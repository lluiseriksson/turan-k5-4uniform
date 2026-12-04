"""
Independent Cross-Check, Exact Zero-Float n=8 Finite Identity, Burnside, and S_7-Invariance Verifier.
- 100% independently implemented from scratch (ZERO imports from verify_zero_float.py).
- Strict stdlib-only import whitelist AST audit (zero floats, zero / division).
- Verifies:
  1. Burnside orbit count N6 = 122 for K_5^(4)-free 6-vertex 4-graphs, ex(6, K_5^(4)) = 12, ex(7, K_5^(4)) = 28.
  2. Exact zero-float Fraction identity LHS == RHS (exact equality, 0 discrepancy!) on 5 concrete dense
     maximal K_5^(4)-free 8-vertex 4-graphs, AND verifies every 7-subset satisfies Psi(G_7) <= U.
  3. Exact S_7 relabelling invariance of Psi on 60 random S_7 permutations of dense K_5^(4)-free 7-graphs.
  4. Direct Psi(G_7) <= U on 100 random K_5^(4)-free Case-2 7-graphs (E <= 19).
  5. Independent verification of |W_tau| = (1, 4, 19, 72, 199), exact S_7-isomorphism counts at top
     Case-1 levels (E=28:1, E=27:1, E=26:19, E=25:188; 209 classes total) with direct Psi <= U on all 209,
     and independent exact rational iterated KNS/Schonheim sequence from Markstrom T(17,5,4) >= 627
     confirming genuine new covering lower bounds for every n >= 44 (starting at T(44,5,4) >= 35,961 > 35,884).
  6. Exact rational arithmetic check of Giraud (1990) 11/16 < U < 1/sqrt(2) (via U^2 < 1/2!) < 71/100 < 1753/2380.
"""
import ast
import hashlib
import itertools
import json
import pathlib
import random
import time
from fractions import Fraction

WHITELIST = frozenset({"ast", "fractions", "hashlib", "itertools", "json", "pathlib", "random", "time"})


def audit_self(path):
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    errs = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name not in WHITELIST:
                    errs.append(f"import {a.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module not in WHITELIST:
                errs.append(f"from {node.module}")
        elif isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            errs.append(f"float literal {node.value!r}")
        elif isinstance(node, ast.Name) and node.id == "float":
            errs.append("float builtin")
        elif isinstance(node, ast.Div):
            errs.append("true-division /")
    if errs:
        raise AssertionError(f"AST audit failed: {errs[:5]}")


def check_no_floats(x):
    if type(x).__name__ == "float":
        raise AssertionError(f"float in cert: {x!r}")
    if isinstance(x, dict):
        for v in x.values():
            check_no_floats(v)
    elif isinstance(x, list):
        for v in x:
            check_no_floats(v)


def unpack_gram(lt):
    n = len(lt)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            val = sum(lt[i][k] * lt[j][k] for k in range(j + 1))
            out[i][j] = val
            out[j][i] = val
    return out


def make_greedy_k5_free(n, seed):
    rng = random.Random(seed)
    all_e = list(itertools.combinations(range(n), 4))
    rng.shuffle(all_e)
    es = set()
    for e in all_e:
        ok = True
        for v in range(n):
            if v in e:
                continue
            if all(tuple(sorted(t + (v,))) in es for t in itertools.combinations(e, 3)):
                ok = False
                break
        if ok:
            es.add(e)
    return es


def main():
    t0 = time.monotonic_ns()
    here = pathlib.Path(__file__).resolve()
    audit_self(here)
    root = here.parent.parent
    cpath = root.joinpath("certs", "cert_turan_k5_4.json")
    raw = cpath.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))
    check_no_floats(cert)

    D_g = cert["D_g"]
    D_g2 = D_g * D_g
    D_u = cert["D_u"]
    U = Fraction(cert["U_num"], cert["U_den"])
    E_cut = cert["E_cut"]
    E_flag_cut = cert["E_flag_cut"]
    v5_int = cert["v5_int"]
    uF_int = cert["uF_int"]

    # 1. Independent Burnside orbit count on 6 vertices for K_5^(4)-free 4-graphs
    e6 = list(itertools.combinations(range(6), 4))
    e6_id = {e: i for i, e in enumerate(e6)}
    k5_masks6 = [sum(1 << e6_id[e] for e in itertools.combinations(sub, 4)) for sub in itertools.combinations(range(6), 5)]
    valid6 = [m for m in range(32768) if not any((m & km).bit_count() == 5 for km in k5_masks6)]
    max_e6 = max(m.bit_count() for m in valid6)
    assert max_e6 == 12
    # Burnside lemma: sum_{p in S_6} |Fix(p)| / 720
    fix_sum = 0
    perms6 = list(itertools.permutations(range(6)))
    valid6_set = set(valid6)
    for p in perms6:
        emap = [e6_id[tuple(sorted((p[a], p[b], p[c], p[d])))] for (a, b, c, d) in e6]
        # Count fixed masks via cycle decomposition of emap!
        vis = [False] * 15
        cycles = []
        for i in range(15):
            if not vis[i]:
                cmask = 0
                cur = i
                while not vis[cur]:
                    vis[cur] = True
                    cmask |= 1 << cur
                    cur = emap[cur]
                cycles.append(cmask)
        nc = len(cycles)
        for sub in range(1 << nc):
            m = 0
            for ci in range(nc):
                if (sub >> ci) & 1:
                    m |= cycles[ci]
            if m in valid6_set:
                fix_sum += 1
    assert fix_sum % 720 == 0 and fix_sum // 720 == 122

    # Build canonical map on 6 vertices independently
    canon6 = {}
    reps6 = []
    for m in valid6:
        if m in canon6:
            continue
        cid = len(reps6)
        reps6.append(m)
        for p in perms6:
            nm = 0
            for j, (a, b, c, d) in enumerate(e6):
                if (m >> j) & 1:
                    nm |= 1 << e6_id[tuple(sorted((p[a], p[b], p[c], p[d])))]
            canon6[nm] = cid
    assert len(reps6) == 122
    ec6 = [m.bit_count() for m in reps6]

    # Independent check that ex(7, K_5^(4)) == 28:
    # Turan 7-vertex: complement is a 7-edge (7,5,4) covering design (e.g. every 5-set misses a 4-edge -> 35 - 7 = 28)
    # Check unique e=12 6-orbit has max extension weight 16 (12 + 16 = 28) and no extension of weight >= 17!
    e12_cids = [i for i in range(122) if ec6[i] == 12]
    assert len(e12_cids) == 1
    m12 = reps6[e12_cids[0]]
    new20 = [e for e in itertools.combinations(range(7), 4) if 6 in e]
    n20_id = {e: i for i, e in enumerate(new20)}
    forbs12 = [sum(1 << n20_id[t + (6,)] for t in itertools.combinations(S, 3)) for si, S in enumerate(e6) if (m12 >> si) & 1]
    full20 = (1 << 20) - 1
    assert not any(not any(((full20 ^ sum(1 << b for b in miss)) & f) == f for f in forbs12) for miss in itertools.combinations(range(20), 3))
    assert any(not any(((full20 ^ sum(1 << b for b in miss)) & f) == f for f in forbs12) for miss in itertools.combinations(range(20), 4))

    # Reconstruct exact rational Q6, Q35_bar, Q5_bar matrices independently
    Q6 = [unpack_gram(lt) for lt in cert["L6_lower_tri"]]

    # (3,5) flags and S_3 average
    f35_can = {}
    f35_reps = []
    for m in range(31):
        sw = (m & 28) | ((m & 1) << 1) | ((m & 2) >> 1)
        cm = min(m, sw)
        if cm not in f35_can:
            f35_can[cm] = len(f35_reps)
            f35_reps.append(cm)
        f35_can[m] = f35_can[cm]
    pairs3 = [(0, 1), (0, 2), (1, 2)]
    p3_id = {pr: i for i, pr in enumerate(pairs3)}
    s3_acts = []
    for p in itertools.permutations(range(3)):
        pm = [p3_id[tuple(sorted((p[a], p[b])))] for (a, b) in pairs3]
        s3_acts.append([f35_can[(cm & 3) | sum((1 << (2 + pm[j])) for j in range(3) if (cm >> (2 + j)) & 1)] for cm in f35_reps])
    Q35_raw = unpack_gram(cert["L35_lower_tri"])
    Q35_bar = [[sum(Q35_raw[ap[i]][ap[j]] for ap in s3_acts) for j in range(23)] for i in range(23)]

    # (5,6) types & blocks
    e5 = list(itertools.combinations(range(5), 4))
    e5_id = {e: i for i, e in enumerate(e5)}
    t5 = list(itertools.combinations(range(5), 3))
    t5_id = {t: i for i, t in enumerate(t5)}
    perms5 = list(itertools.permutations(range(5)))
    q5_reps = []
    q5_map = {}
    for m in range(31):
        if m in q5_map:
            continue
        tid = len(q5_reps)
        q5_reps.append(m)
        for p in perms5:
            nm = sum((1 << e5_id[tuple(sorted((p[a], p[b], p[c], p[d])))]) for j, (a, b, c, d) in enumerate(e5) if (m >> j) & 1)
            if nm not in q5_map:
                inv = [0] * 5
                for v in range(5):
                    inv[p[v]] = v
                q5_map[nm] = (tid, tuple(inv))
    sf_set = {i for i in range(122) if ec6[i] >= E_flag_cut}
    sf_list = sorted(sf_set)
    sf_pos = {c: idx for idx, c in enumerate(sf_list)}
    m5_to_6 = [e6_id[e] for e in e5]
    t5_to_6 = [e6_id[t + (5,)] for t in t5]

    Q5_info = {}  # tid -> (g_sz, Qbar_int, w2i)
    w_sizes = []
    lt_idx = 0
    for tid, rep in enumerate(q5_reps):
        base6 = sum((1 << m5_to_6[j]) for j in range(5) if (rep >> j) & 1)
        wt = [w for w in range(1024) if canon6.get(base6 | sum((1 << t5_to_6[j]) for j in range(10) if (w >> j) & 1), -1) in sf_set]
        w_sizes.append(len(wt))
        if len(wt) < 2:
            continue
        w2i = {w: i for i, w in enumerate(wt)}
        stabs = [p for p in perms5 if sum((1 << e5_id[tuple(sorted((p[a], p[b], p[c], p[d])))]) for j, (a, b, c, d) in enumerate(e5) if (rep >> j) & 1) == rep]
        acts = [[w2i[sum((1 << t5_id[tuple(sorted((p[a], p[b], p[c])))]) for j, (a, b, c) in enumerate(t5) if (w >> j) & 1)] for w in wt] for p in stabs]
        Qi = unpack_gram(cert["L5_lower_tri"][lt_idx])
        lt_idx += 1
        nf = len(wt)
        Qb = [[sum(Qi[ap[i]][ap[j]] for ap in acts) for j in range(nf)] for i in range(nf)]
        Q5_info[tid] = (len(acts), Qb, w2i)
    assert w_sizes == [1, 4, 19, 72, 199], f"Unexpected |W_tau| sizes: {w_sizes}"

    def eval_psi_7_exact(verts, E_set):
        # Returns exact Fraction Psi(G[verts]) directly from definitions!
        # 1. Average B6 over 7 induced 6-subgraphs
        tot_b6 = Fraction(0, 1)
        for drop in range(7):
            sub6 = [verts[i] for i in range(7) if i != drop]
            ec = sum(1 for q in itertools.combinations(sub6, 4) if tuple(sorted(q)) in E_set)
            val = Fraction(ec, 15)
            qsum = 0
            for p in itertools.permutations(sub6):
                r = p[:4]
                vA, vB = p[4], p[5]
                t = 1 if tuple(sorted(r)) in E_set else 0
                fa = sum((1 << j) for j in range(4) if tuple(sorted(r[:j] + r[j + 1:] + (vA,))) in E_set)
                fb = sum((1 << j) for j in range(4) if tuple(sorted(r[:j] + r[j + 1:] + (vB,))) in E_set)
                qsum += Q6[t][fa][fb]
                eA = 1 if tuple(sorted((p[0], p[1], p[2], p[3]))) in E_set else 0
                eB = 1 if tuple(sorted((p[0], p[1], p[4], p[5]))) in E_set else 0
                qsum += Q6[2][eA][eB]
            tot_b6 += val + Fraction(qsum, 720 * D_g2)
        res = tot_b6 * Fraction(1, 7)
        # 2. (3,5) over 105 triples
        s35 = 0
        for R in itertools.combinations(verts, 3):
            rem = [u for u in verts if u not in R]
            for A, B in [((rem[0], rem[1]), (rem[2], rem[3])), ((rem[0], rem[2]), (rem[1], rem[3])), ((rem[0], rem[3]), (rem[1], rem[2]))]:
                mA = (1 if tuple(sorted(R + (A[0],))) in E_set else 0) | ((1 if tuple(sorted(R + (A[1],))) in E_set else 0) << 1) | \
                     ((1 if tuple(sorted((R[0], R[1], A[0], A[1]))) in E_set else 0) << 2) | ((1 if tuple(sorted((R[0], R[2], A[0], A[1]))) in E_set else 0) << 3) | \
                     ((1 if tuple(sorted((R[1], R[2], A[0], A[1]))) in E_set else 0) << 4)
                mB = (1 if tuple(sorted(R + (B[0],))) in E_set else 0) | ((1 if tuple(sorted(R + (B[1],))) in E_set else 0) << 1) | \
                     ((1 if tuple(sorted((R[0], R[1], B[0], B[1]))) in E_set else 0) << 2) | ((1 if tuple(sorted((R[0], R[2], B[0], B[1]))) in E_set else 0) << 3) | \
                     ((1 if tuple(sorted((R[1], R[2], B[0], B[1]))) in E_set else 0) << 4)
                s35 += Q35_bar[f35_can[mA]][f35_can[mB]]
        res += Fraction(s35, 105 * 6 * D_g2)
        # 3. (5,6) over 21 unordered pairs
        s56 = Fraction(0, 1)
        for vA, vB in itertools.combinations(verts, 2):
            core = [u for u in verts if u != vA and u != vB]
            m5 = sum((1 << j) for j, e in enumerate(e5) if tuple(sorted(core[u] for u in e)) in E_set)
            tid, inv = q5_map[m5]
            if tid not in Q5_info:
                continue
            g_sz, Qb, w2i = Q5_info[tid]
            # relabel core by inv
            rcore = [0] * 5
            for orig_i in range(5):
                rcore[inv[orig_i]] = core[orig_i]
            wA = sum((1 << j) for j, t in enumerate(t5) if tuple(sorted((rcore[t[0]], rcore[t[1]], rcore[t[2]], vA))) in E_set)
            wB = sum((1 << j) for j, t in enumerate(t5) if tuple(sorted((rcore[t[0]], rcore[t[1]], rcore[t[2]], vB))) in E_set)
            if wA in w2i and wB in w2i:
                s56 += Fraction(Qb[w2i[wA]][w2i[wB]], 21 * g_sz * D_g2)
        return res + s56

    # 2. EXACT ZERO-FLOAT n=8 FINITE IDENTITY AUDIT (5 concrete dense maximal K_5^(4)-free 8-graphs!)
    for seed in range(5):
        E_set = make_greedy_k5_free(8, seed + 100)
        dens_8 = Fraction(len(E_set), 70)
        # RHS = average of eval_psi_7_exact over all 8 induced 7-subgraphs
        sub7_vals = [eval_psi_7_exact(list(s7), E_set) for s7 in itertools.combinations(range(8), 7)]
        for v in sub7_vals:
            assert v <= U, f"n=8 7-subgraph exceeded U: {v} > {U}"
        rhs = sum(sub7_vals, Fraction(0, 1)) * Fraction(1, 8)
        # LHS = dens_8 + exact disjoint-pair flag averages on G_8
        s45_i = 0
        for r in itertools.permutations(range(8), 4):
            t = 1 if tuple(sorted(r)) in E_set else 0
            rem = [u for u in range(8) if u not in r]
            fs = [sum((1 << j) for j in range(4) if tuple(sorted(r[:j] + r[j + 1:] + (u,))) in E_set) for u in rem]
            for i in range(4):
                for j in range(4):
                    if i != j:
                        s45_i += Q6[t][fs[i]][fs[j]]
        s24_i = 0
        for r in itertools.combinations(range(8), 2):
            rem = [u for u in range(8) if u not in r]
            ps = list(itertools.combinations(rem, 2))
            for A in ps:
                for B in ps:
                    if set(A) & set(B):
                        continue
                    s24_i += Q6[2][1 if tuple(sorted(r + A)) in E_set else 0][1 if tuple(sorted(r + B)) in E_set else 0]
        s35_i = 0
        for R in itertools.combinations(range(8), 3):
            rem = [u for u in range(8) if u not in R]
            ps = list(itertools.combinations(rem, 2))
            for A in ps:
                for B in ps:
                    if set(A) & set(B):
                        continue
                    mA = (1 if tuple(sorted(R + (A[0],))) in E_set else 0) | ((1 if tuple(sorted(R + (A[1],))) in E_set else 0) << 1) | \
                         ((1 if tuple(sorted((R[0], R[1], A[0], A[1]))) in E_set else 0) << 2) | ((1 if tuple(sorted((R[0], R[2], A[0], A[1]))) in E_set else 0) << 3) | \
                         ((1 if tuple(sorted((R[1], R[2], A[0], A[1]))) in E_set else 0) << 4)
                    mB = (1 if tuple(sorted(R + (B[0],))) in E_set else 0) | ((1 if tuple(sorted(R + (B[1],))) in E_set else 0) << 1) | \
                         ((1 if tuple(sorted((R[0], R[1], B[0], B[1]))) in E_set else 0) << 2) | ((1 if tuple(sorted((R[0], R[2], B[0], B[1]))) in E_set else 0) << 3) | \
                         ((1 if tuple(sorted((R[1], R[2], B[0], B[1]))) in E_set else 0) << 4)
                    s35_i += Q35_bar[f35_can[mA]][f35_can[mB]]
        s56 = Fraction(0, 1)
        for core in itertools.combinations(range(8), 5):
            m5 = sum((1 << j) for j, e in enumerate(e5) if tuple(sorted(core[u] for u in e)) in E_set)
            tid, inv = q5_map[m5]
            if tid not in Q5_info:
                continue
            g_sz, Qb, w2i = Q5_info[tid]
            rcore = [0] * 5
            for orig_i in range(5):
                rcore[inv[orig_i]] = core[orig_i]
            rem = [u for u in range(8) if u not in core]
            ws = [sum((1 << j) for j, t in enumerate(t5) if tuple(sorted((rcore[t[0]], rcore[t[1]], rcore[t[2]], u))) in E_set) for u in rem]
            for i in range(3):
                for j in range(3):
                    if i != j and ws[i] in w2i and ws[j] in w2i:
                        s56 += Fraction(Qb[w2i[ws[i]]][w2i[ws[j]]], 56 * 6 * g_sz * D_g2)
        lhs = dens_8 + Fraction(s45_i, 20160 * D_g2) + Fraction(s24_i, 2520 * D_g2) + Fraction(s35_i, 1680 * 6 * D_g2) + s56
        assert lhs == rhs, f"EXACT n=8 identity mismatch on seed {seed}: {lhs} != {rhs}"

    # 3. Exact S_7 relabelling invariance check (60 random S_7 permutations across 6 maximal 7-graphs)
    rng = random.Random(2026)
    for g_idx in range(6):
        E7 = make_greedy_k5_free(7, 500 + g_idx)
        base_val = eval_psi_7_exact(list(range(7)), E7)
        assert base_val <= U
        for _ in range(10):
            perm = list(range(7))
            rng.shuffle(perm)
            E7_p = {tuple(sorted(perm[u] for u in e)) for e in E7}
            assert eval_psi_7_exact(list(range(7)), E7_p) == base_val

    # 4. Random Case-2 check (100 random K_5^(4)-free 7-graphs with E < E_cut)
    c2_checked = 0
    for s in range(100):
        E7 = make_greedy_k5_free(7, 900 + s)
        # Randomly delete edges until E <= E_cut - 1
        e_list = list(E7)
        rng.shuffle(e_list)
        target_e = rng.randint(0, min(len(e_list), E_cut - 1))
        E_sub = set(e_list[:target_e])
        val = eval_psi_7_exact(list(range(7)), E_sub)
        assert val <= U, f"Random Case-2 graph exceeded U: {val} > {U}"
        c2_checked += 1

    # 5. Independent exact S_7-isomorphism enumeration & direct Psi <= U for all top Case-1 levels (E >= 25)
    e7_all = list(itertools.combinations(range(7), 4))
    e7_id = {e: i for i, e in enumerate(e7_all)}
    e6_to_7 = [e7_id[e] for e in e6]
    n20_to_7 = [e7_id[e] for e in new20]
    rank6 = [(ec6[i], i) for i in range(122)]
    # Precompute vertex-deletion edge index lists for fast 6-subgraph extraction
    sub6_idx = []
    for v in range(7):
        rem_v = [u for u in range(7) if u != v]
        sub6_idx.append([e7_id[(rem_v[a], rem_v[b], rem_v[c], rem_v[d])] for (a, b, c, d) in e6])
    # Precompute one canonicalizing perm6 for every valid 6-mask with e >= 11, and Aut(H_0) for e0 >= 11
    cids_ge11 = [c for c in range(122) if ec6[c] >= 11]
    aut_h0 = {}
    perm_to_rep6 = {}
    for cid in cids_ge11:
        m0 = reps6[cid]
        auts = []
        for p in perms6:
            nm = 0
            for j, (a, b, c, d) in enumerate(e6):
                if (m0 >> j) & 1:
                    nm |= 1 << e6_id[tuple(sorted((p[a], p[b], p[c], p[d])))]
            if nm == m0:
                auts.append(p)
            if nm not in perm_to_rep6:
                # p maps m0 -> nm, so inv(p) maps nm -> m0
                invp = [0] * 6
                for i6 in range(6):
                    invp[p[i6]] = i6
                perm_to_rep6[nm] = tuple(invp)
        aut_h0[cid] = auts
    # Precompute 20-bit edge permutation of each Aut(H_0) element for instant Aut(H_0) dedup
    iso_s7_seen = set()
    iso_s7_by_E = {25: 0, 26: 0, 27: 0, 28: 0}
    for cid in cids_ge11:
        e0 = ec6[cid]
        m0 = reps6[cid]
        base7 = sum((1 << e6_to_7[j]) for j in range(15) if (m0 >> j) & 1)
        forbs = [sum(1 << n20_id[t + (6,)] for t in itertools.combinations(S, 3)) for si, S in enumerate(e6) if (m0 >> si) & 1]
        # Build Aut(H_0) action on the 20 incident edges
        aut_maps20 = [[n20_id[tuple(sorted((p[a], p[b], p[c]))) + (6,)] for (a, b, c, _) in new20] for p in aut_h0[cid]]
        min_d = 25 - e0
        seen_aut = set()

        def dfs_top(idx, mask20, wt):
            if wt + (20 - idx) < min_d:
                return
            if idx == 20:
                # Fast Aut(H_0) canonicalization on the 20-bit mask first!
                cm20 = mask20
                for am in aut_maps20:
                    nm20 = 0
                    for j in range(20):
                        if (mask20 >> j) & 1:
                            nm20 |= 1 << am[j]
                    if nm20 < cm20:
                        cm20 = nm20
                if cm20 in seen_aut:
                    return
                seen_aut.add(cm20)
                full7 = base7 | sum((1 << n20_to_7[j]) for j in range(20) if (cm20 >> j) & 1)
                E_tot = e0 + wt
                sub_masks = []
                sub_cids = []
                for v in range(7):
                    sm = 0
                    idxs = sub6_idx[v]
                    for j6 in range(15):
                        if (full7 >> idxs[j6]) & 1:
                            sm |= 1 << j6
                    sub_masks.append(sm)
                    sub_cids.append(canon6[sm])
                if max(rank6[c] for c in sub_cids) != rank6[cid]:
                    return
                # Exact full S_7 canonicalization over all v_star attaining max rank6 (only |Aut(H_0)| perms per v_star!)
                best_m = None
                for v_star in range(7):
                    if sub_cids[v_star] != cid:
                        continue
                    rem_v = [u for u in range(7) if u != v_star]
                    p_base = perm_to_rep6[sub_masks[v_star]]
                    for a6 in aut_h0[cid]:
                        # map rem_v[i] -> a6[p_base[i]], v_star -> 6
                        vmap = [0] * 7
                        for i6 in range(6):
                            vmap[rem_v[i6]] = a6[p_base[i6]]
                        vmap[v_star] = 6
                        nm = 0
                        for je, (a, b, c, d) in enumerate(e7_all):
                            if (full7 >> je) & 1:
                                nm |= 1 << e7_id[tuple(sorted((vmap[a], vmap[b], vmap[c], vmap[d])))]
                        if best_m is None or nm < best_m:
                            best_m = nm
                if best_m not in iso_s7_seen:
                    iso_s7_seen.add(best_m)
                    iso_s7_by_E[E_tot] += 1
                    E_set_top = {e7_all[je] for je in range(35) if (full7 >> je) & 1}
                    assert eval_psi_7_exact(list(range(7)), E_set_top) <= U
                return
            nm20 = mask20 | (1 << idx)
            if not any((nm20 & f) == f for f in forbs):
                dfs_top(idx + 1, nm20, wt + 1)
            dfs_top(idx + 1, mask20, wt)
        dfs_top(0, 0, 0)
    assert iso_s7_by_E == {25: 188, 26: 19, 27: 1, 28: 1}, f"Unexpected S_7 iso counts: {iso_s7_by_E}"

    # 6. Exact headline arithmetic checks & full iterated KNS/Schonheim comparison from T(17,5,4) >= 627
    assert Fraction(11, 16) < U
    assert U * U < Fraction(1, 2)  # exact proof that U < 1/sqrt(2)!
    assert U < Fraction(71, 100) < Fraction(18, 25) < Fraction(1753, 2380)
    K_den = cert["K_den"]
    K45 = Fraction(cert["K45_num"], K_den)
    K24 = Fraction(cert["K24_num"], K_den)
    K35 = Fraction(cert["K35_num"], K_den)
    K56 = Fraction(cert["K56_num"], K_den)

    def env_exact(n):
        return U + K45 * Fraction(1, n - 5) + K24 * Fraction(2 * (2 * n - 7), (n - 4) * (n - 5)) + \
            K35 * Fraction(2 * (2 * n - 9), (n - 5) * (n - 6)) + K56 * Fraction(1, n - 6)

    def comb4(n):
        return (n * (n - 1) * (n - 2) * (n - 3)) // 24

    def comb3(n):
        return (n * (n - 1) * (n - 2)) // 6

    # Iterated KNS/Schonheim from Markstrom T(17,5,4) >= 627: T(n) >= ceil(n/(n-4) * T(n-1))
    kns = {17: 627}
    for n in range(18, 501):
        kns[n] = (n * kns[n - 1] + (n - 4) - 1) // (n - 4)
    assert kns[18] == 807 and kns[43] == 32621 and kns[44] == 35884 and kns[50] == 60880 and kns[100] == 1036704
    # Exact all-n KNS tail bound: T_KNS(n)/C(n,4) <= T_KNS(100)/C(100,4) + 4/(3*C(100,3)) < 2644/10000
    kns_tail_ub = Fraction(kns[100], comb4(100)) + Fraction(4, 3 * comb3(100))
    assert kns_tail_ub < Fraction(2644, 10000)
    assert env_exact(43) < Fraction(1753, 2380)
    assert env_exact(44) < Fraction(7356, 10000)
    # Check concrete covering bounds for all n in 44..500 strictly beat iterated KNS!
    for n in range(44, 501):
        cn4 = comb4(n)
        ev = env_exact(n)
        ex_ub = (ev.numerator * cn4) // ev.denominator
        T_lb = cn4 - ex_ub
        assert T_lb > kns[n], f"Failed iterated KNS at n={n}: {T_lb} <= {kns[n]}"
    c44_4 = comb4(44)
    ev44 = env_exact(44)
    T44_lower = c44_4 - ((ev44.numerator * c44_4) // ev44.denominator)
    assert T44_lower == 35961

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"AST_ZERO_FLOAT_AUDIT: PASS ({here.name})")
    print(f"CERT_SHA256: {sha}")
    print(f"BURNSIDE_N6: 122 PASS | ex(6,K5^4)=12 PASS | ex(7,K5^4)=28 PASS | |W_tau|={w_sizes} PASS")
    print(f"EXACT_N8_FINITE_IDENTITY: 5/5 concrete maximal K_5^(4)-free 8-graphs LHS == RHS EXACT PASS")
    print(f"S7_INVARIANCE: 60/60 exact Fraction equalities PASS")
    print(f"TOP_CASE1_S7_ISO_AUDIT: E>=25 counts {iso_s7_by_E} (209/209 classes <= U) PASS")
    print(f"RANDOM_CASE2_DIRECT_PSI: {c2_checked}/100 <= U PASS")
    print(f"ITERATED_KNS_DOMINATION: all n=44..500 beat KNS(17->n) PASS | T(44,5,4) >= {T44_lower} > {kns[44]} (+77) | tail < 2644/10000 PASS")
    print(f"HEADLINE_INEQUALITIES: 11/16 < {U} < 1/sqrt(2) < 71/100 < 1753/2380 PASS")
    print(f"ALL_INDEPENDENT_CROSS_CHECKS_PASSED in {elapsed_ms} ms")


if __name__ == "__main__":
    main()
