"""
Primary Pure-Stdlib Zero-Float Exhaustive Verifier for Certified N = 7 Flag-Algebra Bound on pi(K_5^(4)).
- Strict stdlib-only import whitelist AST audit (zero float literals, zero float() calls, zero / division).
- Recomputes all 122 K_5^(4)-free 6-vertex 4-graph orbits and exact hitting-set bounds d_max(c) = 20 - tau_3(H_c).
- Reconstructs exact integer Gram matrices Q = L L^T (automatically PSD) and exact integer stabilizer averages.
- Verifies exact pairwise envelopes (Q35 <= v5, Q5 <= uF) and finite-n diagonal bounds K = (K45, K24, K35, K56).
- Exhaustively verifies ALL Case-1 N=7 K_5^(4)-free representatives (E >= E_cut) and ALL Case-2 edge-count tuples (E < E_cut).
"""
import ast
import hashlib
import itertools
import json
import pathlib
import sys
import time
from fractions import Fraction

ALLOWED_IMPORTS = frozenset({"ast", "fractions", "hashlib", "itertools", "json", "pathlib", "sys", "time"})


def ast_audit_zero_float(script_path):
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name not in ALLOWED_IMPORTS:
                    violations.append(f"Disallowed import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module not in ALLOWED_IMPORTS:
                violations.append(f"Disallowed from-import: {node.module}")
        elif isinstance(node, ast.Constant):
            if type(node.value).__name__ == "float":
                violations.append(f"Float literal: {node.value!r}")
        elif isinstance(node, ast.Name):
            if node.id == "float":
                violations.append("Reference to float builtin")
        elif isinstance(node, ast.Div):
            violations.append("True-division operator / forbidden")
    if violations:
        raise AssertionError(f"AST zero-float audit FAILED on {script_path}: {violations[:5]}")


def json_no_floats(obj):
    if type(obj).__name__ == "float":
        raise AssertionError(f"Float found in JSON certificate: {obj!r}")
    if isinstance(obj, dict):
        for v in obj.values():
            json_no_floats(v)
    elif isinstance(obj, list):
        for v in obj:
            json_no_floats(v)


def lt_to_gram_int(lt):
    n = len(lt)
    # Q[i][j] = sum_{k=0..min(i,j)} lt[i][k] * lt[j][k]
    Q = [[0] * n for _ in range(n)]
    for i in range(n):
        li = lt[i]
        for j in range(i + 1):
            lj = lt[j]
            s = 0
            for k in range(j + 1):
                s += li[k] * lj[k]
            Q[i][j] = s
            Q[j][i] = s
    return Q


def main():
    t0 = time.monotonic_ns()
    here = pathlib.Path(__file__).resolve()
    ast_audit_zero_float(here)
    root = here.parent.parent
    cert_path = root.joinpath("certs", "cert_turan_k5_4.json")
    raw_bytes = cert_path.read_bytes()
    sha256_hex = hashlib.sha256(raw_bytes).hexdigest()
    cert = json.loads(raw_bytes.decode("utf-8"))
    json_no_floats(cert)

    E_cut = cert["E_cut"]
    E_flag_cut = cert["E_flag_cut"]
    D_g = cert["D_g"]
    D_g2 = D_g * D_g
    D_u = cert["D_u"]
    U_num = cert["U_num"]
    U_den = cert["U_den"]
    U_frac = Fraction(U_num, U_den)
    K_den = cert["K_den"]
    K45 = Fraction(cert["K45_num"], K_den)
    K24 = Fraction(cert["K24_num"], K_den)
    K35 = Fraction(cert["K35_num"], K_den)
    K56 = Fraction(cert["K56_num"], K_den)
    v5_int = cert["v5_int"]
    uF_int = cert["uF_int"]
    assert all(x >= 0 for x in v5_int) and len(v5_int) == 5
    assert all(x >= 0 for x in uF_int)

    # 1. Reconstruct 5-vertex K_5^(4)-free types (5 types: e5 = 0..4) and stabilizers
    edges5 = list(itertools.combinations(range(5), 4))
    e5_idx = {e: i for i, e in enumerate(edges5)}
    perms5_v = list(itertools.permutations(range(5)))
    perms5_e = [[e5_idx[tuple(sorted((p[a], p[b], p[c], p[d])))] for (a, b, c, d) in edges5] for p in perms5_v]
    q5_reps = []
    q5_to_rep = [None] * 32
    for m in range(31):
        if q5_to_rep[m] is not None:
            continue
        tid = len(q5_reps)
        q5_reps.append(m)
        for p, em in zip(perms5_v, perms5_e):
            nm = 0
            for j in range(5):
                if (m >> j) & 1:
                    nm |= 1 << em[j]
            if q5_to_rep[nm] is None:
                inv = [0] * 5
                for v in range(5):
                    inv[p[v]] = v
                q5_to_rep[nm] = (tid, tuple(inv))
    assert len(q5_reps) == 5
    q5_stabs = [
        [p for p, em in zip(perms5_v, perms5_e)
         if sum((1 << em[j]) for j in range(5) if (rep >> j) & 1) == rep]
        for rep in q5_reps
    ]

    # 2. Reconstruct all 122 K_5^(4)-free 6-vertex 4-graph orbits
    edges6 = list(itertools.combinations(range(6), 4))
    e6_idx = {e: i for i, e in enumerate(edges6)}
    k5_6 = [sum(1 << e6_idx[e] for e in itertools.combinations(sub, 4)) for sub in itertools.combinations(range(6), 5)]
    perms6_v = list(itertools.permutations(range(6)))
    perms6_e = [[e6_idx[tuple(sorted((p[a], p[b], p[c], p[d])))] for (a, b, c, d) in edges6] for p in perms6_v]
    canon6 = [-1] * 32768
    reps6 = []
    stabs6_v = []
    for m in range(32768):
        if any((m & km).bit_count() == 5 for km in k5_6):
            continue
        if canon6[m] != -1:
            continue
        cid = len(reps6)
        reps6.append(m)
        st = []
        for p, em in zip(perms6_v, perms6_e):
            nm = 0
            x = m
            while x:
                lsb = x & -x
                nm |= 1 << em[lsb.bit_length() - 1]
                x ^= lsb
            canon6[nm] = cid
            if nm == m:
                st.append(p)
        stabs6_v.append(st)
    N6 = len(reps6)
    assert N6 == 122
    ec6 = [m.bit_count() for m in reps6]

    # 3. Exact hitting-set bound d_max(c) = 20 - tau_3(H_c)
    tri6 = list(itertools.combinations(range(6), 3))
    tri6_idx = {t: i for i, t in enumerate(tri6)}
    e6_tri = [sum(1 << tri6_idx[t] for t in itertools.combinations(e, 3)) for e in edges6]

    def min_hit(m6):
        sets = [e6_tri[i] for i in range(15) if (m6 >> i) & 1]
        if not sets:
            return 0
        best = [20]

        def bt(rem, k):
            if k >= best[0]:
                return
            if not rem:
                best[0] = k
                return
            x = rem[0]
            while x:
                b = x & -x
                x ^= b
                bt([s for s in rem if not (s & b)], k + 1)

        bt(sets, 0)
        return best[0]

    Emax6 = [ec6[i] + (20 - min_hit(reps6[i])) for i in range(N6)]

    # 4. Reconstruct exact integer Gram matrices Q6[0..2] and exact B6_num[h] (denom = 720 * D_g^2)
    L6_list = cert["L6_lower_tri"]
    assert len(L6_list) == 3 and len(L6_list[0]) == 16 and len(L6_list[1]) == 15 and len(L6_list[2]) == 2
    Q6_ints = [lt_to_gram_int(lt) for lt in L6_list]

    # Check K45 and K24 diagonal bounds
    for t in (0, 1):
        for i in range(len(Q6_ints[t])):
            assert Fraction(Q6_ints[t][i][i], D_g2) <= K45
    for i in range(2):
        assert Fraction(Q6_ints[2][i][i], D_g2) <= K24

    B6_num = [ec6[h] * 48 * D_g2 for h in range(N6)]  # ec6 / 15 = (ec6 * 48) / 720
    # Precompute permutation incidence for (4,5) and (2,4) on 6 vertices
    p6_e4 = []
    p6_fA = []
    p6_fB = []
    p6_24A = []
    p6_24B = []
    for p in perms6_v:
        r = p[:4]
        vA, vB = p[4], p[5]
        p6_e4.append(e6_idx[tuple(sorted(r))])
        p6_fA.append(tuple(e6_idx[tuple(sorted(r[:j] + r[j + 1:] + (vA,)))] for j in range(4)))
        p6_fB.append(tuple(e6_idx[tuple(sorted(r[:j] + r[j + 1:] + (vB,)))] for j in range(4)))
        p6_24A.append(e6_idx[tuple(sorted((p[0], p[1], p[2], p[3])))])
        p6_24B.append(e6_idx[tuple(sorted((p[0], p[1], p[4], p[5])))])

    Q6_0, Q6_1, Q6_2 = Q6_ints
    for h, m in enumerate(reps6):
        s_val = 0
        for idx_p in range(720):
            t = (m >> p6_e4[idx_p]) & 1
            a0, a1, a2, a3 = p6_fA[idx_p]
            b0, b1, b2, b3 = p6_fB[idx_p]
            fa = ((m >> a0) & 1) | (((m >> a1) & 1) << 1) | (((m >> a2) & 1) << 2) | (((m >> a3) & 1) << 3)
            fb = ((m >> b0) & 1) | (((m >> b1) & 1) << 1) | (((m >> b2) & 1) << 2) | (((m >> b3) & 1) << 3)
            s_val += Q6_1[fa][fb] if t else Q6_0[fa][fb]
            s_val += Q6_2[(m >> p6_24A[idx_p]) & 1][(m >> p6_24B[idx_p]) & 1]
        B6_num[h] += s_val

    # 5. Reconstruct (3,5) flags (23 flags), S_3 stabilizer average, envelope v5, and K35
    f35_canon = [-1] * 32
    f35_reps = []
    f35_ec = []
    for m in range(31):
        m_sw = (m & 28) | ((m & 1) << 1) | ((m & 2) >> 1)
        cm = m if m < m_sw else m_sw
        if f35_canon[cm] == -1:
            f35_canon[cm] = len(f35_reps)
            f35_reps.append(cm)
            f35_ec.append(cm.bit_count())
        f35_canon[m] = f35_canon[cm]
    NF35 = len(f35_reps)
    assert NF35 == 23
    pairs3 = [(0, 1), (0, 2), (1, 2)]
    p3_idx = {pr: i for i, pr in enumerate(pairs3)}
    s3_acts35 = []
    for p in itertools.permutations(range(3)):
        pmap = [p3_idx[tuple(sorted((p[a], p[b])))] for (a, b) in pairs3]
        act = []
        for cm in f35_reps:
            nm = (cm & 3) | sum((1 << (2 + pmap[j])) for j in range(3) if (cm >> (2 + j)) & 1)
            act.append(f35_canon[nm])
        s3_acts35.append(act)

    L35_lt = cert["L35_lower_tri"]
    assert len(L35_lt) == 23
    Q35_raw = lt_to_gram_int(L35_lt)
    Q35_bar = [[0] * NF35 for _ in range(NF35)]
    for ap in s3_acts35:
        for i in range(NF35):
            ai = ap[i]
            row_r = Q35_raw[ai]
            row_b = Q35_bar[i]
            for j in range(NF35):
                row_b[j] += row_r[ap[j]]
    for i in range(NF35):
        assert Fraction(Q35_bar[i][i], 6 * D_g2) <= K35
        for j in range(i, NF35):
            assert 2 * Q35_bar[i][j] * D_u <= (v5_int[f35_ec[i]] + v5_int[f35_ec[j]]) * (6 * D_g2)
    Q35_s8 = [[Q35_bar[i][j] * 8 for j in range(NF35)] for i in range(NF35)]

    # 6. Reconstruct (5,6) blocks for S_flag = {e >= E_flag_cut}, stabilizer averages, envelope uF, and K56
    S_flag = [i for i in range(N6) if ec6[i] >= E_flag_cut]
    sf_set = set(S_flag)
    NonF = [i for i in range(N6) if i not in sf_set]
    sf_pos = {c: idx for idx, c in enumerate(S_flag)}
    assert len(uF_int) == len(S_flag)

    tri5 = list(itertools.combinations(range(5), 3))
    tri5_idx = {t: i for i, t in enumerate(tri5)}
    m5_to_m6 = [e6_idx[e] for e in edges5]
    w10_to_m6 = [e6_idx[t + (5,)] for t in tri5]

    active_q5 = []
    for tid, rep in enumerate(q5_reps):
        base6 = sum((1 << m5_to_m6[j]) for j in range(5) if (rep >> j) & 1)
        wt = [w for w in range(1024) if canon6[base6 | sum((1 << w10_to_m6[j]) for j in range(10) if (w >> j) & 1)] in sf_set]
        if len(wt) < 2:
            continue
        w2i = {w: i for i, w in enumerate(wt)}
        st_acts = [
            [w2i[sum((1 << tri5_idx[tuple(sorted((p[a], p[b], p[c])))]) for j, (a, b, c) in enumerate(tri5) if (w >> j) & 1)] for w in wt]
            for p in q5_stabs[tid]
        ]
        wc = [sf_pos[canon6[base6 | sum((1 << w10_to_m6[j]) for j in range(10) if (w >> j) & 1)]] for w in wt]
        active_q5.append((tid, rep, wt, w2i, st_acts, wc))

    assert cert["L5_tids"] == [e[0] for e in active_q5]
    L5_list = cert["L5_lower_tri"]
    assert len(L5_list) == len(active_q5)

    Q5_scaled = []
    for bi, (lt, entry) in enumerate(zip(L5_list, active_q5)):
        tid, rep, wt, w2i, st_acts, wc = entry
        nf = len(wt)
        assert len(lt) == nf
        Qi = lt_to_gram_int(lt)
        g_sz = len(st_acts)
        assert 240 % g_sz == 0
        Qbar = [[0] * nf for _ in range(nf)]
        for ap in st_acts:
            for i in range(nf):
                ri = Qi[ap[i]]
                rb = Qbar[i]
                for j in range(nf):
                    rb[j] += ri[ap[j]]
        den = g_sz * D_g2
        for i in range(nf):
            assert Fraction(Qbar[i][i], den) <= K56
            for j in range(i, nf):
                assert 2 * Qbar[i][j] * D_u <= (uF_int[wc[i]] + uF_int[wc[j]]) * den
        sc = 240 // g_sz
        Q5_scaled.append([[Qbar[i][j] * sc for j in range(nf)] for i in range(nf)])

    # 7. Exhaustive Case-2 verification over ALL valid edge-count 7-tuples (E < E_cut)
    subs5_6 = [tuple(e6_idx[e] for e in itertools.combinations(sub, 4)) for sub in itertools.combinations(range(6), 5)]
    B6_c2 = []
    for h, m6 in enumerate(reps6):
        s5 = 0
        for e_idxs in subs5_6:
            ec5 = sum((m6 >> ei) & 1 for ei in e_idxs)
            s5 += v5_int[ec5]
        B6_c2.append(Fraction(B6_num[h], 720 * D_g2) + Fraction(s5, 6 * D_u))

    max_c2 = Fraction(-10, 1)
    n_c2_tuples = 0
    for E in range(0, E_cut):
        S = 3 * E
        valid_es = sorted(set(ec6[i] for i in range(N6) if ec6[i] <= E <= Emax6[i]))
        if not valid_es:
            continue
        M_nonf = {}
        for e in valid_es:
            if e < E_flag_cut:
                cids = [i for i in NonF if ec6[i] == e and e <= E <= Emax6[i]]
                M_nonf[e] = max(B6_c2[c] for c in cids)
        M_fl = {}
        for kf in range(1, 8):
            for e in valid_es:
                if e >= E_flag_cut:
                    idxs = [k for k, cid in enumerate(S_flag) if ec6[cid] == e and e <= E <= Emax6[cid]]
                    M_fl[(kf, e)] = max(B6_c2[S_flag[k]] + Fraction((kf - 1) * uF_int[k], 6 * D_u) for k in idxs)

        def gen_c2(idx, rem_k, rem_s, cur):
            nonlocal max_c2, n_c2_tuples
            if rem_k == 0:
                if rem_s == 0 and cur[-1] - cur[0] <= 10:
                    n_c2_tuples += 1
                    kf = sum(1 for e in cur if e >= E_flag_cut)
                    tot = Fraction(0, 1)
                    for e in cur:
                        tot += M_fl[(kf, e)] if e >= E_flag_cut else M_nonf[e]
                    val = tot * Fraction(1, 7)
                    if val > max_c2:
                        max_c2 = val
                    assert val <= U_frac, f"Case-2 violation at E={E}, tup={cur}: {val} > {U_frac}"
                return
            if valid_es[idx] * rem_k > rem_s or valid_es[-1] * rem_k < rem_s:
                return
            for j in range(idx, len(valid_es)):
                e = valid_es[j]
                if cur and e - cur[0] > 10:
                    break
                if e * rem_k > rem_s:
                    break
                gen_c2(j, rem_k - 1, rem_s - e, cur + [e])

        gen_c2(0, 7, S, [])

    assert n_c2_tuples == cert["n_case2_tuples"]

    # 8. Exhaustive Case-1 verification over ALL N=7 K_5^(4)-free reps with E >= E_cut!
    edges7 = list(itertools.combinations(range(7), 4))
    new20 = [e for e in edges7 if 6 in e]
    n20_idx = {e: i for i, e in enumerate(new20)}

    def e7_src(quad):
        q = tuple(sorted(quad))
        return (0, e6_idx[q]) if 6 not in q else (1, n20_idx[q])

    triples35 = []
    for R in itertools.combinations(range(7), 3):
        rem = [u for u in range(7) if u not in R]
        for A, B in [
            ((rem[0], rem[1]), (rem[2], rem[3])),
            ((rem[0], rem[2]), (rem[1], rem[3])),
            ((rem[0], rem[3]), (rem[1], rem[2])),
        ]:
            fA_e = [
                e7_src(R + (A[0],)),
                e7_src(R + (A[1],)),
                e7_src((R[0], R[1], A[0], A[1])),
                e7_src((R[0], R[2], A[0], A[1])),
                e7_src((R[1], R[2], A[0], A[1])),
            ]
            fB_e = [
                e7_src(R + (B[0],)),
                e7_src(R + (B[1],)),
                e7_src((R[0], R[1], B[0], B[1])),
                e7_src((R[0], R[2], B[0], B[1])),
                e7_src((R[1], R[2], B[0], B[1])),
            ]
            triples35.append((fA_e, fB_e))
    assert len(triples35) == 105

    pairs7 = []
    for vA, vB in itertools.combinations(range(7), 2):
        core = [u for u in range(7) if u != vA and u != vB]
        c_e = [e7_src(tuple(core[u] for u in e)) + (j,) for j, e in enumerate(edges5)]
        wA_e = [e7_src((core[t[0]], core[t[1]], core[t[2]], vA)) + (j,) for j, t in enumerate(tri5)]
        wB_e = [e7_src((core[t[0]], core[t[1]], core[t[2]], vB)) + (j,) for j, t in enumerate(tri5)]
        pairs7.append((c_e, wA_e, wB_e))
    assert len(pairs7) == 21

    blk_by_tid = {entry[0]: bi for bi, entry in enumerate(active_q5)}
    m5_tbl = [None] * 31
    for m5 in range(31):
        tid, inv = q5_to_rep[m5]
        bi = blk_by_tid.get(tid)
        if bi is None:
            continue
        w2i = active_q5[bi][3]
        tmap = [tri5_idx[tuple(sorted((inv[a], inv[b], inv[c])))] for (a, b, c) in tri5]
        comp = [-1] * 1024
        for w in range(1024):
            nw = 0
            for j in range(10):
                if (w >> j) & 1:
                    nw |= 1 << tmap[j]
            if nw in w2i:
                comp[w] = w2i[nw]
        m5_tbl[m5] = (bi, comp)

    k5_new = [(s_idx, sum(1 << n20_idx[t + (6,)] for t in itertools.combinations(S, 3))) for s_idx, S in enumerate(edges6)]
    sub6_maps = []
    for v in range(6):
        verts = [u for u in range(7) if u != v]
        v_pos = {u: i for i, u in enumerate(verts)}
        g6b = []
        n20b = []
        for e in itertools.combinations(verts, 4):
            dst = e6_idx[tuple(v_pos[u] for u in e)]
            if 6 not in e:
                g6b.append((e6_idx[e], dst))
            else:
                n20b.append((n20_idx[e], dst))
        sub6_maps.append((g6b, n20b))

    rank6 = {cid: r for r, cid in enumerate(sorted(range(N6), key=lambda c: (ec6[c], c)))}
    COM_DEN = 5040 * D_g2
    # Exact integer RHS bound: lhs_num * U_den <= U_num * COM_DEN
    RHS_INT = U_num * COM_DEN
    max_c1_num = -10**30
    n_c1_reps = 0

    for cid0 in range(N6):
        e0 = ec6[cid0]
        if e0 < (3 * E_cut + 6) // 7:
            continue
        r0 = rank6[cid0]
        m6 = reps6[cid0]
        forbs = tuple(req for s_idx, req in k5_new if (m6 >> s_idx) & 1)
        min_d = E_cut - e0
        if min_d > 20:
            continue
        st_n20 = [
            tuple(n20_idx[tuple(sorted((p[a], p[b], p[c]))) + (6,)] for (a, b, c, _) in new20)
            for p in stabs6_v[cid0]
        ]
        # Pre-specialize sub6_maps, triples35, and pairs7 for fixed m6!
        s6_spec = []
        for g6b, n20b in sub6_maps:
            base_s = sum((1 << dst) for sb, dst in g6b if (m6 >> sb) & 1)
            s6_spec.append((base_s, tuple((nb, 1 << dst) for nb, dst in n20b)))

        t35_spec = []
        for fA_e, fB_e in triples35:
            bA = 0
            dA = []
            for j, (src, b) in enumerate(fA_e):
                if src == 0:
                    if (m6 >> b) & 1:
                        bA |= 1 << j
                else:
                    dA.append((b, 1 << j))
            bB = 0
            dB = []
            for j, (src, b) in enumerate(fB_e):
                if src == 0:
                    if (m6 >> b) & 1:
                        bB |= 1 << j
                else:
                    dB.append((b, 1 << j))
            t35_spec.append((bA, tuple(dA), bB, tuple(dB)))
        t35_spec = tuple(t35_spec)

        p7_spec = []
        for c_e, wA_e, wB_e in pairs7:
            bc = 0
            dc = []
            for src, b, j in c_e:
                if src == 0:
                    if (m6 >> b) & 1:
                        bc |= 1 << j
                else:
                    dc.append((b, 1 << j))
            bA = 0
            dA = []
            for src, b, j in wA_e:
                if src == 0:
                    if (m6 >> b) & 1:
                        bA |= 1 << j
                else:
                    dA.append((b, 1 << j))
            bB = 0
            dB = []
            for src, b, j in wB_e:
                if src == 0:
                    if (m6 >> b) & 1:
                        bB |= 1 << j
                else:
                    dB.append((b, 1 << j))
            p7_spec.append((bc, tuple(dc), bA, tuple(dA), bB, tuple(dB)))
        p7_spec = tuple(p7_spec)

        b6_cid0 = B6_num[cid0]
        seen20 = set()

        def dfs(bit, mask, d):
            nonlocal max_c1_num, n_c1_reps
            if d + (20 - bit) < min_d:
                return
            if bit == 20:
                if mask in seen20:
                    return
                total = b6_cid0
                for base_s, n20_pairs in s6_spec:
                    subm = base_s
                    for nb, dbit in n20_pairs:
                        if (mask >> nb) & 1:
                            subm |= dbit
                    c = canon6[subm]
                    if rank6[c] > r0:
                        return
                    total += B6_num[c]
                for em20 in st_n20:
                    nm = 0
                    x = mask
                    while x:
                        lsb = x & -x
                        nm |= 1 << em20[lsb.bit_length() - 1]
                        x ^= lsb
                    seen20.add(nm)
                n_c1_reps += 1
                # Evaluate Q35_s8
                for bA, dA, bB, dB in t35_spec:
                    mA = bA
                    for nb, jbit in dA:
                        if (mask >> nb) & 1:
                            mA |= jbit
                    mB = bB
                    for nb, jbit in dB:
                        if (mask >> nb) & 1:
                            mB |= jbit
                    total += Q35_s8[f35_canon[mA]][f35_canon[mB]]
                # Evaluate Q5_scaled
                for bc, dc, bA, dA, bB, dB in p7_spec:
                    m5 = bc
                    for nb, jbit in dc:
                        if (mask >> nb) & 1:
                            m5 |= jbit
                    ent = m5_tbl[m5]
                    if ent is None:
                        continue
                    bi, comp = ent
                    wA = bA
                    for nb, jbit in dA:
                        if (mask >> nb) & 1:
                            wA |= jbit
                    ia = comp[wA]
                    if ia < 0:
                        continue
                    wB = bB
                    for nb, jbit in dB:
                        if (mask >> nb) & 1:
                            wB |= jbit
                    ib = comp[wB]
                    if ib < 0:
                        continue
                    total += Q5_scaled[bi][ia][ib]
                if total > max_c1_num:
                    max_c1_num = total
                assert total * U_den <= RHS_INT, f"Case-1 violation: {total}/{COM_DEN} > {U_frac}"
                return
            nm = mask | (1 << bit)
            ok = True
            for f in forbs:
                if (nm & f) == f:
                    ok = False
                    break
            if ok:
                dfs(bit + 1, nm, d + 1)
            dfs(bit + 1, mask, d)

        dfs(0, 0, 0)

    assert n_c1_reps == cert["n_case1_reps"]
    max_c1 = Fraction(max_c1_num, COM_DEN)

    # 9. Verify exact finite-n envelope-sharp crossover thresholds
    def env_n(n):
        return (
            U_frac
            + K45 * Fraction(1, n - 5)
            + K24 * Fraction(2 * (2 * n - 7), (n - 4) * (n - 5))
            + K35 * Fraction(2 * (2 * n - 9), (n - 5) * (n - 6))
            + K56 * Fraction(1, n - 6)
        )

    thresholds = {}
    for label, target in [
        ("Markstrom_1753_2380", Fraction(1753, 2380)),
        ("18_25", Fraction(18, 25)),
        ("71_100", Fraction(71, 100)),
    ]:
        n = 7
        while env_n(n) >= target:
            n += 1
        assert env_n(n - 1) >= target and env_n(n) < target
        thresholds[label] = n

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"AST_ZERO_FLOAT_AUDIT: PASS ({here.name})")
    print(f"CERT_SHA256: {sha256_hex} ({len(raw_bytes)} bytes, zero floats)")
    print(f"N6_ORBITS: {N6} | E_cut={E_cut} | E_flag_cut={E_flag_cut}")
    print(f"CASE1_VERIFIED: {n_c1_reps}/{cert['n_case1_reps']} reps, exact max = {max_c1.numerator}/{max_c1.denominator}")
    print(f"CASE2_VERIFIED: {n_c2_tuples}/{cert['n_case2_tuples']} tuples, exact max = {max_c2.numerator}/{max_c2.denominator}")
    print(f"CERTIFIED_BOUND: pi(K_5^(4)) <= {U_num}/{U_den} (strictly < 71/100 < 1753/2380)")
    print(f"ENVELOPE_SHARP_THRESHOLDS: {thresholds}")
    print(f"ALL_EXACT_ZERO_FLOAT_CHECKS_PASSED in {elapsed_ms} ms")


if __name__ == "__main__":
    main()
