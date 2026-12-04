"""
CYCLE 19 TOTAL-EDGE REVOLUTION:
Partition ALL N=7 K_5^(4)-free 4-graphs by TOTAL EDGE COUNT E(G_7)!!
- Case 1: ALL N=7 K_5^(4)-free 4-graphs with E(G_7) >= E_cut (E_cut=23 -> only 13,423 reps; E_cut=22 -> only 52,451 reps!)
- Case 2: ALL N=7 K_5^(4)-free 4-graphs with E(G_7) <= E_cut - 1 (edge density <= 22/35 = 0.6286 or <= 21/35 = 0.6000!)
  with exact sum_{v=0}^6 e(G_7 - v) = 3E, exact e <= E <= Emax6[c], and exact max_e - min_e <= 10!
"""
import itertools, time
import numpy as np
import scipy.sparse as sp
import cvxpy as cp

t0 = time.time()
edges5 = list(itertools.combinations(range(5), 4)); e5_idx = {e: i for i, e in enumerate(edges5)}
perms5_v = list(itertools.permutations(range(5)))
perms5_e = [[e5_idx[tuple(sorted((p[a],p[b],p[c],p[d])))] for (a,b,c,d) in edges5] for p in perms5_v]
q5_reps, q5_to_rep = [], [None]*32
for m in range(31):
    if q5_to_rep[m] is not None: continue
    tid = len(q5_reps); q5_reps.append(m)
    for p, em in zip(perms5_v, perms5_e):
        nm = sum((1 << em[j]) for j in range(5) if (m >> j) & 1)
        if q5_to_rep[nm] is None:
            inv = [0]*5
            for v in range(5): inv[p[v]] = v
            q5_to_rep[nm] = (tid, tuple(inv))
q5_stabs = [[p for p, em in zip(perms5_v, perms5_e) if sum((1 << em[j]) for j in range(5) if (rep >> j) & 1) == rep] for rep in q5_reps]

edges6 = list(itertools.combinations(range(6), 4)); e6_idx = {e: i for i, e in enumerate(edges6)}
k5_6 = [sum(1 << e6_idx[e] for e in itertools.combinations(sub, 4)) for sub in itertools.combinations(range(6), 5)]
perms6_v = list(itertools.permutations(range(6)))
perms6_e = [[e6_idx[tuple(sorted((p[a],p[b],p[c],p[d])))] for (a,b,c,d) in edges6] for p in perms6_v]
canon6 = [-1]*32768; reps6, stabs6_v = [], []
for m in range(32768):
    if any((m & km).bit_count() == 5 for km in k5_6): continue
    if canon6[m] != -1: continue
    cid = len(reps6); reps6.append(m); st = []
    for p, em in zip(perms6_v, perms6_e):
        nm = 0; x = m
        while x: lsb = x & -x; nm |= 1 << em[lsb.bit_length()-1]; x ^= lsb
        canon6[nm] = cid
        if nm == m: st.append(p)
    stabs6_v.append(st)
N6 = len(reps6); ec6 = [m.bit_count() for m in reps6]
dens6 = np.array([e / 15.0 for e in ec6])

tri6 = list(itertools.combinations(range(6), 3))
e6_tri = [sum(1 << tri6.index(t) for t in itertools.combinations(e, 3)) for e in edges6]
def min_hit(m6):
    sets = [e6_tri[i] for i in range(15) if (m6 >> i) & 1]
    if not sets: return 0
    best = [20]
    def bt(rem, k):
        if k >= best[0]: return
        if not rem: best[0] = k; return
        x = rem[0]
        while x:
            b = x & -x; x ^= b
            bt([s for s in rem if not (s & b)], k + 1)
    bt(sets, 0)
    return best[0]
dmax6 = [20 - min_hit(m) for m in reps6]
Emax6 = [ec6[i] + dmax6[i] for i in range(N6)]

sub5_in_6 = np.zeros((N6, 5))
subs5_6 = [tuple(e6_idx[e] for e in itertools.combinations(sub, 4)) for sub in itertools.combinations(range(6), 5)]
for cid, m6 in enumerate(reps6):
    for e_idxs in subs5_6:
        sub5_in_6[cid, sum((m6 >> ei) & 1 for ei in e_idxs)] += 1.0 / 6.0

b6_blocks = []
for t in (0, 1):
    nf = 16 if t == 0 else 15
    A = np.zeros((N6, nf, nf))
    for hid, m in enumerate(reps6):
        for p in perms6_v:
            r = p[:4]; vA, vB = p[4], p[5]
            if ((m >> e6_idx[tuple(sorted(r))]) & 1) != t: continue
            fa = sum((1 << j) for j in range(4) if (m >> e6_idx[tuple(sorted(r[:j] + r[j+1:] + (vA,)))]) & 1)
            fb = sum((1 << j) for j in range(4) if (m >> e6_idx[tuple(sorted(r[:j] + r[j+1:] + (vB,)))]) & 1)
            A[hid, fa, fb] += 1.0 / 720.0
    b6_blocks.append((nf, A))
A24 = np.zeros((N6, 2, 2))
for hid, m in enumerate(reps6):
    for p in perms6_v:
        fa = 1 if (m >> e6_idx[tuple(sorted((p[0],p[1],p[2],p[3])))]) & 1 else 0
        fb = 1 if (m >> e6_idx[tuple(sorted((p[0],p[1],p[4],p[5])))]) & 1 else 0
        A24[hid, fa, fb] += 1.0 / 720.0
b6_blocks.append((2, A24))

f35_canon = [-1]*32; f35_reps = []; f35_ec = []
for m in range(31):
    m_sw = (m & 28) | ((m & 1) << 1) | ((m & 2) >> 1)
    cm = min(m, m_sw)
    if f35_canon[cm] == -1:
        fid = len(f35_reps); f35_reps.append(cm); f35_ec.append(cm.bit_count())
        f35_canon[cm] = fid
    f35_canon[m] = f35_canon[cm]
NF35 = len(f35_reps)
pairs3 = [(0,1), (0,2), (1,2)]; p3_idx = {pr: i for i, pr in enumerate(pairs3)}
s3_acts35 = []
for p in itertools.permutations(range(3)):
    pmap = [p3_idx[tuple(sorted((p[a], p[b])))] for (a, b) in pairs3]
    act = []
    for cm in f35_reps:
        nm = (cm & 3) | sum((1 << (2 + pmap[j])) for j in range(3) if (cm >> (2 + j)) & 1)
        act.append(f35_canon[nm])
    s3_acts35.append(act)

edges7 = list(itertools.combinations(range(7), 4))
new20 = [e for e in edges7 if 6 in e]; n20_idx = {e: i for i, e in enumerate(new20)}
def e7_src(quad):
    q = tuple(sorted(quad))
    return (0, e6_idx[q]) if 6 not in q else (1, n20_idx[q])

triples35 = []
for R in itertools.combinations(range(7), 3):
    rem = [u for u in range(7) if u not in R]
    for A, B in [((rem[0], rem[1]), (rem[2], rem[3])),
                 ((rem[0], rem[2]), (rem[1], rem[3])),
                 ((rem[0], rem[3]), (rem[1], rem[2]))]:
        fA_e = [e7_src(R + (A[0],)), e7_src(R + (A[1],)),
                e7_src((R[0], R[1], A[0], A[1])), e7_src((R[0], R[2], A[0], A[1])), e7_src((R[1], R[2], A[0], A[1]))]
        fB_e = [e7_src(R + (B[0],)), e7_src(R + (B[1],)),
                e7_src((R[0], R[1], B[0], B[1])), e7_src((R[0], R[2], B[0], B[1])), e7_src((R[1], R[2], B[0], B[1]))]
        triples35.append((fA_e, fB_e))

tri5 = list(itertools.combinations(range(5), 3)); tri5_idx = {t: i for i, t in enumerate(tri5)}
m5_to_m6 = [e6_idx[e] for e in edges5]; w10_to_m6 = [e6_idx[t + (5,)] for t in tri5]
k5_new = [(s_idx, sum(1 << n20_idx[t + (6,)] for t in itertools.combinations(S, 3))) for s_idx, S in enumerate(edges6)]
sub6_maps = []
for v in range(6):
    verts = [u for u in range(7) if u != v]; v_pos = {u: i for i, u in enumerate(verts)}
    g6b, n20b = [], []
    for e in itertools.combinations(verts, 4):
        dst = e6_idx[tuple(v_pos[u] for u in e)]
        if 6 not in e: g6b.append((e6_idx[e], dst))
        else: n20b.append((n20_idx[e], dst))
    sub6_maps.append((g6b, n20b))

pairs7 = []
for vA, vB in itertools.combinations(range(7), 2):
    core = [u for u in range(7) if u != vA and u != vB]
    c_e = [e7_src(tuple(core[u] for u in e)) + (j,) for j, e in enumerate(edges5)]
    wA_e = [e7_src((core[t[0]], core[t[1]], core[t[2]], vA)) + (j,) for j, t in enumerate(tri5)]
    wB_e = [e7_src((core[t[0]], core[t[1]], core[t[2]], vB)) + (j,) for j, t in enumerate(tri5)]
    pairs7.append((c_e, wA_e, wB_e))

def wedderburn_from_group(n, st_perms_v, st_acts, seed=42):
    rng = np.random.default_rng(seed)
    g_list = list(st_perms_v); g_idx = {g: i for i, g in enumerate(g_list)}
    def comp(p, q): return tuple(p[q[i]] for i in range(5))
    def inv(p):
        r = [0]*5
        for i, v in enumerate(p): r[v] = i
        return tuple(r)
    seen = set(); classes = []
    for g in g_list:
        if g in seen: continue
        cl = set(comp(comp(h, g), inv(h)) for h in g_list)
        classes.append([g_idx[x] for x in cl]); seen |= cl
    Ps = []
    for a in st_acts:
        P = np.zeros((n, n)); P[a, np.arange(n)] = 1.0; Ps.append(P)
    MZ = np.zeros((n, n))
    for cl in classes:
        c = rng.normal()
        for gi in cl: MZ += c * 0.5 * (Ps[gi] + Ps[gi].T)
    evals, evecs = np.linalg.eigh(MZ)
    iso_spaces = []
    i = 0
    while i < n:
        j = i + 1
        while j < n and abs(evals[j] - evals[i]) < 1e-5: j += 1
        iso_spaces.append(evecs[:, i:j]); i = j
    A0 = rng.normal(size=(n, n)); A0 = 0.5 * (A0 + A0.T)
    R = sum(P @ A0 @ P.T for P in Ps) / len(Ps)
    blocks = []
    for V in iso_spaces:
        Rv = V.T @ R @ V; ev, ec = np.linalg.eigh(Rv)
        clusters = []; i = 0
        while i < V.shape[1]:
            j = i + 1
            while j < V.shape[1] and abs(ev[j] - ev[i]) < 1e-5: j += 1
            clusters.append(V @ ec[:, i:j]); i = j
        d_rho = clusters[0].shape[1]; m_rho = len(clusters)
        if d_rho == 1:
            blocks.append((m_rho, 1, [np.hstack(clusters)]))
        else:
            A1 = rng.normal(size=(n, n)); R1 = sum(P @ A1 @ P.T for P in Ps) / len(Ps)
            B0 = clusters[0]; aligned = [B0]
            for k in range(1, m_rho):
                T = clusters[k].T @ R1 @ B0
                u_s, s_s, vt_s = np.linalg.svd(T)
                aligned.append(clusters[k] @ (u_s @ vt_s))
            Us = [np.column_stack([aligned[k][:, a] for k in range(m_rho)]) for a in range(d_rho)]
            blocks.append((m_rho, d_rho, Us))
    return blocks

# Enumerate ALL K_5^(4)-free 7-vertex reps with E >= E_cut!
rank6 = {cid: r for r, cid in enumerate(sorted(range(N6), key=lambda c: (ec6[c], c)))}
def enumerate_ge_E(E_cut):
    t1 = time.time()
    raw = []
    for cid0 in range(N6):
        e0 = ec6[cid0]
        if e0 < (3 * E_cut + 6) // 7: continue
        r0 = rank6[cid0]; m6 = reps6[cid0]
        forbs = [req for s_idx, req in k5_new if (m6 >> s_idx) & 1]
        min_d = E_cut - e0
        if min_d > 20: continue
        st_n20 = [[n20_idx[tuple(sorted((p[a],p[b],p[c]))) + (6,)] for (a,b,c,_) in new20] for p in stabs6_v[cid0]]
        seen20 = set()
        def dfs(bit, mask, d):
            if d + (20 - bit) < min_d: return
            if bit == 20:
                if mask in seen20: return
                cids = [cid0]
                for v in range(6):
                    g6b, n20b = sub6_maps[v]
                    subm = sum((1 << dst) for sb, dst in g6b if (m6 >> sb) & 1) | sum((1 << dst) for nb, dst in n20b if (mask >> nb) & 1)
                    c = canon6[subm]
                    if rank6[c] > r0: return
                    cids.append(c)
                for em20 in st_n20:
                    nm = 0; x = mask
                    while x: lsb = x & -x; nm |= 1 << em20[lsb.bit_length()-1]; x ^= lsb
                    seen20.add(nm)
                raw.append((m6, mask, cids))
                return
            nm = mask | (1 << bit)
            if not any((nm & f) == f for f in forbs):
                dfs(bit + 1, nm, d + 1)
            dfs(bit + 1, mask, d)
        dfs(0, 0, 0)
    print(f"Enumerated ALL {len(raw)} K_5^(4)-free N=7 reps with E >= {E_cut} in {time.time()-t1:.2f}s", flush=True)
    return raw

# Precompute valid Case-2 edge-count 7-tuples (sorted e_0 <= ... <= e_6) for E <= E_cut - 1!
# Wait: for each E in 0..E_cut-1, enumerate ALL sorted 7-tuples (e_0..e_6) summing to 3*E with:
#   e_6 - e_0 <= 10 (exact!) AND for each e_i there exists orbit c with ec6[c]==e_i and e_i <= E <= Emax6[c]!
# Wait: how many such 7-tuples exist across E=0..22?! Probably ONLY ~150!!
# Even better: split into (k_f subgraphs in S_flag, 7-k_f in NonFlag)!
# A DP is even simpler, OR exact tuple enumeration! Let's check exact tuple count -> TINY!
def solve_config(E_cut, E_flag_cut, use_wedderburn=False):
    ts = time.time()
    c1_raw = enumerate_ge_E(E_cut)
    n_c1 = len(c1_raw)
    c1_f = np.array([cids for _, _, cids in c1_raw], dtype=np.int16)
    m6_arr = np.array([x[0] for x in c1_raw], dtype=np.int32)
    mk_arr = np.array([x[1] for x in c1_raw], dtype=np.int32)

    # M35
    f35_canon_np = np.array(f35_canon, dtype=np.int32)
    s3_acts_np = np.array(s3_acts35, dtype=np.int32)
    M35_dense = np.zeros((n_c1, NF35 * NF35), dtype=np.float64)
    w35 = 1.0 / (105.0 * len(s3_acts35))
    row_idx = np.arange(n_c1)
    for fA_e, fB_e in triples35:
        mA = np.zeros(n_c1, dtype=np.int32)
        for j, (src, b) in enumerate(fA_e): mA |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
        mB = np.zeros(n_c1, dtype=np.int32)
        for j, (src, b) in enumerate(fB_e): mB |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
        ia = f35_canon_np[mA]; ib = f35_canon_np[mB]
        for ap in s3_acts_np:
            np.add.at(M35_dense, (row_idx, ap[ia] * NF35 + ap[ib]), w35)
    M35 = sp.csc_matrix(M35_dense); del M35_dense

    S_flag = [i for i in range(N6) if ec6[i] >= E_flag_cut]
    sf_set = set(S_flag); NonF = [i for i in range(N6) if i not in sf_set]
    sf_pos = {c: idx for idx, c in enumerate(S_flag)}

    active_q5 = []
    for tid, rep in enumerate(q5_reps):
        base6 = sum((1 << m5_to_m6[j]) for j in range(5) if (rep >> j) & 1)
        wt = [w for w in range(1024) if canon6[base6 | sum((1 << w10_to_m6[j]) for j in range(10) if (w >> j) & 1)] in sf_set]
        if len(wt) < 2: continue
        w2i = {w: i for i, w in enumerate(wt)}
        st_acts = [[w2i[sum((1 << tri5_idx[tuple(sorted((p[a],p[b],p[c])))]) for j, (a,b,c) in enumerate(tri5) if (w >> j) & 1)] for w in wt] for p in q5_stabs[tid]]
        wc = [sf_pos[canon6[base6 | sum((1 << w10_to_m6[j]) for j in range(10) if (w >> j) & 1)]] for w in wt]
        wblks = wedderburn_from_group(len(wt), q5_stabs[tid], st_acts) if use_wedderburn else None
        nf = len(wt)
        seen_p = set(); pair_reps = []
        for i in range(nf):
            for j in range(i, nf):
                if (i, j) in seen_p: continue
                pair_reps.append((i, j))
                for ap in st_acts:
                    a, b = ap[i], ap[j]
                    if a > b: a, b = b, a
                    seen_p.add((a, b))
        active_q5.append((tid, rep, wt, w2i, st_acts, wc, wblks, pair_reps))

    blk_by_tid = {entry[0]: bi for bi, entry in enumerate(active_q5)}
    m5_tbl = [None]*31
    for m5 in range(31):
        tid, inv = q5_to_rep[m5]; bi = blk_by_tid.get(tid)
        if bi is None: continue
        w2i = active_q5[bi][3]; tmap = [tri5_idx[tuple(sorted((inv[a],inv[b],inv[c])))] for (a,b,c) in tri5]
        comp = np.full(1024, -1, dtype=np.int32)
        for w in range(1024):
            nw = sum((1 << tmap[j]) for j in range(10) if (w >> j) & 1)
            if nw in w2i: comp[w] = w2i[nw]
        m5_tbl[m5] = (bi, comp)

    if use_wedderburn:
        x_dims, x_map = [], []
        for bi, entry in enumerate(active_q5):
            for ri, (m_rho, d_rho, Us) in enumerate(entry[6]):
                x_map.append((bi, ri, m_rho, d_rho, Us)); x_dims.append(m_rho)
        x_offs = np.cumsum([0] + [m*m for m in x_dims]); tot_x = int(x_offs[-1])
        hits_by_bi = [([], [], []) for _ in active_q5]
        for c_e, wA_e, wB_e in pairs7:
            m5 = np.zeros(n_c1, dtype=np.int32)
            for src, b, j in c_e: m5 |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
            wA = np.zeros(n_c1, dtype=np.int32)
            for src, b, j in wA_e: wA |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
            wB = np.zeros(n_c1, dtype=np.int32)
            for src, b, j in wB_e: wB |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
            for m5_val in np.unique(m5):
                ent = m5_tbl[int(m5_val)]
                if ent is None: continue
                bi, comp = ent
                idxs = np.nonzero(m5 == m5_val)[0]
                ia = comp[wA[idxs]]; ib = comp[wB[idxs]]
                ok = (ia >= 0) & (ib >= 0)
                if not np.any(ok): continue
                hits_by_bi[bi][0].append(idxs[ok]); hits_by_bi[bi][1].append(ia[ok]); hits_by_bi[bi][2].append(ib[ok])
        Mx = np.zeros((n_c1, tot_x), dtype=np.float64)
        for xi, (bi, ri, m_rho, d_rho, Us) in enumerate(x_map):
            if not hits_by_bi[bi][0]: continue
            rows = np.concatenate(hits_by_bi[bi][0]); ias = np.concatenate(hits_by_bi[bi][1]); ibs = np.concatenate(hits_by_bi[bi][2])
            off = int(x_offs[xi]); blk_acc = np.zeros((n_c1, m_rho*m_rho), dtype=np.float64)
            for s in range(0, len(rows), 20000):
                r_b = rows[s:s+20000]; a_b = ias[s:s+20000]; b_b = ibs[s:s+20000]
                val = sum(U[a_b, :, None] * U[b_b, None, :] for U in Us) / 21.0
                np.add.at(blk_acc, r_b, val.reshape(len(r_b), m_rho*m_rho))
            Mx[:, off:off+m_rho*m_rho] = blk_acc
        env_rows_M, env_u_lhs, env_u_rhs, diag_env = [], [], [], []
        for bi, entry in enumerate(active_q5):
            wc = entry[5]; pair_reps = entry[7]
            bi_xs = [(xi, m_rho, Us) for xi, (b2, _, m_rho, _, Us) in enumerate(x_map) if b2 == bi]
            for i, j in pair_reps:
                if i == j: diag_env.append(len(env_rows_M))
                row_vec = np.zeros(tot_x, dtype=np.float64)
                for xi, m_rho, Us in bi_xs:
                    off = int(x_offs[xi])
                    mat = sum(U[i, :, None] * U[j, None, :] + U[j, :, None] * U[i, None, :] for U in Us)
                    row_vec[off:off+m_rho*m_rho] = mat.ravel()
                env_rows_M.append(row_vec); env_u_lhs.append(wc[i]); env_u_rhs.append(wc[j])
        E_env_dense = np.vstack(env_rows_M)
        env_u_lhs = np.array(env_u_lhs, dtype=np.int32); env_u_rhs = np.array(env_u_rhs, dtype=np.int32)
        active_env = list(diag_env)
    else:
        b5_dims = [len(entry[2]) for entry in active_q5]
        b5_offs = np.cumsum([0] + [d*d for d in b5_dims]); tot_q5_vars = int(b5_offs[-1])
        r_list, c_list, v_list = [], [], []
        for c_e, wA_e, wB_e in pairs7:
            m5 = np.zeros(n_c1, dtype=np.int32)
            for src, b, j in c_e: m5 |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
            wA = np.zeros(n_c1, dtype=np.int32)
            for src, b, j in wA_e: wA |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
            wB = np.zeros(n_c1, dtype=np.int32)
            for src, b, j in wB_e: wB |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
            for m5_val in np.unique(m5):
                ent = m5_tbl[int(m5_val)]
                if ent is None: continue
                bi, comp = ent
                idxs = np.nonzero(m5 == m5_val)[0]
                ia = comp[wA[idxs]]; ib = comp[wB[idxs]]
                ok = (ia >= 0) & (ib >= 0)
                if not np.any(ok): continue
                idxs = idxs[ok]; ia = ia[ok]; ib = ib[ok]
                acts = active_q5[bi][4]; w = 1.0 / (21.0 * len(acts)); d = b5_dims[bi]; off = int(b5_offs[bi])
                for ap in acts:
                    ap_np = np.array(ap, dtype=np.int32)
                    r_list.append(idxs); c_list.append(off + ap_np[ia]*d + ap_np[ib]); v_list.append(np.full(len(idxs), w))
        Mq5 = sp.csc_matrix((np.concatenate(v_list), (np.concatenate(r_list), np.concatenate(c_list))), shape=(n_c1, tot_q5_vars))

    rows_b = np.repeat(np.arange(n_c1), 7); cols_b = c1_f.ravel()
    Mb_all = sp.csc_matrix((np.full(7*n_c1, 1.0/7.0), (rows_b, cols_b)), shape=(n_c1, N6))
    row_e = np.sum(np.array(ec6)[c1_f], axis=1)
    active_rows = list(np.argsort(-row_e)[:600])

    # Precompute ALL valid Case-2 sorted 7-tuples (e_0 <= ... <= e_6) for E <= E_cut - 1!
    c2_tuples = []  # (E, tuple_of_7_es)
    for E in range(0, E_cut):
        S = 3 * E
        valid_es = sorted(set(ec6[i] for i in range(N6) if ec6[i] <= E <= Emax6[i]))
        if not valid_es: continue
        def gen(idx, rem_k, rem_s, cur):
            if rem_k == 0:
                if rem_s == 0 and cur[-1] - cur[0] <= 10:
                    c2_tuples.append((E, tuple(cur)))
                return
            lo = valid_es[idx]
            if lo * rem_k > rem_s or valid_es[-1] * rem_k < rem_s: return
            for j in range(idx, len(valid_es)):
                e = valid_es[j]
                if cur and e - cur[0] > 10: break
                if e * rem_k > rem_s: break
                gen(j, rem_k - 1, rem_s - e, cur + [e])
        gen(0, 7, S, [])
    print(f"[E_cut={E_cut}, E_flag={E_flag_cut}, Wed={use_wedderburn}] n_c1={n_c1}, exact Case-2 edge-tuples={len(c2_tuples)} (for E<={E_cut-1})!", flush=True)

    # Build vectorized Case-2 matrix C2_mat (n_tuples x n_mvars)!
    m_keys = []
    m_key_idx = {}
    for E in range(0, E_cut):
        for e in range(0, E_flag_cut):
            cids = [i for i in NonF if ec6[i] == e and e <= E <= Emax6[i]]
            if cids:
                k = ('N', E, e); m_key_idx[k] = len(m_keys); m_keys.append((k, cids, None, 0))
        for kf in range(1, 8):
            for e in range(E_flag_cut, 13):
                idxs = [k for k, cid in enumerate(S_flag) if ec6[cid] == e and e <= E <= Emax6[cid]]
                if idxs:
                    cids = [S_flag[k] for k in idxs]
                    k = ('F', E, kf, e); m_key_idx[k] = len(m_keys); m_keys.append((k, cids, idxs, kf))
    n_mvars = len(m_keys)
    c2_r, c2_c, c2_v = [], [], []
    for ti_idx, (E, tup) in enumerate(c2_tuples):
        kf = sum(1 for e in tup if e >= E_flag_cut)
        for e in tup:
            col = m_key_idx[('F', E, kf, e) if e >= E_flag_cut else ('N', E, e)]
            c2_r.append(ti_idx); c2_c.append(col); c2_v.append(1.0 / 7.0)
    C2_mat = sp.csc_matrix((c2_v, (c2_r, c2_c)), shape=(len(c2_tuples), n_mvars))
    # Also prebuild sparse incidence from B6_c2 / uF to m_vars!
    mb_r, mb_c, mu_r, mu_c, mu_v = [], [], [], [], []
    for mi, (key, cids, idxs, kf) in enumerate(m_keys):
        for j_i, cid in enumerate(cids):
            mb_r.append(len(mb_r)); mb_c.append(cid)
            if idxs is not None:
                mu_r.append(len(mb_r) - 1); mu_c.append(idxs[j_i]); mu_v.append((kf - 1) / 6.0)
    # Row-to-mvar map for vectorized B6_c2[cids] + coef*uF[idxs] <= m_vars[mi]!
    m_lhs_mvar = []
    for mi, (key, cids, idxs, kf) in enumerate(m_keys):
        m_lhs_mvar.extend([mi] * len(cids))
    n_mcons = len(mb_r)
    M_b6_sel = sp.csc_matrix((np.ones(n_mcons), (np.arange(n_mcons), mb_c)), shape=(n_mcons, N6))
    M_uf_sel = sp.csc_matrix((mu_v, (mu_r, mu_c)), shape=(n_mcons, len(S_flag)))
    M_mv_sel = sp.csc_matrix((np.ones(n_mcons), (np.arange(n_mcons), m_lhs_mvar)), shape=(n_mcons, n_mvars))

    # Cutting-plane on Case-2 tuples too (start with top 400 highest-E tuples!)
    c2_E_arr = np.array([E for E, _ in c2_tuples])
    active_c2 = list(np.argsort(-c2_E_arr)[:500])

    for cp_iter in range(12):
        ti = time.time()
        lam = cp.Variable()
        Qs6 = [cp.Variable((nf, nf), PSD=True) for nf, _ in b6_blocks]
        Q35 = cp.Variable((NF35, NF35), PSD=True)
        uF = cp.Variable(len(S_flag), nonneg=True)
        v5 = cp.Variable(5, nonneg=True)
        m_vars = cp.Variable(n_mvars)
        B6 = dens6.copy()
        for (nf, A), Q in zip(b6_blocks, Qs6): B6 = B6 + A.reshape(N6, nf*nf) @ cp.vec(Q, order='C')
        B6_c2 = B6 + sub5_in_6 @ v5
        cons = []
        iu35, ju35 = np.triu_indices(NF35)
        cons.append(2.0 * Q35[iu35, ju35] <= v5[[f35_ec[a] for a in iu35]] + v5[[f35_ec[b] for b in ju35]])

        if use_wedderburn:
            Xs = [cp.Variable((m, m), PSD=True) for m in x_dims]
            x_vec = cp.hstack([cp.vec(X, order='C') for X in Xs])
            ae = np.array(active_env)
            cons.append(E_env_dense[ae] @ x_vec <= uF[env_u_lhs[ae]] + uF[env_u_rhs[ae]])
        else:
            Qs5 = [cp.Variable((d, d), PSD=True) for d in b5_dims]
            for bi, entry in enumerate(active_q5):
                Q = Qs5[bi]; nf = len(entry[2]); wc = entry[5]; iu, ju = np.triu_indices(nf)
                cons.append(2.0 * Q[iu, ju] <= uF[[wc[a] for a in iu]] + uF[[wc[b] for b in ju]])

        cons.append(M_b6_sel @ B6_c2 + M_uf_sel @ uF <= M_mv_sel @ m_vars)
        ac2 = np.array(active_c2)
        cons.append(C2_mat[ac2] @ m_vars <= lam)

        ar = np.array(active_rows)
        if use_wedderburn:
            cons.append(Mb_all[ar] @ B6 + M35[ar] @ cp.vec(Q35, order='C') + Mx[ar] @ x_vec <= lam)
        else:
            cons.append(Mb_all[ar] @ B6 + M35[ar] @ cp.vec(Q35, order='C') + Mq5[ar] @ cp.hstack([cp.vec(Q, order='C') for Q in Qs5]) <= lam)
        prob = cp.Problem(cp.Minimize(lam), cons)
        prob.solve(solver=cp.CLARABEL)

        if use_wedderburn:
            xv = np.concatenate([X.value.ravel() for X in Xs])
            all_c1 = Mb_all @ B6.value + M35 @ Q35.value.ravel() + Mx @ xv
            env_res = E_env_dense @ xv - (uF.value[env_u_lhs] + uF.value[env_u_rhs])
            viol_env = np.nonzero(env_res > 1e-5)[0]
            max_env = float(np.max(env_res))
        else:
            all_c1 = Mb_all @ B6.value + M35 @ Q35.value.ravel() + Mq5 @ np.concatenate([Q.value.ravel() for Q in Qs5])
            viol_env = np.array([], dtype=int); max_env = 0.0
        # Evaluate TRUE m_vars directly from B6_c2.value and uF.value and check ALL 10,694 Case-2 tuples!
        b6c2v = B6_c2.value; ufv = uF.value
        mv_true = np.full(n_mvars, -1e9)
        for mi, (key, cids, idxs, kf) in enumerate(m_keys):
            if idxs is None: mv_true[mi] = float(np.max(b6c2v[cids]))
            else: mv_true[mi] = float(np.max(b6c2v[cids] + ((kf - 1) / 6.0) * ufv[idxs]))
        all_c2 = C2_mat @ mv_true
        max_c1 = float(np.max(all_c1)); max_c2 = float(np.max(all_c2))
        viol_c1 = np.nonzero(all_c1 > lam.value + 1e-5)[0]
        viol_c2 = np.nonzero(all_c2 > lam.value + 1e-5)[0]
        print(f"  iter {cp_iter}: c1={len(active_rows)}, c2={len(active_c2)}, lam={lam.value:.8f}, max_c1={max_c1:.8f} (v={len(viol_c1)}), max_c2={max_c2:.8f} (v={len(viol_c2)}), env_v={len(viol_env)} [{time.time()-ti:.1f}s]", flush=True)
        if len(viol_c1) == 0 and len(viol_c2) == 0 and len(viol_env) == 0:
            worst = max(max_c1, max_c2)
            print(f"==> CONVERGED [E_cut={E_cut}, E_flag={E_flag_cut}, Wed={use_wedderburn}]: pi(K_5^(4)) <= {worst:.8f} (Markstrom=0.73655462, GAIN={1753/2380 - worst:+.8f}, gap_closed={(1753/2380-worst)/(1753/2380-11/16)*100:.2f}%) in {time.time()-ts:.1f}s!!", flush=True)
            break
        if len(viol_c1) > 0:
            add_c1 = viol_c1[np.argsort(-all_c1[viol_c1])[:350]]
            active_rows = sorted(set(active_rows) | set(int(x) for x in add_c1))
        if len(viol_c2) > 0:
            add_c2 = viol_c2[np.argsort(-all_c2[viol_c2])[:300]]
            active_c2 = sorted(set(active_c2) | set(int(x) for x in add_c2))
        if use_wedderburn and len(viol_env) > 0:
            add_env = viol_env[np.argsort(-env_res[viol_env])[:150]]
            active_env = sorted(set(active_env) | set(int(x) for x in add_env))

solve_config(E_cut=23, E_flag_cut=11, use_wedderburn=False)
solve_config(E_cut=23, E_flag_cut=10, use_wedderburn=True)
