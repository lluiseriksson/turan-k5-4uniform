"""
CYCLE 19 EXACT INTEGER CERTIFICATION ENGINE (outside verification trust boundary):
Discovers and rounds the N=7 flag-algebra certificate for pi(K_5^(4)) <= 8,837,831/12,500,000
via Total-Edge E_cut = 20 (374,367 Aut(H_0)-rooted Case-1 reps, 9,747 Case-2 tuples)
+ real Wedderburn E_flag = 10 + exact integer lower-triangular Cholesky Gram factors L
(Q = L L^T / D_g^2, automatically PSD) + exact integer stabilizer averaging + pairwise envelopes.

External discovery dependencies (NOT required by verify/ scripts):
  numpy, scipy, cvxpy, clarabel
"""
import itertools, json, math, hashlib, pathlib, time
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
import cvxpy as cp

t0 = time.time()
SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
ROOT_DIR = SCRIPTS_DIR.parent
code = (SCRIPTS_DIR / "probe_total_edge_smash.py").read_text(encoding="utf-8")
idx = code.index("solve_config(E_cut=23")
exec(code[:idx])

E_cut, E_flag_cut = 20, 10
c1_raw = enumerate_ge_E(E_cut)
n_c1 = len(c1_raw)
c1_f = np.array([cids for _, _, cids in c1_raw], dtype=np.int16)
m6_arr = np.array([x[0] for x in c1_raw], dtype=np.int32)
mk_arr = np.array([x[1] for x in c1_raw], dtype=np.int32)
del c1_raw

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
    wblks = wedderburn_from_group(len(wt), q5_stabs[tid], st_acts)
    nf = len(wt); seen_p = set(); pair_reps = []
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
hits_cat = [(np.concatenate(h[0]), np.concatenate(h[1]), np.concatenate(h[2])) if h[0] else (np.array([],int), np.array([],int), np.array([],int)) for h in hits_by_bi]

f35_canon_np = np.array(f35_canon, dtype=np.int32)
s3_acts_np = np.array(s3_acts35, dtype=np.int32)
def eval_Q35_all(Q35_sym):
    res = np.zeros(n_c1, dtype=np.float64)
    w = 1.0 / 105.0
    for fA_e, fB_e in triples35:
        mA = np.zeros(n_c1, dtype=np.int32)
        for j, (src, b) in enumerate(fA_e): mA |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
        mB = np.zeros(n_c1, dtype=np.int32)
        for j, (src, b) in enumerate(fB_e): mB |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
        res += Q35_sym[f35_canon_np[mA], f35_canon_np[mB]] * w
    return res

def build_M35_sub(ar):
    m6_s = m6_arr[ar]; mk_s = mk_arr[ar]; nr = len(ar)
    M = np.zeros((nr, NF35 * NF35), dtype=np.float64)
    w = 1.0 / (105.0 * len(s3_acts35)); ridx = np.arange(nr)
    for fA_e, fB_e in triples35:
        mA = np.zeros(nr, dtype=np.int32)
        for j, (src, b) in enumerate(fA_e): mA |= (((m6_s if src == 0 else mk_s) >> b) & 1) << j
        mB = np.zeros(nr, dtype=np.int32)
        for j, (src, b) in enumerate(fB_e): mB |= (((m6_s if src == 0 else mk_s) >> b) & 1) << j
        ia = f35_canon_np[mA]; ib = f35_canon_np[mB]
        for ap in s3_acts_np: np.add.at(M, (ridx, ap[ia] * NF35 + ap[ib]), w)
    return M

x_dims, x_map = [], []
for bi, entry in enumerate(active_q5):
    for ri, (m_rho, d_rho, Us) in enumerate(entry[6]):
        x_map.append((bi, ri, m_rho, d_rho, Us)); x_dims.append(m_rho)
s_dims = [m * (m + 1) // 2 for m in x_dims]
s_offs = np.cumsum([0] + s_dims); tot_s = int(s_offs[-1])
triu_maps = [np.triu_indices(m) for m in x_dims]

def build_Mx_sub(ar):
    ar_map = np.full(n_c1, -1, dtype=np.int32); ar_map[ar] = np.arange(len(ar), dtype=np.int32)
    Mx_sub = np.zeros((len(ar), tot_s), dtype=np.float64)
    for bi in range(len(active_q5)):
        r_all, a_all, b_all = hits_cat[bi]
        if not len(r_all): continue
        loc = ar_map[r_all]; keep = loc >= 0
        if not np.any(keep): continue
        loc = loc[keep]; a_b = a_all[keep]; b_b = b_all[keep]
        for xi, (b2, ri, m_rho, d_rho, Us) in enumerate(x_map):
            if b2 != bi: continue
            iu, ju = triu_maps[xi]; off = int(s_offs[xi]); sd = s_dims[xi]
            scale = np.where(iu == ju, 1.0, 2.0) / 21.0
            acc = np.zeros((len(ar), sd), dtype=np.float64)
            for s in range(0, len(loc), 10000):
                lb = loc[s:s+10000]; ab = a_b[s:s+10000]; bb = b_b[s:s+10000]
                val = sum(0.5 * (U[ab][:, iu] * U[bb][:, ju] + U[ab][:, ju] * U[bb][:, iu]) for U in Us) * scale
                np.add.at(acc, lb, val)
            Mx_sub[:, off:off+sd] = acc
    return Mx_sub

def build_E_sub(env_pairs):
    E_sub = np.zeros((len(env_pairs), tot_s), dtype=np.float64)
    ul, ur = [], []
    for idx_p, (bi, i, j) in enumerate(env_pairs):
        wc = active_q5[bi][5]; ul.append(wc[i]); ur.append(wc[j])
        for xi, (b2, ri, m_rho, d_rho, Us) in enumerate(x_map):
            if b2 != bi: continue
            iu, ju = triu_maps[xi]; off = int(s_offs[xi]); sd = s_dims[xi]
            scale = np.where(iu == ju, 2.0, 4.0)
            E_sub[idx_p, off:off+sd] = sum(0.5 * (U[i, iu] * U[j, ju] + U[i, ju] * U[j, iu]) for U in Us) * scale
    return E_sub, np.array(ul, dtype=np.int32), np.array(ur, dtype=np.int32)

c2_tuples = []
for E in range(0, E_cut):
    S = 3 * E
    valid_es = sorted(set(ec6[i] for i in range(N6) if ec6[i] <= E <= Emax6[i]))
    if not valid_es: continue
    def gen(idx, rem_k, rem_s, cur):
        if rem_k == 0:
            if rem_s == 0 and cur[-1] - cur[0] <= 10: c2_tuples.append((E, tuple(cur)))
            return
        if valid_es[idx] * rem_k > rem_s or valid_es[-1] * rem_k < rem_s: return
        for j in range(idx, len(valid_es)):
            e = valid_es[j]
            if cur and e - cur[0] > 10: break
            if e * rem_k > rem_s: break
            gen(j, rem_k - 1, rem_s - e, cur + [e])
    gen(0, 7, S, [])

m_keys, m_key_idx = [], {}
for E in range(0, E_cut):
    for e in range(0, E_flag_cut):
        cids = [i for i in NonF if ec6[i] == e and e <= E <= Emax6[i]]
        if cids: k = ('N', E, e); m_key_idx[k] = len(m_keys); m_keys.append((k, cids, None, 0))
    for kf in range(1, 8):
        for e in range(E_flag_cut, 13):
            idxs = [k for k, cid in enumerate(S_flag) if ec6[cid] == e and e <= E <= Emax6[cid]]
            if idxs: cids = [S_flag[k] for k in idxs]; k = ('F', E, kf, e); m_key_idx[k] = len(m_keys); m_keys.append((k, cids, idxs, kf))
n_mvars = len(m_keys)
c2_r, c2_c, c2_v = [], [], []
for ti_idx, (E, tup) in enumerate(c2_tuples):
    kf = sum(1 for e in tup if e >= E_flag_cut)
    for e in tup:
        c2_r.append(ti_idx); c2_c.append(m_key_idx[('F', E, kf, e) if e >= E_flag_cut else ('N', E, e)]); c2_v.append(1.0 / 7.0)
C2_mat = sp.csc_matrix((c2_v, (c2_r, c2_c)), shape=(len(c2_tuples), n_mvars))
mb_r, mb_c, mu_r, mu_c, mu_v, m_lhs_mvar = [], [], [], [], [], []
for mi, (key, cids, idxs, kf) in enumerate(m_keys):
    m_lhs_mvar.extend([mi] * len(cids))
    for j_i, cid in enumerate(cids):
        mb_r.append(len(mb_r)); mb_c.append(cid)
        if idxs is not None: mu_r.append(len(mb_r) - 1); mu_c.append(idxs[j_i]); mu_v.append((kf - 1) / 6.0)
n_mcons = len(mb_r)
M_b6_sel = sp.csc_matrix((np.ones(n_mcons), (np.arange(n_mcons), mb_c)), shape=(n_mcons, N6))
M_uf_sel = sp.csc_matrix((mu_v, (mu_r, mu_c)), shape=(n_mcons, len(S_flag)))
M_mv_sel = sp.csc_matrix((np.ones(n_mcons), (np.arange(n_mcons), m_lhs_mvar)), shape=(n_mcons, n_mvars))

row_e = np.sum(np.array(ec6)[c1_f], axis=1)
active_rows = list(np.argsort(-row_e)[:600])
active_c2 = list(np.argsort(-np.array([E for E, _ in c2_tuples]))[:400])
active_env_pairs = [(bi, i, j) for bi, entry in enumerate(active_q5) for (i, j) in entry[7] if i == j]

for cp_iter in range(10):
    ar = np.array(active_rows)
    rows_b = np.repeat(np.arange(len(ar)), 7); cols_b = c1_f[ar].ravel()
    Mb_sub = sp.csc_matrix((np.full(7*len(ar), 1.0/7.0), (rows_b, cols_b)), shape=(len(ar), N6))
    M35_sub = build_M35_sub(ar); Mx_sub = build_Mx_sub(ar); E_sub, ul, ur = build_E_sub(active_env_pairs)

    lam = cp.Variable()
    Qs6 = [cp.Variable((nf, nf), PSD=True) for nf, _ in b6_blocks]
    Q35 = cp.Variable((NF35, NF35), PSD=True)
    Xs = [cp.Variable((m, m), PSD=True) for m in x_dims]
    uF = cp.Variable(len(S_flag), nonneg=True)
    v5 = cp.Variable(5, nonneg=True)
    m_vars = cp.Variable(n_mvars)
    B6 = dens6.copy()
    for (nf, A), Q in zip(b6_blocks, Qs6): B6 = B6 + A.reshape(N6, nf*nf) @ cp.vec(Q, order='C')
    B6_c2 = B6 + sub5_in_6 @ v5
    cons = []
    iu35, ju35 = np.triu_indices(NF35)
    cons.append(2.0 * Q35[iu35, ju35] <= v5[[f35_ec[a] for a in iu35]] + v5[[f35_ec[b] for b in ju35]])
    s_vec = cp.hstack([X[triu_maps[xi]] for xi, X in enumerate(Xs)])
    cons.append(E_sub @ s_vec <= uF[ul] + uF[ur])
    cons.append(M_b6_sel @ B6_c2 + M_uf_sel @ uF <= M_mv_sel @ m_vars)
    cons.append(C2_mat[np.array(active_c2)] @ m_vars <= lam)
    cons.append(Mb_sub @ B6 + M35_sub @ cp.vec(Q35, order='C') + Mx_sub @ s_vec <= lam)
    cp.Problem(cp.Minimize(lam), cons).solve(solver=cp.CLARABEL)

    Q35_raw = 0.5 * (Q35.value + Q35.value.T)
    Q35_sym = sum(Q35_raw[np.ix_(ap, ap)] for ap in s3_acts35) / len(s3_acts35)
    Q5_full = []
    for bi, entry in enumerate(active_q5):
        nf = len(entry[2]); Q = np.zeros((nf, nf))
        for xi, (b2, ri, m_rho, d_rho, Us) in enumerate(x_map):
            if b2 != bi: continue
            X = 0.5 * (Xs[xi].value + Xs[xi].value.T)
            for U in Us: Q += U @ X @ U.T
        Q5_full.append(Q)

    all_c1 = np.mean(B6.value[c1_f], axis=1) + eval_Q35_all(Q35_sym)
    for bi, Q in enumerate(Q5_full):
        r_all, a_all, b_all = hits_cat[bi]
        if len(r_all): np.add.at(all_c1, r_all, Q[a_all, b_all] / 21.0)
    b6c2v = B6_c2.value; ufv = uF.value
    mv_true = np.array([float(np.max(b6c2v[cids])) if idxs is None else float(np.max(b6c2v[cids] + ((kf-1)/6.0)*ufv[idxs])) for _, cids, idxs, kf in m_keys])
    all_c2 = C2_mat @ mv_true
    env_viols = [(2.0*Q5_full[bi][i,j] - ufv[entry[5][i]] - ufv[entry[5][j]], (bi, i, j))
                 for bi, entry in enumerate(active_q5) for i, j in entry[7]
                 if 2.0*Q5_full[bi][i,j] - ufv[entry[5][i]] - ufv[entry[5][j]] > 1e-5]
    env_viols.sort(reverse=True)
    viol_c1 = np.nonzero(all_c1 > lam.value + 1e-5)[0]
    viol_c2 = np.nonzero(all_c2 > lam.value + 1e-5)[0]
    print(f"SDP iter {cp_iter}: lam={lam.value:.8f}, v_c1={len(viol_c1)}, v_c2={len(viol_c2)}, v_env={len(env_viols)}", flush=True)
    if len(viol_c1) == 0 and len(viol_c2) == 0 and len(env_viols) == 0: break
    if len(viol_c1): active_rows = sorted(set(active_rows) | set(int(x) for x in viol_c1[np.argsort(-all_c1[viol_c1])[:350]]))
    if len(viol_c2): active_c2 = sorted(set(active_c2) | set(int(x) for x in viol_c2[np.argsort(-all_c2[viol_c2])[:250]]))
    if env_viols:
        cur_set = set(active_env_pairs)
        for _, p in env_viols[:120]:
            if p not in cur_set: active_env_pairs.append(p); cur_set.add(p)

# === EXACT INTEGER CHOLESKY ROUNDING (ZERO FLOATS IN CERTIFICATE!) ===
D_g = 100000  # 10^5 -> D_g^2 = 10^10!
D_g2 = D_g * D_g
D_u = 100000000  # 10^8

def round_to_int_cholesky(Q_mat, eps=1e-9):
    Q_sym = 0.5 * (Q_mat + Q_mat.T)
    ev, ec = np.linalg.eigh(Q_sym)
    ev = np.maximum(ev, 0.0) + eps
    Q_pd = (ec * ev) @ ec.T
    Q_pd = 0.5 * (Q_pd + Q_pd.T)
    L_f = np.linalg.cholesky(Q_pd)
    L_int = np.rint(L_f * D_g).astype(np.int64)
    # Extract compact lower triangle as list of lists (row i has length i+1)
    lt = [[int(L_int[i, j]) for j in range(i + 1)] for i in range(Q_sym.shape[0])]
    # Exact Python-int matrix Q_int = L_int @ L_int.T
    Q_int = L_int.astype(object) @ L_int.T.astype(object)
    return lt, Q_int

L6_list, Q6_ints = [], []
for Q in Qs6:
    lt, Qi = round_to_int_cholesky(Q.value, eps=1e-9)
    L6_list.append(lt); Q6_ints.append(Qi)

L35_lt, Q35_raw_int = round_to_int_cholesky(Q35_sym, eps=1e-9)
# Exact integer S_3-averaging of Q35_raw_int (sum over 6 permutations -> denom 6 * D_g^2)
Q35_bar_int = np.zeros((NF35, NF35), dtype=object)
for ap in s3_acts35:
    for i in range(NF35):
        for j in range(NF35):
            Q35_bar_int[i, j] = int(Q35_bar_int[i, j]) + int(Q35_raw_int[ap[i], ap[j]])

L5_list, Q5_bar_ints = [], []
for bi, (Q_f, entry) in enumerate(zip(Q5_full, active_q5)):
    lt, Qi = round_to_int_cholesky(Q_f, eps=1e-9)
    L5_list.append(lt)
    st_acts = entry[4]; nf = len(entry[2])
    # Exact integer G_tid-averaging (sum over |G_tid| -> denom |G_tid| * D_g^2)
    Qbar = np.zeros((nf, nf), dtype=object)
    # Use int64 since max entry ~ 24 * 10^10 ~ 2.4e11 << 9e18!
    Qi64 = np.array([[int(Qi[i, j]) for j in range(nf)] for i in range(nf)], dtype=np.int64)
    Qb64 = np.zeros((nf, nf), dtype=np.int64)
    for ap in st_acts:
        ap_np = np.array(ap, dtype=np.int32)
        Qb64 += Qi64[np.ix_(ap_np, ap_np)]
    Q5_bar_ints.append((len(st_acts), Qb64))

# Exact integer pairwise envelopes v5_int (denom D_u) and uF_int (denom D_u)!
v5_int = [max(0, int(math.ceil(float(x) * D_u))) for x in v5.value]
# Check exact 2 * Q35_bar_int[i,j] / (6 * D_g^2) <= (v5_int[ec[i]] + v5_int[ec[j]]) / D_u
# i.e. 2 * Q35_bar_int[i,j] * D_u <= (v5_int[ec[i]] + v5_int[ec[j]]) * (6 * D_g^2)
max_bump_v5 = 0
for i in range(NF35):
    for j in range(i, NF35):
        lhs = 2 * int(Q35_bar_int[i, j]) * D_u
        rhs = (v5_int[f35_ec[i]] + v5_int[f35_ec[j]]) * (6 * D_g2)
        if lhs > rhs:
            diff = lhs - rhs
            # need 2 * bump * (6 * D_g2) >= diff
            bump = (diff + 12 * D_g2 - 1) // (12 * D_g2)
            if bump > max_bump_v5: max_bump_v5 = bump
v5_int = [x + max_bump_v5 for x in v5_int]
print(f"Exact v5_int (bump={max_bump_v5}): {v5_int}", flush=True)

uF_int = [max(0, int(math.ceil(float(x) * D_u))) for x in uF.value]
max_bump_uF = 0
for bi, ((g_sz, Qb64), entry) in enumerate(zip(Q5_bar_ints, active_q5)):
    nf = len(entry[2]); wc = entry[5]
    den = g_sz * D_g2
    for i in range(nf):
        for j in range(i, nf):
            lhs = 2 * int(Qb64[i, j]) * D_u
            rhs = (uF_int[wc[i]] + uF_int[wc[j]]) * den
            if lhs > rhs:
                diff = lhs - rhs
                bump = (diff + 2 * den - 1) // (2 * den)
                if bump > max_bump_uF: max_bump_uF = bump
uF_int = [x + max_bump_uF for x in uF_int]
print(f"Exact uF_int (bump={max_bump_uF}): {uF_int}", flush=True)

# Exact rational B6[hid] for all 122 N=6 orbits!
# B6[hid] = ec6[hid]/15 + sum_b (1/(720*D_g^2)) * sum_{p} Q6_int[b][fa, fb]
# Recompute exact integer A_int matrices (multiply float A by 720 -> exact integers!)
B6_exact = [Fraction(ec6[h], 15) for h in range(N6)]
for bi_6, ((nf, A_f), Qi) in enumerate(zip(b6_blocks, Q6_ints)):
    A_int = np.rint(A_f * 720.0).astype(np.int64)
    Qi64 = np.array([[int(Qi[i, j]) for j in range(nf)] for i in range(nf)], dtype=np.int64)
    for h in range(N6):
        s = int(np.sum(A_int[h] * Qi64))
        B6_exact[h] += Fraction(s, 720 * D_g2)

# Exact B6_c2[hid] = B6[hid] + (1/6) sum_{F5 subset H} v5[e(F5)]
B6_c2_exact = []
for h in range(N6):
    s5 = sum(int(round(sub5_in_6[h, e5] * 6)) * v5_int[e5] for e5 in range(5))
    B6_c2_exact.append(B6_exact[h] + Fraction(s5, 6 * D_u))

# Exact Case-2 maximum over ALL 9,747 tuples!
mv_exact = []
for key, cids, idxs, kf in m_keys:
    if idxs is None:
        mv_exact.append(max(B6_c2_exact[c] for c in cids))
    else:
        mv_exact.append(max(B6_c2_exact[S_flag[k]] + Fraction((kf - 1) * uF_int[k], 6 * D_u) for k in idxs))

max_c2_exact = Fraction(-10, 1)
for E, tup in c2_tuples:
    kf = sum(1 for e in tup if e >= E_flag_cut)
    val = sum(mv_exact[m_key_idx[('F', E, kf, e) if e >= E_flag_cut else ('N', E, e)]] for e in tup) / 7
    if val > max_c2_exact: max_c2_exact = val
print(f"EXACT Case-2 max (all {len(c2_tuples)} tuples) = {float(max_c2_exact):.10f} ({max_c2_exact})", flush=True)

# Exact Case-1 maximum over ALL 374,367 reps!
# Use exact integer arithmetic with common denominator L_den!
# B6_exact[h] has denom dividing 720 * D_g^2 (since 15 | 720!).
# Q35_bar_int / (105 * 6 * D_g^2) = Q35_bar_int / (630 * D_g^2).
# Q5_bar_int[bi] / (21 * |G_bi| * D_g^2), where |G_bi| in {24, 12, 12, 24} -> 21 * 24 = 504!
# LCM(7 * 720, 630, 504) = LCM(5040, 630, 504) = 5040!!
# OMG!! 5040 * D_g^2 IS THE EXACT COMMON DENOMINATOR OF EVERY SINGLE TERM!!
# Check:
#   B6[h] / 7: (720 * D_g^2 * 7) = 5040 * D_g^2 -> scale = 1!
#   Q35_bar / (105 * 6 * D_g^2) = Q35_bar / (630 * D_g^2) -> scale = 5040 // 630 = 8!
#   Q5_bar[bi] / (21 * g_sz * D_g^2) -> scale = 5040 // (21 * g_sz) = 240 // g_sz (exact integer: 10 for g=24, 20 for g=12)!!
COM_DEN = 5040 * D_g2
B6_scaled = np.array([int(B6_exact[h] * (720 * D_g2)) for h in range(N6)], dtype=np.int64)
assert all(Fraction(int(B6_scaled[h]), 720 * D_g2) == B6_exact[h] for h in range(N6))

c1_num = np.sum(B6_scaled[c1_f], axis=1, dtype=np.int64)  # denom 5040 * D_g^2!
Q35_s8 = np.array([[int(Q35_bar_int[i, j]) * 8 for j in range(NF35)] for i in range(NF35)], dtype=np.int64)
for fA_e, fB_e in triples35:
    mA = np.zeros(n_c1, dtype=np.int32)
    for j, (src, b) in enumerate(fA_e): mA |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
    mB = np.zeros(n_c1, dtype=np.int32)
    for j, (src, b) in enumerate(fB_e): mB |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
    c1_num += Q35_s8[f35_canon_np[mA], f35_canon_np[mB]]
for bi, (g_sz, Qb64) in enumerate(Q5_bar_ints):
    assert 240 % g_sz == 0
    sc = 240 // g_sz
    Qs = Qb64 * sc
    r_all, a_all, b_all = hits_cat[bi]
    if len(r_all): np.add.at(c1_num, r_all, Qs[a_all, b_all])

max_c1_int = int(np.max(c1_num))
max_c1_exact = Fraction(max_c1_int, COM_DEN)
print(f"EXACT Case-1 max (all {n_c1} reps) = {float(max_c1_exact):.10f} ({max_c1_exact})", flush=True)

true_worst = max(max_c1_exact, max_c2_exact)
# Clean upper rational U = ceil(true_worst * 10^8) / 10^8
U_den = 100000000
U_num = (true_worst.numerator * U_den + true_worst.denominator - 1) // true_worst.denominator
U_frac = Fraction(U_num, U_den)
assert true_worst <= U_frac
gap_closed = float((Fraction(1753, 2380) - U_frac) / (Fraction(1753, 2380) - Fraction(11, 16))) * 100.0
print(f"CERTIFIED EXACT RATIONAL BOUND: pi(K_5^(4)) <= {U_frac.numerator}/{U_frac.denominator} = {float(U_frac):.8f} (Markstrom=0.73655462, gap_closed={gap_closed:.2f}%)!!", flush=True)

# Exact diagonal maxima K = (K45, K24, K35, K56) rounded UP to 10^-4!
def ceil_1e4(f):
    n = (f.numerator * 10000 + f.denominator - 1) // f.denominator
    return Fraction(n, 10000)

K45_raw = max(Fraction(int(Q6_ints[t][i, i]), D_g2) for t in (0, 1) for i in range(Q6_ints[t].shape[0]))
K24_raw = max(Fraction(int(Q6_ints[2][i, i]), D_g2) for i in range(2))
K35_raw = max(Fraction(int(Q35_bar_int[i, i]), 6 * D_g2) for i in range(NF35))
K56_raw = max(Fraction(int(Qb64[i, i]), g_sz * D_g2) for g_sz, Qb64 in Q5_bar_ints for i in range(Qb64.shape[0]))
K45, K24, K35, K56 = ceil_1e4(K45_raw), ceil_1e4(K24_raw), ceil_1e4(K35_raw), ceil_1e4(K56_raw)
print(f"Exact K bounds: K45={K45} ({float(K45):.4f}), K24={K24} ({float(K24):.4f}), K35={K35} ({float(K35):.4f}), K56={K56} ({float(K56):.4f})", flush=True)

def env_n(n):
    return U_frac + K45 / (n - 5) + K24 * 2 * (2 * n - 7) / ((n - 4) * (n - 5)) + K35 * 2 * (2 * n - 9) / ((n - 5) * (n - 6)) + K56 / (n - 6)

for name, thresh in [("Markstrom 1753/2380", Fraction(1753, 2380)), ("18/25 (0.72)", Fraction(18, 25)), ("71/100 (0.71)", Fraction(71, 100))]:
    n = 7
    while env_n(n) >= thresh: n += 1
    print(f"Envelope-sharp threshold for < {name}: n >= {n} (at n-1={n-1}: {float(env_n(n-1)):.8f}, at n={n}: {float(env_n(n)):.8f})", flush=True)

# Write compact zero-float JSON certificate!
cert_dir = ROOT_DIR / "certs"
cert_dir.mkdir(parents=True, exist_ok=True)
cert_obj = {
    "schema": "turan-k5-4uniform-n7-v1",
    "target": "pi(K_5^(4))",
    "E_cut": E_cut,
    "E_flag_cut": E_flag_cut,
    "n_case1_reps": n_c1,
    "n_case2_tuples": len(c2_tuples),
    "D_g": D_g,
    "D_u": D_u,
    "U_num": int(U_frac.numerator),
    "U_den": int(U_frac.denominator),
    "K_den": 10000,
    "K45_num": int(K45 * 10000),
    "K24_num": int(K24 * 10000),
    "K35_num": int(K35 * 10000),
    "K56_num": int(K56 * 10000),
    "v5_int": v5_int,
    "uF_int": uF_int,
    "L6_lower_tri": L6_list,
    "L35_lower_tri": L35_lt,
    "L5_tids": [int(entry[0]) for entry in active_q5],
    "L5_lower_tri": L5_list
}
cert_path = cert_dir / "cert_turan_k5_4.json"
raw_json = json.dumps(cert_obj, separators=(",", ":"))
cert_path.write_text(raw_json, encoding="utf-8")
sha = hashlib.sha256(cert_path.read_bytes()).hexdigest()
print(f"SAVED {cert_path} ({len(raw_json):,} bytes, SHA-256={sha}) in {time.time()-t0:.1f}s!!", flush=True)
