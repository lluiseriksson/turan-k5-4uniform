# Certified $N=7$ Flag-Algebra Upper Bound on Turán's 1941 4-Uniform Problem $\pi(K_5^{(4)}) \le \frac{8{,}837{,}831}{12{,}500{,}000} = 0.70702648$

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Public MIT verification repository accompanying Lluis Eriksson (2026), *"Breaking the 17-Year Barrier on Turán's 4-Uniform Problem: Certified $N=7$ Flag-Algebra Bound $\pi(K_5^{(4)}) < \frac{1}{\sqrt{2}}$ and Explicit Finite-$n$ Covering Improvements for All $n \ge 43$"*.

## Headline Result

For the complete 4-uniform hypergraph $K_5^{(4)}$ on 5 vertices (Turán, 1941), we prove via an exact zero-float $N=7$ flag-algebra certificate (102,558 bytes):

$$\frac{11}{16} = 0.6875 \;\le\; \pi\!\left(K_5^{(4)}\right) \;\le\; \frac{8{,}837{,}831}{12{,}500{,}000} = 0.70702648 \;<\; \frac{1}{\sqrt{2}} \;<\; \frac{71}{100} \;<\; \frac{1753}{2380} \approx 0.73655462.$$

- **Improvement over Klas Markström's 17-year-old bound (2009):** $-0.02952814$, closing **$60.19\%$** of the entire 36-year-old gap between Markström (2009) $\frac{1753}{2380}$ and Giraud (1990) / Sidorenko (1995) $\frac{11}{16}$.
- **Explicit finite-$n$ bound valid for every $n \ge 7$:**
  $$\frac{\operatorname{ex}\!\left(n, K_5^{(4)}\right)}{\binom{n}{4}} \;\le\; \frac{8{,}837{,}831}{12{,}500{,}000} + \frac{7361/10000}{n - 5} + \frac{2(2n - 7)\cdot(1/10000)}{(n - 4)(n - 5)} + \frac{2(2n - 9)\cdot(21/2000)}{(n - 5)(n - 6)} + \frac{3067/10000}{n - 6}.$$
- **Envelope-sharp finite-$n$ crossovers:** strictly below Markström's $\frac{1753}{2380}$ for **every $n \ge 43$**, below $\frac{18}{25} = 0.72$ for **every $n \ge 89$**, and below $\frac{71}{100} = 0.71$ for **every $n \ge 371$**.
- **Concrete Turán / covering number improvements $T(n, 5, 4) = C(n, n-4, n-5)$:**
  - $T(43, 5, 4) \ge 32{,}600$ (vs. $32{,}512$ from $\frac{627}{2380}$, $+88$ blocks),
  - $T(50, 5, 4) \ge 61{,}875$ (vs. $60{,}672$, $+1{,}203$ blocks),
  - $T(100, 5, 4) \ge 1{,}103{,}860$ (vs. $1{,}033{,}029$, $+70{,}831$ blocks).

## Key Methodological Innovations

1. **Total-Edge Case-1 / Case-2 Partition ($E_{\mathrm{cut}} = 20$):** Partitions all $K_5^{(4)}$-free 7-vertex 4-graphs by total edge count $E(G_7)$ rather than minimum 6-subgraph degree. Exhaustively enumerates all **374,367** canonical $K_5^{(4)}$-free 7-vertex representatives with $E \ge 20$, leaving only sparse graphs ($E \le 19$, edge density $\le 19/35 \approx 0.5429$) in Case 2.
2. **Exact Hitting-Set Degree Bound & Spread Inequality in Case 2:** Combines $\sum_{v=0}^6 e(G_7 - v) = 3E$, the exact degree-spread bound $\max_v e(G_7 - v) - \min_v e(G_7 - v) \le \binom{5}{3} = 10$, and the exact $K_5^{(4)}$-free 3-set transversal bound $E \le e(H) + 20 - \tau_3(H)$ to reduce all $E \le 19$ graphs to **9,747** exact edge-count 7-tuples.
3. **Group-Theoretic Wedderburn Block-Diagonalization + Exact Integer Cholesky Certification:** Exploits the exact real Wedderburn decomposition of the stabilizer groups $G_\tau \le S_5$ (collapsing the $199 \times 199$ $S_4$-invariant $(5,6)$ block into 5 blocks of max dimension 28 and 974 pair orbits) during SDP discovery, then certifies the full reconstructed matrices via exact integer lower-triangular Cholesky factors $L$ ($Q = L L^T / D_g^2$, automatically PSD) and exact integer stabilizer averaging with zero floats.

## Verification & Reproduction

- **Certificate:** [`certs/cert_turan_k5_4.json`](certs/cert_turan_k5_4.json) (`102,558` bytes, SHA-256 `def970dc52704967105707a682baca91a7a77c43d50a6b52555ba66251bebbcf`, zero floats).
- **Primary Exhaustive Zero-Float Verifier (~43 s, pure Python 3.12 stdlib, strict AST import whitelist):**
  ```bash
  python -B verify/verify_zero_float.py
  ```
- **Independent Cross-Check, Exact Zero-Float $n=8$ Identity, Burnside & $S_7$-Invariance Verifier (~5 s, zero shared imports):**
  ```bash
  python -B verify/verify_cross_and_invariance.py
  ```
- **Lean 4.31.0 Formalization (51 theorems, 0 `sorry`, 0 `admit`, 0 `native_decide`, standard axioms only):**
  ```bash
  lake build
  lake env lean CheckAxioms.lean
  ```

## Explicit Trust Boundary

- `TuranK5FourUniform/Basic.lean` and `TuranK5FourUniform/Certificates.lean` formalize in Lean 4.31.0 (51 theorems, standard axioms only) the abstract Gram PSD and Cauchy–Schwarz off-diagonal inequalities, stabilizer-averaging PSD preservation, the exact finite-$n$ overlapping-pair count identities and four-family error envelope, the 7-vertex edge-sum/spread/hitting-set inequalities, the Total-Edge Case-2 reduction weights, the all-$n$ monotonicity of the finite-$n$ envelope ($\forall n \ge 43, 89, 371$), and all exact rational headline and covering-number inequalities.
- The finite combinatorial enumeration of the 122 $K_5^{(4)}$-free 6-vertex orbits, the 374,367 Case-1 7-vertex representatives, the 9,747 Case-2 tuples, and the exact integer Gram evaluations are verified outside Lean by the two independently implemented, AST-audited zero-float pure-stdlib Python scripts above (including an exact zero-float `Fraction` finite identity check `LHS == RHS` on 5 concrete maximal $K_5^{(4)}$-free 8-graphs).
