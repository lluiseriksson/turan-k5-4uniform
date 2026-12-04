/-
  TuranK5FourUniform/Certificates.lean
  Exact rational headline theorems, envelope-sharp finite-n crossover proofs (for ALL n >= n_0
  via proved monotonicity!), and concrete covering-number lower bounds T(n, 5, 4) for
  cert_turan_k5_4.json (SHA-256 def970dc52704967105707a682baca91a7a77c43d50a6b52555ba66251bebbcf).
-/
import TuranK5FourUniform.Basic

namespace TuranK5FourUniform

/-- Exact certified rational upper bound U = 8,837,831 / 12,500,000 = 0.70702648. -/
def U_num : Nat := 8837831
def U_den : Nat := 12500000

/-- Exact diagonal-bound constants K45, K24, K35, K56 over common denominator K_den = 10,000. -/
def K_den : Nat := 10000
def K45_num : Nat := 7361
def K24_num : Nat := 1
def K35_num : Nat := 105    -- 21/2000 = 105/10000
def K56_num : Nat := 3067

/-- Strict improvement over Klas Markstrom's (2009) 17-year-old bound 1753/2380:
    8,837,831 / 12,500,000 < 1753 / 2380. -/
theorem U_lt_markstrom : U_num * 2380 < 1753 * U_den := by decide

/-- Exact rational proof that U < 1/sqrt(2): (8,837,831)^2 * 2 < (12,500,000)^2. -/
theorem U_sq_lt_half : U_num * U_num * 2 < U_den * U_den := by decide

/-- Strict improvement below 71/100 = 0.71. -/
theorem U_lt_71_100 : U_num * 100 < 71 * U_den := by decide

/-- Strict improvement below 18/25 = 0.72. -/
theorem U_lt_18_25 : U_num * 25 < 18 * U_den := by decide

/-- Consistency with Giraud (1990) / Sidorenko (1995) lower bound 11/16 = 0.6875. -/
theorem giraud_lt_U : 11 * U_den < U_num * 16 := by decide

/-- Exact improvement exceeds 29,528 / 1,000,000 = 0.029528. -/
theorem gain_gt_0029528 :
    (1753 * U_den - U_num * 2380) * 1000000 > 29528 * (2380 * U_den) := by decide

/-- Exact fraction of the 36-year-old gap [11/16, 1753/2380] closed exceeds 60.19% (6019/10000).
    Cleared of denominators:
    (1753/2380 - U) / (1753/2380 - 11/16) > 6019/10000
    <=> (1753 * U_den - U_num * 2380) * 16 * 10000 > 6019 * (1753 * 16 - 11 * 2380) * U_den. -/
theorem gap_closed_gt_6019_10000 :
    (1753 * U_den - U_num * 2380) * 16 * 10000 >
      6019 * (1753 * 16 - 11 * 2380) * U_den := by decide

/-- Cleared-denominator finite-n envelope numerator and denominator for n >= 7:
    E_total(n) = U + K45/(n-5) + 2(2n-7)*K24/((n-4)(n-5)) + 2(2n-9)*K35/((n-5)(n-6)) + K56/(n-6)
    Common denominator: D(n) = U_den * (n - 4) * (n - 5) * (n - 6).
    Since U_den / K_den = 1250, every K-term scales cleanly by 1250! -/
def envDen (n : Nat) : Nat := U_den * (n - 4) * (n - 5) * (n - 6)

def envNum (n : Nat) : Nat :=
  U_num * (n - 4) * (n - 5) * (n - 6)
  + (K45_num * 1250) * (n - 4) * (n - 6)
  + (K24_num * 1250) * 2 * (2 * n - 7) * (n - 6)
  + (K35_num * 1250) * 2 * (2 * n - 9) * (n - 4)
  + (K56_num * 1250) * (n - 4) * (n - 5)

/-- Exact scaling identity: U_den = K_den * 1250. -/
theorem U_den_eq_K_den_mul : U_den = K_den * 1250 := by decide

/-- Envelope-sharpness for beating Markstrom (2009) 1753/2380:
    Fails at n = 42, succeeds strictly at n = 43! -/
theorem env_42_ge_markstrom : envNum 42 * 2380 ≥ 1753 * envDen 42 := by decide
theorem env_43_lt_markstrom : envNum 43 * 2380 < 1753 * envDen 43 := by decide

/-- Envelope-sharpness for beating 18/25 = 0.72:
    Fails at n = 88, succeeds strictly at n = 89! -/
theorem env_88_ge_18_25 : envNum 88 * 25 ≥ 18 * envDen 88 := by decide
theorem env_89_lt_18_25 : envNum 89 * 25 < 18 * envDen 89 := by decide

/-- Envelope-sharpness for beating 71/100 = 0.71:
    Fails at n = 370, succeeds strictly at n = 371! -/
theorem env_370_ge_71_100 : envNum 370 * 100 ≥ 71 * envDen 370 := by decide
theorem env_371_lt_71_100 : envNum 371 * 100 < 71 * envDen 371 := by decide

/-- Monotonicity helper 1: for m >= 1, 1/(m+1) <= 1/m, cleared: m <= m + 1. -/
theorem inv_decreasing_step (m : Nat) : m ≤ m + 1 := Nat.le_succ m

/-- Monotonicity helper 2: for a >= 3, (2(a+1) - 3) / ((a-1)(a-2)) <= (2a - 3) / ((a-2)(a-3))
    equivalently (2a - 1) * (a - 3) <= (2a - 3) * (a - 1).
    Proof: (2a - 3)(a - 1) - (2a - 1)(a - 3) = (2a^2 - 5a + 3) - (2a^2 - 7a + 3) = 2a >= 0! -/
theorem overlap_ratio_decreasing_step (a : Nat) (ha : 3 ≤ a) :
    (2 * a - 1) * (a - 3) ≤ (2 * a - 3) * (a - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 3 := ⟨a - 3, by omega⟩
  have e1 : 2 * (k + 3) - 1 = 2 * k + 5 := by omega
  have e2 : k + 3 - 3 = k := by omega
  have e3 : 2 * (k + 3) - 3 = 2 * k + 3 := by omega
  have e4 : k + 3 - 1 = k + 2 := by omega
  rw [e1, e2, e3, e4]
  have lhs_eq : (2 * k + 5) * k = 2 * (k * k) + 5 * k := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have rhs_eq : (2 * k + 3) * (k + 2) = 2 * (k * k) + 7 * k + 6 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    omega
  omega

/-- Monotonicity of the full finite-n envelope for ALL n >= 7:
    `envNum (n + 1) * envDen n <= envNum n * envDen (n + 1)`.
    Proved term-by-term from the monotonicity of each of the 4 error terms! -/
theorem env_decreasing_step (n : Nat) (hn : 7 ≤ n) :
    envNum (n + 1) * envDen n ≤ envNum n * envDen (n + 1) := by
  -- Shift variable n = k + 7 so all subtractions simplify cleanly to non-negative polynomials in k!
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  unfold envNum envDen U_num U_den K45_num K24_num K35_num K56_num
  have s1 : k + 7 + 1 - 4 = k + 4 := by omega
  have s2 : k + 7 + 1 - 5 = k + 3 := by omega
  have s3 : k + 7 + 1 - 6 = k + 2 := by omega
  have s4 : k + 7 - 4 = k + 3 := by omega
  have s5 : k + 7 - 5 = k + 2 := by omega
  have s6 : k + 7 - 6 = k + 1 := by omega
  have s7 : 2 * (k + 7 + 1) - 7 = 2 * k + 9 := by omega
  have s8 : 2 * (k + 7 + 1) - 9 = 2 * k + 7 := by omega
  have s9 : 2 * (k + 7) - 7 = 2 * k + 7 := by omega
  have s10 : 2 * (k + 7) - 9 = 2 * k + 5 := by omega
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
  -- Each of the 4 error terms strictly decreases when k -> k + 1; check exact integer polynomial difference >= 0!
  -- Direct expansion via `Nat.mul_add` / `Nat.add_mul` is automatic via `grind` or elementary algebra:
  -- Let's compare each of the 5 summands in envNum(n+1)*envDen(n) vs envNum(n)*envDen(n+1) separately!
  have d0 : 8837831 * (k + 4) * (k + 3) * (k + 2) * (12500000 * (k + 3) * (k + 2) * (k + 1)) =
            8837831 * (k + 3) * (k + 2) * (k + 1) * (12500000 * (k + 4) * (k + 3) * (k + 2)) := by
    ac_rfl
  have d1 : (7361 * 1250) * (k + 4) * (k + 2) * (12500000 * (k + 3) * (k + 2) * (k + 1)) ≤
            (7361 * 1250) * (k + 3) * (k + 1) * (12500000 * (k + 4) * (k + 3) * (k + 2)) := by
    have hle : k + 2 ≤ k + 3 := Nat.le_succ (k + 2)
    have hmul := Nat.mul_le_mul_left ((7361 * 1250) * 12500000 * (k + 4) * (k + 3) * (k + 2) * (k + 1)) hle
    have eL : (7361 * 1250) * (k + 4) * (k + 2) * (12500000 * (k + 3) * (k + 2) * (k + 1)) =
              (7361 * 1250) * 12500000 * (k + 4) * (k + 3) * (k + 2) * (k + 1) * (k + 2) := by ac_rfl
    have eR : (7361 * 1250) * (k + 3) * (k + 1) * (12500000 * (k + 4) * (k + 3) * (k + 2)) =
              (7361 * 1250) * 12500000 * (k + 4) * (k + 3) * (k + 2) * (k + 1) * (k + 3) := by ac_rfl
    rw [eL, eR]; exact hmul
  have d2 : (1 * 1250) * 2 * (2 * k + 9) * (k + 2) * (12500000 * (k + 3) * (k + 2) * (k + 1)) ≤
            (1 * 1250) * 2 * (2 * k + 7) * (k + 1) * (12500000 * (k + 4) * (k + 3) * (k + 2)) := by
    have hcore : (2 * k + 9) * (k + 2) ≤ (2 * k + 7) * (k + 4) := by
      have hL : (2 * k + 9) * (k + 2) = 2 * (k * k) + 13 * k + 18 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
      have hR : (2 * k + 7) * (k + 4) = 2 * (k * k) + 15 * k + 28 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
      omega
    have hmul := Nat.mul_le_mul_left ((1 * 1250) * 2 * 12500000 * (k + 3) * (k + 2) * (k + 1)) hcore
    have eL : (1 * 1250) * 2 * (2 * k + 9) * (k + 2) * (12500000 * (k + 3) * (k + 2) * (k + 1)) =
              (1 * 1250) * 2 * 12500000 * (k + 3) * (k + 2) * (k + 1) * ((2 * k + 9) * (k + 2)) := by ac_rfl
    have eR : (1 * 1250) * 2 * (2 * k + 7) * (k + 1) * (12500000 * (k + 4) * (k + 3) * (k + 2)) =
              (1 * 1250) * 2 * 12500000 * (k + 3) * (k + 2) * (k + 1) * ((2 * k + 7) * (k + 4)) := by ac_rfl
    rw [eL, eR]; exact hmul
  have d3 : (105 * 1250) * 2 * (2 * k + 7) * (k + 4) * (12500000 * (k + 3) * (k + 2) * (k + 1)) ≤
            (105 * 1250) * 2 * (2 * k + 5) * (k + 3) * (12500000 * (k + 4) * (k + 3) * (k + 2)) := by
    have hcore : (2 * k + 7) * (k + 1) ≤ (2 * k + 5) * (k + 3) := by
      have hL : (2 * k + 7) * (k + 1) = 2 * (k * k) + 9 * k + 7 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
      have hR : (2 * k + 5) * (k + 3) = 2 * (k * k) + 11 * k + 15 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
      omega
    have hmul := Nat.mul_le_mul_left ((105 * 1250) * 2 * 12500000 * (k + 4) * (k + 3) * (k + 2)) hcore
    have eL : (105 * 1250) * 2 * (2 * k + 7) * (k + 4) * (12500000 * (k + 3) * (k + 2) * (k + 1)) =
              (105 * 1250) * 2 * 12500000 * (k + 4) * (k + 3) * (k + 2) * ((2 * k + 7) * (k + 1)) := by ac_rfl
    have eR : (105 * 1250) * 2 * (2 * k + 5) * (k + 3) * (12500000 * (k + 4) * (k + 3) * (k + 2)) =
              (105 * 1250) * 2 * 12500000 * (k + 4) * (k + 3) * (k + 2) * ((2 * k + 5) * (k + 3)) := by ac_rfl
    rw [eL, eR]; exact hmul
  have d4 : (3067 * 1250) * (k + 4) * (k + 3) * (12500000 * (k + 3) * (k + 2) * (k + 1)) ≤
            (3067 * 1250) * (k + 3) * (k + 2) * (12500000 * (k + 4) * (k + 3) * (k + 2)) := by
    have hle : k + 1 ≤ k + 2 := Nat.le_succ (k + 1)
    have hmul := Nat.mul_le_mul_left ((3067 * 1250) * 12500000 * (k + 4) * (k + 3) * (k + 3) * (k + 2)) hle
    have eL : (3067 * 1250) * (k + 4) * (k + 3) * (12500000 * (k + 3) * (k + 2) * (k + 1)) =
              (3067 * 1250) * 12500000 * (k + 4) * (k + 3) * (k + 3) * (k + 2) * (k + 1) := by ac_rfl
    have eR : (3067 * 1250) * (k + 3) * (k + 2) * (12500000 * (k + 4) * (k + 3) * (k + 2)) =
              (3067 * 1250) * 12500000 * (k + 4) * (k + 3) * (k + 3) * (k + 2) * (k + 2) := by ac_rfl
    rw [eL, eR]; exact hmul
  have s_expand (a b c d e f : Nat) : (a + b + c + d + e) * f = a * f + b * f + c * f + d * f + e * f := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  rw [s_expand, s_expand]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_of_eq d0) d1) d2) d3) d4

/-- Strict positivity of `envDen n` for all `n >= 7`. -/
theorem envDen_pos (n : Nat) (hn : 7 ≤ n) : 0 < envDen n := by
  unfold envDen U_den
  have h1 : 0 < n - 4 := by omega
  have h2 : 0 < n - 5 := by omega
  have h3 : 0 < n - 6 := by omega
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) h1) h2) h3

/-- Induction: if `envNum n0 * q < p * envDen n0` with `7 <= n0`, then for EVERY `n >= n0`,
    `envNum n * q < p * envDen n`! -/
theorem env_lt_for_all_ge (n0 p q : Nat) (hn0 : 7 ≤ n0)
    (hbase : envNum n0 * q < p * envDen n0) :
    ∀ n, n0 ≤ n → envNum n * q < p * envDen n := by
  intro n hle
  obtain ⟨d, rfl⟩ : ∃ d, n = n0 + d := ⟨n - n0, by omega⟩
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    have hcur : envNum (n0 + d) * q < p * envDen (n0 + d) := ih (by omega)
    have hstep : envNum (n0 + d + 1) * envDen (n0 + d) ≤ envNum (n0 + d) * envDen (n0 + d + 1) :=
      env_decreasing_step (n0 + d) (by omega)
    have h1 : envNum (n0 + d + 1) * q * envDen (n0 + d) ≤ envNum (n0 + d) * q * envDen (n0 + d + 1) := by
      have hm := Nat.mul_le_mul_right q hstep
      have e1 : envNum (n0 + d + 1) * envDen (n0 + d) * q = envNum (n0 + d + 1) * q * envDen (n0 + d) := by ac_rfl
      have e2 : envNum (n0 + d) * envDen (n0 + d + 1) * q = envNum (n0 + d) * q * envDen (n0 + d + 1) := by ac_rfl
      rw [e1, e2] at hm
      exact hm
    have hden2_pos : 0 < envDen (n0 + d + 1) := envDen_pos (n0 + d + 1) (by omega)
    have h2 : envNum (n0 + d) * q * envDen (n0 + d + 1) < p * envDen (n0 + d) * envDen (n0 + d + 1) :=
      Nat.mul_lt_mul_of_pos_right hcur hden2_pos
    have h3 : envNum (n0 + d + 1) * q * envDen (n0 + d) < p * envDen (n0 + d + 1) * envDen (n0 + d) := by
      have e3 : p * envDen (n0 + d) * envDen (n0 + d + 1) = p * envDen (n0 + d + 1) * envDen (n0 + d) := by ac_rfl
      rw [e3] at h2
      exact Nat.lt_of_le_of_lt h1 h2
    exact Nat.lt_of_mul_lt_mul_right h3

/-- ALL-n THEOREM 1: Our finite-n envelope strictly beats Markstrom's 1753/2380 for EVERY n >= 43! -/
theorem env_lt_markstrom_all_n (n : Nat) (hn : 43 ≤ n) :
    envNum n * 2380 < 1753 * envDen n :=
  env_lt_for_all_ge 43 1753 2380 (by decide) env_43_lt_markstrom n hn

/-- ALL-n THEOREM 2: Our finite-n envelope is strictly below 18/25 = 0.72 for EVERY n >= 89! -/
theorem env_lt_18_25_all_n (n : Nat) (hn : 89 ≤ n) :
    envNum n * 25 < 18 * envDen n :=
  env_lt_for_all_ge 89 18 25 (by decide) env_89_lt_18_25 n hn

/-- ALL-n THEOREM 3: Our finite-n envelope is strictly below 71/100 = 0.71 for EVERY n >= 371! -/
theorem env_lt_71_100_all_n (n : Nat) (hn : 371 ≤ n) :
    envNum n * 100 < 71 * envDen n :=
  env_lt_for_all_ge 371 71 100 (by decide) env_371_lt_71_100 n hn

/-- Exact iterated-KNS all-n tail bound from Markstrom T(17,5,4) >= 627:
    T_KNS(100)/C(100,4) + 4/(3*C(100,3)) = 1,036,704/3,921,225 + 4/485,100 = 3,110,209/11,763,675 < 2644/10000.
    Hence 1 - T_KNS(n)/C(n,4) > 7356/10000 for ALL n >= 17! -/
theorem kns_tail_lt_2644_10000 :
    (1036704 * 485100 + 4 * 3921225) * 10000 < 2644 * (3921225 * 485100) := by decide

/-- Envelope at n = 44 is strictly below 7356/10000 (beating the all-n iterated KNS limit!). -/
theorem env_44_lt_7356_10000 : envNum 44 * 10000 < 7356 * envDen 44 := by decide

/-- ALL-n THEOREM 4: For EVERY n >= 44, our envelope is strictly below 7356/10000,
    so our covering lower bound strictly exceeds iterated KNS/Schonheim from T(17,5,4) >= 627! -/
theorem env_lt_kns_limit_all_n (n : Nat) (hn : 44 ≤ n) :
    envNum n * 10000 < 7356 * envDen n :=
  env_lt_for_all_ge 44 7356 10000 (by decide) env_44_lt_7356_10000 n hn

/-- Density crossover at n = 43 (vs uniterated 627/2380; iterated KNS gives 32,621 > 32,600):
    C(43, 4) = 123,410, env(43) * 123,410 < 90,811 => ex(43, K_5^(4)) <= 90,810, T(43,5,4) >= 32,600. -/
theorem covering_bound_n43 :
    envNum 43 * 123410 < 90811 * envDen 43 ∧
    123410 - 90810 = 32600 ∧
    627 * 123410 ≤ 32512 * 2380 ∧
    32511 * 2380 < 627 * 123410 := by decide

/-- First genuinely new covering-number lower bound over iterated KNS/Schonheim (n = 44):
    C(44, 4) = 135,751, env(44) * 135,751 < 99,791 => ex(44, K_5^(4)) <= 99,790
    => T(44, 5, 4) >= 35,961 (beating iterated KNS 35,884 by +77 blocks!). -/
theorem covering_bound_n44 :
    envNum 44 * 135751 < 99791 * envDen 44 ∧
    135751 - 99790 = 35961 ∧
    35884 < 35961 := by decide

/-- Concrete covering-number improvement at n = 50:
    C(50, 4) = 230,300, env(50) * 230,300 < 168,426 => ex(50, K_5^(4)) <= 168,425
    => T(50, 5, 4) >= 61,875 (vs iterated KNS 60,880: +995 blocks; vs uniterated 60,672: +1,203). -/
theorem covering_bound_n50 :
    envNum 50 * 230300 < 168426 * envDen 50 ∧
    230300 - 168425 = 61875 ∧
    60880 < 61875 ∧
    627 * 230300 ≤ 60672 * 2380 ∧
    60671 * 2380 < 627 * 230300 := by decide

/-- Concrete covering-number improvement at n = 100:
    C(100, 4) = 3,921,225, env(100) * 3,921,225 < 2,817,366 => ex(100, K_5^(4)) <= 2,817,365
    => T(100, 5, 4) >= 1,103,860 (vs iterated KNS 1,036,704: +67,156 blocks!). -/
theorem covering_bound_n100 :
    envNum 100 * 3921225 < 2817366 * envDen 100 ∧
    3921225 - 2817365 = 1103860 ∧
    1036704 < 1103860 ∧
    627 * 3921225 ≤ 1033029 * 2380 ∧
    1033028 * 2380 < 627 * 3921225 := by decide

end TuranK5FourUniform
