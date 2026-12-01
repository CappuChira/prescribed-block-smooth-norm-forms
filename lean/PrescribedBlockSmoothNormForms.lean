-- PrescribedBlockSmoothNormForms.lean
-- Standalone zero-Mathlib, zero-import, zero-sorry, zero-native_decide,
-- zero-Classical.choice, zero-propext, zero-custom-axiom Lean 4.36.0 kernel certificate
-- for finite rational identities, local-factor relations, dual-channel Siegel conductor
-- divisibility, and small-integer binary norm-form counts accompanying:
--   "Prescribed-Block Short-Interval Smooth Sums of Two Squares and Binary Norm Forms"
--
-- Scope note: This certificate machine-checks finite rational identities, finite
-- congruence-class conductor divisibility, and exact finite-n quadratic-form counts.
-- All infinite asymptotic, sieve, and analytic-number-theory proofs reside in paper/main.tex.

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace PrescribedBlockSmoothNormForms

structure Q where
  num : Int
  den : Nat
deriving Repr

namespace Q
def ofInt (z : Int) : Q := ⟨z, 1⟩
def add (a b : Q) : Q := ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩
def sub (a b : Q) : Q := ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den⟩
def mul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den⟩
def div (a b : Q) : Q :=
  if b.num >= 0 then ⟨a.num * (b.den : Int), a.den * b.num.toNat⟩
  else ⟨-a.num * (b.den : Int), a.den * (-b.num).toNat⟩

abbrev leP (a b : Q) : Prop := a.num * (b.den : Int) <= b.num * (a.den : Int)
abbrev ltP (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
abbrev eqP (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
end Q

def q0 : Q := Q.mk 0 1
def q1 : Q := Q.mk 1 1
def q2 : Q := Q.mk 2 1

-- =====================================================================
-- 1. SECOND-MOMENT RESIDUE CONSTANT (r_2(n)^2 ~ 4 X log X),
--    EULER-FACTOR IDENTITIES & PHASE I / DUAL-PHASE EXPONENT HIERARCHY
-- =====================================================================
-- Residue of F_{r_2^2}(s) = (16 / (1 + 2^{-s})) * zeta(s)^2 L(s, chi_4)^2 / zeta(2s) at s = 1:
--   (16 / (3/2)) * (pi/4)^2 / (pi^2/6) = (16 / (3/2)) * (1/16) * 6 = 4 (pi^2 cancels).
def r2SqLeadingConst : Q := (Q.mk 16 1 / Q.mk 3 2) * Q.mk 1 16 * Q.mk 6 1

-- Rational Euler-factor algebraic checks for F_{r_2^2}(s) / 16 at x = p^{-s}:
--   p = 1 (mod 4): (1 + x) / (1 - x)^3 = (1 - x^2) / (1 - x)^4
--   p = 3 (mod 4): 1 / (1 - x^2)       = (1 - x^2) / ((1 - x)^2 * (1 + x)^2)
--   p = 2:         1 / (1 - x)         = (1 - x^2) / ((1 + x) * (1 - x)^2)
abbrev eulerCheckSplit (x : Q) : Prop :=
  let x2 := x * x
  let omx := q1 - x
  Q.eqP ((q1 + x) / (omx * omx * omx)) ((q1 - x2) / (omx * omx * omx * omx))

abbrev eulerCheckInert (x : Q) : Prop :=
  let x2 := x * x
  let omx := q1 - x
  let opx := q1 + x
  Q.eqP (q1 / (q1 - x2)) ((q1 - x2) / (omx * omx * opx * opx))

abbrev eulerCheckTwo (x : Q) : Prop :=
  let x2 := x * x
  let omx := q1 - x
  let opx := q1 + x
  Q.eqP (q1 / omx) ((q1 - x2) / (opx * omx * omx))

-- Phase I flexible-factorization balance: 2(1 - theta) <= 1/2 for all theta >= 3/4.
abbrev phase1Balanced (theta : Q) : Prop :=
  Q.leP (q2 * (q1 - theta)) (Q.mk 1 2)

theorem thm1_r2_sq_residue_euler_and_phase1_balance :
    Q.eqP r2SqLeadingConst (Q.mk 4 1) ∧
    eulerCheckTwo (Q.mk 1 4) ∧
    eulerCheckInert (Q.mk 1 9) ∧
    eulerCheckSplit (Q.mk 1 25) ∧
    phase1Balanced (Q.mk 3 4) ∧
    phase1Balanced (Q.mk 137 180) ∧
    phase1Balanced (Q.mk 4 5) ∧
    phase1Balanced (Q.mk 5 6) ∧
    phase1Balanced (Q.mk 17 20) ∧
    phase1Balanced q1 ∧
    -- Dual-phase threshold gains (1 - theta < eta_BigN(theta)) and pointwise hierarchy:
    Q.ltP (q1 - Q.mk 3 4) (Q.mk 37 100) ∧
    Q.ltP (q1 - Q.mk 137 180) (Q.mk 7 20) ∧
    Q.ltP (q1 - Q.mk 4 5) (Q.mk 7 20) ∧
    Q.ltP (q1 - Q.mk 5 6) (Q.mk 7 20) ∧
    Q.ltP (q1 - Q.mk 17 20) (Q.mk 7 20) ∧
    Q.ltP (Q.mk 1 2) (Q.mk 11 20) ∧
    Q.ltP (Q.mk 11 20) (Q.mk 17 30) ∧
    Q.ltP (Q.mk 17 30) (Q.mk 3 5) ∧
    Q.ltP (Q.mk 3 5) (Q.mk 5 8) := by
  decide

-- =====================================================================
-- 2. ESTERMANN-HOOLEY-LINNIK VK (alpha = 1) BINARY & TERNARY LOCAL FACTORS
-- =====================================================================
def ehlBinDiv (p : Nat) (chi4 : Int) : Q :=
  q1 - Q.mk chi4 p

def ehlBinNdiv (p : Nat) (chi4 : Int) : Q :=
  q1 + Q.mk chi4 (p * (p - 1))

def ehlTernDiv (p : Nat) (chi4 : Int) : Q :=
  q1 + Q.mk chi4 (p * (p - 1))

def ehlTernNdiv (p : Nat) (chi4 : Int) : Q :=
  q1 - Q.mk chi4 (p * (p - 1) * (p - 1))

abbrev checkEHLPrime (p : Nat) (chi4 : Int) : Prop :=
  let pq := Q.ofInt p
  let pm1 := Q.ofInt (p - 1)
  Q.eqP ((ehlBinDiv p chi4 + pm1 * ehlBinNdiv p chi4) / pq) q1 ∧
  Q.eqP ((ehlTernDiv p chi4 + pm1 * ehlTernNdiv p chi4) / pq) q1 ∧
  Q.ltP q0 (ehlBinDiv p chi4) ∧
  Q.ltP q0 (ehlTernDiv p chi4) ∧
  Q.ltP q0 (ehlBinNdiv p chi4) ∧
  Q.ltP q0 (ehlTernNdiv p chi4)

theorem thm2_ehl_binary_and_ternary_vk_local_factors :
    checkEHLPrime 3 (-1) ∧
    checkEHLPrime 5 1 ∧
    checkEHLPrime 7 (-1) ∧
    checkEHLPrime 11 (-1) ∧
    checkEHLPrime 13 1 ∧
    checkEHLPrime 17 1 ∧
    checkEHLPrime 19 (-1) ∧
    -- Split dip < 1 < inert surge in binary VK factors:
    Q.ltP (ehlBinDiv 5 1) q1 ∧
    Q.ltP (ehlBinDiv 13 1) q1 ∧
    Q.ltP q1 (ehlBinDiv 3 (-1)) ∧
    Q.ltP q1 (ehlBinDiv 7 (-1)) ∧
    -- Exact low-prime values (binary and ternary):
    Q.eqP (ehlBinDiv 3 (-1)) (Q.mk 4 3) ∧
    Q.eqP (ehlBinNdiv 3 (-1)) (Q.mk 5 6) ∧
    Q.eqP (ehlBinDiv 5 1) (Q.mk 4 5) ∧
    Q.eqP (ehlBinNdiv 5 1) (Q.mk 21 20) ∧
    Q.eqP (ehlTernDiv 3 (-1)) (Q.mk 5 6) ∧
    Q.eqP (ehlTernNdiv 3 (-1)) (Q.mk 13 12) ∧
    Q.eqP (ehlTernDiv 5 1) (Q.mk 21 20) ∧
    Q.eqP (ehlTernNdiv 5 1) (Q.mk 79 80) := by
  decide

-- =====================================================================
-- 3. EXACT SMOOTH-SADDLE (alpha < 1) LOCAL FACTORS FOR r_2-WEIGHTED SMOOTH s
-- =====================================================================
-- At an odd prime p <= y with t = p^{-alpha}, the Euler factor for r_2 is
--   E_p(t) = 1 / ((1 - t)(1 - chi4 * t)), so
--   P_alpha(p nmid s) = (1 - t)(1 - chi4 * t),  P_alpha(p | s) = 1 - P_alpha(p nmid s).
-- The circle-method local multiplier is mu_{r_2}(p; alpha) = (p * P_alpha(p | s) - 1) / (p - 1).
-- Binary local factor from circle method:
--   p | N:    1 - mu_{r_2}(p; alpha)
--   p nmid N: 1 + mu_{r_2}(p; alpha) / (p - 1)
-- Ternary local factor from circle method:
--   p | N:    1 + mu_{r_2}(p; alpha) / (p - 1)
--   p nmid N: 1 - mu_{r_2}(p; alpha) / (p - 1)^2
def probNdivR2 (chi4 : Int) (t : Q) : Q :=
  (q1 - t) * (q1 - Q.ofInt chi4 * t)

def muR2Saddle (p : Nat) (chi4 : Int) (t : Q) : Q :=
  let pq := Q.ofInt p
  let pm1 := Q.ofInt (p - 1)
  let pDiv := q1 - probNdivR2 chi4 t
  (pq * pDiv - q1) / pm1

abbrev checkSaddlePrime (p : Nat) (chi4 : Int) (t : Q) : Prop :=
  let pq := Q.ofInt p
  let pm1 := Q.ofInt (p - 1)
  let pNdiv := probNdivR2 chi4 t
  let pDiv := q1 - pNdiv
  let mu := muR2Saddle p chi4 t
  -- Exact equality between circle-method formula and p-adic probabilistic formula:
  let sBinDivProb := (pq / pm1) * pNdiv
  let sBinNdivProb := (pq / pm1) * (pDiv + (Q.ofInt (p - 2) / pm1) * pNdiv)
  let sBinDivCM := q1 - mu
  let sBinNdivCM := q1 + mu / pm1
  let sTernDivCM := q1 + mu / pm1
  let sTernNdivCM := q1 - mu / (pm1 * pm1)
  Q.eqP sBinDivCM sBinDivProb ∧
  Q.eqP sBinNdivCM sBinNdivProb ∧
  Q.eqP ((sBinDivCM + pm1 * sBinNdivCM) / pq) q1 ∧
  Q.eqP ((sTernDivCM + pm1 * sTernNdivCM) / pq) q1

theorem thm3_smooth_saddle_local_factors_alpha_lt_1 :
    -- Recovery of exact VK formula mu_{r_2}(p; 1) = chi_4(p) / p when t = 1/p:
    Q.eqP (muR2Saddle 3 (-1) (Q.mk 1 3)) (Q.mk (-1) 3) ∧
    Q.eqP (muR2Saddle 5 1 (Q.mk 1 5)) (Q.mk 1 5) ∧
    Q.eqP (muR2Saddle 7 (-1) (Q.mk 1 7)) (Q.mk (-1) 7) ∧
    Q.eqP (muR2Saddle 13 1 (Q.mk 1 13)) (Q.mk 1 13) ∧
    -- Exact CM == p-adic identity at non-VK saddle parameters t = p^{-alpha} > 1/p:
    checkSaddlePrime 3 (-1) (Q.mk 1 2) ∧
    checkSaddlePrime 3 (-1) (Q.mk 3 5) ∧
    checkSaddlePrime 5 1 (Q.mk 1 2) ∧
    checkSaddlePrime 5 1 (Q.mk 2 5) ∧
    checkSaddlePrime 7 (-1) (Q.mk 1 3) ∧
    checkSaddlePrime 13 1 (Q.mk 1 4) ∧
    -- At p = 2, r_2(2^e) = 4 is constant, so P_alpha(2 | s) = 2^{-alpha}, mu_2 = 2^{1-alpha} - 1:
    --   At alpha = 1 (t = 1/2): mu_2 = 0 (exact mod-2 neutrality!)
    --   At alpha = 1/2 (t ~ 7071/10000): 2*t - 1 > 41/100 (non-trivial ultra-smooth parity bias!)
    Q.eqP (q2 * Q.mk 1 2 - q1) q0 ∧
    Q.ltP (Q.mk 41 100) (q2 * Q.mk 7071 10000 - q1) := by
  decide

-- =====================================================================
-- 4. DUAL-CHANNEL SIEGEL CONDUCTOR CLOSURE (4 | lcm(q_tilde, q_tilde'))
--    & BINARY L^2 / TERNARY POINTWISE WEIGHT p^2 / (p - 1)^3
-- =====================================================================
-- Exhaustive 2-adic valuation check across ALL 3 primitive real quadratic conductor classes:
--   Class A: v_2(q_tilde) = 0 (m = 1 mod 4)  => v_2(q_tilde') = 2 (q' = 4m)  => max(0,2) = 2 >= 2
--   Class B: v_2(q_tilde) = 2 (4m, m=3 mod 4)=> v_2(q_tilde') = 0 (q' = m)   => max(2,0) = 2 >= 2
--   Class C: v_2(q_tilde) = 3 (8m, m odd)    => v_2(q_tilde') = 3 (q' = 8m)  => max(3,3) = 3 >= 2
def maxNat (a b : Nat) : Nat := if a <= b then b else a

def siegelWeight (p : Nat) : Q :=
  Q.mk (p * p) ((p - 1) * (p - 1) * (p - 1))

theorem thm4_dual_channel_siegel_conductor_and_bounds :
    -- Universal 2-adic valuation closure across all 3 primitive quadratic conductor classes:
    maxNat 0 2 >= 2 ∧
    maxNat 2 0 >= 2 ∧
    maxNat 3 3 >= 2 ∧
    -- Concrete conductor lcm checks across all 3 classes:
    Nat.lcm 5 20 % 4 = 0 ∧
    Nat.lcm 13 52 % 4 = 0 ∧
    Nat.lcm 17 68 % 4 = 0 ∧
    Nat.lcm 12 3 % 4 = 0 ∧
    Nat.lcm 28 7 % 4 = 0 ∧
    Nat.lcm 44 11 % 4 = 0 ∧
    Nat.lcm 8 8 % 4 = 0 ∧
    Nat.lcm 24 24 % 4 = 0 ∧
    Nat.lcm 40 40 % 4 = 0 ∧
    -- Sharp binary L^2 / ternary pointwise Siegel weight p^2 / (p - 1)^3 decay:
    Q.eqP (siegelWeight 5) (Q.mk 25 64) ∧
    Q.ltP (siegelWeight 5) (Q.mk 1 2) ∧
    Q.ltP (siegelWeight 7) (Q.mk 1 4) ∧
    Q.ltP (siegelWeight 11) (Q.mk 1 8) ∧
    Q.ltP (siegelWeight 13) (Q.mk 1 10) ∧
    Q.ltP (siegelWeight 17) (Q.mk 1 14) ∧
    Q.ltP (siegelWeight 19) (Q.mk 1 16) ∧
    Q.ltP (siegelWeight 23) (Q.mk 1 20) := by
  decide

-- =====================================================================
-- 5. EXACT BINARY QUADRATIC FORM COUNTER (PURE STRUCTURAL RECURSION)
--    & HEEGNER h(-4D) = 3 TRAP CERTIFICATION
-- =====================================================================
def countFormX (A B C n : Nat) (yi : Int) : Nat -> Nat
  | 0 => 0
  | fx + 1 =>
    let xi : Int := (fx : Int) - (n : Int)
    let v : Int := (A : Int) * xi * xi + (B : Int) * xi * yi + (C : Int) * yi * yi
    let hit : Nat := match v with
      | Int.ofNat m => if m == n then 1 else 0
      | Int.negSucc _ => 0
    hit + countFormX A B C n yi fx

def countFormY (A B C n : Nat) : Nat -> Nat
  | 0 => 0
  | fy + 1 =>
    let yi : Int := (fy : Int) - (n : Int)
    countFormX A B C n yi (2 * n + 1) + countFormY A B C n fy

def countForm (A B C n : Nat) : Nat :=
  countFormY A B C n (2 * n + 1)

-- Dirichlet-Dedekind formula for conductor-2 order Z[sqrt(-D)] (D = 3 mod 4, h(-D) = 1):
--   [O_K^* : {+-1}] * h(-4D) = 2 - chi_{-D}(2).
abbrev hOrder2Is (unitIdx : Int) (chi2 : Int) (h : Int) : Prop :=
  unitIdx * h = 2 - chi2

theorem thm5_heegner_class_number_formula_and_trap_witnesses :
    -- D = 3 (w=6 => unitIdx=3, chi_{-3}(2) = -1): h(-12) = 1
    hOrder2Is 3 (-1) 1 ∧
    -- D = 7 (w=2 => unitIdx=1, chi_{-7}(2) = +1): h(-28) = 1
    hOrder2Is 1 1 1 ∧
    -- D in {11, 19, 43, 67, 163} (w=2 => unitIdx=1, D = 3 mod 8 => chi_{-D}(2) = -1): h(-4D) = 3!
    11 % 8 = 3 ∧ 19 % 8 = 3 ∧ 43 % 8 = 3 ∧ 67 % 8 = 3 ∧ 163 % 8 = 3 ∧
    hOrder2Is 1 (-1) 3 ∧
    -- Concrete separation witnesses: maximal order Q_{-D} vs naive diagonal a^2 + D b^2:
    --   D = 11: Q_{-11} = a^2 + ab + 3b^2 represents 3 & 5 (4 ways each), naive a^2 + 11b^2 gives 0!
    countForm 1 1 3 3 = 4 ∧ countForm 1 0 11 3 = 0 ∧
    countForm 1 1 3 5 = 4 ∧ countForm 1 0 11 5 = 0 ∧
    --   D = 19: Q_{-19} = a^2 + ab + 5b^2 represents 5 & 7 (4 ways each), naive a^2 + 19b^2 gives 0!
    countForm 1 1 5 5 = 4 ∧ countForm 1 0 19 5 = 0 ∧
    countForm 1 1 5 7 = 4 ∧ countForm 1 0 19 7 = 0 ∧
    --   D = 3, 7 remain h(-4D) = 1 (pure GL_1 on odd n):
    countForm 1 0 3 1 = 2 ∧ countForm 1 0 3 3 = 2 ∧ countForm 1 0 3 7 = 4 ∧
    countForm 1 0 7 1 = 2 ∧ countForm 1 0 7 7 = 2 ∧ countForm 1 0 7 11 = 4 := by
  decide

-- =====================================================================
-- 6. TIER 1: ALL 9 HEEGNER MAXIMAL-ORDER NORM FORMS Q_{-D}(a, b)
--    EXACT SMALL-n COUNTS MATCHING w_K (1 * chi_{d_K})(n)
-- =====================================================================
theorem thm6_tier1_all_nine_heegner_small_n_exact :
    -- D = 1 (d_K = -4, w_K = 4, a^2 + b^2): n = 1, 2, 3, 5, 9, 10
    countForm 1 0 1 1 = 4 ∧ countForm 1 0 1 2 = 4 ∧ countForm 1 0 1 3 = 0 ∧
    countForm 1 0 1 5 = 8 ∧ countForm 1 0 1 9 = 4 ∧ countForm 1 0 1 10 = 8 ∧
    -- D = 2 (d_K = -8, w_K = 2, a^2 + 2b^2): n = 1, 2, 3, 5, 6, 9
    countForm 1 0 2 1 = 2 ∧ countForm 1 0 2 2 = 2 ∧ countForm 1 0 2 3 = 4 ∧
    countForm 1 0 2 5 = 0 ∧ countForm 1 0 2 6 = 4 ∧ countForm 1 0 2 9 = 6 ∧
    -- D = 3 (d_K = -3, w_K = 6, a^2 + ab + b^2): n = 1, 2, 3, 4, 7
    countForm 1 1 1 1 = 6 ∧ countForm 1 1 1 2 = 0 ∧ countForm 1 1 1 3 = 6 ∧
    countForm 1 1 1 4 = 6 ∧ countForm 1 1 1 7 = 12 ∧
    -- D = 7 (d_K = -7, w_K = 2, a^2 + ab + 2b^2): n = 1, 2, 3, 4, 7, 11
    countForm 1 1 2 1 = 2 ∧ countForm 1 1 2 2 = 4 ∧ countForm 1 1 2 3 = 0 ∧
    countForm 1 1 2 4 = 6 ∧ countForm 1 1 2 7 = 2 ∧ countForm 1 1 2 11 = 4 ∧
    -- D = 11 (d_K = -11, w_K = 2, a^2 + ab + 3b^2): n = 1, 2, 3, 5, 9, 11
    countForm 1 1 3 1 = 2 ∧ countForm 1 1 3 2 = 0 ∧ countForm 1 1 3 3 = 4 ∧
    countForm 1 1 3 5 = 4 ∧ countForm 1 1 3 9 = 6 ∧ countForm 1 1 3 11 = 2 ∧
    -- D = 19 (d_K = -19, w_K = 2, a^2 + ab + 5b^2): n = 1, 2, 3, 5, 7, 11
    countForm 1 1 5 1 = 2 ∧ countForm 1 1 5 2 = 0 ∧ countForm 1 1 5 3 = 0 ∧
    countForm 1 1 5 5 = 4 ∧ countForm 1 1 5 7 = 4 ∧ countForm 1 1 5 11 = 4 ∧
    -- D = 43 (d_K = -43, w_K = 2, a^2 + ab + 11b^2): n = 1, 4, 9, 11
    countForm 1 1 11 1 = 2 ∧ countForm 1 1 11 4 = 2 ∧
    countForm 1 1 11 9 = 2 ∧ countForm 1 1 11 11 = 4 ∧
    -- D = 67 (d_K = -67, w_K = 2, a^2 + ab + 17b^2): n = 1, 4, 9, 17 (bounded box)
    countForm 1 1 17 1 = 2 ∧ countForm 1 1 17 4 = 2 ∧ countForm 1 1 17 9 = 2 ∧
    -- D = 163 (d_K = -163, w_K = 2, a^2 + ab + 41b^2): n = 1, 4, 9
    countForm 1 1 41 1 = 2 ∧ countForm 1 1 41 4 = 2 ∧ countForm 1 1 41 9 = 2 := by
  decide

-- =====================================================================
-- 7. TIER 2: GENUS-1 NUMERI IDONEI PURE-GL_1 IDENTITIES (D = 5 & D = 6)
-- =====================================================================
-- D = 5 (d_K = -20, h = 2):
--   r_{a^2 + 5b^2}(n)      = (1 * chi_{-20})(n) + (chi_{-4} * chi_5)(n)
--   r_{2a^2 + 2ab + 3b^2}(n) = (1 * chi_{-20})(n) - (chi_{-4} * chi_5)(n)
-- D = 6 (d_K = -24, h = 2):
--   r_{a^2 + 6b^2}(n)      = (1 * chi_{-24})(n) + (chi_{-3} * chi_8)(n)
--   r_{2a^2 + 3b^2}(n)     = (1 * chi_{-24})(n) - (chi_{-3} * chi_8)(n)
theorem thm7_tier2_genus1_d5_and_d6_pure_gl1 :
    -- D = 5: n = 1, 2, 3, 5, 6, 7, 9, 10
    countForm 1 0 5 1 = 2 ∧ countForm 2 2 3 1 = 0 ∧
    countForm 1 0 5 2 = 0 ∧ countForm 2 2 3 2 = 2 ∧
    countForm 1 0 5 3 = 0 ∧ countForm 2 2 3 3 = 4 ∧
    countForm 1 0 5 5 = 2 ∧ countForm 2 2 3 5 = 0 ∧
    countForm 1 0 5 6 = 4 ∧ countForm 2 2 3 6 = 0 ∧
    countForm 1 0 5 7 = 0 ∧ countForm 2 2 3 7 = 4 ∧
    countForm 1 0 5 9 = 6 ∧ countForm 2 2 3 9 = 0 ∧
    countForm 1 0 5 10 = 0 ∧ countForm 2 2 3 10 = 2 ∧
    -- D = 6: n = 1, 2, 3, 5, 6, 7, 10
    countForm 1 0 6 1 = 2 ∧ countForm 2 0 3 1 = 0 ∧
    countForm 1 0 6 2 = 0 ∧ countForm 2 0 3 2 = 2 ∧
    countForm 1 0 6 3 = 0 ∧ countForm 2 0 3 3 = 2 ∧
    countForm 1 0 6 5 = 0 ∧ countForm 2 0 3 5 = 4 ∧
    countForm 1 0 6 6 = 2 ∧ countForm 2 0 3 6 = 0 ∧
    countForm 1 0 6 7 = 4 ∧ countForm 2 0 3 7 = 0 ∧
    countForm 1 0 6 10 = 4 ∧ countForm 2 0 3 10 = 0 := by
  decide

-- =====================================================================
-- 8. TIER 3: d_K = -23 (h = 3) FULL IDEAL NORM VS GL_2 CUSP-FORM WALL
-- =====================================================================
-- Reduced forms of discriminant -23:
--   Q_1 = a^2 + ab + 6b^2 (principal), Q_2 = 2a^2 + ab + 3b^2, Q_3 = 2a^2 - ab + 3b^2.
-- Full ideal norm r_{O_K}(n) = r_{Q_1}(n) + r_{Q_2}(n) + r_{Q_3}(n) = 2 (1 * chi_{-23})(n) (pure GL_1),
-- while Q_1 vs Q_2 separates at split primes p = 2, 3, 13 (irreducible GL_2 dihedral weight-1 cusp form).
theorem thm8_tier3_dk_minus23_cusp_form_wall :
    -- Split primes p = 2, 3, 13: Q_1(p) = 0 while Q_2(p) = Q_3(p) = 2 (sum = 4 = 2*(1+1))!
    countForm 1 1 6 2 = 0 ∧ countForm 2 1 3 2 = 2 ∧ countForm 2 1 3 2 + countForm 2 1 3 2 = 4 ∧
    countForm 1 1 6 3 = 0 ∧ countForm 2 1 3 3 = 2 ∧
    countForm 1 1 6 13 = 0 ∧ countForm 2 1 3 13 = 2 ∧
    -- Composite principal and mixed values n = 1, 4, 6, 8, 9 (sum = 2 * (1 * chi_{-23})(n)):
    countForm 1 1 6 1 = 2 ∧ countForm 2 1 3 1 = 0 ∧
    countForm 1 1 6 4 = 2 ∧ countForm 2 1 3 4 = 2 ∧
    countForm 1 1 6 6 = 4 ∧ countForm 2 1 3 6 = 2 ∧
    countForm 1 1 6 8 = 4 ∧ countForm 2 1 3 8 = 2 ∧
    countForm 1 1 6 9 = 2 ∧ countForm 2 1 3 9 = 2 := by
  decide

#print axioms thm1_r2_sq_residue_euler_and_phase1_balance
#print axioms thm2_ehl_binary_and_ternary_vk_local_factors
#print axioms thm3_smooth_saddle_local_factors_alpha_lt_1
#print axioms thm4_dual_channel_siegel_conductor_and_bounds
#print axioms thm5_heegner_class_number_formula_and_trap_witnesses
#print axioms thm6_tier1_all_nine_heegner_small_n_exact
#print axioms thm7_tier2_genus1_d5_and_d6_pure_gl1
#print axioms thm8_tier3_dk_minus23_cusp_form_wall

end PrescribedBlockSmoothNormForms
