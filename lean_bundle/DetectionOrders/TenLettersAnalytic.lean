import DetectionOrders.TenLetters
import DetectionOrders.LowerBound
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Five score levels and the exact minimum alphabet

The histograms have integer coefficients. Evaluating them at `exp θ` means using
`eval₂` with the integer inclusion. Orders below are Mathlib's `analyticOrderAt`,
with `⊤` for absence. We also compute the two-sided leading limits.

The assumption `0 < q` is necessary for the probability law. Row sums are a
separate hypothesis because `LowerBound.Admissible` does not include them.
-/

noncomputable section

namespace DetectionOrders.TenLettersAnalytic

open LowerBound Finset Filter Topology
open Polynomial hiding C

variable {q s : ℕ} {W : Fin q → Fin q → ℤ} {f : Fin q → Bool}

def W10 (i j : Fin 10) : ℤ := TenLetters.atCell i.val j.val

set_option maxRecDepth 8000 in
theorem W10_admissible : Admissible W10 2 where
  range_ge := le_rfl
  even := ⟨5, rfl⟩
  skew := by decide +kernel
  bound := by decide +kernel

set_option maxRecDepth 8000 in
theorem W10_row_zero : ∀ i, ∑ j, W10 i j = 0 := by decide +kernel

/-! ## The exponential tilt and the shifted histograms -/

def Z (W : Fin q → Fin q → ℤ) (θ : ℝ) : ℝ :=
  ∑ i, ∑ j, Real.exp ((W i j : ℝ) * θ)

def blockWeight (W : Fin q → Fin q → ℤ) (f : Fin q → Bool) (a b : Bool) (θ : ℝ) : ℝ :=
  ∑ i, ∑ j, if f i = a ∧ f j = b then Real.exp ((W i j : ℝ) * θ) else 0

def Q (W : Fin q → Fin q → ℤ) (f : Fin q → Bool) (a b : Bool) (θ : ℝ) : ℝ :=
  blockWeight W f a b θ / Z W θ

def atExp (θ : ℝ) : ℤ[X] →+* ℝ :=
  eval₂RingHom (Int.castRingHom ℝ) (Real.exp θ)

theorem atExp_eq_eval (θ : ℝ) (p : ℤ[X]) :
    atExp θ p = (p.map (Int.castRingHom ℝ)).eval (Real.exp θ) :=
  eval₂_eq_eval_map _

theorem Z_pos (hq : 0 < q) (W : Fin q → Fin q → ℤ) (θ : ℝ) : 0 < Z W θ := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  exact sum_pos (fun _ _ => sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty) univ_nonempty

theorem Q_analytic (hq : 0 < q) (W : Fin q → Fin q → ℤ) (f : Fin q → Bool)
    (a b : Bool) (θ : ℝ) : AnalyticAt ℝ (Q W f a b) θ := by
  have h (i j : Fin q) : AnalyticAt ℝ (fun t : ℝ => Real.exp ((W i j : ℝ) * t)) θ :=
    (analyticAt_const.mul analyticAt_id).rexp
  apply AnalyticAt.div (f := blockWeight W f a b) (g := Z W) _ _ (Z_pos hq W θ).ne'
  · unfold blockWeight
    refine analyticAt_fun_sum _ fun i _ => analyticAt_fun_sum _ fun j _ => ?_
    by_cases hij : f i = a ∧ f j = b
    · simpa only [ite_eq_left hij] using h i j
    · simp only [ite_eq_right hij]
      exact analyticAt_const
  · exact analyticAt_fun_sum _ fun i _ => analyticAt_fun_sum _ fun j _ => h i j

private lemma exp_shift {w : ℤ} (hw : |w| ≤ (s : ℤ)) (θ : ℝ) :
    atExp θ (X ^ ((s : ℤ) + w).toNat) =
      Real.exp ((s : ℝ) * θ) * Real.exp ((w : ℝ) * θ) := by
  rw [map_pow, show atExp θ X = Real.exp θ from eval₂_X _ _,
    ← Real.exp_nat_mul, ← Real.exp_add, ← add_mul]
  have hn : 0 ≤ (s : ℤ) + w := by have := (abs_le.mp hw).1; omega
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Int.cast_add, Int.cast_natCast]

theorem H_atExp (hb : ∀ i j, |W i j| ≤ (s : ℤ)) (θ : ℝ) :
    atExp θ (H W s) = Real.exp ((s : ℝ) * θ) * Z W θ := by
  simp only [H, Z, map_sum, exp_shift (hb _ _), mul_sum]

theorem C_atExp (hb : ∀ i j, |W i j| ≤ (s : ℤ)) (f : Fin q → Bool) (a b : Bool) (θ : ℝ) :
    atExp θ (C W s f a b) = Real.exp ((s : ℝ) * θ) * blockWeight W f a b θ := by
  simp only [C, blockWeight, map_sum, apply_ite (atExp θ), map_zero, exp_shift (hb _ _),
    mul_sum, mul_ite, mul_zero]

theorem H_pos (hq : 0 < q) (W : Fin q → Fin q → ℤ) (s : ℕ) (θ : ℝ) :
    0 < atExp θ (H W s) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  simp only [H, map_sum, map_pow, show atExp θ X = Real.exp θ from eval₂_X _ _]
  exact sum_pos (fun _ _ => sum_pos (fun _ _ => pow_pos (Real.exp_pos _) _)
    univ_nonempty) univ_nonempty

theorem Q_eq_ratio (hb : ∀ i j, |W i j| ≤ (s : ℤ)) (f : Fin q → Bool) (a b : Bool) (θ : ℝ) :
    Q W f a b θ = atExp θ (C W s f a b) / atExp θ (H W s) := by
  rw [H_atExp hb, C_atExp hb, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

theorem Q_discrepancy (hq : 0 < q) (hb : ∀ i j, |W i j| ≤ (s : ℤ))
    (f : Fin q → Bool) (a b : Bool) (θ : ℝ) :
    Q W f a b θ - 1/4 = atExp θ (4 * C W s f a b - H W s) / (4 * atExp θ (H W s)) := by
  rw [Q_eq_ratio hb, map_sub, map_mul, map_ofNat]
  have hn := (H_pos hq W s θ).ne'
  field_simp

theorem Q_neg (hs : ∀ i j, W i j = -W j i) (f : Fin q → Bool) (a b : Bool) (θ : ℝ) :
    Q W f a b (-θ) = Q W f b a θ := by
  have h (i j : Fin q) : (W i j : ℝ) * (-θ) = (W j i : ℝ) * θ := by
    rw [hs i j, Int.cast_neg, neg_mul_neg]
  unfold Q blockWeight Z
  simp only [h]
  congr 1
  · rw [sum_comm]
    simp only [and_comm]
  · rw [sum_comm]

/-! ## Exact reconstruction from the first five moments -/

def cellSum (W : Fin q → Fin q → ℤ) (f : Fin q → Bool) (a b : Bool) (r : ℕ) : ℤ :=
  ∑ i, ∑ j, if f i = a ∧ f j = b then W i j ^ r else 0

def M (W : Fin q → Fin q → ℤ) (f : Fin q → Bool) (a b : Bool) (r : ℕ) : ℤ :=
  4 * cellSum W f a b r - ∑ i, ∑ j, W i j ^ r

def D (W : Fin q → Fin q → ℤ) (f : Fin q → Bool) (a b : Bool) : ℤ[X] :=
  4 * C W 2 f a b - H W 2

private def moment (r : ℕ) : ℤ[X] →+ ℤ where
  toFun p := p.sum fun n c => c * ((n : ℤ) - 2) ^ r
  map_zero' := sum_zero_index _
  map_add' p u := sum_add_index p u _ (by simp) (by simp [add_mul])

private lemma moment_term (r n : ℕ) (c : ℤ) :
    moment r (Polynomial.C c * X ^ n) = c * ((n : ℤ) - 2) ^ r := by
  rw [C_mul_X_pow_eq_monomial]
  exact sum_monomial_index c (fun k a => a * ((k : ℤ) - 2) ^ r) (zero_mul _)

private lemma moment_score (r : ℕ) {w : ℤ} (hw : |w| ≤ (2 : ℕ)) :
    moment r (X ^ (((2 : ℕ) : ℤ) + w).toNat) = w ^ r := by
  have hn : ((((2 : ℕ) : ℤ) + w).toNat : ℤ) - 2 = w := by
    have := (abs_le.mp hw).1
    omega
  simpa only [Polynomial.C_1, one_mul, hn] using
    moment_term r (((2 : ℕ) : ℤ) + w).toNat 1

private lemma moment_D (hb : ∀ i j, |W i j| ≤ (2 : ℕ)) (f : Fin q → Bool)
    (a b : Bool) (r : ℕ) : moment r (D W f a b) = M W f a b r := by
  have h4 (p : ℤ[X]) : moment r (4 * p) = 4 * moment r p := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using map_nsmul (moment r) 4 p
  simp only [D, M, map_sub, h4, C, H, cellSum, map_sum, apply_ite (moment r), map_zero,
    moment_score r (hb _ _)]

theorem degree_D (hb : ∀ i j, |W i j| ≤ (2 : ℕ)) (f : Fin q → Bool) (a b : Bool) :
    (D W f a b).natDegree ≤ 4 := by
  have h (i j : Fin q) : (X ^ (((2 : ℕ) : ℤ) + W i j).toNat : ℤ[X]).natDegree ≤ 4 := by
    rw [natDegree_X_pow]
    have := (abs_le.mp (hb i j)).2
    omega
  unfold D
  rw [show (4 : ℤ[X]) = Polynomial.C 4 by simp]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [natDegree_C_mul (by decide : (4 : ℤ) ≠ 0)]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
      natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    split
    · exact h i j
    · simp
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      natDegree_sum_le_of_forall_le _ _ fun j _ => h i j

/-- The inverse moment transformation, grouped by parity around score zero. -/
private lemma reconstruct (p : ℤ[X]) (hp : p.natDegree ≤ 4) :
    24 * p =
      24 * Polynomial.C (moment 0 p) * X^2 +
      12 * Polynomial.C (moment 1 p) * X * (X^2 - 1) +
      12 * Polynomial.C (moment 2 p) * X * (X - 1)^2 +
      2 * Polynomial.C (moment 3 p - moment 1 p) * (X + 1) * (X - 1)^3 +
      Polynomial.C (moment 4 p - moment 2 p) * (X - 1)^4 := by
  rw [p.as_sum_range_C_mul_X_pow' (show p.natDegree < 5 by omega)]
  simp only [sum_range_succ, sum_range_zero, map_add, map_zero, moment_term,
    map_sub, map_mul, map_pow, map_ofNat, Nat.cast_zero, Nat.cast_succ, map_one]
  ring

theorem polynomial_iff_moments (hb : ∀ i j, |W i j| ≤ (2 : ℕ)) (f : Fin q → Bool)
    (a b : Bool) :
    4 * C W 2 f a b - H W 2 = 0 ↔ ∀ r : ℕ, r ≤ 4 → M W f a b r = 0 := by
  change D W f a b = 0 ↔ _
  constructor
  · intro h r _
    rw [← moment_D hb, h, map_zero]
  · intro h
    have e := reconstruct _ (degree_D hb f a b)
    simp only [moment_D hb, h 0 (by decide), h 1 (by decide), h 2 (by decide),
      h 3 (by decide), h 4 (by decide), sub_zero, map_zero, mul_zero, zero_mul,
      add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)

/-! ## Balance, transposition and the vanishing first moment -/

theorem M_zero (he : Even q) (W : Fin q → Fin q → ℤ) (hf : Balanced f) (a b : Bool) :
    M W f a b 0 = 0 := by
  have hc : cellSum W f a b 0 = ((q / 2 : ℕ) : ℤ) * (q / 2 : ℕ) := by
    simp only [cellSum, pow_zero, ite_and, sum_ite_irrel, sum_const_zero, sum_boole]
    rw [← sum_filter, sum_const, hf, hf, nsmul_eq_mul]
  have hq : (q : ℤ) = 2 * (↑(q / 2) : ℤ) := by
    have := Nat.even_iff.mp he
    exact_mod_cast (show q = 2 * (q / 2) by omega)
  simp only [M, hc, pow_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hq]
  ring

private lemma cellSum_swap (hs : ∀ i j, W i j = -W j i) (f : Fin q → Bool)
    (a b : Bool) (r : ℕ) :
    cellSum W f b a r = (-1)^r * cellSum W f a b r := by
  unfold cellSum
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs j i, mul_ite, mul_zero, ← mul_pow, neg_one_mul]
  simp only [and_comm]

theorem M_swap (hs : ∀ i j, W i j = -W j i) (f : Fin q → Bool) (a b : Bool) (r : ℕ) :
    M W f b a r = (-1)^r * M W f a b r := by
  have ht : (∑ i, ∑ j, W i j ^ r) = (-1)^r * (∑ i, ∑ j, W i j ^ r) := by
    conv_lhs => rw [sum_comm]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hs j i, ← mul_pow, neg_one_mul]
  unfold M
  rw [cellSum_swap hs f a b, mul_sub, ← ht]
  ring

theorem M_one (hs : ∀ i j, W i j = -W j i) (hr : ∀ i, ∑ j, W i j = 0)
    (f : Fin q → Bool) (a b : Bool) : M W f a b 1 = 0 := by
  have hd := cellSum_swap hs f a a 1
  have ht : cellSum W f a false 1 + cellSum W f a true 1 = 0 := by
    simp only [cellSum, ← sum_add_distrib, pow_one]
    apply sum_eq_zero
    intro i _
    by_cases hi : f i = a
    · refine Eq.trans ?_ (hr i)
      refine sum_congr rfl fun j _ => ?_
      cases f j <;> simp [hi]
    · simp [hi]
  simp only [pow_one, neg_one_mul] at hd
  simp only [M, pow_one, hr, sum_const_zero]
  cases a <;> cases b <;> omega

/-- All the hypotheses of the five-level model, including nonempty alphabet. -/
structure Model (W : Fin q → Fin q → ℤ) : Prop where
  pos : 0 < q
  adm : Admissible W 2
  rows : ∀ i, ∑ j, W i j = 0

theorem W10_model : Model W10 := ⟨by decide, W10_admissible, W10_row_zero⟩

theorem admissible_of_balanced (hs : ∀ i j, W i j = -W j i)
    (hb : ∀ i j, |W i j| ≤ (2 : ℕ)) (hf : Balanced f) : Admissible W 2 := by
  refine ⟨le_rfl, ?_, hs, hb⟩
  have h := card_filter_add_card_filter_not (s := univ) (fun i => f i = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h
  rw [hf, hf] at h
  exact ⟨q / 2, h.symm⟩

private lemma D_formula (ha : Admissible W 2) (hf : Balanced f) (a b : Bool) :
    24 * D W f a b =
      12 * Polynomial.C (M W f a b 1) * X * (X^2 - 1) +
      12 * Polynomial.C (M W f a b 2) * X * (X - 1)^2 +
      2 * Polynomial.C (M W f a b 3 - M W f a b 1) * (X + 1) * (X - 1)^3 +
      Polynomial.C (M W f a b 4 - M W f a b 2) * (X - 1)^4 := by
  simpa only [moment_D ha.bound, M_zero ha.even W hf,
    map_zero, mul_zero, zero_mul, zero_add] using
    reconstruct _ (degree_D ha.bound f a b)

/-! ## Exact parity formulas -/

/-- The even and odd projections include the factor one half. -/
def evenPart (W : Fin q → Fin q → ℤ) (f : Fin q → Bool) (a b : Bool) (θ : ℝ) : ℝ :=
  (Q W f a b θ + Q W f a b (-θ) - 1/2) / 2

def oddPart (W : Fin q → Fin q → ℤ) (f : Fin q → Bool) (a b : Bool) (θ : ℝ) : ℝ :=
  (Q W f a b θ - Q W f a b (-θ)) / 2

/-- The shifted partition function multiplied by 4 and by the interpolation factor 24. -/
def denom (W : Fin q → Fin q → ℤ) (θ : ℝ) : ℝ := 96 * atExp θ (H W 2)

private lemma denom_zero (W : Fin q → Fin q → ℤ) : denom W 0 = 96 * (q : ℝ)^2 := by
  simp [denom, H, map_sum, show atExp 0 X = Real.exp 0 from eval₂_X _ _, sq]

private lemma denom_analytic (W : Fin q → Fin q → ℤ) : AnalyticAt ℝ (denom W) 0 := by
  have hx (θ : ℝ) : atExp θ X = Real.exp θ := eval₂_X _ _
  unfold denom H
  simp only [map_sum, map_pow, hx]
  exact analyticAt_const.fun_mul (analyticAt_fun_sum _ fun _ _ =>
    analyticAt_fun_sum _ fun _ _ => analyticAt_rexp.fun_pow _)

private lemma Q_formula (hq : 0 < q) (ha : Admissible W 2) (hf : Balanced f) (a b : Bool) (θ : ℝ) :
    Q W f a b θ - 1/4 =
      (12 * M W f a b 1 * Real.exp θ * (Real.exp θ ^ 2 - 1) +
       12 * M W f a b 2 * Real.exp θ * (Real.exp θ - 1)^2 +
       2 * ((M W f a b 3 : ℝ) - M W f a b 1) * (Real.exp θ + 1) * (Real.exp θ - 1)^3 +
       ((M W f a b 4 : ℝ) - M W f a b 2) * (Real.exp θ - 1)^4) / denom W θ := by
  have hc (c : ℤ) : atExp θ (Polynomial.C c) = c := eval₂_C (Int.castRingHom ℝ) _
  have h := congrArg (atExp θ) (D_formula ha hf a b)
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, hc,
    show atExp θ X = Real.exp θ from eval₂_X _ _] at h
  rw [← h, Q_discrepancy hq ha.bound]
  unfold denom D
  ring

theorem parity_formulas (hq : 0 < q) (ha : Admissible W 2) (hf : Balanced f) (a b : Bool) (θ : ℝ) :
    evenPart W f a b θ = (Real.exp θ - 1)^2 *
      ((12 * M W f a b 2 * Real.exp θ +
      ((M W f a b 4 : ℝ) - M W f a b 2) * (Real.exp θ - 1)^2) / denom W θ) ∧
    oddPart W f a b θ = (Real.exp θ - 1)^1 *
      ((Real.exp θ + 1) * (12 * M W f a b 1 * Real.exp θ +
      2 * ((M W f a b 3 : ℝ) - M W f a b 1) * (Real.exp θ - 1)^2) / denom W θ) := by
  unfold evenPart oddPart
  rw [Q_neg ha.skew]
  have h := eq_add_of_sub_eq (Q_formula hq ha hf a b θ)
  have k := eq_add_of_sub_eq (Q_formula hq ha hf b a θ)
  rw [M_swap ha.skew f a b 1, M_swap ha.skew f a b 2, M_swap ha.skew f a b 3,
    M_swap ha.skew f a b 4] at k
  norm_num only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at k
  rw [h, k]
  constructor <;> ring

theorem Q_zero (hq : 0 < q) (ha : Admissible W 2) (hf : Balanced f) (a b : Bool) :
    Q W f a b 0 = 1/4 := by
  apply sub_eq_zero.mp
  rw [Q_formula hq ha hf]
  simp

/-- Two-sided limits on the punctured neighborhood of zero. -/
def Leading (u : ℝ → ℝ) (r : ℕ) (c : ℝ) : Prop :=
  Tendsto (fun θ => u θ / θ^r) (𝓝[≠] 0) (𝓝 c)

private lemma analytic_factor {u v : ℝ → ℝ} {n : ℕ} {c : ℝ}
    (hu : ∀ θ, u θ = (Real.exp θ - 1)^n * v θ)
    (hv : AnalyticAt ℝ v 0) (hc : v 0 = c) :
    Leading u n c ∧ (c ≠ 0 → analyticOrderAt u 0 = n) := by
  have h : Tendsto (fun t : ℝ => (Real.exp t - 1) / t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [show slope Real.exp 0 = fun t => (Real.exp t - Real.exp 0) / (t - 0) from
      funext (slope_def_field _ _)] using (Real.hasDerivAt_exp 0).tendsto_slope
  constructor
  · have hl := (h.pow n).mul (hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [one_pow, one_mul, hc] at hl
    apply hl.congr'
    exact Eventually.of_forall fun t => by dsimp only; rw [hu t, div_pow]; ring
  · intro hn
    have ha : AnalyticAt ℝ (fun t => Real.exp t - 1) 0 := by fun_prop
    have he := ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp)
      (by simp [Real.deriv_exp])
    rw [show u = (fun t => Real.exp t - 1)^n * v from funext hu,
      analyticOrderAt_mul (ha.pow n) hv, analyticOrderAt_pow ha, he,
      hv.analyticOrderAt_eq_zero.mpr (hc ▸ hn)]
    simp

private lemma denom_ne (hq : 0 < q) (W : Fin q → Fin q → ℤ) : denom W 0 ≠ 0 :=
  mul_ne_zero (by norm_num) (H_pos hq W 2 0).ne'

/-- The factor 8 is `4 * 2!`. This limit also holds when the second moment is zero. -/
theorem even_second (hq : 0 < q) (ha : Admissible W 2) (hf : Balanced f) (a b : Bool) :
    Leading (evenPart W f a b) 2 (M W f a b 2 / (8 * (q : ℝ)^2)) ∧
    (M W f a b 2 ≠ 0 → analyticOrderAt (evenPart W f a b) 0 = 2) := by
  have h := analytic_factor (fun θ => (parity_formulas hq ha hf a b θ).1)
    (AnalyticAt.fun_div (by fun_prop) (denom_analytic W) (denom_ne hq W))
    (c := M W f a b 2 / (8 * (q : ℝ)^2)) (by simp [denom_zero]; ring)
  refine ⟨h.1, fun hn => h.2 ?_⟩
  exact div_ne_zero (by exact_mod_cast hn) (by positivity)

/-- The factor 96 is `4 * 4!`. -/
theorem even_fourth (hq : 0 < q) (ha : Admissible W 2) (hf : Balanced f) (a b : Bool)
    (hm : M W f a b 2 = 0) :
    Leading (evenPart W f a b) 4 (M W f a b 4 / (96 * (q : ℝ)^2)) ∧
    (M W f a b 4 ≠ 0 → analyticOrderAt (evenPart W f a b) 0 = 4) := by
  have hu (θ : ℝ) : evenPart W f a b θ =
      (Real.exp θ - 1)^4 * (M W f a b 4 / denom W θ) := by
    rw [(parity_formulas hq ha hf a b θ).1, hm, Int.cast_zero]
    ring
  have h := analytic_factor hu
    (analyticAt_const.fun_div (denom_analytic W) (denom_ne hq W))
    (c := M W f a b 4 / (96 * (q : ℝ)^2)) (by rw [denom_zero])
  refine ⟨h.1, fun hn => h.2 ?_⟩
  exact div_ne_zero (by exact_mod_cast hn) (by positivity)

/-- Skew symmetry alone allows order one. Zero row sums eliminate it by `M_one`. -/
theorem odd_first (hq : 0 < q) (ha : Admissible W 2) (hf : Balanced f) (a b : Bool) :
    Leading (oddPart W f a b) 1 (M W f a b 1 / (4 * (q : ℝ)^2)) ∧
    (M W f a b 1 ≠ 0 → analyticOrderAt (oddPart W f a b) 0 = 1) := by
  have h := analytic_factor (fun θ => (parity_formulas hq ha hf a b θ).2)
    (AnalyticAt.fun_div (by fun_prop) (denom_analytic W) (denom_ne hq W))
    (c := M W f a b 1 / (4 * (q : ℝ)^2)) (by simp [denom_zero]; ring)
  refine ⟨h.1, fun hn => h.2 ?_⟩
  exact div_ne_zero (by exact_mod_cast hn) (by positivity)

/-- The factor 24 is `4 * 3!`. -/
theorem odd_third (hq : 0 < q) (ha : Admissible W 2) (hf : Balanced f) (a b : Bool)
    (h₁ : M W f a b 1 = 0) :
    Leading (oddPart W f a b) 3 (M W f a b 3 / (24 * (q : ℝ)^2)) ∧
    (M W f a b 3 ≠ 0 → analyticOrderAt (oddPart W f a b) 0 = 3) := by
  have hu (θ : ℝ) : oddPart W f a b θ =
      (Real.exp θ - 1)^3 * (2 * M W f a b 3 * (Real.exp θ + 1) / denom W θ) := by
    rw [(parity_formulas hq ha hf a b θ).2, h₁, Int.cast_zero]
    ring
  have h := analytic_factor hu
    (AnalyticAt.fun_div (by fun_prop) (denom_analytic W) (denom_ne hq W))
    (c := M W f a b 3 / (24 * (q : ℝ)^2)) (by simp [denom_zero]; ring)
  refine ⟨h.1, fun hn => h.2 ?_⟩
  exact div_ne_zero (by exact_mod_cast hn) (by positivity)

/-! ## The Taylor orders, cell by cell and for the whole law -/

theorem even_order (hq : 0 < q) (ha : Admissible W 2) (hf : Balanced f) (a b : Bool) :
    analyticOrderAt (evenPart W f a b) 0 =
      if M W f a b 2 = 0 then (if M W f a b 4 = 0 then ⊤ else 4) else 2 := by
  split
  next h₂ =>
    split
    next h₄ =>
      apply analyticOrderAt_eq_top.mpr
      exact Eventually.of_forall fun θ => by
        rw [(parity_formulas hq ha hf a b θ).1, h₂, h₄]
        simp
    next h₄ => exact (even_fourth hq ha hf a b h₂).2 h₄
  next h₂ => exact (even_second hq ha hf a b).2 h₂

theorem odd_order_general (hq : 0 < q) (ha : Admissible W 2) (hf : Balanced f) (a b : Bool) :
    analyticOrderAt (oddPart W f a b) 0 =
      if M W f a b 1 = 0 then (if M W f a b 3 = 0 then ⊤ else 3) else 1 := by
  split
  next h₁ =>
    split
    next h₃ =>
      apply analyticOrderAt_eq_top.mpr
      exact Eventually.of_forall fun θ => by
        rw [(parity_formulas hq ha hf a b θ).2, h₁, h₃]
        simp
    next h₃ => exact (odd_third hq ha hf a b h₁).2 h₃
  next h₁ => exact (odd_first hq ha hf a b).2 h₁

theorem odd_order (hw : Model W) (hf : Balanced f) (a b : Bool) :
    analyticOrderAt (oddPart W f a b) 0 = if M W f a b 3 = 0 then ⊤ else 3 := by
  rw [odd_order_general hw.pos hw.adm hf, ite_eq_left (M_one hw.adm.skew hw.rows f a b)]

theorem even_absent (hq : 0 < q) (W : Fin q → Fin q → ℤ) (f : Fin q → Bool) (a b : Bool) :
    analyticOrderAt (evenPart W f a b) 0 = ⊤ ↔
      ∀ θ : ℝ, Q W f a b θ + Q W f a b (-θ) = 1/2 := by
  have h (θ : ℝ) : AnalyticAt ℝ (evenPart W f a b) θ := by
    unfold evenPart
    have := Q_analytic hq W f a b
    fun_prop
  rw [AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 h, funext_iff]
  simp [evenPart, sub_eq_zero]

theorem odd_absent (hq : 0 < q) (hs : ∀ i j, W i j = -W j i) (f : Fin q → Bool) (a b : Bool) :
    analyticOrderAt (oddPart W f a b) 0 = ⊤ ↔
      ∀ θ : ℝ, Q W f a b θ = Q W f b a θ := by
  have h (θ : ℝ) : AnalyticAt ℝ (oddPart W f a b) θ := by
    unfold oddPart
    have := Q_analytic hq W f a b
    fun_prop
  rw [AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 h, funext_iff]
  simp [oddPart, Q_neg hs, sub_eq_zero]

/-- The projections cannot cancel at a common finite order, since their parities differ. -/
theorem Q_order (hq : 0 < q) (ha : Admissible W 2) (hf : Balanced f) (a b : Bool) :
    analyticOrderAt (fun θ => Q W f a b θ - 1/4) 0 =
      min (analyticOrderAt (evenPart W f a b) 0) (analyticOrderAt (oddPart W f a b) 0) := by
  have he : (fun θ => Q W f a b θ - 1/4) = evenPart W f a b + oddPart W f a b := by
    funext θ
    rw [Pi.add_apply, evenPart, oddPart]
    ring
  rw [he]
  by_cases h : analyticOrderAt (evenPart W f a b) 0 = analyticOrderAt (oddPart W f a b) 0
  · refine le_antisymm ?_ le_analyticOrderAt_add
    rw [even_order hq ha hf, odd_order_general hq ha hf] at h ⊢
    split_ifs at h ⊢ <;> first | exact le_top | norm_num at h
  · exact analyticOrderAt_add_of_ne h

/-- The first nonzero score moment gives the exact order of the full cell discrepancy. -/
theorem Q_order_eq_first (hq : 0 < q) (hs : ∀ i j, W i j = -W j i)
    (hb : ∀ i j, |W i j| ≤ (2 : ℕ)) (hf : Balanced f) (a b : Bool) :
    analyticOrderAt (fun θ => Q W f a b θ - 1/4) 0 =
      if M W f a b 1 ≠ 0 then 1 else if M W f a b 2 ≠ 0 then 2 else
      if M W f a b 3 ≠ 0 then 3 else if M W f a b 4 ≠ 0 then 4 else ⊤ := by
  have ha := admissible_of_balanced hs hb hf
  rw [Q_order hq ha hf, even_order hq ha hf, odd_order_general hq ha hf]
  simp only [ne_eq, ite_not]
  split_ifs <;> norm_num

theorem Q_constant_iff_polynomial (hq : 0 < q) (ha : Admissible W 2)
    (hf : Balanced f) (a b : Bool) :
    (∀ θ, Q W f a b θ = 1/4) ↔ 4 * C W 2 f a b - H W 2 = 0 := by
  have h : analyticOrderAt (fun θ => Q W f a b θ - 1/4) 0 = ⊤ ↔
      ∀ θ, Q W f a b θ = 1/4 := by
    rw [AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0
      (fun θ => (Q_analytic hq W f a b θ).fun_sub analyticAt_const), funext_iff]
    simp [sub_eq_zero]
  rw [← h, Q_order_eq_first hq ha.skew ha.bound hf, polynomial_iff_moments ha.bound]
  constructor
  · intro he r hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact M_zero ha.even W hf a b
    all_goals split_ifs at he <;> first | exact not_ne_iff.mp (by assumption) | simp at he
  · intro hv
    simp [hv 1 (by decide), hv 2 (by decide), hv 3 (by decide), hv 4 (by decide)]

/-- The order of the vector is the least of its four Taylor orders. -/
def order (F : Bool → Bool → ℝ → ℝ) : ℕ∞ := ⨅ a, ⨅ b, analyticOrderAt (F a b) 0

theorem Q_order_law (hq : 0 < q) (ha : Admissible W 2) (hf : Balanced f) :
    order (fun a b θ => Q W f a b θ - 1/4) =
      min (order (evenPart W f)) (order (oddPart W f)) := by
  simp only [order, Q_order hq ha hf, iInf_inf_eq]

abbrev Vanishes (W : Fin q → Fin q → ℤ) (f : Fin q → Bool) (r : ℕ) : Prop :=
  ∀ a b, M W f a b r = 0

theorem even_order_law (hw : Model W) (hf : Balanced f) :
    order (evenPart W f) =
      if Vanishes W f 2 then (if Vanishes W f 4 then ⊤ else 4) else 2 := by
  unfold order
  simp_rw [even_order hw.pos hw.adm hf]
  split
  next h₂ =>
    simp only [h₂, ↓reduceIte]
    split
    next h₄ => simp [h₄]
    next h₄ =>
      unfold Vanishes at h₄
      push Not at h₄
      obtain ⟨a, b, hab⟩ := h₄
      exact le_antisymm (iInf_le_of_le a (iInf_le_of_le b (by simp [hab])))
        (le_iInf fun _ => le_iInf fun _ => by split <;> simp)
  next h₂ =>
    unfold Vanishes at h₂
    push Not at h₂
    obtain ⟨a, b, hab⟩ := h₂
    exact le_antisymm (iInf_le_of_le a (iInf_le_of_le b (by simp [hab])))
      (le_iInf fun _ => le_iInf fun _ => by split_ifs <;> norm_num)

theorem odd_order_law (hw : Model W) (hf : Balanced f) :
    order (oddPart W f) = if Vanishes W f 3 then ⊤ else 3 := by
  unfold order
  simp_rw [odd_order hw hf]
  split
  next h₃ => simp [h₃]
  next h₃ =>
    unfold Vanishes at h₃
    push Not at h₃
    obtain ⟨a, b, hab⟩ := h₃
    exact le_antisymm (iInf_le_of_le a (iInf_le_of_le b (by simp [hab])))
      (le_iInf fun _ => le_iInf fun _ => by split <;> simp)

theorem even_absent_law (hw : Model W) (f : Fin q → Bool) :
    order (evenPart W f) = ⊤ ↔ ∀ a b θ, Q W f a b θ + Q W f a b (-θ) = 1/2 := by
  simp only [order, iInf_eq_top, even_absent hw.pos W f]

theorem odd_absent_law (hw : Model W) (f : Fin q → Bool) :
    order (oddPart W f) = ⊤ ↔ ∀ a b θ, Q W f a b θ = Q W f b a θ := by
  simp only [order, iInf_eq_top, odd_absent hw.pos hw.adm.skew f]

/-- A profile is defined entirely by balance and Taylor orders of probabilities. -/
structure Profile (W : Fin q → Fin q → ℤ) (f : Fin q → Bool) (e o : ℕ∞) : Prop where
  balanced : Balanced f
  even : order (evenPart W f) = e
  odd : order (oddPart W f) = o

theorem blind_law (hw : Model W) (hp : Profile W f ⊤ ⊤) :
    ∀ a b θ, Q W f a b θ = 1/4 := by
  intro a b θ
  have he := (even_absent_law hw f).mp hp.even a b θ
  rw [Q_neg hw.adm.skew, ← (odd_absent_law hw f).mp hp.odd a b θ] at he
  linarith

/-! ## From analytic profiles to the integer hypotheses of the lower bound -/

variable {B : ℤ[X]} {a b : Bool} {o : ℕ∞}

private lemma fourth_moments (hw : Model W) (hp : Profile W f 4 o) :
    Vanishes W f 2 ∧ ¬ Vanishes W f 4 := by
  have he := hp.even
  rw [even_order_law hw hp.balanced] at he
  split_ifs at he <;> first | exact ⟨by assumption, by assumption⟩ | norm_num at he

private lemma third_absent {e : ℕ∞} (hw : Model W) (hp : Profile W f e ⊤) :
    Vanishes W f 3 := by
  have ho := hp.odd
  rw [odd_order_law hw hp.balanced] at ho
  split at ho
  · assumption
  · simp at ho

theorem to_blind (hw : Model W) (hp : Profile W f ⊤ ⊤) : Blind W 2 f := by
  refine ⟨hp.balanced, fun a b => sub_eq_zero.mp ?_⟩
  exact (Q_constant_iff_polynomial hw.pos hw.adm hp.balanced a b).mp (blind_law hw hp a b)

private lemma D_baseline (hB : H W 2 = 4 * B) (f : Fin q → Bool) (a b : Bool) :
    D W f a b = 4 * (C W 2 f a b - B) := by
  rw [D, hB, mul_sub]

/-- Comparing leading coefficients removes the integer factor 96 without
dividing coefficients in the polynomial ring. -/
private lemma fourth_dvd (hw : Model W) (hB : H W 2 = 4 * B)
    (hp : Profile W f 4 o) (h₃ : M W f a b 3 = 0) :
    (X - 1) ^ (2 * 2) ∣ C W 2 f a b - B := by
  let p := C W 2 f a b - B
  have hd : (96 : ℤ[X]) * p = Polynomial.C (M W f a b 4) * (X - 1)^4 := by
    have d := D_formula hw.adm hp.balanced a b
    rw [D_baseline hB, (fourth_moments hw hp).1 a b, h₃, M_one hw.adm.skew hw.rows] at d
    simp only [map_zero, mul_zero, zero_mul, zero_add, sub_zero] at d
    rw [← d]
    unfold p
    ring
  have hc := congrArg leadingCoeff hd
  rw [show (96 : ℤ[X]) = Polynomial.C 96 by simp, leadingCoeff_mul,
    leadingCoeff_C, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow,
    ← Polynomial.C_1, leadingCoeff_X_sub_C, one_pow, mul_one] at hc
  refine ⟨Polynomial.C p.leadingCoeff, mul_left_cancel₀ (by norm_num : (96 : ℤ[X]) ≠ 0) ?_⟩
  change 96 * p = 96 * ((X - 1)^4 * Polynomial.C p.leadingCoeff)
  rw [hd, ← hc, map_mul, map_ofNat]
  ring

private lemma fourth_visible (hw : Model W) (hB : H W 2 = 4 * B)
    (hn : M W f a b 4 ≠ 0) : C W 2 f a b ≠ B := by
  intro he
  apply hn
  rw [← moment_D hw.adm.bound, D_baseline hB, he, sub_self, mul_zero, map_zero]

theorem to_evenProfile (hw : Model W) (hB : H W 2 = 4 * B) (hp : Profile W f 4 ⊤) :
    EvenProfile W 2 B f := by
  have h₃ := third_absent hw hp
  refine ⟨hp.balanced, ?_, fun a b => fourth_dvd hw hB hp (h₃ a b), ?_⟩
  · have hd : D W f true false = D W f false true := by
      apply mul_left_cancel₀ (by norm_num : (24 : ℤ[X]) ≠ 0)
      rw [D_formula hw.adm hp.balanced, D_formula hw.adm hp.balanced,
        M_one hw.adm.skew hw.rows f true false, M_one hw.adm.skew hw.rows f false true,
        h₃ true false, h₃ false true, M_swap hw.adm.skew f false true 2,
        M_swap hw.adm.skew f false true 4]
      norm_num
    unfold D at hd
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ[X]) ≠ 0) (sub_left_inj.mp hd)
  · have hn := (fourth_moments hw hp).2
    unfold Vanishes at hn
    push Not at hn
    obtain ⟨a, b, hab⟩ := hn
    exact ⟨a, b, fourth_visible hw hB hab⟩

private lemma M_sum (W : Fin q → Fin q → ℤ) (f : Fin q → Bool) (r : ℕ) :
    M W f false false r + M W f false true r +
      M W f true false r + M W f true true r = 0 := by
  have h : cellSum W f false false r + cellSum W f false true r +
      cellSum W f true false r + cellSum W f true true r = ∑ i, ∑ j, W i j ^ r := by
    simp only [cellSum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    cases f i <;> cases f j <;> simp
  unfold M
  omega

theorem to_oddProfile (hw : Model W) (hB : H W 2 = 4 * B) (hp : Profile W f 4 3) :
    OddProfile W 2 B f := by
  refine ⟨hp.balanced, ?_, ?_, ?_⟩
  · intro he
    have ho : order (oddPart W f) = ⊤ := by
      apply (odd_absent_law hw f).mpr
      intro a b θ
      rw [Q_eq_ratio hw.adm.bound, Q_eq_ratio hw.adm.bound]
      cases a <;> cases b <;> simp [he]
    rw [hp.odd] at ho
    simp at ho
  · intro a
    apply fourth_dvd hw hB hp
    have h := M_swap hw.adm.skew f a a 3
    norm_num at h
    omega
  · suffices ∃ a, M W f a a 4 ≠ 0 by
      obtain ⟨a, ha⟩ := this
      exact ⟨a, fourth_visible hw hB ha⟩
    by_contra! h
    have ht := M_sum W f 4
    have hs := M_swap hw.adm.skew f false true 4
    norm_num at hs
    apply (fourth_moments hw hp).2
    have := h true
    have := h false
    intro a b
    cases a <;> cases b <;> omega

/-- One matrix, with a possibly different balanced selector for each profile. -/
def Simultaneous (W : Fin q → Fin q → ℤ) : Prop :=
  Model W ∧ ∀ e o : ℕ∞, (e = 2 ∨ e = 4 ∨ e = ⊤) → (o = 3 ∨ o = ⊤) →
    ∃ f, Profile W f e o

theorem q2_lower_bound (h : Simultaneous W) : 10 ≤ q := by
  obtain ⟨hw, hall⟩ := h
  obtain ⟨f₀, h₀⟩ := hall ⊤ ⊤ (Or.inr (Or.inr rfl)) (Or.inr rfl)
  obtain ⟨f₄, h₄⟩ := hall 4 ⊤ (Or.inr (Or.inl rfl)) (Or.inr rfl)
  obtain ⟨g, hg⟩ := hall 4 3 (Or.inr (Or.inl rfl)) (Or.inl rfl)
  obtain ⟨B, hB⟩ := blind_forces_div4 (to_blind hw h₀)
  exact strict_lower_bound hw.adm hB (to_evenProfile hw hB h₄) (to_oddProfile hw hB hg)

/-! ## The six selectors from Section 4.2

The names follow the certificate's convention that a digit 0 denotes infinity.
We use its lookup function and check the integer moments in the Fin-indexed model.
-/

def selector (l : List ℕ) (i : Fin 10) : Bool := TenLetters.bit l i.val == 1

section
open TenLetters

private lemma sum_pairs (g : ℕ × ℕ → ℤ) :
    (pairs.map g).sum = ∑ i : Fin 10, ∑ j : Fin 10, g (i.val, j.val) := by
  have h (u : ℕ → ℤ) : (letters.map u).sum = ∑ i : Fin 10, u i.val := by
    rw [letters, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]
  rw [pairs, List.map_flatMap]
  simp only [List.flatMap_def, List.sum_flatten, List.map_map,
    Function.comp_def, h]

private lemma filtered_pairs (p : ℕ × ℕ → Bool) (g : ℕ × ℕ → ℤ) :
    ((pairs.filter p).map g).sum =
      ∑ i : Fin 10, ∑ j : Fin 10, if p (i.val, j.val) then g (i.val, j.val) else 0 := by
  have h := List.sum_map_ite (fun x => p x = true) g (fun _ => 0) pairs
  simp only [List.sum_map_zero, add_zero, Bool.decide_eq_true, sum_pairs] at h
  exact h.symm

variable {l : List ℕ}

private lemma block_sum (hb : ∀ i : Fin 10, bit l i.val = 0 ∨ bit l i.val = 1)
    (a b : Bool) (r : ℕ) :
    powerSum (block l (2 * a.toNat + b.toNat)) r = cellSum W10 (selector l) a b r := by
  unfold powerSum block cellSum
  rw [filtered_pairs]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  dsimp only [selector, W10]
  rcases hb i with hi | hi <;> rcases hb j with hj | hj <;>
    cases a <;> cases b <;> simp [hi, hj]

/-- The Boolean change test in the original certificate checks exactly the four
entries of the moment vector in the analytic model. -/
theorem changes_iff (hb : ∀ i : Fin 10, bit l i.val = 0 ∨ bit l i.val = 1) (r : ℕ) :
    changes l r = false ↔ Vanishes W10 (selector l) r := by
  have ht : powerSum pairs r = ∑ i, ∑ j, W10 i j ^ r :=
    sum_pairs (fun p => atCell p.1 p.2 ^ r)
  simp only [changes, List.any_eq_false, List.mem_range, bne_iff_ne, not_ne_iff, ht]
  constructor
  · intro h a b
    rw [M, ← block_sum hb a b r, h _ (by cases a <;> cases b <;> decide), sub_self]
  · intro h n hn
    have hc (a b : Bool) := sub_eq_zero.mp (h a b)
    have hcell (a b : Bool) :
        4 * powerSum (block l (2 * a.toNat + b.toNat)) r = ∑ i, ∑ j, W10 i j ^ r := by
      rw [block_sum hb]
      exact hc a b
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact hcell false false
    · exact hcell false true
    · exact hcell true false
    · exact hcell true true

private lemma balanced_of_M_zero {g : Fin 10 → Bool} (h : Vanishes W10 g 0) :
    Balanced g := by
  intro a
  have ha := h a a
  simp only [M, cellSum, pow_zero, ite_and, sum_ite_irrel, sum_const_zero, sum_boole,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ha
  rw [← sum_filter, sum_const, nsmul_eq_mul] at ha
  apply Nat.mul_self_inj.mp
  exact_mod_cast (show ((univ.filter fun i => g i = a).card : ℤ) *
    (univ.filter fun i => g i = a).card = (↑(10 / 2 : ℕ) : ℤ) * ↑(10 / 2 : ℕ) by
      norm_num at ha ⊢
      omega)

def decode (n : ℕ) : ℕ∞ := if n = 0 then ⊤ else n

/-- Soundness of the finite certificate, including its zero code for global absence. -/
theorem profile_of_cert {e o : ℕ} (h : cert l e o = true) :
    Profile W10 (selector l) (decode e) (decode o) := by
  simp only [cert, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hl, hv⟩, _⟩, h₀⟩, _⟩, rfl⟩, rfl⟩ := h
  have hb (i : Fin 10) : bit l i.val = 0 ∨ bit l i.val = 1 := by
    have hi : i.val < l.length := hl.symm ▸ i.isLt
    rw [bit, List.getElem?_eq_getElem hi]
    exact hv _ (List.getElem_mem hi)
  have hf := balanced_of_M_zero ((changes_iff hb 0).mp h₀)
  refine ⟨hf, ?_, ?_⟩
  · simp only [even_order_law W10_model hf, ← changes_iff hb]
    cases changes l 2 <;> cases changes l 4 <;> rfl
  · simp only [odd_order_law W10_model hf, ← changes_iff hb]
    cases changes l 3 <;> rfl

end

def f20 := selector [1,0,0,0,0,1,0,1,1,1]
def f23 := selector [1,0,0,0,0,0,1,1,1,1]
def f40 := selector [1,1,0,0,0,1,0,1,1,0]
def f43 := selector [1,1,1,0,0,0,0,1,1,0]
def f00 := selector [1,0,0,0,1,1,0,0,1,1]
def f03 := selector [1,0,0,0,1,0,0,1,1,1]

abbrev VectorEq (f : Fin 10 → Bool) (r : ℕ) (u v w x : ℤ) : Prop :=
  M W10 f false false r = u ∧ M W10 f false true r = v ∧
  M W10 f true false r = w ∧ M W10 f true true r = x

section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem moments20 : Balanced f20 ∧ VectorEq f20 2 40 (-24) (-24) 8 ∧
    Vanishes W10 f20 3 ∧ VectorEq f20 4 232 (-120) (-120) 8 := by
  unfold LowerBound.Balanced
  decide +kernel

theorem moments23 : Balanced f23 ∧ VectorEq f23 2 16 (-8) (-8) 0 ∧
    VectorEq f23 3 0 (-24) 24 0 ∧ VectorEq f23 4 112 (-56) (-56) 0 := by
  unfold LowerBound.Balanced
  decide +kernel

theorem moments40 : Balanced f40 ∧ Vanishes W10 f40 2 ∧
    Vanishes W10 f40 3 ∧ VectorEq f40 4 96 0 0 (-96) := by
  unfold LowerBound.Balanced
  decide +kernel

theorem moments43 : Balanced f43 ∧ Vanishes W10 f43 2 ∧
    VectorEq f43 3 0 (-24) 24 0 ∧ VectorEq f43 4 96 (-48) (-48) 0 := by
  unfold LowerBound.Balanced
  decide +kernel

theorem moments00 : Balanced f00 ∧ Vanishes W10 f00 2 ∧
    Vanishes W10 f00 3 ∧ Vanishes W10 f00 4 := by
  unfold LowerBound.Balanced
  decide +kernel

theorem moments03 : Balanced f03 ∧ Vanishes W10 f03 2 ∧
    VectorEq f03 3 0 (-48) 48 0 ∧ Vanishes W10 f03 4 := by
  unfold LowerBound.Balanced
  decide +kernel

end

/-- The oriented mixed-cell difference is twice the odd projection. -/
theorem mixed_limit (hw : Model W) (hf : Balanced f) :
    Tendsto (fun θ => (Q W f false true θ - Q W f true false θ) / θ^3)
      (𝓝[≠] 0) (𝓝 (M W f false true 3 / (12 * (q : ℝ)^2))) := by
  have h := (odd_third hw.pos hw.adm hf false true (M_one hw.adm.skew hw.rows f false true)).1
  unfold Leading oddPart at h
  simp only [Q_neg hw.adm.skew] at h
  have ht := h.const_mul 2
  rw [show 2 * (M W f false true 3 / (24 * (q : ℝ)^2)) =
    M W f false true 3 / (12 * (q : ℝ)^2) by ring] at ht
  exact ht.congr' (Eventually.of_forall fun θ => by dsimp only; ring)

theorem profile_0_0 : Profile W10 f00 ⊤ ⊤ ∧ ∀ a b θ, Q W10 f00 a b θ = 1/4 := by
  have hp : Profile W10 f00 ⊤ ⊤ := profile_of_cert TenLetters.profile_0_0
  exact ⟨hp, blind_law W10_model hp⟩

theorem profile_0_3 : Profile W10 f03 ⊤ 3 ∧
    (∀ a b θ, Q W10 f03 a b θ + Q W10 f03 a b (-θ) = 1/2) ∧
    Tendsto (fun θ => (Q W10 f03 false true θ - Q W10 f03 true false θ) / θ^3)
      (𝓝[≠] 0) (𝓝 (-1/25)) := by
  have hp : Profile W10 f03 ⊤ 3 := profile_of_cert TenLetters.profile_0_3
  obtain ⟨hb, _, h₃, _⟩ := moments03
  refine ⟨hp, (even_absent_law W10_model f03).mp hp.even, ?_⟩
  have ht := mixed_limit W10_model hb
  rw [h₃.2.1] at ht
  norm_num at ht ⊢
  exact ht

theorem profile_2_0 : Profile W10 f20 2 ⊤ ∧
    Leading (evenPart W10 f20 false false) 2 (1/20) ∧
    ∀ a b θ, Q W10 f20 a b θ = Q W10 f20 b a θ := by
  have hp : Profile W10 f20 2 ⊤ := profile_of_cert TenLetters.profile_2_0
  obtain ⟨hb, h₂, _, _⟩ := moments20
  refine ⟨hp, ?_, (odd_absent_law W10_model f20).mp hp.odd⟩
  have ht := (even_second W10_model.pos W10_admissible hb false false).1
  rw [h₂.1] at ht
  norm_num at ht ⊢
  exact ht

theorem profile_2_3 : Profile W10 f23 2 3 ∧
    Leading (evenPart W10 f23 false false) 2 (1/50) ∧
    Tendsto (fun θ => (Q W10 f23 false true θ - Q W10 f23 true false θ) / θ^3)
      (𝓝[≠] 0) (𝓝 (-1/50)) := by
  obtain ⟨hb, h₂, h₃, _⟩ := moments23
  refine ⟨profile_of_cert TenLetters.profile_2_3, ?_, ?_⟩
  · have ht := (even_second W10_model.pos W10_admissible hb false false).1
    rw [h₂.1] at ht
    norm_num at ht ⊢
    exact ht
  · have ht := mixed_limit W10_model hb
    rw [h₃.2.1] at ht
    norm_num at ht ⊢
    exact ht

theorem profile_4_0 : Profile W10 f40 4 ⊤ ∧
    Leading (evenPart W10 f40 false false) 4 (1/100) ∧
    ∀ a b θ, Q W10 f40 a b θ = Q W10 f40 b a θ := by
  have hp : Profile W10 f40 4 ⊤ := profile_of_cert TenLetters.profile_4_0
  obtain ⟨hb, h₂, _, h₄⟩ := moments40
  refine ⟨hp, ?_, (odd_absent_law W10_model f40).mp hp.odd⟩
  have ht := (even_fourth W10_model.pos W10_admissible hb false false (h₂ false false)).1
  rw [h₄.1] at ht
  norm_num at ht ⊢
  exact ht

theorem profile_4_3 : Profile W10 f43 4 3 ∧
    Leading (evenPart W10 f43 false false) 4 (1/100) ∧
    Tendsto (fun θ => (Q W10 f43 false true θ - Q W10 f43 true false θ) / θ^3)
      (𝓝[≠] 0) (𝓝 (-1/50)) := by
  obtain ⟨hb, h₂, h₃, h₄⟩ := moments43
  refine ⟨profile_of_cert TenLetters.profile_4_3, ?_, ?_⟩
  · have ht := (even_fourth W10_model.pos W10_admissible hb false false (h₂ false false)).1
    rw [h₄.1] at ht
    norm_num at ht ⊢
    exact ht
  · have ht := mixed_limit W10_model hb
    rw [h₃.2.1] at ht
    norm_num at ht ⊢
    exact ht

theorem q2_upper_bound : Simultaneous W10 := by
  refine ⟨W10_model, ?_⟩
  rintro e o (rfl | rfl | rfl) (rfl | rfl)
  · exact ⟨f23, profile_2_3.1⟩
  · exact ⟨f20, profile_2_0.1⟩
  · exact ⟨f43, profile_4_3.1⟩
  · exact ⟨f40, profile_4_0.1⟩
  · exact ⟨f03, profile_0_3.1⟩
  · exact ⟨f00, profile_0_0.1⟩

/-- Ten is the least alphabet size for all six analytic profiles on one matrix. -/
theorem q2_exact_ten : IsLeast {q : ℕ | ∃ W : Fin q → Fin q → ℤ, Simultaneous W} 10 := by
  refine ⟨⟨W10, q2_upper_bound⟩, ?_⟩
  rintro q ⟨W, hW⟩
  exact q2_lower_bound hW

#print axioms W10_admissible
#print axioms W10_row_zero
#print axioms atExp_eq_eval
#print axioms Z_pos
#print axioms Q_analytic
#print axioms H_atExp
#print axioms C_atExp
#print axioms H_pos
#print axioms Q_eq_ratio
#print axioms Q_discrepancy
#print axioms Q_neg
#print axioms degree_D
#print axioms polynomial_iff_moments
#print axioms M_zero
#print axioms M_swap
#print axioms M_one
#print axioms W10_model
#print axioms admissible_of_balanced
#print axioms parity_formulas
#print axioms Q_zero
#print axioms even_second
#print axioms even_fourth
#print axioms odd_first
#print axioms odd_third
#print axioms even_order
#print axioms odd_order_general
#print axioms odd_order
#print axioms even_absent
#print axioms odd_absent
#print axioms Q_order
#print axioms Q_order_eq_first
#print axioms Q_constant_iff_polynomial
#print axioms Q_order_law
#print axioms even_order_law
#print axioms odd_order_law
#print axioms even_absent_law
#print axioms odd_absent_law
#print axioms blind_law
#print axioms to_blind
#print axioms to_evenProfile
#print axioms to_oddProfile
#print axioms q2_lower_bound
#print axioms changes_iff
#print axioms profile_of_cert
#print axioms moments20
#print axioms moments23
#print axioms moments40
#print axioms moments43
#print axioms moments00
#print axioms moments03
#print axioms mixed_limit
#print axioms profile_0_0
#print axioms profile_0_3
#print axioms profile_2_0
#print axioms profile_2_3
#print axioms profile_4_0
#print axioms profile_4_3
#print axioms q2_upper_bound
#print axioms q2_exact_ten

end DetectionOrders.TenLettersAnalytic
