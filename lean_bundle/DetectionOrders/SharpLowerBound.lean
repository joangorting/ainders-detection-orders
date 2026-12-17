import DetectionOrders.LowerBound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative lower bounds for the top two detection orders

We use the profiles of `DetectionOrders.LowerBound`. The additional hypothesis on
the mixed difference is its divisibility at order `2*s - 1`.

Evaluating at -1 turns each cell into a sum of signs. Two cells with opposite
discrepancies have small intersection, since the common entries cancel in the
difference. With equal diagonals we can instead compare all four cells at once.

Write `z` for the correlation of the sign vectors and `T = (2*s).choose s`.
Matching diagonal polynomials force the odd multiplier to be even. If a pair
of aligned diagonals differs, its discrepancy already gives the same distance
bound `2*T ≤ q*(q - |z|)`. Combined with the intersection estimate this yields
`T² ≤ 4*q²*Delta q s`, and the four-cell comparison gives `T ≤ 4*Delta q s`
for equal diagonals. Both estimates hold for all alphabet sizes.
-/

noncomputable section

namespace DetectionOrders.SharpLowerBound

open DetectionOrders.LowerBound
open Finset
open Polynomial hiding C

variable {q s : ℕ} {W : Fin q → Fin q → ℤ} {B : ℤ[X]} {f g : Fin q → Bool}

/-- Excess mass of a cell over the binomial baseline. -/
def Delta (q s : ℕ) : ℕ := (q / 2) ^ 2 - (2 ^ s) ^ 2

private lemma level_le (hW : Admissible W s) (i j : Fin q) :
    ((s : ℤ) + W i j).toNat ≤ 2 * s := by
  have := (abs_le.mp (hW.bound i j)).2
  omega

private lemma cell_degree (hW : Admissible W s) (u : Fin q → Bool) (a b : Bool) :
    (C W s u a b).natDegree ≤ 2 * s := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  split
  · rw [natDegree_X_pow]
    exact level_le hW i j
  · simp

private def parity (W : Fin q → Fin q → ℤ) (s : ℕ) (i j : Fin q) : ℤ :=
  (-1) ^ ((s : ℤ) + W i j).toNat

private lemma level_reflect (hW : Admissible W s) (i j : Fin q) :
    ((s : ℤ) + W i j).toNat + ((s : ℤ) + W j i).toNat = 2 * s := by
  have hr := abs_le.mp (hW.bound i j)
  rw [hW.skew j i]
  omega

private lemma parity_symm (hW : Admissible W s) (i j : Fin q) :
    parity W s i j = parity W s j i := by
  have he := level_reflect hW i j
  have h : parity W s i j * parity W s j i = 1 := by
    unfold parity
    rw [← pow_add, he, pow_mul]
    norm_num
  unfold parity at *
  rcases neg_one_pow_eq_or ℤ ((s : ℤ) + W i j).toNat with e | e <;>
    rw [e] at h ⊢ <;> omega

private lemma mixed_root (hW : Admissible W s) (g : Fin q → Bool) :
    (C W s g true false - C W s g false true).eval (-1) = 0 := by
  rw [eval_sub, sub_eq_zero]
  simp only [C, eval_finsetSum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [and_comm]
  split
  · rw [eval_pow, eval_X, eval_pow, eval_X]
    exact parity_symm hW j i
  · rfl

/-! ## The odd polynomial and its coefficient norm -/

/-- Transposing the ordered pair reflects the exponent about `s` and exchanges
the two mixed cells. Thus their difference is anti-reciprocal. -/
theorem odd_diff_anti_reciprocal (hW : Admissible W s) (g : Fin q → Bool)
    {k : ℕ} (hk : k ≤ 2 * s) :
    (C W s g true false - C W s g false true).coeff (2 * s - k) =
      -(C W s g true false - C W s g false true).coeff k := by
  have hswap (a b : Bool) : (C W s g a b).coeff (2 * s - k) = (C W s g b a).coeff k := by
    simp only [C, finsetSum_coeff]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [and_comm]
    split
    · rw [coeff_X_pow, coeff_X_pow]
      have := level_reflect hW i j
      split_ifs <;> first | rfl | omega
    · rfl
  rw [coeff_sub, coeff_sub, hswap, hswap, neg_sub]

/-- Skew symmetry supplies the missing root at -1. -/
theorem odd_diff_factorization (hW : Admissible W s)
    (hne : C W s g true false ≠ C W s g false true)
    (hd : (X - 1) ^ (2 * s - 1) ∣ C W s g true false - C W s g false true) :
    ∃ d : ℤ, d ≠ 0 ∧ C W s g true false - C W s g false true =
      Polynomial.C d * ((X - 1) ^ (2 * s - 1) * (X + 1)) := by
  let D := C W s g true false - C W s g false true
  have hd' : (X - 1) ^ (2 * s - 1) * (X + 1) ∣ D := by
    obtain ⟨p, hp⟩ := hd
    have hr := mixed_root hW g
    rw [hp, eval_mul, eval_pow, eval_sub, eval_X, eval_one] at hr
    have hz : p.eval (-1) = 0 :=
      (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ (by decide))
    have hdiv : X + 1 ∣ p := by
      simpa using (dvd_iff_isRoot.mpr (IsRoot.def.mpr hz))
    change _ ∣ C W s g true false - C W s g false true
    rw [hp]
    exact mul_dvd_mul_left _ hdiv
  have hm : Monic ((X - 1 : ℤ[X]) ^ (2 * s - 1)) := by
    rw [← Polynomial.C_1]
    exact (monic_X_sub_C _).pow _
  have hn : Monic (X + 1 : ℤ[X]) := by
    rw [← Polynomial.C_1]
    exact monic_X_add_C _
  refine ⟨D.leadingCoeff, leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hne),
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (hm.mul hn) hd' ?_⟩
  rw [natDegree_mul hm.ne_zero hn.ne_zero, natDegree_pow, ← Polynomial.C_1,
    natDegree_X_sub_C, natDegree_X_add_C, mul_one, Nat.sub_add_cancel (by
      have := hW.range_ge
      omega)]
  exact (natDegree_sub_le _ _).trans
    (max_le (cell_degree hW g true false) (cell_degree hW g false true))

/-- The absolute coefficients of `p * (X + 1)` dominate the variation of
`|p.coeff j|` from zero to any selected coefficient and back to zero. -/
private lemma variation_bound (p : ℤ[X]) {k n : ℕ} (hk : k ≤ n) (hn : p.coeff n = 0) :
    2 * |p.coeff k| ≤ ∑ j ∈ range (n + 1), |(p * (X + 1)).coeff j| := by
  rw [sum_range_succ', ← sum_range_add_sum_Ico _ hk, mul_add, mul_one, coeff_add,
    coeff_mul_X_zero, zero_add]
  have hl : |p.coeff k| - |p.coeff 0| ≤
      ∑ j ∈ range k, |(p * X + p).coeff (j + 1)| := by
    rw [← sum_range_sub (fun j => |p.coeff j|) k]
    refine sum_le_sum fun j _ => ?_
    rw [coeff_add, coeff_mul_X, add_comm (p.coeff j)]
    exact abs_sub_abs_le_abs_add _ _
  have hr : -|p.coeff n| - -|p.coeff k| ≤
      ∑ j ∈ Ico k n, |(p * X + p).coeff (j + 1)| := by
    rw [← sum_Ico_sub (fun j => -|p.coeff j|) hk]
    refine sum_le_sum fun j _ => ?_
    rw [coeff_add, coeff_mul_X, neg_sub_neg]
    exact abs_sub_abs_le_abs_add _ _
  rw [hn, abs_zero] at hr
  omega

private lemma odd_multiple_l1 (hs : 2 ≤ s) {d : ℤ} {D : ℤ[X]}
    (he : D = Polynomial.C d * ((X - 1) ^ (2 * s - 1) * (X + 1))) :
    |d| * ((2 * s).choose s : ℤ) ≤ ∑ j ∈ range (2 * s + 1), |D.coeff j| := by
  rw [he, ← mul_assoc]
  let p : ℤ[X] := Polynomial.C d * (X - 1) ^ (2 * s - 1)
  have hc (j : ℕ) : |p.coeff j| = |d| * ((2 * s - 1).choose j : ℤ) := by
    unfold p
    rw [coeff_C_mul, sub_eq_add_neg X, ← Polynomial.C_1, ← Polynomial.C_neg,
      coeff_X_add_C_pow, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Int.natCast_nonneg _)]
  have hz : p.coeff (2 * s) = 0 := by
    rw [← abs_eq_zero, hc, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  refine le_trans ?_ (variation_bound p (k := s - 1) (by omega) hz)
  rw [hc]
  have hchoose : (2 * s).choose s = 2 * (2 * s - 1).choose (s - 1) := by
    have h := Nat.choose_succ_succ (2 * s - 1) (s - 1)
    have hsymm := Nat.choose_symm (show s ≤ 2 * s - 1 by omega)
    rw [show 2 * s - 1 - s = s - 1 by omega] at hsymm
    rw [show (2 * s - 1).succ = 2 * s by omega, show (s - 1).succ = s by omega,
      ← hsymm, ← two_mul] at h
    exact h
  rw [hchoose, Nat.cast_mul, Nat.cast_ofNat, mul_left_comm]

/-- The mixed difference has coefficient ℓ¹ norm at least the central binomial
coefficient. The integer multiplier has absolute value at least one. -/
theorem odd_diff_l1_ge_central_binom (hW : Admissible W s)
    (hne : C W s g true false ≠ C W s g false true)
    (hd : (X - 1) ^ (2 * s - 1) ∣ C W s g true false - C W s g false true) :
    ((2 * s).choose s : ℤ) ≤ ∑ j ∈ range (2 * s + 1),
      |(C W s g true false - C W s g false true).coeff j| := by
  obtain ⟨d, hd0, he⟩ := odd_diff_factorization hW hne hd
  exact (le_mul_of_one_le_left (Int.natCast_nonneg _) (Int.one_le_abs hd0)).trans
    (odd_multiple_l1 hW.range_ge he)

/-! ## The mixed difference and the distance between selectors -/

private def spin (b : Bool) : ℤ := if b then 1 else -1

private def corr (f g : Fin q → Bool) : ℤ := ∑ i, spin (f i) * spin (g i)

private lemma corr_bound (f g : Fin q → Bool) : |corr f g| ≤ (q : ℤ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp [spin, apply_ite abs]

/-- Orienting the first selector optimally gives twice the Hamming distance. -/
private lemma orient (f g : Fin q → Bool) :
    ∃ e : ℤ, ∑ i, |spin (g i) - e * spin (f i)| = (q : ℤ) - |corr f g| := by
  obtain ⟨e, he, hec⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e * corr f g = |corr f g| := by
    rcases le_total 0 (corr f g) with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, abs_of_nonpos h]⟩
  refine ⟨e, ?_⟩
  have ht (i : Fin q) : |spin (g i) - e * spin (f i)| =
      1 - e * (spin (f i) * spin (g i)) := by
    rcases he with rfl | rfl <;> cases f i <;> cases g i <;> decide
  simp only [ht, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [← hec]
  rfl

private lemma mixed_coeff (W : Fin q → Fin q → ℤ) (s : ℕ) (u : Fin q → Bool) (k : ℕ) :
    2 * (C W s u true false - C W s u false true).coeff k =
    ∑ i, ∑ j, if k = ((s : ℤ) + W i j).toNat then spin (u i) - spin (u j) else 0 := by
  simp only [C, coeff_sub, finsetSum_coeff, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  cases u i <;> cases u j <;> simp [spin, coeff_X_pow]
  split <;> norm_num

private lemma mixed_coeff_distance (hf : C W s f true false = C W s f false true)
    (g : Fin q → Bool) (e : ℤ) (k : ℕ) :
    2 * |(C W s g true false - C W s g false true).coeff k| ≤
      ∑ i, ∑ j, if k = ((s : ℤ) + W i j).toNat then
        |spin (g i) - e * spin (f i)| + |spin (g j) - e * spin (f j)| else 0 := by
  have hz := mixed_coeff W s f k
  rw [hf, sub_self, coeff_zero, mul_zero] at hz
  rw [← abs_of_pos (by decide : (0 : ℤ) < 2), ← abs_mul, mixed_coeff]
  have hsub (x : ℤ) : x = x - e * (∑ i, ∑ j, if k = ((s : ℤ) + W i j).toNat then
      spin (f i) - spin (f j) else 0) := by rw [← hz, mul_zero, sub_zero]
  conv_lhs =>
    arg 1
    rw [hsub (∑ i, ∑ j, if k = ((s : ℤ) + W i j).toNat then
      spin (g i) - spin (g j) else 0)]
  simp only [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
  split
  · rw [show spin (g i) - spin (g j) - e * (spin (f i) - spin (f j)) =
        spin (g i) - e * spin (f i) - (spin (g j) - e * spin (f j)) by ring]
    exact abs_sub _ _
  · simp

/-- Each changed letter affects one row and one column. -/
private lemma odd_norm_upper (hW : Admissible W s)
    (hf : C W s f true false = C W s f false true) (g : Fin q → Bool) :
    (∑ k ∈ range (2 * s + 1), |(C W s g true false - C W s g false true).coeff k|) ≤
      (q : ℤ) * (q - |corr f g|) := by
  obtain ⟨e, he⟩ := orient f g
  apply le_of_mul_le_mul_left _ (by decide : (0 : ℤ) < 2)
  rw [mul_sum]
  refine (sum_le_sum fun k _ => mixed_coeff_distance hf g e k).trans ?_
  rw [sum_comm]
  have hm (i j : Fin q) : ((s : ℤ) + W i j).toNat ∈ range (2 * s + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (level_le hW i j))
  simp_rw [sum_comm (s := range (2 * s + 1)) (t := (univ : Finset (Fin q))),
    sum_ite_eq', ite_eq_left (hm _ _)]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, he]
  exact le_of_eq (by ring)

/-! ## Cell sums at -1 -/

private def cell (W : Fin q → Fin q → ℤ) (s : ℕ) (u : Fin q → Bool) (a b : Bool) : ℤ :=
  (C W s u a b).eval (-1)

private lemma cells_sum (W : Fin q → Fin q → ℤ) (s : ℕ) (u : Fin q → Bool) :
    C W s u false false + C W s u false true +
      C W s u true false + C W s u true true = H W s := by
  simp only [C, H, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  cases u i <;> cases u j <;> simp

private lemma cell_total (hB : H W s = 4 * B) (u : Fin q → Bool) :
    cell W s u false false + cell W s u false true +
      cell W s u true false + cell W s u true true = 4 * B.eval (-1) := by
  simpa only [cell, eval_add, eval_mul, eval_ofNat] using
    congrArg (eval (-1 : ℤ)) ((cells_sum W s u).trans hB)

private lemma baseline_degree (hW : Admissible W s) (hB : H W s = 4 * B) :
    B.natDegree ≤ 2 * s := by
  have ht : (H W s).natDegree ≤ 2 * s := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
      natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    rw [natDegree_X_pow]
    exact level_le hW i j
  rw [hB, show (4 : ℤ[X]) = Polynomial.C 4 by simp,
    natDegree_C_mul (by decide : (4 : ℤ) ≠ 0)] at ht
  exact ht

/-- A nonzero discrepancy of top order has absolute value at least `M² = 4^s` at -1. -/
private lemma top_gap {p r : ℤ[X]} (hp : p.natDegree ≤ 2 * s) (hr : r.natDegree ≤ 2 * s)
    (hd : (X - 1) ^ (2 * s) ∣ p - r) (hne : p ≠ r) :
    ((2 : ℤ) ^ s) ^ 2 ≤ |p.eval (-1) - r.eval (-1)| := by
  have he : p - r = Polynomial.C (p - r).leadingCoeff * (X - 1) ^ (2 * s) := by
    apply eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le _ hd
    · rw [natDegree_pow, ← Polynomial.C_1, natDegree_X_sub_C, mul_one]
      exact (natDegree_sub_le _ _).trans (max_le hp hr)
    · rw [← Polynomial.C_1]
      exact (monic_X_sub_C _).pow _
  rw [← eval_sub, he, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one,
    abs_mul, abs_pow, show |(-1 : ℤ) - 1| = 2 by decide, mul_comm 2 s, pow_mul]
  exact le_mul_of_one_le_left (sq_nonneg _)
    (Int.one_le_abs (leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hne)))

private lemma cell_gap (hW : Admissible W s) (hB : H W s = 4 * B) {a b : Bool}
    (hd : (X - 1) ^ (2 * s) ∣ C W s f a b - B) (hne : C W s f a b ≠ B) :
    ((2 : ℤ) ^ s) ^ 2 ≤ |cell W s f a b - B.eval (-1)| :=
  top_gap (cell_degree hW f a b) (baseline_degree hW hB) hd hne

/-- The four discrepancies sum to zero. Each nonzero one is separated from
zero by the same gap, so both signs occur with at least that magnitude. -/
private lemma even_gaps (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) :
    (∃ a b, cell W s f a b ≤ B.eval (-1) - ((2 : ℤ) ^ s) ^ 2) ∧
    (∃ a b, B.eval (-1) + ((2 : ℤ) ^ s) ^ 2 ≤ cell W s f a b) := by
  have ht := cell_total hB f
  have hz (a b : Bool) : cell W s f a b = B.eval (-1) ∨
      ((2 : ℤ) ^ s) ^ 2 ≤ |cell W s f a b - B.eval (-1)| := by
    by_cases h : C W s f a b = B
    · left
      rw [cell, h]
    · exact Or.inr (cell_gap hW hB (hf.divisible a b) h)
  obtain ⟨a, b, hab⟩ := hf.visible
  have hn := cell_gap hW hB (hf.divisible a b) hab
  have hp : (0 : ℤ) < ((2 : ℤ) ^ s) ^ 2 := by positivity
  simp only [Bool.forall_bool, le_abs] at hz hn
  simp only [Bool.exists_bool]
  cases a <;> cases b <;> omega

private lemma opposite_cells (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) (hg : OddProfile W s B g) :
    ∃ a b c, 2 * ((2 : ℤ) ^ s) ^ 2 ≤ |cell W s f a b - cell W s g c c| := by
  obtain ⟨c, hc⟩ := hg.visible
  have h := cell_gap hW hB (hg.divisible c) hc
  obtain ⟨⟨a, b, hab⟩, ⟨u, v, huv⟩⟩ := even_gaps hW hB hf
  rcases le_abs.mp h with h | h
  · exact ⟨a, b, c, le_abs.mpr (Or.inr (by omega))⟩
  · exact ⟨u, v, c, le_abs.mpr (Or.inl (by omega))⟩

private def ind (x a : Bool) : ℤ := if x = a then 1 else 0

private lemma cell_eq_sum (W : Fin q → Fin q → ℤ) (s : ℕ) (u : Fin q → Bool)
    (a b : Bool) :
    cell W s u a b = ∑ i, ∑ j, parity W s i j * (ind (u i) a * ind (u j) b) := by
  simp only [cell, C, eval_finsetSum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : u i = a <;> by_cases hj : u j = b <;>
    simp [hi, hj, ind, parity]

private lemma ind_sum (hf : Balanced f) (a : Bool) :
    ∑ i, ind (f i) a = ((q / 2 : ℕ) : ℤ) := by
  simp only [ind, sum_boole, hf a]

private lemma spin_sum (hf : Balanced f) : ∑ i, spin (f i) = 0 := by
  have he (b : Bool) : spin b = ind b true - ind b false := by cases b <;> decide
  simp only [he, sum_sub_distrib, ind_sum hf, sub_self]

private def overlap (f g : Fin q → Bool) (a c : Bool) : ℤ :=
  ∑ i, ind (f i) a * ind (g i) c

private lemma overlap_eq (hf : Balanced f) (hg : Balanced g) (a c : Bool) :
    4 * overlap f g a c = (q : ℤ) + spin a * spin c * corr f g := by
  have he (x y : Bool) :
      4 * (ind x a * ind y c) = 1 + spin a * spin x + spin c * spin y +
        spin a * spin c * (spin x * spin y) := by
    cases a <;> cases c <;> cases x <;> cases y <;> decide
  unfold overlap
  rw [mul_sum]
  simp only [he, sum_add_distrib, ← mul_sum, spin_sum hf, spin_sum hg, mul_zero,
    add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rfl

/-- Every pair of fibers meets in at least a quarter of `q - |corr|`. -/
private lemma overlap_bound (hf : Balanced f) (hg : Balanced g) (a c : Bool) :
    (q : ℤ) - |corr f g| ≤ 4 * overlap f g a c := by
  rw [overlap_eq hf hg]
  have := neg_abs_le (corr f g)
  have := le_abs_self (corr f g)
  cases a <;> cases c <;> norm_num [spin] <;> omega

/-- In a difference of two parity sums, entries counted on both sides cancel. -/
private lemma cell_distance (W : Fin q → Fin q → ℤ) (s : ℕ) (hf : Balanced f)
    (hg : Balanced g) (a b c : Bool) :
    |cell W s f a b - cell W s g c c| ≤
      2 * ((q / 2 : ℕ) : ℤ) ^ 2 - 2 * (overlap f g a c * overlap f g b c) := by
  rw [cell_eq_sum, cell_eq_sum]
  simp only [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ j, (ind (f i) a * ind (f j) b + ind (g i) c * ind (g j) c -
        2 * (ind (f i) a * ind (g i) c * (ind (f j) b * ind (g j) c))) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
      rw [← mul_sub, abs_mul, parity, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      unfold ind
      split_ifs <;> decide
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, ind_sum hf,
        ind_sum hg]
      unfold overlap
      ring

private lemma delta_cast (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) :
    (Delta q s : ℤ) = ((q / 2 : ℕ) : ℤ) ^ 2 - ((2 : ℤ) ^ s) ^ 2 := by
  have hn := (lower_bound_weak hW hB hf).2
  rw [pow_succ] at hn
  have hl : 2 ^ s ≤ q / 2 := by omega
  rw [Delta, Nat.cast_sub (Nat.pow_le_pow_left hl _)]
  push_cast
  rfl

private lemma twice_half (hW : Admissible W s) : (q : ℤ) = 2 * ((q / 2 : ℕ) : ℤ) := by
  have := Nat.even_iff.mp hW.even
  omega

private lemma size_eq (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) :
    (q : ℤ) ^ 2 = 4 * ((2 : ℤ) ^ s) ^ 2 + 4 * Delta q s := by
  rw [delta_cast hW hB hf]
  conv_lhs => rw [twice_half hW]
  ring

/-- A rectangle with opposite discrepancies controls the square of the
distance. This uses the exact cancellation on the intersection. -/
private lemma distance_sq (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) (hg : OddProfile W s B g) :
    ((q : ℤ) - |corr f g|) ^ 2 ≤ 16 * Delta q s := by
  obtain ⟨a, b, c, hab⟩ := opposite_cells hW hB hf hg
  have hh := hab.trans (cell_distance W s hf.balanced hg.balanced a b c)
  have hl : overlap f g a c * overlap f g b c ≤ (Delta q s : ℤ) := by
    rw [delta_cast hW hB hf]
    omega
  have ha := overlap_bound hf.balanced hg.balanced a c
  have hb := overlap_bound hf.balanced hg.balanced b c
  have hn := sub_nonneg.mpr (corr_bound f g)
  calc
    _ ≤ 4 * overlap f g a c * (4 * overlap f g b c) := by
      rw [sq]
      exact mul_le_mul ha hb hn (hn.trans ha)
    _ = 16 * (overlap f g a c * overlap f g b c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by decide)

/-! ## A factor of two from the integral profiles -/

private lemma aligned_fibers (hf : Balanced f) (hg : Balanced g) :
    ∃ a : Bool, 4 * overlap f g a true = (q : ℤ) + |corr f g| ∧
      4 * overlap f g (!a) false = (q : ℤ) + |corr f g| := by
  rcases le_total 0 (corr f g) with h | h
  · exact ⟨true, by simp [overlap_eq hf hg, spin, abs_of_nonneg h]⟩
  · exact ⟨false, by simp [overlap_eq hf hg, spin, abs_of_nonpos h]⟩

/-- Unequal aligned diagonals are separated by a full top-order discrepancy. -/
private lemma aligned_gap (hW : Admissible W s) (hf : EvenProfile W s B f)
    (hg : OddProfile W s B g) {a c : Bool}
    (hal : 4 * overlap f g a c = (q : ℤ) + |corr f g|)
    (hne : C W s f a a ≠ C W s g c c) :
    2 * ((2 * s).choose s : ℤ) ≤ (q : ℤ) * (q - |corr f g|) := by
  have hd : (X - 1) ^ (2 * s) ∣ C W s f a a - C W s g c c := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (hf.divisible a a) (hg.divisible c)
  have ht := top_gap (cell_degree hW f a a) (cell_degree hW g c c) hd hne
  have hh := ht.trans (cell_distance W s hf.balanced hg.balanced a a c)
  have hb : ((2 * s).choose s : ℤ) ≤ ((2 : ℤ) ^ s) ^ 2 := by
    rw [← pow_mul, mul_comm s 2, pow_mul, show (2 : ℤ) ^ 2 = 4 by decide]
    exact_mod_cast Nat.centralBinom_le_four_pow s
  have hs := congrArg (fun x : ℤ => x ^ 2) hal
  have hn := congrArg (fun x : ℤ => x ^ 2) (twice_half hW)
  nlinarith only [hb, hh, hs, hn, sq_nonneg ((q : ℤ) - |corr f g|)]

/-- When the diagonals match, the two mixed cells of `g` sum to twice an
integer polynomial. Their difference at 0 is even, forcing `|d| ≥ 2`. -/
private lemma aligned_even (hf : EvenProfile W s B f) {a : Bool}
    (ht : C W s f a a = C W s g true true)
    (hb : C W s f (!a) (!a) = C W s g false false)
    {d : ℤ} (hd0 : d ≠ 0)
    (he : C W s g true false - C W s g false true =
      Polynomial.C d * ((X - 1) ^ (2 * s - 1) * (X + 1))) :
    2 ≤ |d| := by
  have hm := congrArg (eval (0 : ℤ)) ((cells_sum W s f).trans (cells_sum W s g).symm)
  rw [← ht, ← hb, hf.symmetric] at hm
  simp only [eval_add] at hm
  have hz := congrArg (eval (0 : ℤ)) he
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, zero_sub, eval_add,
    zero_add, mul_one] at hz
  rw [le_abs]
  rcases neg_one_pow_eq_or ℤ (2 * s - 1) with h | h <;> rw [h] at hz <;>
    cases a <;> simp only [Bool.not_true, Bool.not_false] at hm <;> omega

private lemma twice_binom_le_distance (hW : Admissible W s) (hf : EvenProfile W s B f)
    (hg : OddProfile W s B g)
    (hd : (X - 1) ^ (2 * s - 1) ∣ C W s g true false - C W s g false true) :
    2 * ((2 * s).choose s : ℤ) ≤ (q : ℤ) * (q - |corr f g|) := by
  obtain ⟨a, ht, hb⟩ := aligned_fibers hf.balanced hg.balanced
  by_cases h₁ : C W s f a a = C W s g true true
  · by_cases h₂ : C W s f (!a) (!a) = C W s g false false
    · obtain ⟨d, hd0, he⟩ := odd_diff_factorization hW hg.asymmetric hd
      exact (mul_le_mul_of_nonneg_right (aligned_even hf h₁ h₂ hd0 he)
        (Int.natCast_nonneg _)).trans ((odd_multiple_l1 hW.range_ge he).trans
          (odd_norm_upper hW hf.symmetric g))
    · exact aligned_gap hW hf hg hb h₂
  · exact aligned_gap hW hf hg ht h₁

/-- Direct comparison at -1 and integrality give the unrestricted bound with constant 4,
even without a small-excess hypothesis. -/
theorem sharp_lower_bound_unrestricted_sq (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) (hg : OddProfile W s B g)
    (hd : (X - 1) ^ (2 * s - 1) ∣ C W s g true false - C W s g false true) :
    (2 * s).choose s ^ 2 ≤ 4 * q ^ 2 * Delta q s := by
  have ht := twice_binom_le_distance hW hf hg hd
  have hu := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow, mul_pow] at hu
  have hv := hu.trans (mul_le_mul_of_nonneg_left (distance_sq hW hB hf hg) (sq_nonneg _))
  have hl : ((2 * s).choose s : ℤ) ^ 2 ≤ 4 * (q : ℤ) ^ 2 * Delta q s := by
    linarith only [hv]
  exact_mod_cast hl

/-- The unrestricted quantitative lower bound following from (11) in Section 3. -/
theorem sharp_lower_bound_unrestricted (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) (hg : OddProfile W s B g)
    (hd : (X - 1) ^ (2 * s - 1) ∣ C W s g true false - C W s g false true) :
    (2 ^ s) ^ 2 ≤ 2 * Delta q s ∨ (2 * s).choose s ^ 2 ≤ 32 * q ^ 2 * Delta q s := by
  right
  refine (sharp_lower_bound_unrestricted_sq hW hB hf hg hd).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-! ## Equal diagonal polynomials -/

/-- The parity matrix evaluated on the sign vector of a selector. -/
private def form (W : Fin q → Fin q → ℤ) (s : ℕ) (u : Fin q → Bool) : ℤ :=
  ∑ i, ∑ j, parity W s i j * (spin (u i) * spin (u j))

private lemma form_eq (hB : H W s = 4 * B) {u : Fin q → Bool}
    (hu : C W s u true true = C W s u false false) :
    form W s u = 4 * (cell W s u true true - B.eval (-1)) := by
  have he : form W s u = cell W s u false false - cell W s u false true -
      cell W s u true false + cell W s u true true := by
    simp only [form, cell_eq_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    cases u i <;> cases u j <;> simp [spin, ind]
  have hd : cell W s u true true = cell W s u false false := congrArg (eval (-1 : ℤ)) hu
  have := cell_total hB u
  omega

private lemma form_even (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) (he : C W s f true true = C W s f false false) :
    4 * ((2 : ℤ) ^ s) ^ 2 ≤ |form W s f| := by
  have h := (even_gaps hW hB hf).1
  have h₁ : cell W s f true true = cell W s f false false := congrArg (eval (-1 : ℤ)) he
  have h₂ : cell W s f true false = cell W s f false true :=
    congrArg (eval (-1 : ℤ)) hf.symmetric
  have := cell_total hB f
  simp only [Bool.exists_bool] at h
  rw [form_eq hB he, le_abs]
  omega

private lemma form_odd (hW : Admissible W s) (hB : H W s = 4 * B)
    (hg : OddProfile W s B g) (he : C W s g true true = C W s g false false) :
    4 * ((2 : ℤ) ^ s) ^ 2 ≤ |form W s g| := by
  obtain ⟨a, ha⟩ := hg.visible
  have hn : C W s g true true ≠ B := by
    cases a
    · rwa [he]
    · exact ha
  rw [form_eq hB he, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 4)]
  exact mul_le_mul_of_nonneg_left (cell_gap hW hB (hg.divisible true) hn) (by decide)

/-- For signs `x,y`, the identity `|x + y| = 1 + x*y` sums to a bound involving
the squared correlation. The parameter `e` permits either relative sign. -/
private lemma form_pair (W : Fin q → Fin q → ℤ) (s : ℕ) (f g : Fin q → Bool)
    {e : ℤ} (he : e = 1 ∨ e = -1) :
    |form W s f + e * form W s g| ≤ (q : ℤ) ^ 2 + e * corr f g ^ 2 := by
  unfold form
  simp only [mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ i, ∑ j, (1 + e * (spin (f i) * spin (g i) * (spin (f j) * spin (g j)))) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
      rw [mul_left_comm e, ← mul_add, abs_mul, parity, abs_pow, abs_neg, abs_one,
        one_pow, one_mul]
      rcases he with rfl | rfl <;> cases f i <;> cases f j <;> cases g i <;> cases g j <;>
        decide
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, corr, sq]

private lemma form_bound (W : Fin q → Fin q → ℤ) (s : ℕ) (f g : Fin q → Bool) :
    |form W s f| + |form W s g| ≤ (q : ℤ) ^ 2 + corr f g ^ 2 := by
  have hp := form_pair W s f g (Or.inl rfl : (1 : ℤ) = 1 ∨ 1 = -1)
  have hn := form_pair W s f g (Or.inr rfl : (-1 : ℤ) = 1 ∨ -1 = -1)
  rw [one_mul, one_mul, abs_le] at hp
  rw [neg_one_mul, neg_one_mul, abs_le] at hn
  have := sq_nonneg (corr f g)
  rw [abs_eq_max_neg, abs_eq_max_neg]
  omega

/-- With equal diagonals, comparing the entire parity matrix to the two
sign matrices controls the distance linearly for every value of the excess. -/
theorem sharp_lower_bound_equal_diagonals_linear (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) (hg : OddProfile W s B g)
    (hd : (X - 1) ^ (2 * s - 1) ∣ C W s g true false - C W s g false true)
    (hef : C W s f true true = C W s f false false)
    (heg : C W s g true true = C W s g false false) :
    (2 * s).choose s ≤ 4 * Delta q s := by
  have hh := (add_le_add (form_even hW hB hf hef) (form_odd hW hB hg heg)).trans
    (form_bound W s f g)
  have hq := size_eq hW hB hf
  have hdist : (q : ℤ) * (q - |corr f g|) ≤ 8 * Delta q s := by
    have hc := mul_le_mul_of_nonneg_right (corr_bound f g) (abs_nonneg (corr f g))
    rw [← sq, sq_abs] at hc
    rw [mul_sub, ← sq]
    omega
  have ht := (twice_binom_le_distance hW hf hg hd).trans hdist
  exact_mod_cast (show ((2 * s).choose s : ℤ) ≤ 4 * Delta q s by omega)

/-- The equal-diagonal quantitative lower bound following from (11) in Section 3. -/
theorem sharp_lower_bound_equal_diagonals (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) (hg : OddProfile W s B g)
    (hd : (X - 1) ^ (2 * s - 1) ∣ C W s g true false - C W s g false true)
    (hef : C W s f true true = C W s f false false)
    (heg : C W s g true true = C W s g false false) :
    (2 ^ s) ^ 2 ≤ 2 * Delta q s ∨ (2 * s).choose s ≤ 8 * Delta q s :=
  Or.inr ((sharp_lower_bound_equal_diagonals_linear hW hB hf hg hd hef heg).trans
    (Nat.mul_le_mul_right _ (by decide)))

/-! ## Explicit numerical estimates -/

/-- Squared version of the central binomial lower bound. After clearing
the denominator in the recurrence, the induction uses
`4*s*(s+1) ≤ (2*s+1)^2`. -/
theorem central_binom_sq_lower (hs : 1 ≤ s) :
    ((2 ^ s) ^ 2) ^ 2 ≤ 4 * s * (2 * s).choose s ^ 2 := by
  change ((2 ^ s) ^ 2) ^ 2 ≤ 4 * s * s.centralBinom ^ 2
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    apply Nat.le_of_mul_le_mul_left (c := n + 1) _ (Nat.succ_pos n)
    calc
      _ = ((n + 1) * 16) * ((2 ^ n) ^ 2) ^ 2 := by rw [pow_succ]; ring
      _ ≤ ((n + 1) * 16) * (4 * n * n.centralBinom ^ 2) := Nat.mul_le_mul_left _ ih
      _ ≤ ((n + 1) * 16) * (4 * n * n.centralBinom ^ 2) + 16 * n.centralBinom ^ 2 :=
        Nat.le_add_right _ _
      _ = 4 * (2 * (2 * n + 1) * n.centralBinom) ^ 2 := by ring
      _ = _ := by rw [← Nat.succ_mul_centralBinom_succ]; ring

/-- The central binomial bound in square-root form. -/
theorem central_binom_sqrt_lower (hs : 1 ≤ s) :
    (4 : ℝ) ^ s / Real.sqrt (4 * (s : ℝ)) ≤ ((2 * s).choose s : ℝ) := by
  have hp : 0 < (s : ℝ) := by exact_mod_cast hs
  rw [div_le_iff₀ (by positivity), ← sq_le_sq₀ (by positivity) (by positivity),
    mul_pow, Real.sq_sqrt (by positivity), mul_comm _ (4 * (s : ℝ))]
  have he : (4 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 2 := by
    rw [← pow_mul, mul_comm s 2, pow_mul]
    norm_num
  rw [he]
  exact_mod_cast central_binom_sq_lower hs

private lemma size_real (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) :
    (q : ℝ) ^ 2 = 4 * ((2 : ℝ) ^ s) ^ 2 + 4 * Delta q s := by
  exact_mod_cast size_eq hW hB hf

/-- Convert a bound on the excess into an additive improvement. The hypothesis
on `D` is needed only for `Q² ≤ 5*N²`. -/
private lemma excess_gain {Q N D r c : ℝ} (hN : 0 < N) (hr : 1 ≤ r)
    (hc : 0 < c) (hc' : c ≤ 1 / 10) (hq : 2 * N ≤ Q)
    (he : Q ^ 2 = 4 * N ^ 2 + 4 * D)
    (hd : Q ^ 2 ≤ 5 * N ^ 2 → N ^ 2 ≤ 4 / (5 * c) * r * D) :
    2 * N + c * N / r ≤ Q := by
  have hr' : 0 < r := by linarith
  rw [← le_sub_iff_add_le', div_le_iff₀ hr']
  by_cases h : Q ≤ 3 * N ∧ Q ^ 2 ≤ 5 * N ^ 2
  · have hb := hd h.2
    have hu : 4 * D ≤ (Q - 2 * N) * (5 * N) := by
      nlinarith only [he, mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr hq)]
    have hl := mul_le_mul_of_nonneg_left hb (show 0 ≤ 5 * c by positivity)
    rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (by positivity : 5 * c ≠ 0)] at hl
    apply le_of_mul_le_mul_left _ (show 0 < 5 * N by positivity)
    linarith only [hl, mul_le_mul_of_nonneg_left hu hr'.le]
  · have hbig : N / 10 ≤ Q - 2 * N := by
      by_contra! hsmall
      apply h
      constructor
      · linarith
      · nlinarith [sq_nonneg (21 * N - 10 * Q)]
    have hl := mul_le_mul_of_nonneg_right hc' hN.le
    have hu := le_mul_of_one_le_right (sub_nonneg.mpr hq) hr
    linarith

private lemma size_lower_real (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) :
    2 * (2 : ℝ) ^ s ≤ (q : ℝ) := by
  have hn := (lower_bound_weak hW hB hf).2
  rw [pow_succ'] at hn
  exact_mod_cast hn

/-- Uniform additive lower bound with the explicit constant `1/100`. -/
theorem sharp_lower_bound_unrestricted_real (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) (hg : OddProfile W s B g)
    (hd : (X - 1) ^ (2 * s - 1) ∣ C W s g true false - C W s g false true) :
    2 * (2 : ℝ) ^ s + (1 / 100 : ℝ) * 2 ^ s / s ≤ (q : ℝ) := by
  have hs : 1 ≤ s := le_trans (by decide) hW.range_ge
  have ht : ((2 * s).choose s : ℝ) ^ 2 ≤ 4 * (q : ℝ) ^ 2 * Delta q s := by
    exact_mod_cast sharp_lower_bound_unrestricted_sq hW hB hf hg hd
  refine excess_gain (by positivity) (by exact_mod_cast hs) (by norm_num) (by norm_num)
    (size_lower_real hW hB hf) (size_real hW hB hf) ?_
  intro hsmall
  have hb : (((2 : ℝ) ^ s) ^ 2) ^ 2 ≤ 4 * s * ((2 * s).choose s : ℝ) ^ 2 := by
    exact_mod_cast central_binom_sq_lower hs
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (2 ^ s) ^ 2 by positivity)
  calc
    _ = (((2 : ℝ) ^ s) ^ 2) ^ 2 := (sq _).symm
    _ ≤ 4 * s * ((2 * s).choose s : ℝ) ^ 2 := hb
    _ ≤ 4 * s * (4 * (q : ℝ) ^ 2 * Delta q s) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ 4 * s * (4 * (5 * ((2 : ℝ) ^ s) ^ 2) * Delta q s) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsmall (by norm_num)) (by positivity)) (by positivity)
    _ = _ := by ring

/-- Equal diagonals improve the additive term to `2^s / (10 * sqrt s)`. -/
theorem sharp_lower_bound_equal_diagonals_real (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) (hg : OddProfile W s B g)
    (hd : (X - 1) ^ (2 * s - 1) ∣ C W s g true false - C W s g false true)
    (hef : C W s f true true = C W s f false false)
    (heg : C W s g true true = C W s g false false) :
    2 * (2 : ℝ) ^ s + (1 / 10 : ℝ) * 2 ^ s / Real.sqrt s ≤ (q : ℝ) := by
  have hs : 1 ≤ s := le_trans (by decide) hW.range_ge
  have ht : ((2 * s).choose s : ℝ) ≤ 4 * Delta q s := by
    exact_mod_cast sharp_lower_bound_equal_diagonals_linear hW hB hf hg hd hef heg
  refine excess_gain (by positivity) (Real.one_le_sqrt.mpr (by exact_mod_cast hs))
    (by norm_num) le_rfl (size_lower_real hW hB hf) (size_real hW hB hf) ?_
  intro _
  have hp : (0 : ℝ) < s := by exact_mod_cast hs
  have hb := (div_le_iff₀ (by positivity : 0 < Real.sqrt (4 * (s : ℝ)))).mp
    (central_binom_sqrt_lower hs)
  have hsqrt : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt] at hb
  calc
    _ = (4 : ℝ) ^ s := by rw [← pow_mul, mul_comm s 2, pow_mul]; norm_num
    _ ≤ ((2 * s).choose s : ℝ) * (2 * Real.sqrt s) := hb
    _ ≤ (4 * (Delta q s : ℝ)) * (2 * Real.sqrt s) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

/-- The constant in the unrestricted estimate works simultaneously for every
order and every alphabet satisfying the stated hypotheses. -/
theorem sharp_lower_bound_unrestricted_uniform :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s → ∀ {q : ℕ} {W : Fin q → Fin q → ℤ}
      {B : ℤ[X]} {f g : Fin q → Bool}, Admissible W s → H W s = 4 * B →
      EvenProfile W s B f → OddProfile W s B g →
      (X - 1) ^ (2 * s - 1) ∣ C W s g true false - C W s g false true →
      2 * (2 : ℝ) ^ s + c * 2 ^ s / s ≤ (q : ℝ) := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro s _ q W B f g hW hB hf hg hd
  exact sharp_lower_bound_unrestricted_real hW hB hf hg hd

private lemma excess_eq (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) :
    q ^ 2 - 4 * 4 ^ s = 4 * Delta q s := by
  have he : q ^ 2 = 4 * (2 ^ s) ^ 2 + 4 * Delta q s := by
    exact_mod_cast size_eq hW hB hf
  rw [← pow_mul, mul_comm s 2, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide] at he
  omega

/-- The elementary squared estimate holds without any restriction on `q²`. -/
theorem sharp_lower_bound_unrestricted_elementary (hW : Admissible W s)
    (hB : H W s = 4 * B) (hf : EvenProfile W s B f) (hg : OddProfile W s B g)
    (hd : (X - 1) ^ (2 * s - 1) ∣ C W s g true false - C W s g false true) :
    4 * (2 * s).choose s ^ 2 ≤ 32 * q ^ 2 * (q ^ 2 - 4 * 4 ^ s) := by
  rw [excess_eq hW hB hf, mul_left_comm (32 * q ^ 2)]
  exact Nat.mul_le_mul_left _ ((sharp_lower_bound_unrestricted_sq hW hB hf hg hd).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))

/-- The elementary linear estimate in terms of the squared alphabet size. -/
theorem sharp_lower_bound_equal_diagonals_elementary (hW : Admissible W s)
    (hB : H W s = 4 * B) (hf : EvenProfile W s B f) (hg : OddProfile W s B g)
    (hd : (X - 1) ^ (2 * s - 1) ∣ C W s g true false - C W s g false true)
    (hef : C W s f true true = C W s f false false)
    (heg : C W s g true true = C W s g false false) :
    4 * (2 * s).choose s ≤ 8 * (q ^ 2 - 4 * 4 ^ s) := by
  rw [excess_eq hW hB hf]
  have := sharp_lower_bound_equal_diagonals_linear hW hB hf hg hd hef heg
  omega

#print axioms odd_diff_anti_reciprocal
#print axioms odd_diff_factorization
#print axioms odd_diff_l1_ge_central_binom
#print axioms sharp_lower_bound_unrestricted_sq
#print axioms sharp_lower_bound_unrestricted
#print axioms sharp_lower_bound_equal_diagonals_linear
#print axioms sharp_lower_bound_equal_diagonals
#print axioms central_binom_sq_lower
#print axioms central_binom_sqrt_lower
#print axioms sharp_lower_bound_unrestricted_real
#print axioms sharp_lower_bound_equal_diagonals_real
#print axioms sharp_lower_bound_unrestricted_uniform
#print axioms sharp_lower_bound_unrestricted_elementary
#print axioms sharp_lower_bound_equal_diagonals_elementary

end DetectionOrders.SharpLowerBound
