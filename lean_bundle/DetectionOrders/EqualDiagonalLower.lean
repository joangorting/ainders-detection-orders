import DetectionOrders.EqualDiagonal
import DetectionOrders.Eighteen
import DetectionOrders.Bridge
import DetectionOrders.SharpLowerBound

/-!
# The equal-diagonal lower bound

Write `M = 2^s`. By the strict bound and balance it suffices to exclude
`q = 2M + 2`. We count ordered pairs, including the diagonal. The entry
`cut f x y` is +1 within a half and -1 across the cut, so complementing
the selector preserves this matrix.

* The parity matrix `P` comes from evaluating each level at -1. Its inner
  product `form P f` with a cut matrix is `q²` minus twice their Hamming distance.
  At top even order, equal diagonal polynomials imply `|form P f| ≥ 4M²`.
  After a common sign choice the two designated cuts each differ from `P`
  on at most `4M + 2` entries. Their selectors differ on only two vertices
  up to complementation.
* For any balanced selector `h`, `imbalance P h` is twice the difference
  of the sums in the two diagonal blocks. The two cuts bound its magnitude
  by `8M + 8 < 2M²`. A third top-even selector with unequal diagonal
  polynomials would violate this bound.
* Three such cuts cannot coexist. Their pointwise majority must be close
  to `P`, but counting the eight vertex-label patterns forces the majority
  to have too large an imbalance along the first cut.
-/

open Finset Polynomial
open DetectionOrders.AsymptoticUpper DetectionOrders.EqualDiagonal

namespace DetectionOrders.EqualDiagonalLower

variable {A : Type} [Fintype A] {s : ℕ} {W : A → A → ℤ}
  {f g h : A → Bool} {P : A → A → ℤ} {M : ℤ}

private def Balanced (f : A → Bool) : Prop := ∑ x, sign (f x) = 0

private def DistinctCuts (f g : A → Bool) : Prop :=
  f ≠ g ∧ f ≠ fun x => !(g x)

private def IsSign (z : ℤ) := z = 1 ∨ z = -1

private def cut (f : A → Bool) (x y : A) := sign (f x) * sign (f y)

private def weight (f : A → Bool) (x y : A) := sign (f x) + sign (f y)

private def corr (f g : A → Bool) := ∑ x, sign (f x) * sign (g x)

private def triple (f g h : A → Bool) :=
  ∑ x, sign (f x) * sign (g x) * sign (h x)

omit [Fintype A] in
private lemma cut_sign (f : A → Bool) (x y : A) : IsSign (cut f x y) := by
  unfold IsSign cut
  cases f x <;> cases f y <;> decide

private lemma balanced_of_card (hf : ∀ a, #{x | f x = a} = Fintype.card A / 2) :
    Balanced f := by
  have he (b : Bool) : sign b =
      (if b = false then 1 else 0) - (if b = true then 1 else 0) := by cases b <;> decide
  simp only [Balanced, he, sum_sub_distrib, sum_boole, hf, sub_self]

/-- Distinct unordered balanced cuts differ at least twice in either orientation. -/
private lemma corr_bound (hf : Balanced f) (hg : Balanced g) (hd : DistinctCuts f g) :
    |corr f g| ≤ (Fintype.card A : ℤ) - 4 := by
  have low : (-(Fintype.card A : ℤ)) < corr f g := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hd.2
    have H : (∑ _ : A, (-1 : ℤ)) < corr f g := by
      refine sum_lt_sum (fun y _ => ?_) ⟨x, mem_univ _, ?_⟩
      · cases f y <;> cases g y <;> decide
      · cases he : f x <;> cases he' : g x <;> simp [he, he', sign] at hx ⊢
    simpa using H
  have high : corr f g < (Fintype.card A : ℤ) := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hd.1
    have H : corr f g < ∑ _ : A, (1 : ℤ) := by
      refine sum_lt_sum (fun y _ => ?_) ⟨x, mem_univ _, ?_⟩
      · cases f y <;> cases g y <;> decide
      · cases he : f x <;> cases he' : g x <;> simp [he, he', sign] at hx ⊢
    simpa using H
  have overlap (a : Bool) :
      4 * (∑ x, if f x = false ∧ g x = a then (1 : ℤ) else 0) =
        Fintype.card A + sign a * corr f g := by
    have e (b c : Bool) :
        4 * (if b = false ∧ c = a then (1 : ℤ) else 0) =
          1 + sign b + sign a * sign c + sign a * (sign b * sign c) := by
      cases a <;> cases b <;> cases c <;> decide
    unfold Balanced at hf hg
    rw [mul_sum]
    simp only [e, sum_add_distrib, ← mul_sum, hf, hg, mul_zero, add_zero, sum_const,
      card_univ, nsmul_eq_mul, mul_one, corr]
  have h₀ := overlap false
  have h₁ := overlap true
  norm_num [sign] at h₀ h₁
  rw [abs_le]
  omega

/-- When each pair differs in two vertices up to complementation, the sum of
the threefold products is 4 modulo 8. The four nonnegative pattern counts
exclude inconsistent choices of signs for the pairwise correlations. -/
private lemma triple_bound (hf : Balanced f) (hg : Balanced g) (hh : Balanced h)
    (hq : (Fintype.card A : ℤ) = 2 * M + 2) (hm : 8 ≤ M)
    (hfg : |corr f g| = (Fintype.card A : ℤ) - 4)
    (hfh : |corr f h| = (Fintype.card A : ℤ) - 4)
    (hgh : |corr g h| = (Fintype.card A : ℤ) - 4) :
    4 ≤ |triple f g h| := by
  have pattern (a b : Bool) :
      0 ≤ (Fintype.card A : ℤ) + sign a * corr f g + sign b * corr f h +
        (sign a * sign b) * corr g h := by
    have e (u v w : Bool) :
        0 ≤ 1 + sign a * (sign u * sign v) + sign b * (sign u * sign w) +
          (sign a * sign b) * (sign v * sign w) := by
      cases a <;> cases b <;> cases u <;> cases v <;> cases w <;> decide
    have H := sum_nonneg (s := univ) (fun x _ => e (f x) (g x) (h x))
    simpa only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one,
      corr] using H
  have e (u v w : Bool) :
      8 * (if u = false ∧ v = false ∧ w = false then (1 : ℤ) else 0) =
        1 + sign u + sign v + sign w + sign u * sign v + sign u * sign w +
          sign v * sign w + sign u * sign v * sign w := by
    cases u <;> cases v <;> cases w <;> decide
  have H := sum_congr (s₁ := univ) rfl (fun x _ => e (f x) (g x) (h x))
  unfold Balanced at hf hg hh
  simp only [sum_add_distrib, ← mul_sum, hf, hg, hh, add_zero, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at H
  have p₀ := pattern false false
  have p₁ := pattern false true
  have p₂ := pattern true false
  have p₃ := pattern true true
  norm_num [sign] at p₀ p₁ p₂ p₃
  simp only [abs_eq_max_neg, corr, triple] at *
  omega

/-! ## Counting ordered pairs using signs -/

private def total (P : A → A → ℤ) := ∑ x, ∑ y, P x y

private def form (P : A → A → ℤ) (f : A → Bool) :=
  total fun x y => P x y * cut f x y

private def imbalance (P : A → A → ℤ) (f : A → Bool) :=
  total fun x y => P x y * weight f x y

private lemma total_bound {U V : A → A → ℤ} (he : ∀ x y, |U x y| ≤ V x y) :
    |total U| ≤ total V :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => he x y))

private lemma total_add (U V : A → A → ℤ) :
    total (fun x y => U x y + V x y) = total U + total V := by
  simp only [total, sum_add_distrib]

private lemma total_sub (U V : A → A → ℤ) :
    total (fun x y => U x y - V x y) = total U - total V := by
  simp only [total, sum_sub_distrib]

private lemma total_scale (z : ℤ) (U : A → A → ℤ) :
    total (fun x y => z * U x y) = z * total U := by
  simp only [total, mul_sum]

private lemma total_const (z : ℤ) :
    total (fun _ _ : A => z) = z * (Fintype.card A : ℤ) ^ 2 := by
  simp only [total, sum_const, card_univ, nsmul_eq_mul]
  ring

private lemma total_outer (u v : A → ℤ) :
    total (fun x y => u x * v y) = (∑ x, u x) * ∑ y, v y := by
  rw [sum_mul]
  simp only [total, mul_sum]

private lemma total_cut (hf : Balanced f) : total (cut f) = 0 := by
  unfold Balanced at hf
  unfold cut
  rw [total_outer (fun x => sign (f x)) (fun x => sign (f x)), hf, zero_mul]

private lemma total_pair (f g : A → Bool) :
    total (fun x y => cut f x y * cut g x y) = corr f g ^ 2 := by
  have he (x y : A) : cut f x y * cut g x y =
      sign (f x) * sign (g x) * (sign (f y) * sign (g y)) := by unfold cut; ring
  simp only [he, total_outer, corr, sq]

private lemma total_three (f g h : A → Bool) :
    total (fun x y => cut f x y * cut g x y * cut h x y) = triple f g h ^ 2 := by
  have he (x y : A) : cut f x y * cut g x y * cut h x y =
      sign (f x) * sign (g x) * sign (h x) * (sign (f y) * sign (g y) * sign (h y)) := by
    unfold cut
    ring
  simp only [he, total_outer, triple, sq]

private lemma total_weight (hf : Balanced f) (g : A → Bool) :
    total (fun x y => cut f x y * weight g x y) = 0 := by
  have he (x y : A) : cut f x y * weight g x y =
      sign (f x) * sign (g x) * sign (f y) + sign (f x) * (sign (f y) * sign (g y)) := by
    unfold cut weight
    ring
  unfold Balanced at hf
  simp only [he, total_add, total_outer, hf, zero_mul, mul_zero, add_zero]

private lemma total_three_weight (f g h : A → Bool) :
    total (fun x y => cut f x y * cut g x y * cut h x y * weight f x y) =
      2 * triple f g h * corr g h := by
  have he (x y : A) : cut f x y * cut g x y * cut h x y * weight f x y =
      sign (g x) * sign (h x) * (sign (f y) * sign (g y) * sign (h y)) +
      sign (f x) * sign (g x) * sign (h x) * (sign (g y) * sign (h y)) := by
    unfold cut weight
    cases f x <;> cases f y <;>
      simp only [show sign false = 1 from rfl, show sign true = -1 from rfl] <;> ring
  simp only [he, total_add, total_outer, triple, corr]
  ring

/-- The triangle inequality for two cut matrices, allowing either relative sign. -/
private lemma pair_estimate (hp : ∀ x y, IsSign (P x y)) (f g : A → Bool)
    {e : ℤ} (he : IsSign e) :
    |form P f + e * form P g| ≤ (Fintype.card A : ℤ) ^ 2 + e * corr f g ^ 2 := by
  have point {p a b e : ℤ} (hp : IsSign p) (ha : IsSign a) (hb : IsSign b)
      (he : IsSign e) : |p * a + e * (p * b)| ≤ 1 + e * (a * b) := by
    rcases hp with rfl | rfl <;> rcases ha with rfl | rfl <;>
      rcases hb with rfl | rfl <;> rcases he with rfl | rfl <;> decide
  have H := total_bound fun x y => point (hp x y) (cut_sign f x y) (cut_sign g x y) he
  simpa only [total_add, total_scale, total_const, one_mul, total_pair, form] using H

/-- Two large forms must have the same sign at this size. -/
private lemma same_sign (hp : ∀ x y, IsSign (P x y))
    (hq : (Fintype.card A : ℤ) = 2 * M + 2) (hm : 8 ≤ M)
    (lf : 4 * M ^ 2 ≤ form P f) (lg : 4 * M ^ 2 ≤ |form P g|) :
    4 * M ^ 2 ≤ form P g := by
  rcases le_abs.mp lg with h | h
  · exact h
  have le := (le_abs_self _).trans (pair_estimate hp f g (e := -1) (Or.inr rfl))
  rw [hq] at le
  nlinarith [sq_nonneg (corr f g), sq_nonneg (M - 8)]

private lemma pair_close (hp : ∀ x y, IsSign (P x y))
    (hq : (Fintype.card A : ℤ) = 2 * M + 2) (hm : 8 ≤ M)
    (hf : Balanced f) (hg : Balanced g) (hd : DistinctCuts f g)
    (lf : 4 * M ^ 2 ≤ form P f) (lg : 4 * M ^ 2 ≤ form P g) :
    |corr f g| = (Fintype.card A : ℤ) - 4 := by
  refine le_antisymm (corr_bound hf hg hd) ?_
  by_contra! h
  have le := (le_abs_self _).trans (pair_estimate hp f g (e := 1) (Or.inl rfl))
  have hs := pow_le_pow_left₀ (abs_nonneg (corr f g))
    (show |corr f g| ≤ (Fintype.card A : ℤ) - 5 by omega) 2
  rw [sq_abs, hq] at hs
  rw [hq] at le
  linarith

/-- When the first two cuts disagree across the third cut, neither error
can contribute to its internal imbalance. The last two terms account for this. -/
private lemma two_estimate (hp : ∀ x y, IsSign (P x y))
    (hf : Balanced f) (hg : Balanced g) (hh : Balanced h) :
    |2 * imbalance P h| ≤ 3 * (Fintype.card A : ℤ) ^ 2 -
      2 * form P f - 2 * form P g + corr f g ^ 2 - triple f g h ^ 2 := by
  have point {p a b : ℤ} (hp : IsSign p) (ha : IsSign a) (hb : IsSign b) (u v : Bool) :
      |2 * (p * (sign u + sign v)) - a * (sign u + sign v) - b * (sign u + sign v)| ≤
        3 - 2 * (p * a) - 2 * (p * b) + a * b + sign u * sign v -
          a * b * (sign u * sign v) := by
    rcases hp with rfl | rfl <;> rcases ha with rfl | rfl <;>
      rcases hb with rfl | rfl <;> cases u <;> cases v <;> decide
  have H := total_bound fun x y =>
    point (hp x y) (cut_sign f x y) (cut_sign g x y) (h x) (h y)
  simp only [← weight.eq_def, ← cut.eq_def, total_sub, total_add, total_scale,
    total_const, total_weight hf, total_weight hg, total_pair, total_three,
    total_cut hh, sub_zero, add_zero] at H
  exact H

/-- Twice the majority of three signs is `a+b+c-abc`. Its error is controlled
by the three individual errors less half the pairwise distances. -/
private lemma three_estimate (hp : ∀ x y, IsSign (P x y))
    (hf : Balanced f) (hg : Balanced g) (hh : Balanced h) (hz : imbalance P f = 0) :
    |2 * triple f g h * corr g h| ≤
      2 * (3 * (Fintype.card A : ℤ) ^ 2 - 2 * form P f - 2 * form P g -
        2 * form P h + corr f g ^ 2 + corr f h ^ 2 + corr g h ^ 2) := by
  have point {p a b c : ℤ} (hp : IsSign p) (ha : IsSign a) (hb : IsSign b)
      (hc : IsSign c) (u v : Bool) :
      |2 * (p * (sign u + sign v)) - a * (sign u + sign v) - b * (sign u + sign v) -
        c * (sign u + sign v) + a * b * c * (sign u + sign v)| ≤
        2 * (3 - 2 * (p * a) - 2 * (p * b) - 2 * (p * c) + a * b + a * c + b * c) := by
    rcases hp with rfl | rfl <;> rcases ha with rfl | rfl <;>
      rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> cases u <;> cases v <;> decide
  have H := total_bound fun x y =>
    point (hp x y) (cut_sign f x y) (cut_sign g x y) (cut_sign h x y) (f x) (f y)
  unfold imbalance at hz
  simp only [← weight.eq_def, total_sub, total_add, total_scale, total_const,
    total_weight hf, total_weight hg, total_weight hh, total_pair, total_three_weight,
    hz, mul_zero, sub_zero, zero_add] at H
  exact H

/-- Two strong balanced cuts leave too little room for a third cut with
a nonzero top-order diagonal difference, even at `M = 8`. -/
private lemma small_imbalance (hp : ∀ x y, IsSign (P x y))
    (hq : (Fintype.card A : ℤ) = 2 * M + 2) (hm : 8 ≤ M)
    (hf : Balanced f) (hg : Balanced g) (hh : Balanced h)
    (lf : 4 * M ^ 2 ≤ form P f) (lg : 4 * M ^ 2 ≤ form P g)
    (hfg : |corr f g| = (Fintype.card A : ℤ) - 4) :
    |imbalance P h| < 2 * M ^ 2 := by
  have H := two_estimate hp hf hg hh
  rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2), ← sq_abs (corr f g), hfg, hq] at H
  nlinarith [sq_nonneg (triple f g h), sq_nonneg (M - 8)]

/-- The right side in `three_estimate` is at most 48, whereas the left
side is at least `8 * (q - 4)`. -/
private lemma no_three (hp : ∀ x y, IsSign (P x y))
    (hq : (Fintype.card A : ℤ) = 2 * M + 2) (hm : 8 ≤ M)
    (hf : Balanced f) (hg : Balanced g) (hh : Balanced h)
    (dfg : DistinctCuts f g) (dfh : DistinctCuts f h) (dgh : DistinctCuts g h)
    (lf : 4 * M ^ 2 ≤ form P f) (lg : 4 * M ^ 2 ≤ form P g)
    (lh : 4 * M ^ 2 ≤ form P h) (hz : imbalance P f = 0) : False := by
  have hfg := pair_close hp hq hm hf hg dfg lf lg
  have hfh := pair_close hp hq hm hf hh dfh lf lh
  have hgh := pair_close hp hq hm hg hh dgh lg lh
  have ht := triple_bound hf hg hh hq hm hfg hfh hgh
  have H := three_estimate hp hf hg hh hz
  rw [abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2),
    ← sq_abs (corr f g), ← sq_abs (corr f h), ← sq_abs (corr g h), hfg, hfh, hgh, hq] at H
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 2 * M + 2 - 4 by omega)]

/-! ## Polynomial consequences of top even order -/

variable {base : ℤ[X]} {d : Fin s} {o : OddOrder s}

private def parityMatrix (s : ℕ) (W : A → A → ℤ) (x y : A) : ℤ :=
  (-1) ^ ((s : ℤ) + W x y).toNat

private lemma sum_cells (s : ℕ) (W : A → A → ℤ) (f : A → Bool) :
    counts s W f false false + counts s W f false true +
      counts s W f true false + counts s W f true true = globalCounts s W := by
  simp only [counts, globalCounts, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  cases f x <;> cases f y <;> simp

private lemma degree_diag (hb : ∀ x y, |W x y| ≤ s) (f : A → Bool) (a : Bool) :
    (counts s W f a a).natDegree ≤ 2 * s := by
  refine natDegree_sum_le_of_forall_le _ _ fun x _ =>
    natDegree_sum_le_of_forall_le _ _ fun y _ => ?_
  split
  · rw [level, natDegree_X_pow]
    have := (abs_le.mp (hb x y)).2
    omega
  · simp

private lemma degree_base (hb : ∀ x y, |W x y| ≤ s) (hb₀ : globalCounts s W = 4 * base) :
    base.natDegree ≤ 2 * s := by
  have H : (globalCounts s W).natDegree ≤ 2 * s := by
    refine natDegree_sum_le_of_forall_le _ _ fun x _ =>
      natDegree_sum_le_of_forall_le _ _ fun y _ => ?_
    rw [level, natDegree_X_pow]
    have := (abs_le.mp (hb x y)).2
    omega
  rw [hb₀, show (4 : ℤ[X]) = C 4 by simp, natDegree_C_mul (by decide : (4 : ℤ) ≠ 0)] at H
  exact H

/-- At top order the quotient is the integral leading coefficient. -/
private lemma top_gap {p r : ℤ[X]} (hp : p.natDegree ≤ 2 * s) (hr : r.natDegree ≤ 2 * s)
    (hd : (X - 1) ^ (2 * s) ∣ p - r) (hne : p ≠ r) :
    ((2 : ℤ) ^ s) ^ 2 ≤ |p.eval (-1) - r.eval (-1)| := by
  have he : p - r = C (p - r).leadingCoeff * (X - 1) ^ (2 * s) := by
    refine eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le ?_ hd ?_
    · rw [← C_1]
      exact (monic_X_sub_C _).pow _
    · rw [natDegree_pow, ← C_1, natDegree_X_sub_C, mul_one]
      exact (natDegree_sub_le _ _).trans (max_le hp hr)
  rw [← eval_sub, he, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one,
    abs_mul, abs_pow, show |(-1 : ℤ) - 1| = 2 by decide, mul_comm 2 s, pow_mul]
  exact le_mul_of_one_le_left (sq_nonneg _)
    (Int.one_le_abs (leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr hne)))

private lemma top_diagonals (hd : d.val + 1 = s) (hb₀ : globalCounts s W = 4 * base)
    (ho : HasOrders (counts s W f) base (some d) o) :
    (∀ a, (X - 1) ^ (2 * s) ∣ counts s W f a a - base) ∧
      ¬(counts s W f false false = base ∧ counts s W f true true = base) := by
  obtain ⟨R, hR, a, b, hn⟩ := ho.1
  simp only [hd] at hR
  constructor
  · intro c
    apply Bridge.half_dvd
    exact ⟨R c c, by rw [← hR]; ring⟩
  · rintro ⟨hf, ht⟩
    have H := (sum_cells s W f).trans hb₀
    rw [hf, ht] at H
    have hz : (X - 1) ^ (2 * s) * R a b = 0 := by
      rw [← hR]
      cases a <;> cases b <;> first | simp only [hf, ht]; ring1 | linear_combination H
    have hnz : (X - 1 : ℤ[X]) ^ (2 * s) ≠ 0 :=
      pow_ne_zero _ (by rw [← C_1]; exact X_sub_C_ne_zero _)
    exact hn (by rw [(mul_eq_zero.mp hz).resolve_left hnz, eval_zero])

private lemma eval_form (hb₀ : globalCounts s W = 4 * base)
    (he : counts s W f false false = counts s W f true true) :
    form (parityMatrix s W) f =
      4 * ((counts s W f false false).eval (-1) - base.eval (-1)) := by
  have H : form (parityMatrix s W) f =
      (counts s W f false false).eval (-1) - (counts s W f false true).eval (-1) -
      (counts s W f true false).eval (-1) + (counts s W f true true).eval (-1) := by
    simp only [form, total, counts, eval_finsetSum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold cut
    cases f x <;> cases f y <;> simp [sign, level, parityMatrix]
  have sum := congrArg (eval (-1 : ℤ)) ((sum_cells s W f).trans hb₀)
  simp only [eval_add, eval_mul, eval_ofNat, he] at sum H ⊢
  omega

private lemma eval_imbalance (s : ℕ) (W : A → A → ℤ) (f : A → Bool) :
    imbalance (parityMatrix s W) f = 2 *
      ((counts s W f false false).eval (-1) - (counts s W f true true).eval (-1)) := by
  simp only [imbalance, total, counts, eval_finsetSum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold weight
  cases f x <;> cases f y <;> simp [sign, level, parityMatrix] <;> ring

private lemma large_form (hd : d.val + 1 = s) (hb : ∀ x y, |W x y| ≤ s)
    (hb₀ : globalCounts s W = 4 * base)
    (ho : HasOrders (counts s W f) base (some d) o)
    (he : counts s W f false false = counts s W f true true) :
    4 * ((2 : ℤ) ^ s) ^ 2 ≤ |form (parityMatrix s W) f| := by
  obtain ⟨hdiv, hn⟩ := top_diagonals hd hb₀ ho
  have hne : counts s W f false false ≠ base := fun h => hn ⟨h, he.symm.trans h⟩
  rw [eval_form hb₀ he, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 4)]
  exact mul_le_mul_of_nonneg_left
    (top_gap (degree_diag hb f false) (degree_base hb hb₀) (hdiv false) hne) (by decide)

private lemma top_alternative (hd : d.val + 1 = s) (hb : ∀ x y, |W x y| ≤ s)
    (hb₀ : globalCounts s W = 4 * base)
    (ho : HasOrders (counts s W h) base (some d) o) :
    4 * ((2 : ℤ) ^ s) ^ 2 ≤ |form (parityMatrix s W) h| ∨
    2 * ((2 : ℤ) ^ s) ^ 2 ≤ |imbalance (parityMatrix s W) h| := by
  by_cases he : counts s W h false false = counts s W h true true
  · exact Or.inl (large_form hd hb hb₀ ho he)
  right
  have hdiv := (top_diagonals hd hb₀ ho).1
  have hsub := dvd_sub (hdiv false) (hdiv true)
  rw [sub_sub_sub_cancel_right] at hsub
  rw [eval_imbalance, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
  exact mul_le_mul_of_nonneg_left
    (top_gap (degree_diag hb h false) (degree_diag hb h true) hsub he) (by decide)

/-! ## Odd order distinguishes unordered cuts -/

private noncomputable def mixed (s : ℕ) (W : A → A → ℤ) (f : A → Bool) :=
  counts s W f false true - counts s W f true false

private lemma mixed_flip (s : ℕ) (W : A → A → ℤ) (f : A → Bool) :
    mixed s W (fun x => !(f x)) = -mixed s W f := by
  simp [mixed, counts]

private lemma distinct_of_mixed {p : ℤ[X]} (hd : p ∣ mixed s W f)
    (hn : ¬p ∣ mixed s W g) : DistinctCuts f g := by
  constructor
  · rintro rfl
    exact hn hd
  · intro he
    rw [he, mixed_flip, dvd_neg] at hd
    exact hn hd

private lemma odd_separates {i : OddIndex s} {e : EvenOrder s}
    (ho : HasOrders (counts s W g) base e (some i)) :
    ¬(X - 1) ^ (orderO i + 1) ∣ mixed s W g := by
  obtain ⟨R, hR, hn⟩ := ho.2
  rintro ⟨T, ht⟩
  rw [mixed, hR, pow_succ, mul_assoc] at ht
  have hnz : (X - 1 : ℤ[X]) ^ orderO i ≠ 0 :=
    pow_ne_zero _ (by rw [← C_1]; exact X_sub_C_ne_zero _)
  apply hn
  rw [mul_left_cancel₀ hnz ht]
  simp

private lemma none_distinct {i : OddIndex s} {e : EvenOrder s}
    (hf : HasOrders (counts s W f) base e none)
    (hg : HasOrders (counts s W g) base e (some i)) : DistinctCuts f g := by
  apply distinct_of_mixed _ (odd_separates hg)
  have he : counts s W f false true = counts s W f true false := hf.2
  rw [mixed, he, sub_self]
  exact dvd_zero _

private lemma odd_distinct {i j : OddIndex s} {e : EvenOrder s}
    (hij : orderO j < orderO i)
    (hg : HasOrders (counts s W g) base e (some i))
    (hh : HasOrders (counts s W h) base e (some j)) : DistinctCuts g h := by
  obtain ⟨R, hR, _⟩ := hg.2
  exact distinct_of_mixed ((pow_dvd_pow _ hij).trans ⟨R, hR⟩) (odd_separates hh)

/-! ## Excluding the first possible even size -/

private lemma obstruction (hp : ∀ x y, IsSign (P x y))
    (hq : (Fintype.card A : ℤ) = 2 * M + 2) (hm : 8 ≤ M)
    (hf : Balanced f) (hg : Balanced g) (hh : Balanced h)
    (dfg : DistinctCuts f g) (dfh : DistinctCuts f h) (dgh : DistinctCuts g h)
    (lf : 4 * M ^ 2 ≤ |form P f|) (lg : 4 * M ^ 2 ≤ |form P g|)
    (lh : 4 * M ^ 2 ≤ |form P h| ∨ 2 * M ^ 2 ≤ |imbalance P h|)
    (hz : imbalance P f = 0) : False := by
  -- A single global sign change suffices for all three cuts.
  have impossible (Q : A → A → ℤ) (hs : ∀ x y, IsSign (Q x y))
      (af : 4 * M ^ 2 ≤ form Q f) (ag : 4 * M ^ 2 ≤ |form Q g|)
      (ah : 4 * M ^ 2 ≤ |form Q h| ∨ 2 * M ^ 2 ≤ |imbalance Q h|)
      (az : imbalance Q f = 0) : False := by
    have bg := same_sign hs hq hm af ag
    have hc := pair_close hs hq hm hf hg dfg af bg
    have bh := ah.resolve_right (not_le.mpr (small_imbalance hs hq hm hf hg hh af bg hc))
    exact no_three hs hq hm hf hg hh dfg dfh dgh af bg (same_sign hs hq hm af bh) az
  rcases le_abs.mp lf with lf | lf
  · exact impossible P hp lf lg lh hz
  refine impossible (fun x y => -P x y) ?_ ?_ ?_ ?_ ?_
  · intro x y
    rcases hp x y with he | he <;> simp [IsSign, he]
  · simpa only [form, total, neg_mul, sum_neg_distrib] using lf
  · simpa only [form, total, neg_mul, sum_neg_distrib, abs_neg] using lg
  · simpa only [form, imbalance, total, neg_mul, sum_neg_distrib, abs_neg] using lh
  · simpa only [imbalance, total, neg_mul, sum_neg_distrib, neg_eq_zero] using hz

/-- Direct matrix lower bound for the two designated equal diagonals. -/
theorem card_ge_two_pow_plus_four (hs : 3 ≤ s)
    (hW : SimultaneousTopEqDiag s (by omega) W) :
    2 * 2 ^ s + 4 ≤ Fintype.card A := by
  have lower := (Bridge.bridge hs (Bridge.transport (Fintype.equivFin A).symm
    (topEq_imp_simultaneous (by omega) hW))).1
  rw [pow_succ] at lower
  obtain ⟨_, _, hb, base, hb₀, hall⟩ := hW
  let d : Fin s := ⟨s - 1, by omega⟩
  let i : OddIndex s := ⟨s - 2, by omega⟩
  let j : OddIndex s := ⟨s - 3, by omega⟩
  have hd : d.val + 1 = s := by
    simp only [d]
    omega
  have hij : orderO j < orderO i := by
    simp only [orderO, i, j]
    omega
  obtain ⟨f, bf, ordersF, ef⟩ := hall (some d) none
  obtain ⟨g, bg, ordersG, eg⟩ := hall (some d) (some i)
  obtain ⟨h, bh, ordersH, _⟩ := hall (some d) (some j)
  have heven := card_filter_add_card_filter_not (s := univ) (fun x => f x = true)
  simp only [Bool.not_eq_true, card_univ, bf] at heven
  by_contra! hsmall
  have hq : (Fintype.card A : ℤ) = 2 * (2 : ℤ) ^ s + 2 := by
    exact_mod_cast (show Fintype.card A = 2 * 2 ^ s + 2 by omega)
  have hm : 8 ≤ (2 : ℤ) ^ s := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hs
  have he := ef ⟨rfl, Or.inl rfl⟩
  have he' := eg ⟨rfl, Or.inr rfl⟩
  have hz : imbalance (parityMatrix s W) f = 0 := by
    rw [eval_imbalance, he, sub_self, mul_zero]
  exact obstruction (fun x y => neg_one_pow_eq_or ℤ _) hq hm
    (balanced_of_card bf) (balanced_of_card bg) (balanced_of_card bh)
    (none_distinct ordersF ordersG) (none_distinct ordersF ordersH) (odd_distinct hij ordersG ordersH)
    (large_form hd hb hb₀ ordersF he) (large_form hd hb hb₀ ordersG he')
    (top_alternative hd hb hb₀ ordersH) hz

/-! ## The minima -/

/-- The general asymptotic witness has equal diagonals for every profile. -/
private lemma top_nonempty (hs : 3 ≤ s) : (feasibleTopEq s (by omega)).Nonempty := by
  refine ⟨q_asymp s, Alphabet s, inferInstance, W_asymp s, alphabet_card s,
    W_asymp_skew, W_asymp_row_sum hs, W_asymp_bound, B s, H_div_four hs, ?_⟩
  intro e o
  refine ⟨selector e o, ?_, selector_orders e o hs, fun _ => ?_⟩
  · rw [alphabet_card]
    exact selector_balanced e o
  · change cell e o false false = cell e o true true
    rw [histogram _ _ hs, histogram _ _ hs]
    simp [S, sign]

/-- At every order at least three, equal diagonals cost at least four
letters above the power-of-two baseline. -/
theorem q_s_eq_ge_two_pow_plus_four (hs : 3 ≤ s) :
    2 * 2 ^ s + 4 ≤ q_s_eq s (by omega) := by
  have hmin : q_s_eq s (by omega) ∈ feasibleTopEq s (by omega) :=
    Nat.sInf_mem (top_nonempty hs)
  obtain ⟨A, inst, W, hcard, hW⟩ := hmin
  rw [← hcard]
  exact card_ge_two_pow_plus_four hs hW

theorem exact_three_eq : q_s_eq 3 (by decide) = 20 :=
  Nat.le_antisymm q_s_eq_three_le_20 (q_s_eq_ge_two_pow_plus_four (s := 3) (by decide))

theorem exact_three_all_eq : q_s_all_eq 3 = 20 := by
  have hne : (feasibleAllEq 3).Nonempty :=
    ⟨20, W20.A, inferInstance, W20.W, Fintype.card_fin _, W20.simultaneous20_all_eq⟩
  exact Nat.le_antisymm q_s_all_eq_three_le_20
    (exact_three_eq.ge.trans (q_s_eq_le_q_s_all_eq (by decide) hne))

theorem strict_separation_three : q_s 3 < q_s_eq 3 (by decide) := by
  rw [Eighteen.exact_three, exact_three_eq]
  decide

#print axioms card_ge_two_pow_plus_four
#print axioms q_s_eq_ge_two_pow_plus_four
#print axioms exact_three_eq
#print axioms exact_three_all_eq
#print axioms strict_separation_three

end DetectionOrders.EqualDiagonalLower
