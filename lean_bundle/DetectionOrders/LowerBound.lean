import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.Basic

/-! Bounds on the alphabet size from Section 3 of the paper.

The profiles below are polynomial conditions. Only the two-letter obstruction
requires the zero row sums of the interaction.
-/

noncomputable section

namespace DetectionOrders.LowerBound

open Finset
open Polynomial hiding C

variable {q s : ℕ} {W : Fin q → Fin q → ℤ} {B : ℤ[X]} {f g : Fin q → Bool}

/-- The assumptions on the common interaction used for the alphabet bounds. -/
structure Admissible (W : Fin q → Fin q → ℤ) (s : ℕ) : Prop where
  range_ge : 2 ≤ s
  even : Even q
  skew : ∀ i j, W i j = -W j i
  bound : ∀ i j, |W i j| ≤ (s : ℤ)

/-- Each of the two fibers has half of the letters. -/
def Balanced (f : Fin q → Bool) : Prop :=
  ∀ a : Bool, (univ.filter fun i => f i = a).card = q / 2

/-- Global level histogram, shifted so that all exponents are nonnegative. -/
def H (W : Fin q → Fin q → ℤ) (s : ℕ) : ℤ[X] :=
  ∑ i, ∑ j, X ^ ((s : ℤ) + W i j).toNat

/-- Histogram of one ordered cell of a shared binary selector. -/
def C (W : Fin q → Fin q → ℤ) (s : ℕ) (f : Fin q → Bool) (a b : Bool) : ℤ[X] :=
  ∑ i, ∑ j, if f i = a ∧ f j = b then X ^ ((s : ℤ) + W i j).toNat else 0

/-- The completely blind profile. -/
structure Blind (W : Fin q → Fin q → ℤ) (s : ℕ) (f : Fin q → Bool) : Prop where
  balanced : Balanced f
  cells : ∀ a b, 4 * C W s f a b = H W s

/-- The profile with even order `2*s` and no odd discrepancy. -/
structure EvenProfile (W : Fin q → Fin q → ℤ) (s : ℕ) (B : ℤ[X])
    (f : Fin q → Bool) : Prop where
  balanced : Balanced f
  symmetric : C W s f true false = C W s f false true
  divisible : ∀ a b, (X - 1) ^ (2 * s) ∣ C W s f a b - B
  visible : ∃ a b, C W s f a b ≠ B

/-- Only the diagonal even order and mixed-cell asymmetry are needed here. -/
structure OddProfile (W : Fin q → Fin q → ℤ) (s : ℕ) (B : ℤ[X])
    (g : Fin q → Bool) : Prop where
  balanced : Balanced g
  asymmetric : C W s g true false ≠ C W s g false true
  divisible : ∀ a, (X - 1) ^ (2 * s) ∣ C W s g a a - B
  visible : ∃ a, C W s g a a ≠ B

/-- The common baseline is an integer polynomial because it is a blind cell. -/
theorem blind_forces_div4 (hf : Blind W s f) : ∃ B : ℤ[X], H W s = 4 * B :=
  ⟨C W s f true true, (hf.cells true true).symm⟩

private lemma cells_sum (W : Fin q → Fin q → ℤ) (s : ℕ) (f : Fin q → Bool) :
    C W s f false false + C W s f false true +
    C W s f true false + C W s f true true = H W s := by
  simp only [C, H, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  cases f i <;> cases f j <;> simp

private lemma baseline_mass (hB : H W s = 4 * B) :
    (q : ℤ) ^ 2 = 4 * B.eval 1 := by
  have h := congrArg (eval (1 : ℤ)) hB
  simpa [H, eval_finsetSum, eval_ofNat, sq] using h

private lemma level_degree (hW : Admissible W s) (i j : Fin q) :
    (X ^ ((s : ℤ) + W i j).toNat : ℤ[X]).natDegree ≤ 2 * s := by
  rw [natDegree_X_pow]
  have := (abs_le.mp (hW.bound i j)).2
  omega

private lemma degree_baseline (hW : Admissible W s) (hB : H W s = 4 * B) :
    B.natDegree ≤ 2 * s := by
  have h : (H W s).natDegree ≤ 2 * s :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      natDegree_sum_le_of_forall_le _ _ fun j _ => level_degree hW i j
  rw [hB, show (4 : ℤ[X]) = Polynomial.C 4 by simp, natDegree_C_mul (by decide : (4 : ℤ) ≠ 0)] at h
  exact h

private lemma degree_cell (hW : Admissible W s) (f : Fin q → Bool) (a b : Bool) :
    (C W s f a b).natDegree ≤ 2 * s := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  split
  · exact level_degree hW i j
  · simp

private lemma term_nonneg {p : Prop} [Decidable p] {m n : ℕ} :
    0 ≤ (if p then X ^ m else (0 : ℤ[X])).coeff n := by
  split <;> simp [coeff_X_pow]
  split <;> decide

private lemma coeff_nonneg (W : Fin q → Fin q → ℤ) (s : ℕ) (f : Fin q → Bool)
    (a b : Bool) (n : ℕ) : 0 ≤ (C W s f a b).coeff n := by
  simp only [C, finsetSum_coeff]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => term_nonneg

private lemma entry_pos (W : Fin q → Fin q → ℤ) (s : ℕ) (f : Fin q → Bool)
    (i j : Fin q) : 0 < (C W s f (f i) (f j)).coeff ((s : ℤ) + W i j).toNat := by
  simp only [C, finsetSum_coeff]
  exact sum_pos' (fun _ _ => sum_nonneg fun _ _ => term_nonneg)
    ⟨i, mem_univ _, sum_pos' (fun _ _ => term_nonneg) ⟨j, mem_univ _, by simp⟩⟩

/-! ### The integer multiples of the top-order discrepancy -/

private def k (W : Fin q → Fin q → ℤ) (s : ℕ) (B : ℤ[X]) (f : Fin q → Bool)
    (a b : Bool) : ℤ :=
  (C W s f a b - B).leadingCoeff

variable {a b : Bool}

private lemma discrepancy (hW : Admissible W s) (hB : H W s = 4 * B)
    (hd : (X - 1) ^ (2 * s) ∣ C W s f a b - B) :
    C W s f a b - B = Polynomial.C (k W s B f a b) * (X - 1) ^ (2 * s) := by
  apply eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le _ hd
  · rw [natDegree_pow, ← Polynomial.C_1, natDegree_X_sub_C, mul_one]
    exact (natDegree_sub_le _ _).trans
      (max_le (degree_cell hW f a b) (degree_baseline hW hB))
  · rw [← Polynomial.C_1]
    exact (monic_X_sub_C _).pow _

private lemma k_ne_zero (h : C W s f a b ≠ B) : k W s B f a b ≠ 0 :=
  leadingCoeff_ne_zero.mpr (sub_ne_zero.mpr h)

private lemma cell_coeff (hW : Admissible W s) (hB : H W s = 4 * B)
    (hd : (X - 1) ^ (2 * s) ∣ C W s f a b - B) (j : ℕ) :
    (C W s f a b).coeff j = B.coeff j +
      k W s B f a b * ((-1 : ℤ) ^ (2 * s - j) * (2 * s).choose j) := by
  have h := congrArg (fun p : ℤ[X] => p.coeff j) (discrepancy hW hB hd)
  rw [coeff_sub, coeff_C_mul, sub_eq_add_neg X, ← Polynomial.C_1, ← Polynomial.C_neg,
    coeff_X_add_C_pow] at h
  exact sub_eq_iff_eq_add'.mp h

private lemma k_sum (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) :
    k W s B f false false + k W s B f false true +
    k W s B f true false + k W s B f true true = 0 := by
  have h := congrArg (fun p : ℤ[X] => p.coeff (2 * s)) ((cells_sum W s f).trans hB)
  have hc (a b : Bool) := cell_coeff hW hB (hf.divisible a b) (2 * s)
  simp only [coeff_add, hc, tsub_self, pow_zero, Nat.choose_self, Nat.cast_one,
    mul_one, show (4 : ℤ[X]) = Polynomial.C 4 by simp, coeff_C_mul] at h
  omega

private lemma k_signs (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) :
    (∃ a b, k W s B f a b < 0) ∧ (∃ a b, 0 < k W s B f a b) := by
  have hs := k_sum hW hB hf
  obtain ⟨a, b, hab⟩ := hf.visible
  have hn := k_ne_zero hab
  simp only [Bool.exists_bool]
  cases a <;> cases b <;> omega

private lemma coeff_bound (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) (j : ℕ) :
    ((1 + X : ℤ[X]) ^ (2 * s)).coeff j ≤ B.coeff j := by
  rw [coeff_one_add_X_pow]
  obtain ⟨⟨a, b, hn⟩, ⟨c, d, hp⟩⟩ := k_signs hW hB hf
  have h (u v : Bool) := coeff_nonneg W s f u v j
  have hj : (0 : ℤ) ≤ (2 * s).choose j := Int.natCast_nonneg _
  rcases neg_one_pow_eq_or ℤ (2 * s - j) with he | ho
  · specialize h a b
    rw [cell_coeff hW hB (hf.divisible a b), he, one_mul] at h
    have hm := mul_le_mul_of_nonneg_right (show k W s B f a b ≤ -1 by omega) hj
    rw [neg_one_mul] at hm
    omega
  · specialize h c d
    rw [cell_coeff hW hB (hf.divisible c d), ho, neg_one_mul, mul_neg] at h
    have hm := mul_le_mul_of_nonneg_right (show 1 ≤ k W s B f c d by omega) hj
    rw [one_mul] at hm
    omega

private lemma threshold_sq (s : ℕ) :
    ((2 : ℤ) ^ (s + 1)) ^ 2 = 4 * 2 ^ (2 * s) := by
  rw [pow_succ (2 : ℤ) s, mul_pow, mul_comm 2 s, pow_mul]
  ring

/-- A nonzero polynomial with nonnegative coefficients has positive mass at one. -/
private lemma eval_pos {p : ℤ[X]} (h : ∀ j, 0 ≤ p.coeff j) (hn : p ≠ 0) :
    0 < p.eval 1 := by
  simp only [eval_eq_sum, Polynomial.sum, one_pow, mul_one]
  exact sum_pos (fun j hj => lt_of_le_of_ne' (h j) (mem_support_iff.mp hj))
    (support_nonempty.mpr hn)

private lemma mass_bound (hB : H W s = 4 * B)
    (hc : ∀ j, ((1 + X : ℤ[X]) ^ (2 * s)).coeff j ≤ B.coeff j) :
    2 ^ (s + 1) ≤ q ∧ (q = 2 ^ (s + 1) → B = (1 + X) ^ (2 * s)) := by
  have hm := baseline_mass hB
  have ht := threshold_sq s
  have he : ((1 + X : ℤ[X]) ^ (2 * s)).eval 1 = 2 ^ (2 * s) := by
    rw [eval_pow, eval_add, eval_one, eval_X, one_add_one_eq_two]
  have hpos (hne : B ≠ (1 + X) ^ (2 * s)) : (2 : ℤ) ^ (2 * s) < B.eval 1 := by
    have h := eval_pos (p := B - (1 + X) ^ (2 * s))
      (fun j => by rw [coeff_sub]; exact sub_nonneg.mpr (hc j)) (sub_ne_zero.mpr hne)
    rwa [eval_sub, he, sub_pos] at h
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have hle : (2 : ℤ) ^ (2 * s) ≤ B.eval 1 := by
      by_cases h : B = (1 + X) ^ (2 * s)
      · rw [h, he]
      · exact (hpos h).le
    exact_mod_cast (show ((2 : ℤ) ^ (s + 1)) ^ 2 ≤ (q : ℤ) ^ 2 by omega)
  · intro hq
    rw [hq, Nat.cast_pow, Nat.cast_ofNat] at hm
    by_contra hne
    have := hpos hne
    omega

/-- The two profiles force the binomial coefficient bound and the first size bound. -/
theorem lower_bound_weak (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) :
    (∀ j : ℕ, ((1 + X : ℤ[X]) ^ (2 * s)).coeff j ≤ B.coeff j) ∧ 2 ^ (s + 1) ≤ q :=
  ⟨coeff_bound hW hB hf, (mass_bound hB (coeff_bound hW hB hf)).1⟩

/-! ### Rigidity at the binomial baseline -/

private lemma extremal_coeff (hW : Admissible W s) (hB : H W s = 4 * B)
    (he : B = (1 + X) ^ (2 * s))
    (hd : (X - 1) ^ (2 * s) ∣ C W s f a b - B) (j : ℕ) :
    (C W s f a b).coeff j =
      (1 + k W s B f a b * (-1 : ℤ) ^ (2 * s - j)) * (2 * s).choose j := by
  rw [cell_coeff hW hB hd, he, coeff_one_add_X_pow, add_mul, one_mul, mul_assoc]

/-- At the last two exponents the alternating factor has opposite signs. -/
private lemma k_bounds (hW : Admissible W s) (hB : H W s = 4 * B)
    (he : B = (1 + X) ^ (2 * s))
    (hd : (X - 1) ^ (2 * s) ∣ C W s f a b - B) :
    -1 ≤ k W s B f a b ∧ k W s B f a b ≤ 1 := by
  have hn (j : ℕ) (hj : j ≤ 2 * s) :
      0 ≤ 1 + k W s B f a b * (-1 : ℤ) ^ (2 * s - j) := by
    have h := coeff_nonneg W s f a b j
    rw [extremal_coeff hW hB he hd] at h
    exact nonneg_of_mul_nonneg_left h (by exact_mod_cast Nat.choose_pos hj)
  have hl := hn (2 * s) le_rfl
  have hu := hn (2 * s - 1) (Nat.sub_le _ _)
  have hs := hW.range_ge
  rw [tsub_self, pow_zero, mul_one] at hl
  rw [show 2 * s - (2 * s - 1) = 1 by omega, pow_one, mul_neg_one] at hu
  omega

private lemma half_nonempty (hq : 2 ≤ q) (hf : Balanced f) (a : Bool) :
    ∃ i, f i = a := by
  have h : 0 < (univ.filter fun i => f i = a).card := by rw [hf a]; omega
  obtain ⟨i, hi⟩ := card_pos.mp h
  exact ⟨i, (mem_filter.mp hi).2⟩

/-- The parity of the distance from the top level is forced on each nontrivial
cell. This is the shifted form of the entrywise parity identity from Section 3. -/
private lemma entry_parity (hW : Admissible W s) (hB : H W s = 4 * B)
    (he : B = (1 + X) ^ (2 * s)) (i j : Fin q)
    (hd : (X - 1) ^ (2 * s) ∣ C W s f (f i) (f j) - B)
    (hk : k W s B f (f i) (f j) ≠ 0) :
    (-1 : ℤ) ^ (2 * s - ((s : ℤ) + W i j).toNat) = k W s B f (f i) (f j) := by
  have hp := entry_pos W s f i j
  rw [extremal_coeff hW hB he hd] at hp
  have hn := left_ne_zero_of_mul hp.ne'
  have hb := k_bounds hW hB he hd
  rcases neg_one_pow_eq_or ℤ (2 * s - ((s : ℤ) + W i j).toNat) with h | h <;>
    rw [h] at hn ⊢ <;> simp only [mul_one, mul_neg_one] at hn <;> omega

/-- Each diagonal contains a zero score, so its central coefficient cannot vanish. -/
private lemma diagonal_k (hW : Admissible W s) (hB : H W s = 4 * B)
    (he : B = (1 + X) ^ (2 * s)) (hq : 2 ≤ q) (hf : Balanced f)
    (hd : (X - 1) ^ (2 * s) ∣ C W s f a a - B) :
    k W s B f a a = 0 ∨ k W s B f a a = (-1 : ℤ) ^ s := by
  obtain ⟨i, hi⟩ := half_nonempty hq hf a
  have hz : W i i = 0 := by have := hW.skew i i; omega
  by_cases hk : k W s B f a a = 0
  · exact Or.inl hk
  have hp := entry_parity (f := f) hW hB he i i (by rw [hi]; exact hd) (by rw [hi]; exact hk)
  rw [hi, hz, add_zero, Int.toNat_natCast, show 2 * s - s = s by omega] at hp
  exact Or.inr hp.symm

/-- The diagonal multipliers must coincide since the mixed multipliers are equal.
Visibility then rules out two zero diagonals. -/
private lemma profile_k (hW : Admissible W s) (hB : H W s = 4 * B)
    (he : B = (1 + X) ^ (2 * s)) (hq : 2 ≤ q) (hf : EvenProfile W s B f)
    (a b : Bool) :
    k W s B f a b = if a = b then (-1 : ℤ) ^ s else -((-1 : ℤ) ^ s) := by
  have h₀ := diagonal_k hW hB he hq hf.balanced (hf.divisible false false)
  have h₁ := diagonal_k hW hB he hq hf.balanced (hf.divisible true true)
  have hs := k_sum hW hB hf
  have hm : k W s B f true false = k W s B f false true := by
    unfold k
    rw [hf.symmetric]
  have hv := (k_signs hW hB hf).1
  simp only [Bool.exists_bool] at hv
  have ht := neg_one_pow_eq_or ℤ s
  cases a <;> cases b <;> simp <;> omega

private lemma same_half (hW : Admissible W s) (hB : H W s = 4 * B)
    (he : B = (1 + X) ^ (2 * s)) (hq : 2 ≤ q)
    (hf : EvenProfile W s B f) (hg : OddProfile W s B g)
    (ha : C W s g a a ≠ B) (i j : Fin q) (hi : g i = a) (hj : g j = a) :
    f i = f j := by
  have hkg := (diagonal_k hW hB he hq hg.balanced (hg.divisible a)).resolve_left
    (k_ne_zero ha)
  have eg := entry_parity (f := g) hW hB he i j
    (by rw [hi, hj]; exact hg.divisible a) (by rw [hi, hj]; exact k_ne_zero ha)
  rw [hi, hj, hkg] at eg
  have hkf := profile_k hW hB he hq hf (f i) (f j)
  by_contra hne
  rw [ite_eq_right hne] at hkf
  have ef := entry_parity hW hB he i j (hf.divisible (f i) (f j))
    (by rw [hkf]; simp)
  rw [eg, hkf] at ef
  have := neg_one_pow_eq_or ℤ s
  omega

/-- Containment of two equally sized fibers is equality, which determines a
binary selector up to a global exchange of labels. -/
private lemma balanced_dichotomy (hq : 2 ≤ q) (hf : Balanced f) (hg : Balanced g)
    (a : Bool) (hc : ∀ i j, g i = a → g j = a → f i = f j) :
    g = f ∨ g = fun i => !(f i) := by
  obtain ⟨i, hi⟩ := half_nonempty hq hg a
  have hsub : (univ.filter fun j => g j = a) ⊆ (univ.filter fun j => f j = f i) := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, hc j i (mem_filter.mp hj).2 hi⟩
  have heq := eq_of_subset_of_card_le hsub (by rw [hf, hg])
  have he (j : Fin q) : g j = a ↔ f j = f i := by
    simpa using (show j ∈ (univ.filter fun j => g j = a) ↔
      j ∈ (univ.filter fun j => f j = f i) by rw [heq])
  by_cases h : a = f i
  · left
    funext j
    specialize he j
    rw [h] at he
    revert he
    cases g j <;> cases f j <;> cases f i <;> decide
  · right
    funext j
    specialize he j
    revert h he
    cases g j <;> cases f j <;> cases f i <;> cases a <;> decide

private lemma binomial_impossible (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) (hg : OddProfile W s B g) (hq : 2 ≤ q)
    (he : B = (1 + X) ^ (2 * s)) : False := by
  obtain ⟨a, ha⟩ := hg.visible
  have hc := same_half hW hB he hq hf hg ha
  apply hg.asymmetric
  rcases balanced_dichotomy hq hf.balanced hg.balanced a hc with h | h
  · rw [h, hf.symmetric]
  · rw [h]
    simpa [C] using hf.symmetric.symm

/-- Odd visibility for a third balanced map excludes equality, and `q` is even. -/
theorem strict_lower_bound (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) (hg : OddProfile W s B g) :
    2 ^ (s + 1) + 2 ≤ q := by
  obtain ⟨hle, he⟩ := mass_bound hB (coeff_bound hW hB hf)
  have hq : 2 ≤ q := by
    have := Nat.two_pow_pos s
    rw [pow_succ] at hle
    omega
  have hn : q ≠ 2 ^ (s + 1) := fun h => binomial_impossible hW hB hf hg hq (he h)
  have := Nat.even_iff.mp hW.even
  rw [pow_succ] at hn hle ⊢
  omega

/-! ### An exact monomial forces divisibility of the alphabet size -/

/-- The constant coefficient determines the proportionality factor over the integers. -/
private lemma integral_scale {c : ℝ} {m : ℤ} (hc : c ≠ 0)
    (h : Polynomial.C c * B.map (Int.castRingHom ℝ) =
      Polynomial.C (m : ℝ) * (X + 1) ^ (2 * s)) :
    B = Polynomial.C (B.coeff 0) * (1 + X) ^ (2 * s) := by
  have hj (j : ℕ) : c * (B.coeff j : ℝ) = (m : ℝ) * (2 * s).choose j := by
    have e := congrArg (fun p : ℝ[X] => p.coeff j) h
    rw [coeff_C_mul, coeff_map, coeff_C_mul, coeff_X_add_one_pow] at e
    exact e
  have h₀ := hj 0
  rw [Nat.choose_zero_right, Nat.cast_one, mul_one] at h₀
  ext j
  rw [coeff_C_mul, coeff_one_add_X_pow]
  apply Int.cast_injective (α := ℝ)
  apply mul_left_cancel₀ hc
  rw [hj, Int.cast_mul, Int.cast_natCast, ← mul_assoc, h₀]

private lemma threshold_dvd (hB : H W s = 4 * B)
    (he : B = Polynomial.C (B.coeff 0) * (1 + X) ^ (2 * s)) :
    2 ^ (s + 1) ∣ q := by
  have hm := baseline_mass hB
  rw [he, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X, one_add_one_eq_two] at hm
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)]
  refine ⟨B.coeff 0, ?_⟩
  rw [hm, threshold_sq]
  ring

/-- An exact nonzero monomial discrepancy in a single cell costs at least
`4 * 2^s` letters. The scalar in the identity is allowed to be real. -/
theorem monomial_rigidity (hW : Admissible W s) (hB : H W s = 4 * B)
    (hf : EvenProfile W s B f) (hg : OddProfile W s B g)
    {c : ℝ} (hc : c ≠ 0)
    (hmono : ((X + 1 : ℝ[X]) ^ (2 * s)) *
        (4 * (C W s f a b).map (Int.castRingHom ℝ) - (H W s).map (Int.castRingHom ℝ)) =
      Polynomial.C c * (X - 1) ^ (2 * s) * (H W s).map (Int.castRingHom ℝ)) :
    4 * 2 ^ s ≤ q := by
  have hd := congrArg (fun p : ℤ[X] => p.map (Int.castRingHom ℝ))
    (discrepancy hW hB (hf.divisible a b))
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_sub, map_X, Polynomial.map_one] at hd
  rw [hB, Polynomial.map_mul, Polynomial.map_ofNat, ← mul_sub, hd] at hmono
  have hn : (4 : ℝ[X]) * (X - 1) ^ (2 * s) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    rw [← Polynomial.C_1]
    exact pow_ne_zero _ (X_sub_C_ne_zero _)
  have he : Polynomial.C c * B.map (Int.castRingHom ℝ) =
      Polynomial.C (k W s B f a b : ℝ) * (X + 1) ^ (2 * s) := by
    apply mul_right_cancel₀ hn
    calc
      _ = Polynomial.C c * (X - 1) ^ (2 * s) * (4 * B.map (Int.castRingHom ℝ)) := by ring
      _ = _ := hmono.symm
      _ = _ := by rw [Int.coe_castRingHom]; ring
  have hdvd := threshold_dvd hB (integral_scale hc he)
  have hlt : 2 ^ (s + 1) < q := by
    have := strict_lower_bound hW hB hf hg
    omega
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hdvd (dvd_refl _))
  rw [pow_succ] at hle hlt
  omega

/-- For two letters skew symmetry kills the diagonal, and each row then has
only one remaining entry. -/
theorem q1_impossible_q2 (W : Fin 2 → Fin 2 → ℤ)
    (hskew : ∀ i j, W i j = -W j i) (hrow : ∀ i, ∑ j, W i j = 0) :
    ∀ i j, W i j = 0 := by
  simp only [Fin.sum_univ_two, Fin.forall_fin_two] at hskew hrow ⊢
  omega

#print axioms blind_forces_div4
#print axioms lower_bound_weak
#print axioms strict_lower_bound
#print axioms monomial_rigidity
#print axioms q1_impossible_q2

end DetectionOrders.LowerBound
