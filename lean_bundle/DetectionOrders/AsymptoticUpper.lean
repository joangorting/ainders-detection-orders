import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A simultaneous alphabet of size (2 + O(1/√s)) 2^s

Sections 4.3--4.5 of the paper. All count
polynomials are over ℤ. We use `false` for the label +1 and `none` for an
infinite order. The only choices needed for the construction are finite
packings and enumerations of their entries.
-/

noncomputable section

namespace DetectionOrders.AsymptoticUpper

open Finset Polynomial Filter

variable {s n o : ℕ}

def H_k (s k : ℕ) : ℤ[X] := (X - 1)^k * (X + 1)^(2*s - k)

def p_o (s o : ℕ) : ℕ :=
  (∑ j ∈ range (2*s + 1), max ((H_k s o).coeff j) 0).toNat

private lemma degH (ho : o ≤ 2*s) : (H_k s o).natDegree = 2*s := by
  rw [H_k, natDegree_mul, natDegree_pow, natDegree_pow, ← C_1, natDegree_X_sub_C,
    natDegree_X_add_C, mul_one, mul_one, Nat.add_sub_of_le ho]
  · exact pow_ne_zero _ (by rw [← C_1]; exact X_sub_C_ne_zero _)
  · exact pow_ne_zero _ (by rw [← C_1]; exact X_add_C_ne_zero _)

private lemma revPower (p : ℤ[X]) (k : ℕ) : (p^k).reverse = p.reverse ^ k := by
  induction k with
  | zero => simp [reverse, reflect_one]
  | succ k ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]

theorem H_odd_antirecip (hodd : Odd o) (ho : o ≤ 2*s) {j : ℕ} (hj : j ≤ 2*s) :
    (H_k s o).coeff (2*s-j) = -(H_k s o).coeff j := by
  have hm : (X - 1 : ℤ[X]).reverse = -(X - 1) := by
    have d : (X - 1 : ℤ[X]).natDegree = 1 := by rw [← C_1, natDegree_X_sub_C]
    rw [reverse, d, reflect_sub, reflect_one_X, reflect_one, pow_one, neg_sub]
  have hp : (X + 1 : ℤ[X]).reverse = X + 1 := by
    have d : (X + 1 : ℤ[X]).natDegree = 1 := by rw [← C_1, natDegree_X_add_C]
    rw [reverse, d, reflect_add, reflect_one_X, reflect_one, pow_one, add_comm]
  have h : (H_k s o).reverse = -H_k s o := by
    rw [H_k, reverse_mul_of_domain, revPower, revPower, hm, hp, hodd.neg_pow, neg_mul]
  have hc := congrArg (fun p : ℤ[X] => p.coeff j) h
  simpa only [coeff_reverse, degH ho, revAt_le hj, coeff_neg] using hc

theorem H_odd_center (hodd : Odd o) (ho : o ≤ 2*s) : (H_k s o).coeff s = 0 := by
  have h := H_odd_antirecip hodd ho (j := s) (by omega)
  rw [show 2*s-s = s by omega] at h
  omega

private lemma vanish (h3 : 3 ≤ o) (s : ℕ) :
    (H_k s o).eval 1 = 0 ∧ (derivative (H_k s o)).eval 1 = 0 := by
  simp [H_k, derivative_mul, derivative_pow, zero_pow (show o ≠ 0 by omega),
    zero_pow (show o-1 ≠ 0 by omega)]

private lemma mass_zero (h3 : 3 ≤ o) (ho : o ≤ 2*s) :
    ∑ j ∈ range (2*s + 1), (H_k s o).coeff j = 0 := by
  have h := (vanish h3 s).1
  rw [eval_eq_sum_range' (show (H_k s o).natDegree < 2*s+1 by rw [degH ho]; omega)] at h
  simpa using h

theorem H_first_moment (h3 : 3 ≤ o) (ho : o ≤ 2*s) :
    ∑ j ∈ range (2*s + 1), ((j : ℤ) - s) * (H_k s o).coeff j = 0 := by
  have h := (vanish h3 s).2
  rw [(H_k s o).as_sum_range_C_mul_X_pow' (n := 2*s+1) (by rw [degH ho]; omega)] at h
  simp only [derivative_sum, derivative_C_mul_X_pow, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X, one_pow, mul_one] at h
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, mass_zero h3 ho, mul_zero, sub_zero]
  simpa only [mul_comm] using h

theorem twice_p_o (h3 : 3 ≤ o) (ho : o ≤ 2*s) :
    2 * (p_o s o : ℤ) = ∑ j ∈ range (2*s + 1), |(H_k s o).coeff j| := by
  rw [p_o, Int.toNat_of_nonneg (sum_nonneg fun _ _ => le_max_right _ _)]
  conv_rhs => rw [← add_zero (∑ _ ∈ _, _), ← mass_zero h3 ho, ← sum_add_distrib]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by rw [abs_eq_max_neg]; omega

/-! ## Characters of the discrete cube -/

abbrev Cube (n : ℕ) := Fin n → Bool

def sign (b : Bool) : ℤ := if b then -1 else 1

def chi (A : Finset (Fin n)) (x : Cube n) : ℤ := ∏ i ∈ A, sign (x i)

def bits (b : Bool) (x : Cube n) : ℕ := ∑ i, if x i = b then 1 else 0

private lemma bits_total (x : Cube n) : bits false x + bits true x = n := by
  unfold bits
  rw [← sum_add_distrib]
  have h (b : Bool) : (if b = false then 1 else 0) + (if b = true then 1 else 0) = 1 :=
    by cases b <;> decide
  simp [h]

private lemma cube_gen (A : Finset (Fin n)) (b : Bool) :
    ∑ x : Cube n, C (chi A x) * X ^ bits b x =
      (if b then -(X - 1) else X - 1)^A.card * (X + 1)^(n-A.card) := by
  let f (i : Fin n) (t : Bool) : ℤ[X] :=
    (if i ∈ A then C (sign t) else 1) * X ^ (if t = b then 1 else 0 : ℕ)
  have hc (i : Fin n) : ∑ t : Bool, f i t =
      if i ∈ A then (if b then -(X - 1) else X - 1) else X + 1 := by
    by_cases h : i ∈ A <;> cases b <;> simp [f, sign, h] <;> ring
  calc
    _ = ∑ x : Cube n, ∏ i, f i (x i) := by
      refine sum_congr rfl fun x _ => ?_
      simp only [f, prod_mul_distrib, prod_ite_mem, univ_inter, chi, map_prod, bits,
        Finset.prod_pow_eq_pow_sum]
    _ = ∏ i, ∑ t, f i t := (Fintype.prod_sum f).symm
    _ = _ := by
      simp only [hc]
      rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter,
        filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ _), card_univ,
        Fintype.card_fin]

theorem orthogonal (A B : Finset (Fin n)) :
    ∑ x : Cube n, chi A x * chi B x = if A = B then (2:ℤ)^n else 0 := by
  let f (i : Fin n) (t : Bool) :=
    (if i ∈ A then sign t else 1) * (if i ∈ B then sign t else 1)
  have hc : (∑ x : Cube n, chi A x * chi B x) = ∏ i, ∑ t, f i t := by
    rw [Fintype.prod_sum f]
    simp only [f, prod_mul_distrib, prod_ite_mem, univ_inter, chi]
  rw [hc]
  split
  next h =>
    subst B
    have hh (i : Fin n) : ∑ t, f i t = 2 := by
      by_cases hi : i ∈ A <;> norm_num [f, sign, hi]
    simp only [hh, prod_const, card_univ, Fintype.card_fin]
  next h =>
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ A ↔ i ∈ B) := by
      by_contra! h'
      exact h (Finset.ext h')
    apply prod_eq_zero (mem_univ i)
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha, hb, f, sign] at *

/-- The numerator of the character average, with denominators cleared. -/
def charSum (n o : ℕ) (x : Cube n) : ℤ :=
  ∑ A ∈ powersetCard o univ, chi A x

def U_o (n o : ℕ) (x : Cube n) : ℝ := charSum n o x / (n.choose o : ℝ)

theorem charSum_sq (n o : ℕ) :
    ∑ x : Cube n, (charSum n o x)^2 = (n.choose o : ℤ) * 2^n := by
  simp only [charSum, sq, sum_mul_sum]
  rw [sum_comm]
  have h (A : Finset (Fin n)) (ha : A ∈ powersetCard o univ) :
      ∑ x : Cube n, ∑ B ∈ powersetCard o univ, chi A x * chi B x = 2^n := by
    rw [sum_comm]
    simp [orthogonal, ha]
  rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem U_o_second_moment (ho : o ≤ n) :
    (∑ x : Cube n, U_o n o x ^ 2) / 2^n = 1 / (n.choose o : ℝ) := by
  have hc : ∑ x : Cube n, (charSum n o x : ℝ)^2 = (n.choose o : ℝ) * 2^n := by
    exact_mod_cast charSum_sq n o
  have hn : (0 : ℝ) < n.choose o := by exact_mod_cast Nat.choose_pos ho
  simp only [U_o, div_pow]
  simp only [div_eq_mul_inv, ← sum_mul, hc]
  field_simp

theorem charSum_gen (s o : ℕ) :
    ∑ x : Cube (2*s), C (charSum (2*s) o x) * X ^ bits false x =
      C ((2*s).choose o : ℤ) * H_k s o := by
  simp only [charSum, map_sum, sum_mul]
  rw [sum_comm]
  have h (A : Finset (Fin (2*s))) (ha : A ∈ powersetCard o univ) :
      ∑ x : Cube (2*s), C (chi A x) * X ^ bits false x = H_k s o := by
    rw [cube_gen, (mem_powersetCard.mp ha).2]
    rfl
  rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    nsmul_eq_mul, map_natCast]

/-- Generating in the subset size shows the character sum is constant
on each fiber of the number of positive signs. -/
theorem charSum_by_weight (o : ℕ) (x : Cube n) :
    charSum n o x = ((1+X : ℤ[X])^bits false x * (1-X)^(n-bits false x)).coeff o := by
  let P := ∏ i, (1 + C (sign (x i)) * X)
  have hc : P.coeff o = charSum n o x := by
    unfold P charSum
    rw [prod_one_add, finsetSum_coeff, powersetCard_eq_filter, sum_filter]
    refine sum_congr rfl fun A _ => ?_
    rw [prod_mul_distrib, prod_const, ← map_prod, coeff_C_mul, coeff_X_pow]
    simp only [chi, mul_ite, mul_one, mul_zero, eq_comm]
  rw [← hc]
  have h (i : Fin n) : 1 + C (sign (x i)) * X =
      if x i = false then 1+X else 1-X := by
    cases x i <;> simp [sign, sub_eq_add_neg]
  have hb : bits false x = #{i | x i = false} := (card_filter _ _).symm
  have he : P = (1+X)^bits false x * (1-X)^(n-bits false x) := by
    unfold P
    simp only [h]
    rw [prod_ite, prod_const, prod_const, hb]
    have hcard := card_filter_add_card_filter_not (s := univ) (fun i => x i = false)
    rw [card_univ, Fintype.card_fin] at hcard
    rw [← Nat.eq_sub_of_add_eq' hcard]
  rw [he]

private lemma l1_char (h3 : 3 ≤ o) (ho : o ≤ 2*s) :
    ((2*s).choose o : ℤ) * (2 * p_o s o) =
      ∑ x : Cube (2*s), |charSum (2*s) o x| := by
  rw [twice_p_o h3 ho, mul_sum]
  have eq (j : ℕ) : ((2*s).choose o : ℤ) * |(H_k s o).coeff j| =
      ∑ x : Cube (2*s), if j = bits false x then |charSum (2*s) o x| else 0 := by
    have h := congrArg (fun p : ℤ[X] => p.coeff j) (charSum_gen s o)
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero] at h
    rw [← abs_of_nonneg (Int.natCast_nonneg ((2*s).choose o)), ← abs_mul, ← h,
      ← sum_filter, ← sum_filter]
    let t := ((1+X : ℤ[X])^j * (1-X)^(2*s-j)).coeff o
    have hf (x : Cube (2*s)) (hx : x ∈ univ.filter (fun y => j = bits false y)) :
        charSum (2*s) o x = t := by
      rw [charSum_by_weight, ← (mem_filter.mp hx).2]
    rw [sum_congr rfl hf, sum_congr rfl (fun x hx => congrArg abs (hf x hx))]
    simp only [sum_const, nsmul_eq_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  simp only [eq]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have h : bits false x ∈ range (2*s+1) := mem_range.mpr (by have := bits_total x; omega)
  simp [h]

/-- Equivalently, E|U_o| is the coefficient norm divided by 4^s. -/
theorem U_o_l1 (h3 : 3 ≤ o) (ho : o ≤ 2*s) :
    ∑ x : Cube (2*s), |U_o (2*s) o x| = 2 * (p_o s o : ℝ) := by
  have hn : (0:ℝ) < (2*s).choose o := by exact_mod_cast Nat.choose_pos ho
  have h := congrArg (Int.cast (R := ℝ)) (l1_char h3 ho)
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_sum, Int.cast_abs] at h
  simp only [U_o, abs_div, abs_of_pos hn]
  simp only [div_eq_mul_inv, ← sum_mul, ← h]
  field_simp

theorem U_o_cauchy (n o : ℕ) :
    ((∑ x : Cube n, |U_o n o x|) / 2^n)^2 ≤ (∑ x : Cube n, U_o n o x ^ 2) / 2^n := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Cube n => (1:ℝ))
    (fun x => |U_o n o x|)
  simp only [one_mul, one_pow, sq_abs, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Cube, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at h
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination (2:ℝ)^n * h

theorem krawtchouk_l1_bound (h3 : 3 ≤ o) (ho : o ≤ 2*s) :
    (2 * p_o s o : ℝ)^2 * ((2*s).choose o : ℝ) ≤ ((4:ℝ)^s)^2 := by
  have hn : (0:ℝ) < (2*s).choose o := by exact_mod_cast Nat.choose_pos ho
  have h := U_o_cauchy (2*s) o
  rw [U_o_l1 h3 ho, U_o_second_moment ho, div_pow,
    div_le_div_iff₀ (by positivity) hn, one_mul,
    show (2:ℝ)^(2*s) = 4^s by rw [pow_mul]; norm_num] at h
  exact h

/-! ## From coefficients to scores -/

def V_o (s o : ℕ) : Multiset ℤ :=
  ∑ j ∈ range (2*s+1), Multiset.replicate ((H_k s o).coeff j).toNat ((j : ℤ)-s)

def level (s : ℕ) (w : ℤ) : ℤ[X] := X ^ ((s : ℤ) + w).toNat

def diff (s : ℕ) (w : ℤ) : ℤ[X] := level s w - level s (-w)

theorem V_card (s o : ℕ) : (V_o s o).card = p_o s o := by
  rw [V_o, Multiset.card_sum, p_o]
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sum, Int.toNat_of_nonneg (sum_nonneg fun _ _ => le_max_right _ _)]
  exact sum_congr rfl fun _ _ => by rw [Multiset.card_replicate]; omega

theorem V_range (hodd : Odd o) (ho : o ≤ 2*s) :
    ∀ w ∈ V_o s o, w ≠ 0 ∧ |w| ≤ s := by
  intro w hw
  obtain ⟨j, hj, hjw⟩ := Multiset.mem_sum.mp hw
  obtain ⟨hne, rfl⟩ := Multiset.mem_replicate.mp hjw
  have hj' := mem_range.mp hj
  have hjs : j ≠ s := fun h => hne (by rw [h, H_odd_center hodd ho]; rfl)
  rw [abs_le]
  omega

private def mapSum {R : Type} [AddCommMonoid R] (f : ℤ → R) :
    Multiset ℤ →+ R := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)

private lemma positive_part {R : Type} [Ring R] (F : ℤ → R) (s o : ℕ) :
    ((V_o s o).map F).sum =
      ∑ j ∈ range (2*s+1), (((H_k s o).coeff j).toNat : R) * F ((j:ℤ)-s) := by
  change mapSum F _ = _
  rw [V_o, map_sum]
  refine sum_congr rfl fun j _ => ?_
  change (Multiset.map F (Multiset.replicate _ _)).sum = _
  rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]

private lemma signed_test {R : Type} [Ring R] (F : ℤ → R) (hodd : Odd o) (ho : o ≤ 2*s) :
    ((V_o s o).map (fun w => F w - F (-w))).sum =
      ∑ j ∈ range (2*s+1), ((H_k s o).coeff j : R) * F ((j:ℤ)-s) := by
  rw [Multiset.sum_map_sub, positive_part, positive_part]
  conv_lhs => rhs; rw [← sum_range_reflect]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ 2*s := by simpa using mem_range.mp hj
  have he (z : ℤ) : (z.toNat : R) - ((-z).toNat : R) = (z : R) := by
    have h' := congrArg (Int.cast (R := R)) (show (z.toNat : ℤ) - ((-z).toNat : ℤ) = z by omega)
    simpa only [Int.cast_sub, Int.cast_natCast] using h'
  rw [Nat.add_sub_cancel, H_odd_antirecip hodd ho h,
    show -(((2*s-j : ℕ):ℤ)-s) = (j:ℤ)-s by omega, ← sub_mul, he]

theorem V_zero (hodd : Odd o) (h3 : 3 ≤ o) (ho : o ≤ 2*s) : (V_o s o).sum = 0 := by
  have h := signed_test (fun w => w) hodd ho
  rw [Multiset.sum_map_sub, Multiset.sum_map_neg, Multiset.map_id'] at h
  have h' := H_first_moment h3 ho
  simp only [Int.cast_id, mul_comm] at h
  simp only [mul_comm] at h'
  omega

theorem V_histogram (hodd : Odd o) (ho : o ≤ 2*s) :
    ((V_o s o).map (diff s)).sum = H_k s o := by
  unfold diff
  rw [signed_test (level s) hodd ho]
  conv_rhs => rw [(H_k s o).as_sum_range_C_mul_X_pow' (n := 2*s+1) (by rw [degH ho]; omega)]
  refine sum_congr rfl fun j _ => ?_
  rw [level, show ((s:ℤ) + ((j:ℤ)-s)).toNat = j by omega]
  simp

/-! ## Partition and next-fit packing of zero-sum multisets -/

private lemma next_score {V : Multiset ℤ} (hne : V ≠ 0)
    (hb : ∀ w ∈ V, w ≠ 0 ∧ |w| ≤ s) (h : -V.sum ∈ Ioc (-(s:ℤ)) s) :
    ∃ w ∈ V, -V.sum + w ∈ Ioc (-(s:ℤ)) s := by
  rw [mem_Ioc] at h
  by_cases hp : V.sum < 0
  · obtain ⟨w, hw, hw'⟩ : ∃ w ∈ V, w < 0 := by
      by_contra! h'
      exact hp.not_ge (Multiset.sum_nonneg h')
    have := abs_le.mp (hb w hw).2
    exact ⟨w, hw, mem_Ioc.mpr (by omega)⟩
  · obtain ⟨w, hw, hw'⟩ : ∃ w ∈ V, 0 < w := by
      by_contra! h'
      obtain ⟨v,hv⟩ := Multiset.exists_mem_of_ne_zero hne
      have hh := Multiset.sum_lt_sum (s := V) (f := fun x => x) (g := fun _ => 0)
        h' ⟨v, hv, lt_of_le_of_ne (h' v hv) (hb v hv).1⟩
      simp only [Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
        smul_zero] at hh
      exact hp hh
    have := abs_le.mp (hb w hw).2
    exact ⟨w, hw, mem_Ioc.mpr (by omega)⟩

/-- On a minimal piece we record minus the sums of all nonempty remainders.
These are the partial sums *before* each step, including the initial zero.
A collision would remove a nonempty proper zero-sum submultiset. -/
private lemma partial_sums (V : Multiset ℤ)
    (hb : ∀ w ∈ V, w ≠ 0 ∧ |w| ≤ s) (h : -V.sum ∈ Ioc (-(s:ℤ)) s)
    (hmin : ∀ U < V, U ≠ 0 → U.sum ≠ 0) :
    ∃ T : Finset ℤ, T ⊆ Ioc (-(s:ℤ)) s ∧ T.card = V.card ∧
      ∀ a ∈ T, ∃ U ≤ V, U ≠ 0 ∧ -U.sum = a := by
  induction V using Multiset.strongInductionOn with
  | _ V ih =>
    by_cases hz : V = 0
    · subst V
      exact ⟨∅, by simp⟩
    obtain ⟨w, hw, hs⟩ := next_score hz hb h
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hw
    have hr := Multiset.lt_cons_self R w
    have hs' : -R.sum ∈ Ioc (-(s:ℤ)) s := by
      rw [Multiset.sum_cons, show -(w + R.sum) + w = -R.sum by ring] at hs
      exact hs
    obtain ⟨T, ht, hc, hu⟩ := ih R hr
      (fun _ hx => hb _ (Multiset.mem_of_le hr.le hx)) hs'
      (fun _ hx => hmin _ (hx.trans hr))
    have fresh : -(w ::ₘ R).sum ∉ T := by
      intro ha
      obtain ⟨U, hU, hn, he⟩ := hu _ ha
      have lt := lt_of_le_of_lt hU hr
      obtain ⟨D, hd⟩ := Multiset.le_iff_exists_add.mp lt.le
      have hh := Multiset.card_lt_card lt
      rw [hd, Multiset.card_add] at hh
      rw [hd, Multiset.sum_add] at he
      have hd' : D < w ::ₘ R := by
        rw [hd]
        exact lt_of_le_of_ne (Multiset.le_add_left _ _) (fun heq => by
          have := congrArg Multiset.card heq
          rw [Multiset.card_add] at this
          have := Multiset.card_pos.mpr hn
          omega)
      exact hmin D hd' (Multiset.card_pos.mp (by omega)) (by omega)
    refine ⟨insert (-(w ::ₘ R).sum) T, insert_subset h ht,
      by rw [card_insert_of_notMem fresh, hc, Multiset.card_cons], ?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨_, le_rfl, hz, rfl⟩
    · obtain ⟨U, hU, hu'⟩ := hu _ ha
      exact ⟨U, hU.trans hr.le, hu'⟩

theorem minimal_zero_sum_bound (V : Multiset ℤ) (hz : V.sum = 0)
    (hb : ∀ w ∈ V, w ≠ 0 ∧ |w| ≤ s)
    (hmin : ∀ U < V, U ≠ 0 → U.sum ≠ 0) : V.card ≤ 2*s := by
  by_cases h : V = 0
  · simp [h]
  obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero h
  have hn := (hb w hw).1
  have hle := abs_le.mp (hb w hw).2
  obtain ⟨T, ht, hc, _⟩ := partial_sums V hb (mem_Ioc.mpr (by omega)) hmin
  have := card_le_card ht
  rw [Int.card_Ioc] at this
  omega

theorem zero_sum_partition (V : Multiset ℤ) (hz : V.sum = 0)
    (hb : ∀ w ∈ V, w ≠ 0 ∧ |w| ≤ s) :
    ∃ P : List (Multiset ℤ), P.sum = V ∧
      ∀ U ∈ P, U ≠ 0 ∧ U.sum = 0 ∧ U.card ≤ 2*s := by
  induction V using Multiset.strongInductionOn with
  | _ V ih =>
    by_cases he : V = 0
    · exact ⟨[], by simp [he]⟩
    by_cases hm : ∀ U < V, U ≠ 0 → U.sum ≠ 0
    · exact ⟨[V], by simp [he, hz, minimal_zero_sum_bound V hz hb hm]⟩
    push Not at hm
    obtain ⟨U, lt, hn, hu⟩ := hm
    obtain ⟨D, hd⟩ := Multiset.le_iff_exists_add.mp lt.le
    have hd' : D < V := by
      rw [hd]
      exact lt_of_le_of_ne (Multiset.le_add_left _ _) (fun heq => by
        have := congrArg Multiset.card heq
        rw [Multiset.card_add] at this
        have := Multiset.card_pos.mpr hn
        omega)
    rw [hd, Multiset.sum_add, hu, zero_add] at hz
    obtain ⟨P, hp, hp'⟩ := ih U lt hu (fun _ hw => hb _ (Multiset.mem_of_le lt.le hw))
    obtain ⟨Q, hq, hq'⟩ := ih D hd' hz (fun _ hw => hb _ (Multiset.mem_of_le hd'.le hw))
    refine ⟨P ++ Q, by rw [List.sum_append, hp, hq, hd], fun R hr => ?_⟩
    exact (List.mem_append.mp hr).elim (hp' R) (hq' R)

/-- Keep one row open. Charge every closed row at least m − 2s entries. -/
private lemma next_fit {m : ℕ} (hm : 2*s < m) (P : List (Multiset ℤ))
    (hp : ∀ U ∈ P, U ≠ 0 ∧ U.sum = 0 ∧ U.card ≤ 2*s) :
    ∃ (R : Multiset ℤ) (L : List (Multiset ℤ)),
      R + L.sum = P.sum ∧ (∀ U ∈ R :: L, U.sum = 0 ∧ U.card ≤ m) ∧
      L.length * (m-2*s) ≤ L.sum.card := by
  induction P with
  | nil => exact ⟨0, [], by simp⟩
  | cons U P ih =>
    obtain ⟨_, hu, hc⟩ := hp U (by simp)
    obtain ⟨R, L, he, hrows, hle⟩ := ih (fun _ hw => hp _ (List.mem_cons_of_mem _ hw))
    obtain ⟨hr, hr'⟩ := hrows R (by simp)
    by_cases fit : U.card + R.card ≤ m
    · refine ⟨U+R, L, by rw [add_assoc, he, List.sum_cons], ?_, hle⟩
      intro A ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨by rw [Multiset.sum_add, hu, hr, add_zero], by rw [Multiset.card_add]; exact fit⟩
      exact hrows A (List.mem_cons_of_mem _ ha)
    · refine ⟨U, R :: L, by rw [List.sum_cons, he, List.sum_cons], ?_, ?_⟩
      · intro A ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨hu, by omega⟩
        exact hrows A ha
      · rw [List.length_cons, Nat.succ_mul, List.sum_cons, Multiset.card_add]
        omega

private lemma enumerate {A : Type} [Fintype A] (U : Multiset ℤ)
    (hc : U.card = Fintype.card A) :
    ∃ v : A → ℤ, ∑ x, ({v x} : Multiset ℤ) = U := by
  let e : A ≃ Fin U.toList.length := Fintype.equivOfCardEq (by simp [hc])
  refine ⟨fun x => U.toList.get (e x), ?_⟩
  rw [Equiv.sum_comp e (fun j => ({U.toList.get j} : Multiset ℤ)), ← List.sum_ofFn]
  have h := Multiset.sum_map_singleton (U.toList : Multiset ℤ)
  rw [Multiset.map_coe, Multiset.sum_coe, Multiset.coe_toList] at h
  convert h using 2
  change List.ofFn ((fun w => ({w} : Multiset ℤ)) ∘ U.toList.get) = _
  rw [← List.map_ofFn (f := U.toList.get) (g := fun w => ({w} : Multiset ℤ)), List.ofFn_get]

private lemma get_sum {A : Type} [AddCommMonoid A] (L : List A) : ∑ i, L.get i = L.sum := by
  rw [← List.sum_ofFn, List.ofFn_get]

private lemma power_margin (hs : 3 ≤ s) : 8*s ≤ 3 * 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih => rw [pow_succ]; omega

theorem capacity (hs : 3 ≤ s) : 2*s < 2^s := by
  have := power_margin hs
  omega

/-- A packing includes the multiset equality, so that each original entry
occurs exactly once, with only zeros added. -/
theorem zero_sum_packing (hs : 3 ≤ s) (V : Multiset ℤ) (hz : V.sum = 0)
    (hb : ∀ w ∈ V, w ≠ 0 ∧ |w| ≤ s) :
    ∃ (r : ℕ) (v : Fin r → Cube s → ℤ) (z : ℕ),
      r ≤ 1 + V.card / (2^s - 2*s) ∧ (∀ i, ∑ x, v i x = 0) ∧
      (∀ i x, |v i x| ≤ s) ∧
      (∑ i, ∑ x, ({v i x} : Multiset ℤ)) = V + Multiset.replicate z 0 := by
  obtain ⟨P, hp, hp'⟩ := zero_sum_partition V hz hb
  obtain ⟨R, L, he, hr, hl⟩ := next_fit (capacity hs) P hp'
  let rows := R :: L
  have eq : rows.sum = V := by rw [List.sum_cons, he, hp]
  have count : rows.length ≤ 1 + V.card / (2^s - 2*s) := by
    have hc := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt (capacity hs))).mpr
      (hl.trans (Multiset.card_le_card (Multiset.le_add_left _ R)))
    rw [he, hp] at hc
    simp only [rows, List.length_cons]
    omega
  let z (i : Fin rows.length) := 2^s - (rows.get i).card
  have hrow (i : Fin rows.length) := hr _ (rows.get_mem i)
  have hc (i : Fin rows.length) :
      (rows.get i + Multiset.replicate (z i) 0).card = Fintype.card (Cube s) := by
    simp [Cube, z, Nat.add_sub_of_le (hrow i).2, -List.get_eq_getElem]
  choose v hv using fun i => enumerate _ (hc i)
  have heq : (∑ i, ∑ x, ({v i x} : Multiset ℤ)) =
      V + Multiset.replicate (∑ i, z i) 0 := by
    simp only [hv, sum_add_distrib, get_sum, eq]
    congr 1
    simp only [← Multiset.nsmul_singleton, sum_smul]
  refine ⟨_, v, _, count, ?_, ?_, heq⟩
  · intro i
    have h := congrArg (fun U : Multiset ℤ => U.sum) (hv i)
    change Multiset.sumAddMonoidHom _ = Multiset.sumAddMonoidHom _ at h
    simpa [map_sum, Multiset.sum_add, Multiset.sum_replicate, (hrow i).1, -List.get_eq_getElem] using h
  · intro i x
    have hi : v i x ∈ ∑ j, ∑ y, ({v j y} : Multiset ℤ) :=
      Multiset.mem_sum.mpr ⟨i, mem_univ _, Multiset.mem_sum.mpr ⟨x, mem_univ _, by simp⟩⟩
    rw [heq, Multiset.mem_add, Multiset.mem_replicate] at hi
    rcases hi with h | ⟨_, h⟩
    · exact (hb _ h).2
    · simp [h]

/-! ## The simultaneous alphabet -/

/-- Index i stands for the odd order 2i + 3. -/
abbrev OddIndex (s : ℕ) := Fin (s-1)

def orderO (i : OddIndex s) := 2*i.val + 3

private lemma odd_ord (i : OddIndex s) : Odd (orderO i) :=
  ⟨i.val + 1, by unfold orderO; omega⟩

private lemma ord_range (i : OddIndex s) : 3 ≤ orderO i ∧ orderO i ≤ 2*s-1 := by
  unfold orderO
  omega

structure Pack (s : ℕ) (i : OddIndex s) where
  rows : ℕ
  val : Fin rows → Cube s → ℤ
  count : rows ≤ 1 + p_o s (orderO i) / (2^s - 2*s)
  zero : ∀ r, ∑ x, val r x = 0
  bound : ∀ r x, |val r x| ≤ s
  entries : 3 ≤ s → ∃ z, (∑ r, ∑ x, ({val r x} : Multiset ℤ)) =
    V_o s (orderO i) + Multiset.replicate z 0

private lemma exists_pack (i : OddIndex s) : Nonempty (Pack s i) := by
  by_cases hs : 3 ≤ s
  · have ho : orderO i ≤ 2*s := le_trans (ord_range i).2 (Nat.sub_le _ _)
    obtain ⟨r, v, z, hc, hz, hb, hv⟩ := zero_sum_packing hs (V_o s (orderO i))
      (V_zero (odd_ord i) (ord_range i).1 ho) (V_range (odd_ord i) ho)
    rw [V_card] at hc
    exact ⟨⟨r, v, hc, hz, hb, fun _ => ⟨z, hv⟩⟩⟩
  · exact ⟨⟨0, fun r => Fin.elim0 r, Nat.zero_le _, fun r => Fin.elim0 r,
      fun r => Fin.elim0 r, fun h => (hs h).elim⟩⟩

theorem Pack.hist {i : OddIndex s} (p : Pack s i) (hs : 3 ≤ s) :
    ∑ r, ∑ x, diff s (p.val r x) = H_k s (orderO i) := by
  obtain ⟨z, hv⟩ := p.entries hs
  have h := congrArg (mapSum (diff s)) hv
  simp only [map_sum, map_add] at h
  have one (w : ℤ) : mapSum (diff s) {w} = diff s w := by simp [mapSum]
  have pad : mapSum (diff s) (Multiset.replicate z 0) = 0 := by
    simp [mapSum, Multiset.map_replicate, Multiset.sum_replicate, diff]
  rw [pad, add_zero] at h
  simp only [one] at h
  exact h.trans (V_histogram (odd_ord i) ((ord_range i).2.trans (Nat.sub_le _ _)))

def pack (i : OddIndex s) : Pack s i := Classical.choice (exists_pack i)

def totalRows (s : ℕ) := ∑ i : OddIndex s, (pack i).rows

def q_asymp (s : ℕ) := 2 * 2^s + 4 * totalRows s

abbrev Row (s : ℕ) := Σ i : OddIndex s, Fin (pack i).rows
abbrev E (s : ℕ) := Cube s × Bool
abbrev O (s : ℕ) := Row s × Bool × Bool
abbrev Alphabet (s : ℕ) := E s ⊕ O s

theorem alphabet_card (s : ℕ) : Fintype.card (Alphabet s) = q_asymp s := by
  simp [Alphabet, E, O, Row, Cube, Fintype.card_sigma, q_asymp, totalRows, OddIndex]
  ring

/-- Coordinate read by cyclic rotation. -/
def nextBit (i : Fin s) : Fin s :=
  if h : i.val + 1 < s then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

def Q (x : Cube s) : Cube s := fun i => x (nextBit i)

private lemma next_ne (hs : 2 ≤ s) (i : Fin s) : nextBit i ≠ i := by
  unfold nextBit
  split <;> simp only [ne_eq, Fin.ext_iff] <;> omega

def addBits (x y : Cube s) : Cube s := fun i => x i ^^ y i

private lemma cancel_bits (x y : Cube s) : addBits (addBits x y) y = x := by
  funext i
  simp [addBits]

def mix (x y : Cube s) := addBits x (Q (addBits x y))

private lemma mix_sum (x y : Cube s) :
    addBits (mix x y) (mix y x) = addBits x y := by
  funext i
  simp only [mix, addBits, Q]
  simp [Bool.xor_comm, Bool.xor_left_comm]

private lemma mix_inv (x y : Cube s) : mix (mix x y) (mix y x) = x := by
  rw [mix, mix_sum]
  exact cancel_bits _ _

def offset (s : ℕ) (b : Bool) : Cube s := fun i => if i.val = 0 then b else false

def W₀ (x y : Cube s) : ℤ := (bits true (mix y x) : ℤ) - bits true (mix x y)

def W_E (x y : E s) : ℤ :=
  W₀ (addBits x.1 (offset s y.2)) (addBits y.1 (offset s x.2))

def rowVal (r : Row s) := (pack r.1).val r.2

def cross (u : O s) (x : E s) := if u.2.2 then -rowVal u.1 x.1 else rowVal u.1 x.1

def W_asymp (s : ℕ) : Alphabet s → Alphabet s → ℤ
  | .inl x, .inl y => W_E x y
  | .inl x, .inr u => -cross u x
  | .inr u, .inl x => cross u x
  | .inr _, .inr _ => 0

theorem W_asymp_skew (x y : Alphabet s) : W_asymp s x y = -W_asymp s y x := by
  cases x <;> cases y <;> simp [W_asymp, W_E, W₀, neg_sub]

private lemma cross_bound (u : O s) (x : E s) : |cross u x| ≤ s := by
  unfold cross
  split
  · rw [abs_neg]; exact (pack u.1.1).bound u.1.2 x.1
  · exact (pack u.1.1).bound u.1.2 x.1

theorem W_asymp_bound (x y : Alphabet s) : |W_asymp s x y| ≤ s := by
  cases x <;> cases y <;> simp only [W_asymp, abs_neg]
  · unfold W_E W₀
    rw [abs_le]
    have h (u : Cube s) : bits true u ≤ s := by have := bits_total u; omega
    have hh (u v : Cube s) : -(s:ℤ) ≤ (bits true u : ℤ) - bits true v ∧
        (bits true u : ℤ) - bits true v ≤ s := by
      have := h u
      have := h v
      omega
    apply hh
  · apply cross_bound
  · apply cross_bound
  · simp

private def translate (z : Cube s) : Equiv.Perm (Cube s) :=
  Function.Involutive.toPerm (fun x => addBits x z) (fun x => cancel_bits x z)

/-- Toggling the neighbor of i complements both primitive bits at i. -/
theorem W₀_row_sum (hs : 2 ≤ s) (x : Cube s) : ∑ y, W₀ x y = 0 := by
  let bit (b : Bool) : ℤ := if b then 1 else 0
  let D (y : Cube s) (i : Fin s) := bit (mix y x i) - bit (mix x y i)
  have he (y : Cube s) : W₀ x y = ∑ i, D y i := by
    simp [W₀, bits, D, bit, sum_sub_distrib]
  simp only [he]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  let f := translate (fun j => decide (j = nextBit i))
  have h (y : Cube s) : D (f y) i = -D y i := by
    have hn := (next_ne hs i).symm
    change D (addBits y (fun j => decide (j = nextBit i))) i = _
    simp [D, mix, addBits, Q, hn]
    generalize x i = a
    generalize y i = b
    generalize x (nextBit i) = c
    generalize y (nextBit i) = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have hh := Equiv.sum_comp f (fun y => D y i)
  simp only [h, sum_neg_distrib] at hh
  omega

theorem W_E_row_sum (hs : 2 ≤ s) (x : E s) : ∑ y, W_E x y = 0 := by
  rw [Fintype.sum_prod_type, sum_comm]
  apply sum_eq_zero
  intro b _
  exact (Equiv.sum_comp (translate (offset s x.2))
    (W₀ (addBits x.1 (offset s b)))).trans (W₀_row_sum hs _)

theorem W_asymp_row_sum (hs : 3 ≤ s) (x : Alphabet s) : ∑ y, W_asymp s x y = 0 := by
  rw [Fintype.sum_sum_type]
  cases x with
  | inl x =>
    simp only [W_asymp, W_E_row_sum (by omega : 2 ≤ s), zero_add]
    simp [Fintype.sum_prod_type, cross]
  | inr u =>
    simp only [W_asymp, sum_const_zero, add_zero, Fintype.sum_prod_type, Fintype.sum_bool]
    have h : ∑ x, rowVal u.1 x = 0 := (pack u.1.1).zero u.1.2
    by_cases hu : u.2.2 = true <;> simp [cross, hu, sum_add_distrib, sum_neg_distrib, h]

/-! ## Selectors and inversion of the four binary cells -/

abbrev EvenOrder (s : ℕ) := Option (Fin s)
abbrev OddOrder (s : ℕ) := Option (OddIndex s)

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

def parity (A : Finset (Fin s)) (x : Cube s) : Bool := A.fold Bool.xor false x

def labelE (e : EvenOrder s) (x : E s) : Bool :=
  x.2 ^^ (match e with
  | none => false
  | some d => parity (Iic d) x.1)

def labelO (o : OddOrder s) (u : O s) : Bool :=
  if o = some u.1.1 then u.2.2 else u.2.1

def selector (e : EvenOrder s) (o : OddOrder s) : Alphabet s → Bool :=
  Sum.elim (labelE e) (labelO o)

variable (e : EvenOrder s) (o' : OddOrder s)

theorem selector_balanced (a : Bool) :
    #{x : Alphabet s | selector e o' x = a} = q_asymp s / 2 := by
  have he (x : Cube s) : (∑ b : Bool, if labelE e (x,b) = a then 1 else 0 : ℕ) = 1 := by
    have h (c : Bool) : (∑ b : Bool, if (b ^^ c) = a then 1 else 0 : ℕ) = 1 :=
      by cases a <;> cases c <;> decide
    apply h
  have ho (r : Row s) :
      (∑ c : Bool, ∑ b : Bool, if labelO o' (r,c,b) = a then 1 else 0 : ℕ) = 2 := by
    by_cases h : o' = some r.1 <;> cases a <;> simp [labelO, h]
  rw [card_filter, Fintype.sum_sum_type]
  change (∑ x : E s, if labelE e x = a then 1 else 0) +
    (∑ u : O s, if labelO o' u = a then 1 else 0) = _
  simp only [Fintype.sum_prod_type, he, ho, sum_const, card_univ, smul_eq_mul, mul_one]
  have hrow : Fintype.card (Row s) = totalRows s := by
    simp [Row, Fintype.card_sigma, totalRows]
  rw [hrow, q_asymp, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  omega

/-- Embed a label in the integer polynomial ring as a constant ±1. -/
def S (a : Bool) : ℤ[X] := C (sign a)

private lemma S_xor (b c : Bool) : S (b ^^ c) = S b * S c := by
  cases b <;> cases c <;> simp [S, sign]

private lemma S_parity (A : Finset (Fin s)) (x : Cube s) : S (parity A x) = C (chi A x) := by
  unfold parity chi
  induction A using Finset.induction_on with
  | empty => simp [S, sign]
  | @insert j A hj ih =>
    rw [fold_insert hj, S_xor, ih, prod_insert hj, map_mul]
    rfl

private lemma chi_add (A : Finset (Fin s)) (x y : Cube s) :
    chi A (addBits x y) = chi A x * chi A y := by
  have h (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
    cases a <;> cases b <;> norm_num [sign]
  simp only [chi, addBits, h, prod_mul_distrib]

private lemma chi_offset (d : Fin s) (b : Bool) : chi (Iic d) (offset s b) = sign b := by
  let k : Fin s := ⟨0, Nat.zero_lt_of_lt d.isLt⟩
  have hk : k ∈ Iic d := mem_Iic.mpr (Nat.zero_le _)
  unfold chi
  rw [prod_eq_single_of_mem k hk]
  · simp [offset, k]
  · intro j _ hj
    have h : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [offset, sign, h]

def delta (a b u v : Bool) (P : ℤ[X]) : ℤ[X] :=
  4 * (if u = a ∧ v = b then P else 0) - P

private lemma invert (a b u v : Bool) (P : ℤ[X]) :
    delta a b u v P = (S a * S u + S b * S v + S a * S b * S u * S v) * P := by
  cases a <;> cases b <;> cases u <;> cases v <;> norm_num [delta, S, sign] <;> ring

def evenPoly (e : EvenOrder s) : ℤ[X] :=
  match e with
  | none => 0
  | some d => (-1)^(d.val+1) * H_k s (2*(d.val+1))

def oddPoly (o : OddOrder s) : ℤ[X] :=
  match o with
  | none => 0
  | some i => H_k s (orderO i)

/-! ## The even square -/

/-- First undo the rotation involution, then translate by the opposite bit. -/
private def unmix (s : ℕ) : ((Cube s × Cube s) × Bool × Bool) ≃ E s × E s where
  toFun
    | ((u,v),b,c) =>
      ((addBits (mix u v) (offset s c), b), (addBits (mix v u) (offset s b), c))
  invFun
    | ((x,b),(y,c)) =>
      ((mix (addBits x (offset s c)) (addBits y (offset s b)),
        mix (addBits y (offset s b)) (addBits x (offset s c))), b, c)
  left_inv := by
    rintro ⟨⟨u,v⟩,b,c⟩
    simp only [cancel_bits, mix_inv]
  right_inv := by
    rintro ⟨⟨x,b⟩,y,c⟩
    simp only [mix_inv, cancel_bits]

private lemma primitive_level (u v : Cube s) :
    level s (W₀ (mix u v) (mix v u)) = X ^ bits false u * X ^ bits true v := by
  have h := bits_total u
  rw [W₀, mix_inv, mix_inv, level, ← pow_add]
  congr 1
  omega

private def pairChar (e : EvenOrder s) (u v : Cube s) : ℤ[X] :=
  match e with
  | none => 0
  | some d => C (chi (Iic d) u) * C (chi (Iic d) v)

private lemma even_bits (a b : Bool) (u v : Cube s) (P : ℤ[X]) :
    (∑ r : Bool, ∑ t : Bool,
      delta a b (labelE e (addBits (mix u v) (offset s t), r))
        (labelE e (addBits (mix v u) (offset s r), t)) P) =
      4 * S a * S b * pairChar e u v * P := by
  have h (A : Finset (Fin s)) :
      C (chi A (mix u v)) * C (chi A (mix v u)) = C (chi A u) * C (chi A v) := by
    rw [← map_mul, ← chi_add, mix_sum, chi_add, map_mul]
  cases e with
  | none =>
    simp only [Fintype.sum_bool, invert, labelE, pairChar, S_xor,
      show S true = -1 by simp [S, sign], show S false = 1 by simp [S, sign]]
    ring
  | some d =>
    simp only [Fintype.sum_bool, invert, labelE, pairChar, S_xor, S_parity, chi_add,
      chi_offset, map_mul, ← h, show S true = -1 by simp [S, sign],
      show S false = 1 by simp [S, sign], show C (sign true) = -1 by simp [sign],
      show C (sign false) = 1 by simp [sign]]
    ring

private lemma pair_gen :
    (∑ u : Cube s, ∑ v : Cube s, pairChar e u v * (X ^ bits false u * X ^ bits true v)) =
      evenPoly e := by
  cases e with
  | none => simp [pairChar, evenPoly]
  | some d =>
    calc
      _ = (∑ u : Cube s, C (chi (Iic d) u) * X ^ bits false u) *
          ∑ v : Cube s, C (chi (Iic d) v) * X ^ bits true v := by
        rw [sum_mul_sum]
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        rw [pairChar]
        ring
      _ = _ := by
        rw [cube_gen, cube_gen, Fin.card_Iic, evenPoly, H_k,
          show 2*s - 2*(d.val+1) = (s-(d.val+1)) + (s-(d.val+1)) by omega,
          two_mul (d.val+1), pow_add, pow_add]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [neg_eq_neg_one_mul (X-1 : ℤ[X]), mul_pow]
        ring

theorem even_square (a b : Bool) :
    (∑ x : E s, ∑ y : E s,
      delta a b (labelE e x) (labelE e y) (level s (W_E x y))) =
      4 * S a * S b * evenPoly e := by
  let f (p : E s × E s) :=
    delta a b (labelE e p.1) (labelE e p.2) (level s (W_E p.1 p.2))
  calc
    _ = ∑ p, f p := (Fintype.sum_prod_type f).symm
    _ = ∑ p, f (unmix s p) := (Equiv.sum_comp _ _).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, unmix, f, Equiv.coe_fn_mk, W_E, cancel_bits,
        primitive_level, even_bits, mul_assoc, ← mul_sum, pair_gen]

/-! ## The other three rectangles -/

private lemma odd_balance : ∑ u, S (labelO o' u) = 0 := by
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro r _
  by_cases h : o' = some r.1 <;> simp [Fintype.sum_prod_type, labelO, h, S, sign]

private lemma odd_square (a b : Bool) :
    (∑ u, ∑ v, delta a b (labelO o' u) (labelO o' v) (level s 0)) = 0 := by
  simp only [invert, ← sum_mul, sum_add_distrib, ← mul_sum, odd_balance, mul_zero,
    add_zero, sum_const, nsmul_eq_mul, card_univ]
  ring

private lemma cross_bit (a b t d : Bool) (w : ℤ) :
    (∑ c : Bool, (delta a b t (c ^^ d) (level s w) +
      delta a b (c ^^ d) t (level s (-w)))) =
      2 * S t * (S a * level s w + S b * level s (-w)) := by
  simp only [Fintype.sum_bool, invert, S_xor, show S true = -1 by simp [S, sign],
    show S false = 1 by simp [S, sign]]
  ring

private lemma cross_four (a b : Bool) (r : Row s) (x : Cube s) :
    (∑ j : Bool, ∑ k : Bool, ∑ c : Bool,
      (delta a b (labelO o' (r,j,k)) (labelE e (x,c)) (level s (cross (r,j,k) (x,c))) +
      delta a b (labelE e (x,c)) (labelO o' (r,j,k)) (level s (-cross (r,j,k) (x,c))))) =
      if o' = some r.1 then 4 * (S a - S b) * diff s (rowVal r x) else 0 := by
  simp only [labelE, cross, cross_bit]
  by_cases h : o' = some r.1 <;>
    simp only [Fintype.sum_bool, labelO, h, ↓reduceIte, Bool.false_eq_true, neg_neg, diff,
      show S true = -1 by simp [S, sign], show S false = 1 by simp [S, sign]] <;> ring

private lemma regroup_cross {R X : Type} [Fintype R] [Fintype X]
    (F : (R × Bool × Bool) → (X × Bool) → ℤ[X]) :
    (∑ u, ∑ x, F u x) =
      ∑ r, ∑ x, ∑ j, ∑ k, ∑ c, F (r,j,k) (x,c) := by
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  rw [sum_comm (f := fun x j => ∑ k, ∑ c, F (r,j,k) (x,c))]
  exact sum_congr rfl fun j _ => sum_comm

theorem cross_rectangles (hs : 3 ≤ s) (a b : Bool) :
    (∑ u : O s, ∑ x : E s,
      (delta a b (labelO o' u) (labelE e x) (level s (cross u x)) +
       delta a b (labelE e x) (labelO o' u) (level s (-cross u x)))) =
       4 * (S a - S b) * oddPoly o' := by
  rw [regroup_cross, Fintype.sum_sigma]
  simp only [cross_four, rowVal]
  cases o' with
  | none => simp [oddPoly]
  | some i =>
    simp [oddPoly]
    rw [← (pack i).hist hs]
    simp only [mul_sum]

/-! ## The common normalizer and exact histogram theorem -/

def H (s : ℕ) : ℤ[X] := ∑ x, ∑ y, level s (W_asymp s x y)

def cell (e : EvenOrder s) (o : OddOrder s) (a b : Bool) : ℤ[X] :=
  ∑ x, ∑ y, if selector e o x = a ∧ selector e o y = b then level s (W_asymp s x y)
    else 0

def B (s : ℕ) : ℤ[X] := cell (s := s) none none false false

theorem H_symmetric {j : ℕ} (hj : j ≤ 2*s) :
    (H s).coeff (2*s-j) = (H s).coeff j := by
  simp only [H, finsetSum_coeff, level, coeff_X_pow]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have h := abs_le.mp (W_asymp_bound x y)
  rw [W_asymp_skew y x]
  split <;> split <;> first | rfl | omega

theorem H_at_one (s : ℕ) : (H s).eval 1 = (q_asymp s : ℤ)^2 := by
  simp only [H, level, eval_finsetSum, eval_pow, eval_X, one_pow, sum_const, card_univ,
    alphabet_card, nsmul_eq_mul, mul_one, sq]

theorem H_positive (s : ℕ) : 0 < (H s).eval 1 := by
  rw [H_at_one, q_asymp]
  positivity

/-- The unshifted normalizer is even in θ. The polynomial H itself is
reciprocal in degree 2s, since its exponents were shifted by s. -/
def normalizer (s : ℕ) (θ : ℝ) : ℝ :=
  ∑ x, ∑ y, Real.exp (θ * W_asymp s x y)

theorem normalizer_even (s : ℕ) : Function.Even (normalizer s) := by
  intro t
  unfold normalizer
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [W_asymp_skew y x, Int.cast_neg, neg_mul_neg]

theorem H_eval_exp (s : ℕ) (θ : ℝ) :
    (H s).eval₂ (Int.castRingHom ℝ) (Real.exp θ) =
      Real.exp (θ * s) * normalizer s θ := by
  simp only [H, level, eval₂_finsetSum, eval₂_pow, eval₂_X, normalizer, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hb := (abs_le.mp (W_asymp_bound x y)).1
  have h := congrArg (Int.cast (R := ℝ))
    (Int.toNat_of_nonneg (show 0 ≤ (s:ℤ) + W_asymp s x y by omega))
  simp only [Int.cast_natCast, Int.cast_add] at h
  rw [← Real.exp_nat_mul, h, ← Real.exp_add, mul_comm, mul_add]

theorem histogram_four (hs : 3 ≤ s) (a b : Bool) :
    4 * cell e o' a b - H s =
      4 * (S a * S b * evenPoly e) + 4 * ((S a - S b) * oddPoly o') := by
  let D (x y : Alphabet s) :=
    delta a b (selector e o' x) (selector e o' y) (level s (W_asymp s x y))
  have hd : 4 * cell e o' a b - H s = ∑ x, ∑ y, D x y := by
    simp only [cell, H, D, delta, sum_sub_distrib, mul_sum]
  have hEO : (∑ x : E s, ∑ u : O s, D (.inl x) (.inr u)) +
      (∑ u : O s, ∑ x : E s, D (.inr u) (.inl x)) = 4 * (S a - S b) * oddPoly o' := by
    rw [sum_comm, add_comm, ← sum_add_distrib]
    simp only [← sum_add_distrib]
    exact cross_rectangles e o' hs a b
  have hEE : (∑ x : E s, ∑ y : E s, D (.inl x) (.inl y)) =
      4 * S a * S b * evenPoly e := even_square e a b
  have hOO : (∑ u : O s, ∑ v : O s, D (.inr u) (.inr v)) = 0 := odd_square o' a b
  rw [hd]
  simp only [Fintype.sum_sum_type, sum_add_distrib, hEE, hOO]
  linear_combination hEO

theorem H_div_four (hs : 3 ≤ s) : H s = 4 * B s := by
  have h := histogram_four (s := s) none none hs false false
  simp only [evenPoly, oddPoly, mul_zero, add_zero, sub_eq_zero] at h
  exact h.symm

/-- Histogram identity (18), with the same integral baseline for every cell
and every pair of orders. -/
theorem histogram (hs : 3 ≤ s) (a b : Bool) :
    cell e o' a b = B s + S a * S b * evenPoly e + (S a - S b) * oddPoly o' := by
  apply mul_left_cancel₀ (show (4 : ℤ[X]) ≠ 0 by norm_num)
  have h := histogram_four e o' hs a b
  rw [H_div_four hs] at h
  linear_combination h

/-! ## Summing the cost of the odd profiles -/

private lemma choose_inc {a b : ℕ} (hab : a ≤ b) (hb : b ≤ s) :
    (2*s).choose a ≤ (2*s).choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private lemma choose_three (hs : 3 ≤ s) : s^3 ≤ 3 * (2*s).choose 3 := by
  have h2 := Nat.choose_succ_right_eq (2*s) 1
  have h3 := Nat.choose_succ_right_eq (2*s) 2
  rw [Nat.choose_one_right] at h2
  calc
    _ = s * s * s := by ring
    _ ≤ s * (2*s-1) * (2*s-2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = 3 * (2*s).choose 3 := by
      have hh : (2*s).choose 2 = s * (2*s-1) := by
        rw [show 2*s*(2*s-1) = s*(2*s-1)*2 by ring] at h2
        exact Nat.mul_right_cancel (by decide : 0 < 2) h2
      rw [← hh, ← h3, mul_comm]

private lemma choose_inner (hs : 3 ≤ s) (h3 : 3 ≤ o) (ho : o ≤ 2*s-3) :
    s^3 ≤ 3 * (2*s).choose o := by
  apply (choose_three hs).trans
  apply Nat.mul_le_mul_left
  by_cases h : o ≤ s
  · exact choose_inc h3 h
  · rw [← Nat.choose_symm (show o ≤ 2*s by omega)]
    exact choose_inc (by omega) (by omega)

private lemma p_scaled (h3 : 3 ≤ o) (ho : o ≤ 2*s) (a : ℝ)
    (ha : a^2 * s ≤ 4 * ((2*s).choose o : ℝ)) :
    (p_o s o : ℝ) * Real.sqrt s * a ≤ ((2:ℝ)^s)^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  have he : (4:ℝ)^s = ((2:ℝ)^s)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h := krawtchouk_l1_bound h3 ho
  rw [he] at h
  calc
    _ = (p_o s o : ℝ)^2 * (a^2 * s) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    _ ≤ (p_o s o : ℝ)^2 * (4 * ((2*s).choose o : ℝ)) :=
      mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    _ = (2 * p_o s o : ℝ)^2 * ((2*s).choose o : ℝ) := by ring
    _ ≤ _ := h

private def last (hs : 3 ≤ s) : OddIndex s := ⟨s-2, by omega⟩

private lemma cost_one (hs : 3 ≤ s) (i : OddIndex s) :
    (p_o s (orderO i) : ℝ) * Real.sqrt s * s ≤
      ((2:ℝ)^s)^2 + (if i = last hs then ((2:ℝ)^s)^2 * s else 0) := by
  obtain ⟨h3, ho⟩ := ord_range i
  have hle : orderO i ≤ 2*s := by omega
  split
  next h =>
    have he : (2*s).choose (orderO i) = 2*s := by
      rw [show orderO i = 2*s - 1 by subst i; unfold orderO last; simp; omega,
        Nat.choose_symm (by omega), Nat.choose_one_right]
    have h1 := p_scaled h3 hle 1 (by rw [he]; push_cast; nlinarith [(Nat.cast_nonneg (α := ℝ) s)])
    rw [mul_one] at h1
    exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg s)).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  next h =>
    rw [add_zero]
    have hi : orderO i ≤ 2*s - 3 := by
      have hn : i.val ≠ s-2 := fun hh => h (Fin.ext hh)
      unfold orderO
      omega
    apply p_scaled h3 hle
    have hh : (s:ℝ)^3 ≤ 3 * ((2*s).choose (orderO i) : ℝ) := by
      exact_mod_cast choose_inner hs h3 hi
    nlinarith [Nat.cast_nonneg (α := ℝ) ((2*s).choose (orderO i))]

theorem total_p_bound (hs : 3 ≤ s) :
    (∑ i : OddIndex s, (p_o s (orderO i) : ℝ)) * Real.sqrt s ≤ 2 * ((2:ℝ)^s)^2 := by
  have h := sum_le_sum (s := univ) (fun i _ => cost_one hs i)
  rw [← sum_mul, ← sum_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, OddIndex, Fintype.card_fin] at h
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  apply le_of_mul_le_mul_right _ hs'
  have hl : ((s-1:ℕ):ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ((2:ℝ)^s))])

private lemma rows_cost (hs : 3 ≤ s) (i : OddIndex s) :
    (pack i).rows * 2^s ≤ 2^s + 4 * p_o s (orderO i) := by
  let p := p_o s (orderO i)
  let d := 2^s - 2*s
  have hd : 2^s ≤ 4*d := by
    have := power_margin hs
    unfold d
    omega
  calc
    _ ≤ (1 + p / d) * 2^s := Nat.mul_le_mul_right _ (pack i).count
    _ = 2^s + p / d * 2^s := by rw [add_mul, one_mul]
    _ ≤ 2^s + p / d * (4*d) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _
    _ = 2^s + 4 * (p / d * d) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.div_mul_le_self p d)) _

private lemma total_cost (hs : 3 ≤ s) :
    (totalRows s : ℝ) * 2^s ≤
      (s:ℝ) * 2^s + 4 * ∑ i : OddIndex s, (p_o s (orderO i) : ℝ) := by
  have h := sum_le_sum (s := univ) (fun i _ => rows_cost hs i)
  rw [← sum_mul, sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at h
  have hcard : Fintype.card (OddIndex s) ≤ s := by simp [OddIndex]
  have h' := h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) _)
  unfold totalRows
  exact_mod_cast h'

private lemma overhead (hs : 3 ≤ s) : (s:ℝ) * Real.sqrt s ≤ 2 * (2:ℝ)^s := by
  have h : s^2 ≤ 2 * 2^s := by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ s hs ih =>
      rw [pow_succ 2 s]
      nlinarith
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hr : Real.sqrt s ≤ (s:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  apply (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg s)).trans
  rw [← sq]
  exact_mod_cast h

theorem totalRows_bound (hs : 3 ≤ s) :
    (totalRows s : ℝ) * Real.sqrt s ≤ 10 * (2:ℝ)^s := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^s by positivity)
  have hc := mul_le_mul_of_nonneg_right (total_cost hs) (Real.sqrt_nonneg (s:ℝ))
  have ho := mul_le_mul_of_nonneg_right (overhead hs) (show (0:ℝ) ≤ 2^s by positivity)
  linarith only [hc, ho, total_p_bound hs]

/-- A uniform explicit constant, including the small cases s = 3 and s = 4. -/
theorem q_asymp_le (hs : 3 ≤ s) :
    (q_asymp s : ℝ) ≤ (2 + 40 / Real.sqrt s) * (2:ℝ)^s := by
  have h : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < s by omega))
  unfold q_asymp
  push_cast
  rw [add_mul, div_mul_eq_mul_div]
  apply add_le_add_right
  rw [le_div_iff₀ h]
  linarith only [totalRows_bound hs]

theorem asymptotic_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 3 ≤ s →
      (q_asymp s : ℝ) ≤ (2 + C / Real.sqrt s) * (2:ℝ)^s :=
  ⟨40, by norm_num, fun _ hs => q_asymp_le hs⟩

theorem q_asymp_lower (s : ℕ) : 2 ≤ (q_asymp s : ℝ) / (2:ℝ)^s := by
  rw [le_div_iff₀ (by positivity), q_asymp]
  push_cast
  exact le_add_of_nonneg_right (by positivity)

theorem q_asymp_tendsto :
    Tendsto (fun s : ℕ => (q_asymp s : ℝ) / (2:ℝ)^s) atTop (nhds 2) := by
  have hr : Tendsto (fun s : ℕ => Real.sqrt s) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun s : ℕ => 2 + 40 / Real.sqrt s) atTop (nhds 2) := by
    simpa using ((tendsto_const_nhds (x := (40:ℝ))).div_atTop hr).const_add 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall q_asymp_lower) ?_
  filter_upwards [eventually_ge_atTop 3] with s hs
  exact (div_le_iff₀ (by positivity)).mpr (q_asymp_le hs)

/-! ## The unrestricted minimum

We use the polynomial tests (3)--(4) of the paper. The even test pools each
cell with its transpose (thus doubling a diagonal). A finite order k means
that a common power (X − 1)^k factors out and some remaining component is
nonzero at 1. No relation between the two diagonal cells is required.
The blind selector makes the baseline an integer polynomial.
-/

def HasOrders (T : Bool → Bool → ℤ[X]) (base : ℤ[X])
    (e : EvenOrder s) (o : OddOrder s) : Prop :=
  (match e with
   | none => ∀ a b, T a b + T b a - 2*base = 0
   | some d => ∃ R : Bool → Bool → ℤ[X],
       (∀ a b, T a b + T b a - 2*base = (X-1)^(2*(d.val+1)) * R a b) ∧
       ∃ a b, (R a b).eval 1 ≠ 0) ∧
  (match o with
   | none => T false true = T true false
   | some i => ∃ R : ℤ[X], T false true - T true false = (X-1)^orderO i * R ∧
       R.eval 1 ≠ 0)

theorem selector_orders (hs : 3 ≤ s) : HasOrders (cell e o') (B s) e o' := by
  constructor
  · cases e with
    | none =>
      intro a b
      rw [histogram _ _ hs, histogram _ _ hs, evenPoly]
      ring
    | some d =>
      let k := 2*(d.val+1)
      refine ⟨fun a b => 2 * S a * S b * (-1)^(d.val+1) * (X+1)^(2*s-k), ?_, ?_⟩
      · intro a b
        rw [histogram _ _ hs, histogram _ _ hs, evenPoly, H_k]
        unfold k
        ring
      · refine ⟨false, false, ?_⟩
        simp [S, sign, eval_ofNat]
  · cases o' with
    | none =>
      rw [histogram _ _ hs, histogram _ _ hs, oddPoly]
      ring
    | some i =>
      refine ⟨4 * (X+1)^(2*s-orderO i), ?_, ?_⟩
      · rw [histogram _ _ hs, histogram _ _ hs, oddPoly, H_k]
        simp only [S, sign, Bool.false_eq_true, ↓reduceIte, map_neg, map_one]
        ring
      · simp [eval_ofNat]

section GeneralAlphabet

variable {A : Type} [Fintype A]

def globalCounts (s : ℕ) (W : A → A → ℤ) := ∑ x, ∑ y, level s (W x y)

def counts (s : ℕ) (W : A → A → ℤ) (f : A → Bool) (a b : Bool) : ℤ[X] :=
  ∑ x, ∑ y, if f x = a ∧ f y = b then level s (W x y) else 0

def Simultaneous (s : ℕ) (W : A → A → ℤ) : Prop :=
  (∀ x y, W x y = -W y x) ∧ (∀ x, ∑ y, W x y = 0) ∧ (∀ x y, |W x y| ≤ s) ∧
  ∃ base : ℤ[X], globalCounts s W = 4 * base ∧
    ∀ (e : EvenOrder s) (o : OddOrder s), ∃ f : A → Bool,
      (∀ a, #{x | f x = a} = Fintype.card A / 2) ∧ HasOrders (counts s W f) base e o

theorem simultaneous (hs : 3 ≤ s) : Simultaneous s (W_asymp s) := by
  refine ⟨W_asymp_skew, W_asymp_row_sum hs, W_asymp_bound, B s, H_div_four hs,
    fun e o => ⟨selector e o, ?_, selector_orders e o hs⟩⟩
  rw [alphabet_card]
  exact selector_balanced e o

/-- A degree bound leaves a constant quotient for the top order. -/
private lemma top_coeff (P : ℤ[X]) (hd : P.natDegree ≤ n) (hv : (X-1)^n ∣ P) :
    P = C (P.coeff n) * (X-1)^n := by
  obtain ⟨R, rfl⟩ := hv
  by_cases h : R = 0
  · simp [h]
  have hm : Monic ((X-1 : ℤ[X])^n) := by rw [← C_1]; exact (monic_X_sub_C _).pow _
  have hn : ((X-1 : ℤ[X])^n).natDegree = n := by
    rw [natDegree_pow, ← C_1, natDegree_X_sub_C, mul_one]
  rw [natDegree_mul hm.ne_zero h, hn] at hd
  rw [eq_C_of_natDegree_eq_zero (show R.natDegree = 0 by omega), mul_comm, coeff_C_mul]
  have hc : ((X-1 : ℤ[X])^n).coeff n = 1 := by
    have hl : ((X-1 : ℤ[X])^n).coeff ((X-1 : ℤ[X])^n).natDegree =
        ((X-1 : ℤ[X])^n).leadingCoeff := coeff_natDegree
    rw [hn] at hl
    exact hl.trans hm
  rw [hc, mul_one]

private lemma counts_degree (W : A → A → ℤ) (hb : ∀ x y, |W x y| ≤ s)
    (f : A → Bool) (a b : Bool) : (counts s W f a b).natDegree ≤ 2*s := by
  refine natDegree_sum_le_of_forall_le _ _ fun x _ =>
    natDegree_sum_le_of_forall_le _ _ fun y _ => ?_
  split
  · rw [level, natDegree_X_pow]
    have := (abs_le.mp (hb x y)).2
    omega
  · simp

private lemma counts_nonneg (W : A → A → ℤ) (f : A → Bool) (a b : Bool) (j : ℕ) :
    0 ≤ (counts s W f a b).coeff j := by
  simp only [counts, finsetSum_coeff]
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  split
  · rw [level, coeff_X_pow]
    split <;> decide
  · simp

private lemma counts_total (s : ℕ) (W : A → A → ℤ) (f : A → Bool) :
    counts s W f false false + counts s W f false true +
    counts s W f true false + counts s W f true true = globalCounts s W := by
  simp only [counts, globalCounts, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  cases f x <;> cases f y <;> simp

private lemma dominate {T : Bool → Bool → ℤ[X]} {base : ℤ[X]}
    (ht : T false false + T false true + T true false + T true true = 4*base)
    (hn : ∀ a b j, 0 ≤ (T a b).coeff j)
    (hk : ∀ a b, T a b - base = C ((T a b - base).coeff n) * (X-1)^n)
    (hv : ∃ a b, T a b ≠ base) (j : ℕ) :
    ((1 + X : ℤ[X])^n).coeff j ≤ base.coeff j := by
  let k := fun a b => (T a b - base).coeff n
  have hsum : k false false + k false true + k true false + k true true = 0 := by
    have hh := congrArg (fun p : ℤ[X] => p.coeff n) ht
    simp only [coeff_add, coeff_ofNat_mul] at hh
    simp only [k, coeff_sub]
    omega
  obtain ⟨a, b, hab⟩ := hv
  have hne : k a b ≠ 0 := by
    intro he
    have hh := hk a b
    change T a b - base = C (k a b) * _ at hh
    simp only [he, map_zero, zero_mul, sub_eq_zero] at hh
    exact hab hh
  have signs : (∃ x y, k x y < 0) ∧ (∃ x y, 0 < k x y) := by
    simp only [Bool.exists_bool]
    cases a <;> cases b <;> omega
  obtain ⟨⟨c,d,hc⟩, ⟨u,v,hu⟩⟩ := signs
  have bound (x y : Bool) : 0 ≤ base.coeff j +
      k x y * ((-1:ℤ)^(n-j) * n.choose j) := by
    have hh := hk x y
    rw [sub_eq_iff_eq_add', sub_eq_add_neg X, ← C_1, ← C_neg] at hh
    have h := hn x y j
    rw [hh, coeff_add, coeff_C_mul, coeff_X_add_C_pow] at h
    exact h
  rw [coeff_one_add_X_pow]
  rcases neg_one_pow_eq_or ℤ (n-j) with h | h
  · have hh := bound c d
    rw [h, one_mul] at hh
    have hm := mul_le_mul_of_nonneg_right (show k c d ≤ -1 by omega)
      (Int.natCast_nonneg (n.choose j))
    rw [neg_one_mul] at hm
    omega
  · have hh := bound u v
    rw [h, neg_one_mul, mul_neg] at hh
    have hm := mul_le_mul_of_nonneg_right (show 1 ≤ k u v by omega)
      (Int.natCast_nonneg (n.choose j))
    rw [one_mul] at hm
    omega

/-- Only the blind and (2s,∞) profiles are needed for the weak lower
bound. This gives the other half of the squeeze for the minimum. -/
theorem simultaneous_lower (hs : 3 ≤ s) {W : A → A → ℤ} (hW : Simultaneous s W) :
    2 * 2^s ≤ Fintype.card A := by
  obtain ⟨_, _, hb, base, hg, hall⟩ := hW
  let d : Fin s := ⟨s-1, by omega⟩
  obtain ⟨f, _, ⟨R, hr, ⟨a,b,hn⟩⟩, hsym⟩ := hall (some d) none
  let T := counts s W f
  have hcomm (x y : Bool) : T y x = T x y := by
    cases x <;> cases y
    · rfl
    · exact Eq.symm hsym
    · exact hsym
    · rfl
  have hbase : base.natDegree ≤ 2*s := by
    have h : (globalCounts s W).natDegree ≤ 2*s := by
      refine natDegree_sum_le_of_forall_le _ _ fun x _ =>
        natDegree_sum_le_of_forall_le _ _ fun y _ => ?_
      rw [level, natDegree_X_pow]
      have := (abs_le.mp (hb x y)).2
      omega
    rw [hg, show (4:ℤ[X]) = C 4 by simp, natDegree_C_mul (by decide : (4:ℤ) ≠ 0)] at h
    exact h
  have he (x y : Bool) : 2 * (T x y - base) = (X-1)^(2*s) * R x y := by
    have h : T x y + T y x - 2*base = (X-1)^(2*(d.val+1)) * R x y := hr x y
    rw [hcomm x y, show d.val + 1 = s by unfold d; simp; omega] at h
    rw [mul_sub, two_mul, h]
  have hk (x y : Bool) : T x y - base =
      C ((T x y - base).coeff (2*s)) * (X-1)^(2*s) := by
    have hd : (2 * (T x y - base)).natDegree ≤ 2*s := by
      rw [show (2:ℤ[X]) = C 2 by simp, natDegree_C_mul (by decide : (2:ℤ) ≠ 0)]
      exact (natDegree_sub_le _ _).trans (max_le (counts_degree W hb f x y) hbase)
    have h := top_coeff _ hd ⟨R x y, he x y⟩
    rw [coeff_ofNat_mul, map_mul, map_ofNat, mul_assoc] at h
    exact mul_left_cancel₀ (by norm_num : (2:ℤ[X]) ≠ 0) h
  have hv : T a b ≠ base := by
    intro heq
    have h := he a b
    have hnz : (X-1 : ℤ[X])^(2*s) ≠ 0 :=
      pow_ne_zero _ (by rw [← C_1]; exact X_sub_C_ne_zero _)
    have hz : R a b = 0 := (mul_eq_zero.mp (by rw [← h, heq, sub_self, mul_zero])).resolve_left hnz
    exact hn (by rw [hz, eval_zero])
  have hc := dominate (T := T) ((counts_total s W f).trans hg)
    (counts_nonneg W f) hk ⟨a,b,hv⟩
  have hp : (2:ℤ)^(2*s) ≤ base.eval 1 := by
    have hh : 0 ≤ (base - (1+X)^(2*s)).eval 1 := by
      rw [eval_eq_sum]
      apply sum_nonneg
      intro j _
      simpa only [one_pow, mul_one, coeff_sub] using
        (sub_nonneg.mpr (hc j))
    rwa [eval_sub, eval_pow, eval_add, eval_X, eval_one, one_add_one_eq_two, sub_nonneg] at hh
  have hm := congrArg (fun p : ℤ[X] => p.eval 1) hg
  simp only [globalCounts, level, eval_finsetSum, eval_pow, eval_X, one_pow, sum_const,
    card_univ, nsmul_eq_mul, mul_one, eval_mul, eval_ofNat] at hm
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  have h : (2 * (2:ℤ)^s)^2 ≤ (Fintype.card A : ℤ)^2 := by
    rw [mul_comm 2 s, pow_mul] at hp
    rw [mul_pow, sq (Fintype.card A : ℤ), hm]
    norm_num
    linarith
  exact_mod_cast h

end GeneralAlphabet

/-- All feasible alphabet sizes for the polynomial order problem. -/
def feasible (s : ℕ) : Set ℕ :=
  {q | ∃ (A : Type) (_ : Fintype A) (W : A → A → ℤ),
    Fintype.card A = q ∧ Simultaneous s W}

def q_s (s : ℕ) : ℕ := sInf (feasible s)

theorem q_asymp_feasible (hs : 3 ≤ s) : q_asymp s ∈ feasible s :=
  ⟨Alphabet s, inferInstance, W_asymp s, alphabet_card s, simultaneous hs⟩

theorem q_s_bounds (hs : 3 ≤ s) : 2 * 2^s ≤ q_s s ∧ q_s s ≤ q_asymp s := by
  have h := q_asymp_feasible hs
  refine ⟨?_, Nat.sInf_le h⟩
  have hm : q_s s ∈ feasible s := Nat.sInf_mem ⟨_, h⟩
  obtain ⟨A, inst, W, hcard, hW⟩ := hm
  rw [← hcard]
  exact simultaneous_lower hs hW

theorem q_s_upper (hs : 3 ≤ s) :
    (q_s s : ℝ) ≤ (2 + 40 / Real.sqrt s) * (2:ℝ)^s :=
  (Nat.cast_le.mpr (q_s_bounds hs).2).trans (q_asymp_le hs)

theorem q_s_tendsto :
    Tendsto (fun s : ℕ => (q_s s : ℝ) / (2:ℝ)^s) atTop (nhds 2) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q_asymp_tendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with s hs
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (q_s_bounds hs).1
  · filter_upwards [eventually_ge_atTop 3] with s hs
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (q_s_bounds hs).2) (by positivity)

/-- The upper bound and limit of Theorem 2, for the unrestricted minimum. -/
theorem theorem_two :
    (∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 3 ≤ s →
      (q_s s : ℝ) ≤ (2 + C / Real.sqrt s) * (2:ℝ)^s) ∧
    Tendsto (fun s : ℕ => (q_s s : ℝ) / (2:ℝ)^s) atTop (nhds 2) :=
  ⟨⟨40, by norm_num, fun _ hs => q_s_upper hs⟩, q_s_tendsto⟩

#print axioms H_odd_antirecip
#print axioms H_odd_center
#print axioms H_first_moment
#print axioms twice_p_o
#print axioms orthogonal
#print axioms charSum_sq
#print axioms U_o_second_moment
#print axioms charSum_gen
#print axioms charSum_by_weight
#print axioms U_o_l1
#print axioms U_o_cauchy
#print axioms krawtchouk_l1_bound
#print axioms V_card
#print axioms V_range
#print axioms V_zero
#print axioms V_histogram
#print axioms minimal_zero_sum_bound
#print axioms zero_sum_partition
#print axioms capacity
#print axioms zero_sum_packing
#print axioms Pack.hist
#print axioms alphabet_card
#print axioms W_asymp_skew
#print axioms W_asymp_bound
#print axioms W₀_row_sum
#print axioms W_E_row_sum
#print axioms W_asymp_row_sum
#print axioms selector_balanced
#print axioms even_square
#print axioms cross_rectangles
#print axioms H_symmetric
#print axioms H_at_one
#print axioms H_positive
#print axioms normalizer_even
#print axioms H_eval_exp
#print axioms histogram_four
#print axioms H_div_four
#print axioms histogram
#print axioms total_p_bound
#print axioms totalRows_bound
#print axioms q_asymp_le
#print axioms asymptotic_upper
#print axioms q_asymp_lower
#print axioms q_asymp_tendsto
#print axioms selector_orders
#print axioms simultaneous
#print axioms simultaneous_lower
#print axioms q_asymp_feasible
#print axioms q_s_bounds
#print axioms q_s_upper
#print axioms q_s_tendsto
#print axioms theorem_two

end DetectionOrders.AsymptoticUpper

end
