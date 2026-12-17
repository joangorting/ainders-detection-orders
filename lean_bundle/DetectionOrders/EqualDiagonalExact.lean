import DetectionOrders.EqualDiagonal
import DetectionOrders.EqualDiagonalLower
import DetectionOrders.SecondOrderExact
import DetectionOrders.SharpLowerBound
import DetectionOrders.AsymptoticUpper
import DetectionOrders.Bridge

/-!
# The equal-diagonal constant is 3/4

For both minima we first bound the correction by 3T/(4M) with error
O(M/s), where M = 2^s and T is the central binomial coefficient.

* The lower bound tests the two top cuts against the score parity matrix.
  It charges the mixed difference at each exponent and counts the pairs
  of flipped endpoints separately.
* The upper bound uses a four-quadrant cyclic core. The two labelings give
  the same odd contribution. A switch cancels or doubles it, and attached
  rows realize the other orders with equal diagonal counts.
* The Wallis estimates in `SecondOrderExact` give the square-root
  normalization and an explicit common threshold of 1024.
-/

noncomputable section
namespace DetectionOrders.EqualDiagonalExact
open Finset Filter Polynomial Real AsymptoticUpper EqualDiagonal SecondOrderExact
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
variable {s : ℕ}

/-! ## The two cuts and the parity split -/

section Lower
variable {A : Type} [Fintype A] {W : A → A → ℤ}
  {f g : A → Bool} {P : A → A → ℤ}

private def IsSign (z : ℤ) := z = 1 ∨ z = -1

private def cut (f : A → Bool) (x y : A) := sign (f x) * sign (f y)
private def corr (f g : A → Bool) := ∑ x, sign (f x) * sign (g x)

omit [Fintype A] in
private lemma cut_sign (f : A → Bool) (x y : A) : IsSign (cut f x y) := by
  unfold IsSign cut
  cases f x <;> cases f y <;> decide

private def total (P : A → A → ℤ) := ∑ x, ∑ y, P x y

private def form (P : A → A → ℤ) (f : A → Bool) :=
  total fun x y => P x y * cut f x y

private lemma total_bound {U V : A → A → ℤ} (he : ∀ x y, |U x y| ≤ V x y) :
    |total U| ≤ total V :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => he x y))

private lemma total_add (U V : A → A → ℤ) :
    total (fun x y => U x y + V x y) = total U + total V := by
  simp only [total, sum_add_distrib]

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

private lemma total_pair (f g : A → Bool) :
    total (fun x y => cut f x y * cut g x y) = corr f g ^ 2 := by
  have he (x y : A) : cut f x y * cut g x y =
      sign (f x) * sign (g x) * (sign (f y) * sign (g y)) := by unfold cut; ring
  simp only [he, total_outer, corr, sq]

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

variable {base : ℤ[X]} {d : Fin s} {o : OddOrder s}

private def parityMatrix (s : ℕ) (W : A → A → ℤ) (x y : A) : ℤ :=
  (-1) ^ ((s : ℤ) + W x y).toNat

private lemma sum_cells (s : ℕ) (W : A → A → ℤ) (f : A → Bool) :
    counts s W f false false + counts s W f false true +
      counts s W f true false + counts s W f true true = globalCounts s W := by
  simp only [counts, globalCounts, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  cases f x <;> cases f y <;> simp

private lemma degree_cell (hb : ∀ x y, |W x y| ≤ s) (f : A → Bool) (a b : Bool) :
    (counts s W f a b).natDegree ≤ 2 * s := by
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

private lemma top_data (hd : d.val + 1 = s) (hb : ∀ x y, |W x y| ≤ s)
    (hg : globalCounts s W = 4 * base)
    (ho : HasOrders (counts s W f) base (some d) o)
    (he : counts s W f false false = counts s W f true true)
    (hq : (Fintype.card A : ℤ)^2 < 8 * (M s : ℤ)^2) :
    ∃ k : ℤ, IsSign k ∧ counts s W f false false = base + C k * H_k s (2*s) ∧
      form (parityMatrix s W) f = 4*k*(M s : ℤ)^2 := by
  obtain ⟨hdv,hn⟩ := top_diagonals hd hg ho
  let R := counts s W f false false - base
  let k := R.leadingCoeff
  have hnz : k ≠ 0 := leadingCoeff_ne_zero.mpr
    (sub_ne_zero.mpr (fun h => hn ⟨h,he.symm.trans h⟩))
  have hr : R = C k * (X-1)^(2*s) := by
    refine eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le ?_ (hdv false) ?_
    · rw [← C_1]; exact (monic_X_sub_C _).pow _
    rw [natDegree_pow, ← C_1, natDegree_X_sub_C, mul_one]
    exact (natDegree_sub_le _ _).trans (max_le (degree_cell hb _ _ _) (degree_base hb hg))
  have hf : form (parityMatrix s W) f = 4*k*(M s : ℤ)^2 := by
    rw [eval_form hg he, ← eval_sub]
    change 4 * R.eval (-1) = _
    rw [hr,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_one,
        show (-1:ℤ)-1 = -2 by decide, (even_two_mul s).neg_pow, mul_comm 2 s,pow_mul,M]
    push_cast
    ring
  refine ⟨k,?_,?_,hf⟩
  · have hu : |form (parityMatrix s W) f| ≤ (Fintype.card A:ℤ)^2 := by
      have hh := total_bound (U := fun x y => parityMatrix s W x y * cut f x y)
        (V := fun _ _ => 1) (fun x y => by
          rcases cut_sign f x y with h|h <;> simp [h,parityMatrix,abs_pow])
      rw [total_const,one_mul] at hh
      exact hh
    rw [hf,abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<4),abs_of_nonneg (sq_nonneg (M s:ℤ))] at hu
    have : |k| < 2 := by
      by_contra! h
      linarith only [hu,hq,mul_le_mul_of_nonneg_right h (sq_nonneg (M s:ℤ))]
    have := abs_lt.mp this
    unfold IsSign
    omega
  · rw [H_k,Nat.sub_self,pow_zero,mul_one,← hr]
    unfold R
    ring

private def skewPart (s : ℕ) (W : A → A → ℤ) (g : A → Bool) :=
  counts s W g false true - counts s W g true false

private lemma odd_factor (hs : 3 ≤ s) (hsk : ∀ x y, W x y = - W y x)
    (hb : ∀ x y, |W x y| ≤ s)
    (hg : globalCounts s W = 4 * base)
    (he : counts s W g false false = counts s W g true true)
    {i : OddIndex s} (hi : orderO i = top s)
    (ho : HasOrders (counts s W g) base (some d) (some i)) :
    ∃ l : ℤ, l ≠ 0 ∧ skewPart s W g = 2 * (C l * H_k s (top s)) := by
  obtain ⟨L,hL,hne⟩ := ho.2
  rw [hi] at hL
  let R := counts s W g false true + counts s W g false false - 2*base
  have hR : 2*R = skewPart s W g := by
    unfold R skewPart
    linear_combination (sum_cells s W g).trans hg + he
  have hm : Monic ((X-1:ZP)^top s) := by rw [← C_1]; exact (monic_X_sub_C _).pow _
  have hn : Monic (X+1:ZP) := by rw [← C_1]; exact monic_X_add_C _
  have hv : (X-1)^top s ∣ R := Bridge.half_dvd ⟨L,hR.trans hL⟩
  have hnz : R ≠ 0 := by
    intro hz
    have h := hR.trans hL
    rw [hz,mul_zero] at h
    exact hne (by rw [(mul_eq_zero.mp h.symm).resolve_left hm.ne_zero,eval_zero])
  have hz : (skewPart s W g).eval (-1) = 0 := by
    rw [skewPart,eval_sub,sub_eq_zero]
    simp only [counts,eval_finsetSum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [and_comm]
    split
    · rw [level,level,eval_pow,eval_pow,eval_X]
      have h := abs_le.mp (hb x y)
      have hh : ((s:ℤ)+W y x).toNat + ((s:ℤ)+W x y).toNat = 2*s := by
        rw [hsk y x]; omega
      apply mul_right_cancel₀ (pow_ne_zero ((s:ℤ)+W x y).toNat (by decide : (-1:ℤ) ≠ 0))
      rw [← pow_add,hh,← pow_add,(even_two_mul s).neg_one_pow,
        (Even.add_self _).neg_one_pow]
    · rfl
  have hdv : (X-1)^top s * (X+1) ∣ R := by
    obtain ⟨U,hu⟩ := hv
    rw [← hR,hu,eval_mul,eval_ofNat,eval_mul,eval_pow,eval_sub,eval_X,eval_one] at hz
    have h0 := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by decide))).resolve_left
      (pow_ne_zero _ (by decide))
    rw [hu]
    apply mul_dvd_mul_left
    simpa using (dvd_iff_isRoot.mpr (IsRoot.def.mpr h0))
  refine ⟨R.leadingCoeff,leadingCoeff_ne_zero.mpr hnz,?_⟩
  rw [← hR,H_k,show 2*s-top s = 1 by unfold top; omega,pow_one]
  congr 1
  refine eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (hm.mul hn) hdv ?_
  rw [natDegree_mul hm.ne_zero hn.ne_zero,natDegree_pow,← C_1,natDegree_X_sub_C,
    natDegree_X_add_C,mul_one,show top s + 1 = 2*s by unfold top; omega]
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le (degree_cell hb _ _ _) (degree_cell hb _ _ _)))
    ((natDegree_mul_le).trans (by simpa using degree_base hb hg)))

private def flipBit (f g : A → Bool) (x : A) : ℤ := if f x = g x then 0 else 1
private def revBit (f g : A → Bool) (x y : A) : ℤ :=
  if f x = f y then 0 else flipBit f g x * flipBit f g y
private def reversals (s : ℕ) (W : A → A → ℤ) (f g : A → Bool) (k : ℕ) :=
  total fun x y => revBit f g x y * (level s (W x y)).coeff k

private lemma rev_sum (s : ℕ) (W : A → A → ℤ) (f g : A → Bool) :
    2 * ∑ k ∈ range (2*s+1), reversals s W f g k ≤ (∑ x, flipBit f g x)^2 := by
  let u := flipBit f g
  let z := fun x => u x * sign (f x)
  have he (x y : A) : 2*revBit f g x y = u x * u y - z x * z y := by
    unfold revBit z u
    cases f x <;> cases f y <;> simp [sign] <;> ring
  have ht : (∑ k ∈ range (2*s+1), reversals s W f g k) ≤ total (revBit f g) := by
    unfold reversals total
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    have hp : 0 ≤ revBit f g x y := by unfold revBit flipBit; split_ifs <;> decide
    simp only [level,coeff_X_pow,mul_ite,mul_one,mul_zero,sum_ite_eq']
    split <;> first | exact le_rfl | exact hp
  have h2 : 2*total (revBit f g) = (∑ x, u x)^2 - (∑ x, z x)^2 := by
    rw [← total_scale]
    rw [sq,sq,← total_outer,← total_outer]
    simp only [he,total,sum_sub_distrib]
  change _ ≤ (∑ x, u x)^2
  linarith only [ht,h2,sq_nonneg (∑ x, z x)]

private lemma rev_nonneg (s : ℕ) (W : A → A → ℤ) (f g : A → Bool) (k : ℕ) :
    0 ≤ reversals s W f g k := by
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  simp only [revBit,flipBit,level,coeff_X_pow]
  split_ifs <;> decide

/-- Only mixed pairs with both endpoints flipped can contribute twice
without occurring in a diagonal cell. -/
private lemma one_flip (s : ℕ) (W : A → A → ℤ) (f g : A → Bool) (k : ℕ) :
    |(skewPart s W g).coeff k - (skewPart s W f).coeff k| ≤
      (counts s W f false false).coeff k + (counts s W f true true).coeff k +
      (counts s W g false false).coeff k + (counts s W g true true).coeff k +
      2 * reversals s W f g k := by
  simp only [skewPart,coeff_sub,counts,finsetSum_coeff,reversals,total,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  refine total_bound fun x y => ?_
  simp only [revBit,flipBit,level]
  cases f x <;> cases f y <;> cases g x <;> cases g y <;>
    simp [coeff_X_pow] <;> split <;> decide

private lemma cell_nn (s : ℕ) (W : A → A → ℤ) (g : A → Bool) (a b : Bool) (k : ℕ) :
    0 ≤ (counts s W g a b).coeff k := by
  simp only [counts,finsetSum_coeff]
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split
  · rw [level,coeff_X_pow]; split <;> decide
  · simp

/-- The mixed cells charge four units in one parity. In the other parity
the diagonal cells charge two units, up to the cost of reversals. -/
private def charge (s : ℕ) (k : ℤ) (j : ℕ) :=
  (3+k*(-1)^j) * |(H_k s (top s)).coeff j|

private lemma point_cost (hg : globalCounts s W = 4*base) {k l : ℤ}
    (hk : IsSign k) (hl : l ≠ 0)
    (hf : counts s W f false false = base + C k * H_k s (2*s))
    (hf' : counts s W f false false = counts s W f true true)
    (h0 : counts s W f false true = counts s W f true false)
    (hc : counts s W g false false = base + C k * H_k s (2*s))
    (hc' : counts s W g false false = counts s W g true true)
    (hd : skewPart s W g = 2 * (C l * H_k s (top s))) {j : ℕ} (hj : j ≤ 2*s) :
    charge s k j ≤ 4 * (base.coeff j - (H_k s 0).coeff j) + 2 * reversals s W f g j := by
  have hu : 2 * |(H_k s (top s)).coeff j| ≤ |(skewPart s W g).coeff j| := by
    rw [hd,two_mul (C l * _),coeff_add,coeff_C_mul,← two_mul,abs_mul,abs_mul,
      abs_of_pos (by decide : (0:ℤ) < 2)]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _)
      (Int.one_le_abs hl)) (by decide)
  have hdg : (counts s W g false false).coeff j =
      base.coeff j + k * (-1)^j * (2*s).choose j := by
    rw [hc,coeff_add,coeff_C_mul,last_coeff hj,mul_assoc]
  have hsg : k * (-1)^j = 1 ∨ k * (-1)^j = -1 := by
    rcases hk with rfl|rfl <;> rcases neg_one_pow_eq_or ℤ j with t|t <;> rw [t] <;> decide
  unfold charge
  rw [zero_coeff]
  rcases hsg with ht|ht
  · have hs := congrArg (fun U : ZP => U.coeff j) ((sum_cells s W g).trans hg)
    simp only [coeff_add,← hc',hdg,ht,show (4:ZP) = C 4 by simp,coeff_C_mul] at hs
    rw [ht]
    rw [skewPart,coeff_sub] at hu
    have hab : |(counts s W g false true).coeff j - (counts s W g true false).coeff j| ≤
        (counts s W g false true).coeff j + (counts s W g true false).coeff j := by
      rw [abs_le]
      constructor <;> linarith only [cell_nn s W g false true j,cell_nn s W g true false j]
    have := rev_nonneg s W f g j
    omega
  · have ht' := one_flip s W f g j
    rw [show skewPart s W f = 0 by rw [skewPart,h0,sub_self],coeff_zero,sub_zero,
      ← hf',← hc',hf,← hc,hdg,ht] at ht'
    rw [ht]
    omega

private lemma charge_sum (hs : 3 ≤ s) {k : ℤ} (hk : IsSign k) :
    (3*(2*(s:ℤ)-1)-1)*T s ≤
      (2*(s:ℤ)-1) * ∑ j ∈ range (2*s+1), charge s k j := by
  have ht : top s ≤ 2*s := Nat.sub_le _ _
  have hmid : charge s k s = 0 := by
    simp [charge,H_odd_center (top_odd (by omega : 1 ≤ s)) ht]
  have hpair (i : ℕ) (hi : i ∈ range s) :
      charge s k (s+i+1) + charge s k (2*s-(s+i+1)) =
        6*(v s i:ℤ) + (2*k*(-1)^(s+1))*((-1)^i*v s i) := by
    have hu := mem_range.mp hi
    have he : (-1:ℤ)^(2*s-(s+i+1)) = (-1)^(s+i+1) := by
      apply mul_right_cancel₀ (pow_ne_zero (s+i+1) (by decide : (-1:ℤ) ≠ 0))
      rw [← pow_add,Nat.sub_add_cancel (by omega),← pow_add,(even_two_mul s).neg_one_pow,
        (Even.add_self _).neg_one_pow]
    unfold charge
    rw [H_odd_antirecip (top_odd (by omega : 1 ≤ s)) ht (by omega),abs_neg,he,
      show (H_k s (top s)).coeff (s+i+1) = _ from top_coeff (by omega) hu,
      abs_mul,sg,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (Int.natCast_nonneg _),
      show s+i+1 = s+1+i by omega,pow_add]
    ring
  rw [split_center,hmid,zero_add,sum_congr rfl hpair,sum_add_distrib,← mul_sum,← mul_sum,
    ← Nat.cast_sum,← parity_add,← parity_sub]
  obtain ⟨ha,hb,hc⟩ := v_totals (by omega : 2 ≤ s)
  have he : 2*((pF s:ℤ)+pC s) = T s := by exact_mod_cast ha
  have hd : 2*(2*(s:ℤ)-1)*((pF s:ℤ)-pC s) = T s := by
    have ht := congrArg (Nat.cast (R := ℤ)) hc
    push_cast [Nat.cast_sub hb,Nat.cast_sub (show 1 ≤ 2*s by omega)] at ht
    exact ht
  change _ ≤ (2*(s:ℤ)-1) * (6*((pF s+pC s:ℕ):ℤ) +
    2*k*(-1)^(s+1)*((pF s:ℤ)-pC s))
  rw [Nat.cast_add]
  rcases hk with rfl|rfl <;> rcases neg_one_pow_eq_or ℤ (s+1) with t|t <;>
    rw [t] <;> linarith only [congrArg ((2*(s:ℤ)-1)*·) he,hd,Int.natCast_nonneg (T s)]

private lemma orient_cut (f g : A → Bool) (s : ℕ) (W : A → A → ℤ)
    (he : counts s W f false false = counts s W f true true)
    (hm : counts s W f false true = counts s W f true false) :
    ∃ u : A → Bool, 0 ≤ corr u g ∧ counts s W u = counts s W f ∧
      form (parityMatrix s W) u = form (parityMatrix s W) f := by
  by_cases h : 0 ≤ corr f g
  · exact ⟨f,h,rfl,rfl⟩
  let u := fun x => !(f x)
  have hs (x) : sign (u x) = -sign (f x) := by unfold u; cases f x <;> decide
  refine ⟨u,?_,?_,?_⟩
  · have : corr u g = -corr f g := by simp [corr,hs]
    rw [this]; omega
  · funext a b
    have ht : counts s W u a b = counts s W f (!a) (!b) := by
      unfold counts
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      unfold u
      cases f x <;> cases f y <;> cases a <;> cases b <;> simp
    rw [ht]
    cases a <;> cases b <;> simp [he,hm]
  · simp [form,cut,hs]

/-- Equation (2), with denominators cleared. Here q² − 4M² is 4Δ.
The distance witness counts the flips after orienting the first cut. -/
theorem eq_diag_finite_lower (hs : 3 ≤ s)
    (hw : SimultaneousTopEqDiag s (by omega) W)
    (hq : (Fintype.card A : ℤ)^2 < 8 * (M s:ℤ)^2) :
    ∃ h : ℤ, 0 ≤ h ∧ h * Fintype.card A ≤ (Fintype.card A:ℤ)^2 - 4*(M s:ℤ)^2 ∧
      (3*(2*(s:ℤ)-1)-1)*T s ≤
        (2*(s:ℤ)-1) * ((Fintype.card A:ℤ)^2 - 4*(M s:ℤ)^2 + h^2) := by
  obtain ⟨hsk,_,hb,B,hB,hall⟩ := hw
  let d : Fin s := ⟨s-1,by omega⟩
  let i : OddIndex s := ⟨s-2,by omega⟩
  have hd : d.val+1 = s := by unfold d; simp; omega
  obtain ⟨f,_,hf,ef⟩ := hall (some d) none
  obtain ⟨g,_,hg,eg⟩ := hall (some d) (some i)
  have he := ef ⟨rfl,.inl rfl⟩
  have he' := eg ⟨rfl,.inr rfl⟩
  have h0 : counts s W f false true = counts s W f true false := hf.2
  obtain ⟨k,hk,hf1,hf2⟩ := top_data hd hb hB hf he hq
  obtain ⟨k',hk',hg1,hg2⟩ := top_data hd hb hB hg he' hq
  obtain ⟨l,hl,hl'⟩ := odd_factor hs hsk hb hB he' (by unfold orderO i top; simp; omega) hg
  obtain ⟨u,hu,hu',hu''⟩ := orient_cut f g s W he h0
  have hp (x y) : IsSign (parityMatrix s W x y) := neg_one_pow_eq_or _ _
  have hkEq : k' = k := by
    have hz := pair_estimate hp u g (e := -1) (.inr rfl)
    rw [hu'',hf2,hg2] at hz
    obtain ⟨hn,hp'⟩ := abs_le.mp hz
    rcases hk with h|h <;> rcases hk' with t|t <;> rw [t,h] at hn hp' ⊢ <;>
      first | rfl | exfalso; linarith only [hn,hp',sq_nonneg (corr u g),hq]
  subst k'
  let r := ∑ x, flipBit u g x
  have hr : 0 ≤ r := sum_nonneg fun x _ => by unfold flipBit; split <;> decide
  refine ⟨r,hr,?_,?_⟩
  · have hc : corr u g = (Fintype.card A:ℤ) - 2*r := by
      have hh (x) : sign (u x) * sign (g x) = 1 - 2*flipBit u g x := by
        unfold flipBit; cases u x <;> cases g x <;> decide
      simp [corr,hh,sum_sub_distrib,← mul_sum,r]
    have hz := pair_estimate hp u g (e := 1) (.inl rfl)
    rw [hu'',hf2,hg2] at hz
    obtain ⟨hn,hp'⟩ := abs_le.mp hz
    have hprod := mul_nonneg hr hu
    rw [hc] at hn hp' hprod
    rcases hk with t|t <;> rw [t] at hn hp' <;> linarith only [hn,hp',hprod]
  · have hpt (j) (hj : j ∈ range (2*s+1)) :=
      point_cost hB hk hl (f := u) (by rw [hu',hf1]) (by rw [hu',he]) (by rw [hu',h0])
        hg1 he' hl' (show j ≤ 2*s by have := mem_range.mp hj; omega)
    have ht := sum_le_sum hpt
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,
      sum_coeff (j := 0) (by omega)] at ht
    simp only [↓reduceIte] at ht
    have htotal : 4 * (∑ j ∈ range (2*s+1), B.coeff j) = (Fintype.card A:ℤ)^2 := by
      have h := eval_eq_sum_range' (p := B) (n := 2*s+1) (by have := degree_base hb hB; omega) (1:ℤ)
      simp only [one_pow,mul_one] at h
      rw [← h]
      have ht := congrArg (eval (1:ℤ)) hB
      simpa [globalCounts,eval_finsetSum,level,sq,eval_ofNat] using ht.symm
    apply (charge_sum hs hk).trans
    apply mul_le_mul_of_nonneg_left _ (by omega)
    have hr' : 2 * ∑ j ∈ range (2*s+1), reversals s W u g j ≤ r^2 := rev_sum _ _ _ _
    linarith only [ht,htotal,hr']

/-- The same finite bound in the notation of the report. -/
theorem eq_diag_finite_lower_real (hs : 3 ≤ s)
    (hw : SimultaneousTopEqDiag s (by omega) W)
    (hq : ((Fintype.card A:ℝ) / 2)^2 < 2*(2^s:ℝ)^2) :
    let q : ℝ := Fintype.card A
    let Δ := (q/2)^2 - (2^s:ℝ)^2
    let t : ℝ := (2*s).choose s
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 4*Δ/q ∧
      3*t/4 - t/(4*(2*(s:ℝ)-1)) ≤ Δ + h^2/4 := by
  have hc : (Fintype.card A:ℤ)^2 < 8*(M s:ℤ)^2 := by
    have hu : (Fintype.card A:ℝ)^2 < 8*(2^s:ℝ)^2 := by linarith
    unfold M
    exact_mod_cast hu
  obtain ⟨h,hh,hd,hf⟩ := eq_diag_finite_lower hs hw hc
  have hp : (0:ℝ) < Fintype.card A := by
    have hu := simultaneous_lower hs (topEq_imp_simultaneous _ hw)
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < 2*2^s) hu
  have hd' : (h:ℝ)*Fintype.card A ≤ (Fintype.card A:ℝ)^2 - 4*(2^s:ℝ)^2 := by
    unfold M at hd
    exact_mod_cast hd
  have hf' : (3*(2*(s:ℝ)-1)-1)*((2*s).choose s : ℝ) ≤
      (2*(s:ℝ)-1) * ((Fintype.card A:ℝ)^2 - 4*(2^s:ℝ)^2 + (h:ℝ)^2) := by
    unfold M T at hf
    exact_mod_cast hf
  dsimp only
  refine ⟨h,by exact_mod_cast hh,(le_div_iff₀ hp).mpr (by linarith only [hd']),?_⟩
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hpos : 0 < 2*(s:ℝ)-1 := by linarith
  field_simp
  linarith only [hf']

end Lower

/-! ## The quadrant length and integer matching counts

Offsets are zero based. Thus `Even i` means that the score i+1 is odd.
The matching count p is parametrized by p = 3b + 2a.
-/

def Fits (s n : ℕ) := (M s)^2 + pC s ≤ 4*n^2
instance (s n : ℕ) : Decidable (Fits s n) := by unfold Fits; infer_instance

private lemma enough (hs : 1024 ≤ s) : Fits s (M s) := by
  have := (v_totals (show 2 ≤ s by omega)).1
  have := (margins hs).2.2.1
  unfold Fits
  omega

/-- The ceiling of √(M² + V_ev) / 2. -/
def quadrant (s : ℕ) (hs : 1024 ≤ s) := Nat.find (show ∃ n, Fits s n from ⟨_,enough hs⟩)

lemma quadrant_spec (hs : 1024 ≤ s) :
    let n := quadrant s hs
    Fits s n ∧ M s ≤ 2*n ∧ n ≤ M s ∧ 4*n*M s ≤ 2*(M s)^2 + pC s + 4*M s := by
  let n := quadrant s hs
  have h : Fits s n := Nat.find_spec (show ∃ n, Fits s n from ⟨_,enough hs⟩)
  have hl : M s ≤ 2*n := by
    unfold Fits at h
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
  have hu : n ≤ M s := Nat.find_min' (show ∃ n, Fits s n from ⟨_,enough hs⟩) (enough hs)
  have hp := M_pos s
  have hm : ¬Fits s (n-1) := Nat.find_min (show ∃ n, Fits s n from ⟨_,enough hs⟩)
    (show n-1 < n by omega)
  refine ⟨h,hl,hu,?_⟩
  unfold Fits at hm
  have hsq : 4*(n-1)*M s ≤ 4*(n-1)^2+(M s)^2 := by nlinarith [sq_nonneg ((2:ℤ)*(n-1:ℕ)-M s)]
  change 4*n*M s ≤ _
  linarith only [hm,hsq,congrArg (· * M s) (show n-1+1 = n by omega)]

def wt (s i : ℕ) := sg s i * ↑(i+1 : ℕ)
def pile (s : ℕ) (u : ℕ → ℕ) : Bag :=
  ∑ i ∈ range s, Multiset.replicate (u i) (wt s i)
def moment (s : ℕ) (u : ℕ → ℕ) := ∑ i ∈ range s, (u i : ℤ) * wt s i

lemma pile_card (s : ℕ) (u) : (pile s u).card = ∑ i ∈ range s, u i := by
  simp [pile,Multiset.card_sum]

lemma pile_sum (s : ℕ) (u) : (pile s u).sum = moment s u := by
  change Multiset.sumAddMonoidHom _ = _
  simp [pile,map_sum,Multiset.sum_replicate,moment]

lemma wt_abs (s i : ℕ) : |wt s i| = ↑(i+1:ℕ) := by
  rw [wt,abs_mul,show |sg s i| = 1 by simp [sg,abs_pow],one_mul,abs_of_nonneg (by positivity)]

lemma pile_range (s : ℕ) (u) (w) (hw : w ∈ pile s u) : w ≠ 0 ∧ |w| ≤ s := by
  obtain ⟨i,hi,h⟩ := Multiset.mem_sum.mp hw
  rw [(Multiset.mem_replicate.mp h).2]
  have := mem_range.mp hi
  rw [← abs_pos,wt_abs]
  omega

lemma pile_split {u w b : ℕ → ℕ} (he : ∀ i < s, u i + w i = b i) :
    pile s u + pile s w = pile s b := by
  rw [pile,pile,pile,← sum_add_distrib]
  exact sum_congr rfl fun i hi => by rw [← he i (mem_range.mp hi),Multiset.replicate_add]

lemma full_moment (hs : 3 ≤ s) : moment s (v s) = 0 := by
  rw [← pile_sum,show pile s (v s) = V_o s (top s) from (top_inventory (by omega)).symm]
  exact V_zero (top_odd (by omega)) (by unfold top; omega) (Nat.sub_le _ _)

lemma strong_exp (hs : 1024 ≤ s) : 1024*s^4 ≤ M s := by
  have h : 64 ≤ s := by omega
  clear hs
  unfold M
  induction s,h using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    linarith only [ih,Nat.mul_le_mul_right (k^3) hk,Nat.mul_le_mul_right (k^2) hk,
      Nat.mul_le_mul_right k hk,hk]

private lemma supply (hs : 1024 ≤ s) {n : ℕ} (hn : n ≤ M s) (hp : 0 < n)
    {i : ℕ} (hi : i ≤ 1) : s^2 ≤ v s i / (4*n) := by
  have h1 : T s ≤ 2*P s 0 := by
    have := first_supply hs
    have := (inventory_id (s := s) (by omega) (i := 0) (by omega)).1
    omega
  have h2 : P s 0 ≤ 2*P s 1 := by
    have h := Nat.choose_succ_right_eq (2*s) (s+1)
    rw [show 2*s-(s+1) = s-1 by omega] at h
    change P s 1 * (s+1+1) = P s 0 * (s-1) at h
    apply le_of_mul_le_mul_right _ (show 0 < s-1 by omega)
    linarith only [h,Nat.mul_le_mul_left (P s 1) (show s+1+1 ≤ 2*(s-1) by omega)]
  have h3 : T s ≤ 4*s*v s i := by
    have h := (inventory_id (s := s) (by omega) (i := i) (by omega)).2.1
    interval_cases i <;> linarith
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*n)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < 4*s*s by positivity)
  have h4 : 16*(M s)^2 ≤ s*T s := (margins hs).2.1
  have h5 : s^4*n ≤ (M s)^2 := by
    rw [sq (M s)]
    exact Nat.mul_le_mul (by have := strong_exp hs; omega) hn
  linarith only [h4,h5,Nat.mul_le_mul_left s h3]

def rounded (s n i : ℕ) := v s i / (4*n)

private lemma round_error (hs : 1024 ≤ s) {n : ℕ} (hn : 0 < n) :
    |moment s (rounded s n)| ≤ (s:ℤ)^2 := by
  let z : ℤ := 4*n
  have hz : 0 < z := by unfold z; positivity
  have h (i) (hi : i ∈ range s) :
      |(v s i:ℤ)*wt s i - z*((rounded s n i:ℤ)*wt s i)| ≤ z*s := by
    rw [← mul_assoc,← sub_mul,abs_mul,wt_abs]
    have hr : 0 ≤ (v s i:ℤ) - z*rounded s n i ∧ (v s i:ℤ) - z*rounded s n i ≤ z := by
      have hh := Nat.mod_add_div (v s i) (4*n)
      have ht := Nat.mod_lt (v s i) (by positivity : 0 < 4*n)
      have he : z*(rounded s n i:ℤ) + (v s i % (4*n):ℕ) = v s i := by
        unfold z rounded
        rw [add_comm]; exact_mod_cast hh
      have ht' : ((v s i % (4*n):ℕ):ℤ) < z := by unfold z; exact_mod_cast ht
      omega
    rw [abs_of_nonneg hr.1]
    exact mul_le_mul hr.2 (by exact_mod_cast mem_range.mp hi) (by positivity) hz.le
  have hu := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
  rw [sum_sub_distrib,← mul_sum,← moment,← moment,full_moment (by omega),zero_sub,
    abs_neg,abs_mul,abs_of_pos hz,sum_const,card_range,nsmul_eq_mul] at hu
  exact le_of_mul_le_mul_left (by linarith only [hu] : z * |moment s (rounded s n)| ≤ z*s^2) hz

/-- Delete at most s² of each of the first two scores. Deleting a one
and a two together changes the signed moment by one unit. -/
lemma repaired (hs : 1024 ≤ s) {n : ℕ} (hn : n ≤ M s) (hp : 0 < n) :
    ∃ b : ℕ → ℕ, moment s b = 0 ∧ ∀ i < s,
      4*n*b i ≤ v s i ∧ v s i ≤ 4*n*b i + 4*n*(1+s^2) := by
  let r := rounded s n
  let z := sg s 0
  let d := z * moment s r
  let x := d.natAbs
  let y := (-d).toNat
  have hz : z = 1 ∨ z = -1 := neg_one_pow_eq_or _ _
  have hx : x ≤ s^2 := by
    have hu : |d| ≤ (s:ℤ)^2 := by
      unfold d
      rw [abs_mul,show |z| = 1 by rcases hz with h|h <;> rw [h] <;> decide,one_mul]
      exact round_error hs hp
    rw [← Int.natCast_natAbs] at hu
    exact_mod_cast hu
  have hy : y ≤ s^2 := by unfold x at hx; unfold y; omega
  have he : (x:ℤ)-2*y = d := by unfold x y; omega
  let del (i : ℕ) := (if i = 0 then x else 0) + (if i = 1 then y else 0)
  have hd (i) : del i ≤ r i ∧ del i ≤ s^2 := by
    by_cases h : i ≤ 1
    · have h' : s^2 ≤ r i := supply hs hn hp h
      interval_cases i <;> simp [del] <;> omega
    · simp [del,show i ≠ 0 by omega,show i ≠ 1 by omega]
  let b i := r i - del i
  refine ⟨b,?_,fun i _ => ?_⟩
  · have hh : moment s b + moment s del = moment s r := by
      rw [moment,moment,moment,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← add_mul,← Nat.cast_add,show b i + del i = r i from Nat.sub_add_cancel (hd i).1]
    have hdel : moment s del = moment s r := by
      have hw : wt s 1 = -(z*2) := by
        unfold wt z sg
        simp only [add_zero,pow_succ]
        push_cast
        ring
      have hw' : wt s 0 = z := by simp [wt,z]
      simp only [moment,del,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,add_mul,ite_mul,
        zero_mul,sum_add_distrib,sum_ite_eq',mem_range,show 0 < s by omega,
        show 1 < s by omega,↓reduceIte,hw,hw']
      change _ = moment s r
      unfold d at he
      rcases hz with h|h <;> rw [h] at he ⊢ <;> linarith
    omega
  · have he' : b i + del i = r i := Nat.sub_add_cancel (hd i).1
    have hh : v s i % (4*n) + 4*n*r i = v s i := Nat.mod_add_div _ _
    have ht := Nat.mod_lt (v s i) (by positivity : 0 < 4*n)
    rw [← he',mul_add] at hh
    constructor
    · omega
    · linarith only [hh,ht,Nat.mul_le_mul_left (4*n) (hd i).2]

structure Plan (s n : ℕ) where
  b : ℕ → ℕ
  a : ℕ → ℕ
  zero : moment s b = 0
  odd_fit : ∀ i < s, 4*n*b i ≤ v s i
  odd_loss : ∀ i < s, v s i ≤ 4*n*b i + 4*n*(1+s^2)
  even_fit : ∀ i < s, n*(3*b i + 2*a i) ≤ P s i
  even_loss : ∀ i < s, P s i ≤ n*(3*b i + 2*a i) + 2*n

variable {n : ℕ}

theorem plan_exists (hs : 1024 ≤ s) (hn : n ≤ M s) (hp : 0 < n) :
    Nonempty (Plan s n) := by
  obtain ⟨b,hb,h⟩ := repaired hs hn hp
  let a i := (P s i - 3*n*b i) / (2*n)
  have he (i) (hi : i < s) :
      n*(3*b i + 2*a i) ≤ P s i ∧ P s i ≤ n*(3*b i + 2*a i) + 2*n := by
    have hu : 3*n*b i ≤ P s i := by
      linarith only [(h i hi).1,(inventory_id (by omega) hi).1,Nat.zero_le (c s i),
        Nat.zero_le (n*b i)]
    have hh : (P s i-3*n*b i) % (2*n) + 2*n*a i = P s i - 3*n*b i := Nat.mod_add_div _ _
    have ht := Nat.mod_lt (P s i-3*n*b i) (by positivity : 0 < 2*n)
    have h₀ := Nat.sub_add_cancel hu
    constructor <;> linarith only [hh,ht,h₀,Nat.zero_le ((P s i-3*n*b i) % (2*n))]
  exact ⟨⟨b,a,hb,fun i hi => (h i hi).1,fun i hi => (h i hi).2,
    fun i hi => (he i hi).1,fun i hi => (he i hi).2⟩⟩

namespace Plan
variable (L : Plan s n)
def p (i : ℕ) := 3*L.b i + 2*L.a i
def inside (i : ℕ) := if Even i then 0 else 2*L.b i + L.a i
def across (i : ℕ) := if Even i then L.p i else L.b i

lemma capacity (hs : 1024 ≤ s) (hf : Fits s n) (hp : 0 < n) :
    2 * ∑ i ∈ range s, L.inside i < n ∧ ∑ i ∈ range s, L.across i ≤ n := by
  have h1 (i) (hi : i ∈ range s) :
      4*n*L.across i ≤ 4*onSide true (P s) i + onSide false (v s) i ∧
      4*n*(2*L.inside i) ≤ 4*onSide false (P s) i + onSide false (v s) i := by
    have h := mem_range.mp hi
    have hu := L.even_fit i h
    have hv := L.odd_fit i h
    constructor <;> by_cases t : Even i <;> simp [across,inside,onSide,t,p] <;>
      linarith
  have ha := sum_le_sum (fun i hi => (h1 i hi).1)
  have hb := sum_le_sum (fun i hi => (h1 i hi).2)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ha
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hb
  obtain ⟨hc,hd⟩ := P_totals (show 1 ≤ s by omega)
  change 4*n*(∑ i ∈ range s, L.across i) ≤ 4*parityMass s true (P s) + pC s at ha
  change 4*n*(2*∑ i ∈ range s, L.inside i) ≤ 4*parityMass s false (P s) + pC s at hb
  unfold Fits at hf
  constructor
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (4*n))
    linarith only [hd,hb,hf,T_pos s]
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*n)
    linarith only [ha,hf,hc]

end Plan

/-! ## Cyclic matchings

Each row and each column sees the same multiset of shifts. For a
diagonal block we only use shifts d with 0 < 2d < n, then skew-symmetrize.
-/

private def constLab (n : ℕ) (u : Sig) : Lab (Fin n) := fun _ => u

private lemma cyclic_inside {U : Bag} (hb : Bounded s U) (hc : 2*U.card < n) (u : Sig) :
    Sq s (constLab n u) (fun p => n * test (edge s p (u p) (u p)) U) := by
  let : NeZero n := ⟨by omega⟩
  let e : Fin U.card ↪ Fin n :=
    ⟨fun i => ⟨i.val+1,by omega⟩,fun i j h => Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  let S := univ.map e
  have sm (i : Fin n) (hi : i ∈ S) : 0 < i.val ∧ 2*i.val < n := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    change 0 < j.val+1 ∧ 2*(j.val+1) < n
    omega
  obtain ⟨v,hv,ht⟩ := fill (A := ↥S) U (by rw [Fintype.card_coe]; simp [S]) hb
  let w := fun i : Fin n => if h : i ∈ S then v ⟨i,h⟩ else 0
  have hw (i) : |w i| ≤ s := by unfold w; split; exact hv _; simp
  have dis (i : Fin n) : w i = 0 ∨ w (-i) = 0 := by
    by_cases h : i ∈ S
    · right
      have h' : -i ∉ S := by
        intro h'
        obtain ⟨ha,hb'⟩ := sm i h
        have hh := (sm _ h').2
        have hne : i ≠ 0 := by intro h0; subst i; simp at ha
        simp only [Fin.val_neg,hne,↓reduceIte] at hh
        omega
      simp [w,h']
    · left; simp [w,h]
  let L (i j : Fin n) := w (j-i)
  have cond (i j) : L i j = 0 ∨ L j i = 0 := by simpa [L] using dis (j-i)
  refine ⟨fun i j => L i j - L j i, by simp, fun i => ?_, fun i j => ?_,fun p => ?_⟩
  · rw [sum_sub_distrib]
    exact sub_eq_zero.mpr ((Equiv.sum_comp (Equiv.subRight i) w).trans
      (Equiv.sum_comp (Equiv.subLeft i) w).symm)
  · rcases cond i j with h|h
    · simpa [h] using (show |L j i| ≤ s from hw _)
    · simpa [h] using (show |L i j| ≤ s from hw _)
  · let F := edge s p (u p) (u p)
    have hsplit (i j) : arc s p (u p) (u p) (L i j - L j i) =
        arc s p (u p) (u p) (L i j) + arc s p (u p) (u p) (-L j i) := by
      rcases cond i j with h|h <;> simp [h,arc]
    have htest (i) : ∑ j, F (L i j) = test F U := by
      refine (Equiv.sum_comp (Equiv.subRight i) (fun d => F (w d))).trans ?_
      rw [← sum_subset (subset_univ S) (fun d _ hd => by simp [w,hd,F]),← sum_finset_coe,
        ← ht ZP F (edge_zero _ _ _ _)]
      exact sum_congr rfl fun d _ => by simp [w]
    have hsum : ∑ i, ∑ j, F (L i j) = n * test F U := by simp [htest]
    simp only [F,edge,sum_add_distrib] at hsum
    simp only [constLab,hsplit,sum_add_distrib]
    rw [sum_comm (f := fun i j => arc s p (u p) (u p) (-L j i))]
    exact hsum

/-- A rectangular block, before cancellation of its row moment. -/
private def Lane (s n : ℕ) (U : Bag) (W : Fin n → Fin n → ℤ) :=
  (∀ i, ∑ j, W i j = U.sum) ∧ (∀ j, ∑ i, W i j = U.sum) ∧
  (∀ i j, |W i j| ≤ s) ∧ ∀ p x y, ∑ i, ∑ j, edge s p x y (W i j) =
    n * test (edge s p x y) U

private lemma cyclic {U : Bag} (hn : 0 < n) (hb : Bounded s U) (hc : U.card ≤ n) :
    ∃ W, Lane s n U W := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨w,hw,ht⟩ := fill (A := Fin n) U (by simpa using hc) hb
  have h : ∑ i, w i = U.sum := (ht ℤ id rfl).trans (by simp [test])
  refine ⟨fun i j => w (j-i),fun i => (Equiv.sum_comp (Equiv.subRight i) w).trans h,
    fun j => (Equiv.sum_comp (Equiv.subLeft j) w).trans h,fun _ _ => hw _,fun p x y => ?_⟩
  have he (i : Fin n) : ∑ j, edge s p x y (w (j-i)) = test (edge s p x y) U :=
    (Equiv.sum_comp (Equiv.subRight i) (fun t => edge s p x y (w t))).trans
      (ht ZP _ (edge_zero _ _ _ _))
  simp [he]

private def ledger (s n : ℕ) (U : Bag) (x y : Sig) : Sig :=
  fun p => n * test (edge s p (x p) (y p)) U

private lemma straight {U : Bag} {W : Fin n → Fin n → ℤ} (h : Lane s n U W)
    (hz : U.sum = 0) (x y : Sig) :
    Rect s (constLab n x) (constLab n y) (ledger s n U x y) :=
  ⟨W,fun i => (h.1 i).trans hz,fun j => (h.2.1 j).trans hz,h.2.2.1,fun p => h.2.2.2 p _ _⟩

private lemma four_lanes {U R Q : Bag} {W V Y : Fin n → Fin n → ℤ}
    (hu : Lane s n U W) (hr : Lane s n R V) (hq : Lane s n Q Y)
    (hz : U.sum + R.sum = 0) (hz' : U.sum + Q.sum = 0) (x y z t : Sig) :
    Rect s (Sum.elim (constLab n x) (constLab n z))
      (Sum.elim (constLab n y) (constLab n t))
      (ledger s n U x y + ledger s n R x t + (ledger s n Q z y + ledger s n U z t)) := by
  let L := Sum.elim (fun i => Sum.elim (W i) (V i)) (fun i => Sum.elim (Y i) (W i))
  refine ⟨L,?_,?_,?_,fun p => ?_⟩
  · rintro (i|i) <;> simp [L,Fintype.sum_sum_type,hu.1,hr.1,hq.1] <;> omega
  · rintro (j|j) <;> simp [L,Fintype.sum_sum_type,hu.2.1,hr.2.1,hq.2.1] <;> omega
  · rintro (i|i) (j|j) <;> simp [L,hu.2.2.1,hr.2.2.1,hq.2.2.1]
  · simp only [L,constLab,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib,
      hu.2.2.2,hr.2.2.2,hq.2.2.2,ledger,Pi.add_apply]
    abel

abbrev Half (n : ℕ) := Fin n ⊕ Fin n
abbrev Four (n : ℕ) := Half n ⊕ Half n

def switchSign (s : ℕ) (p : Profile) : ZP := if p.e = 2*s then 1 else -1

/-- Order of the four summands is A+, B+, A−, B−. -/
def labels (s n : ℕ) : Lab (Four n) :=
  Sum.elim (Sum.elim (constLab n 1) (constLab n (-switchSign s)))
    (Sum.elim (constLab n (switchSign s)) (constLab n (-1)))

lemma labels_ok (s n : ℕ) : BalancedLab (labels s n) ∧ Stable (labels s n) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ((i|i)|(i|i)) p <;> by_cases he : p.e = 2*s <;>
      simp [labels,constLab,switchSign,he]
  · intro p
    simp [labels,constLab,Fintype.sum_sum_type]
  · rintro ((i|i)|(i|i)) <;> intros <;> rfl

namespace Plan
variable (L : Plan s n)

/-- Positive and negative copies are relative to the signed score wt. -/
def copies (w : ℤ) (c : ℕ × ℕ) : Bag :=
  Multiset.replicate c.1 w + Multiset.replicate c.2 (-w)
def batch (s : ℕ) (c : ℕ → ℕ × ℕ) : Bag :=
  ∑ i ∈ range s, copies (wt s i) (c i)
-- U is used for A+ → A− and B+ → B−, V for A+ → B+ and A− → B−.
-- R and Q give the remaining pairs A+ → B− and B+ → A−.
def U (i : ℕ) := if Even i then (0,0) else (3*L.b i + L.a i,L.b i + L.a i)
def V (i : ℕ) := if Even i then (2*L.b i + L.a i,L.b i + L.a i) else (L.b i,0)
def R (i : ℕ) := if Even i then (3*L.b i + L.a i,L.a i) else (L.b i,0)
def Q (i : ℕ) := if Even i then (2*L.b i + L.a i,L.b i + L.a i) else (0,L.b i)

lemma bounded (s : ℕ) (c) : Bounded s (batch s c) := by
  intro w hw
  obtain ⟨i,hi,h⟩ := Multiset.mem_sum.mp hw
  have := mem_range.mp hi
  rcases Multiset.mem_add.mp h with h|h <;>
    rw [(Multiset.mem_replicate.mp h).2] <;> simp only [abs_neg,wt_abs] <;> omega

lemma batch_counts (s : ℕ) (c) :
    (batch s c).card = ∑ i ∈ range s, ((c i).1 + (c i).2) := by
  simp [batch,copies,Multiset.card_sum]

lemma batch_sum (s : ℕ) (c) :
    (batch s c).sum = ∑ i ∈ range s, (((c i).1:ℤ)-(c i).2)*wt s i := by
  change Multiset.sumAddMonoidHom _ = _
  rw [batch,map_sum]
  exact sum_congr rfl fun _ _ => by simp [copies,Multiset.sum_replicate]; ring

lemma balances :
    (batch s L.V).sum = 0 ∧
    (batch s L.U).sum + (batch s L.R).sum = 0 ∧
    (batch s L.U).sum + (batch s L.Q).sum = 0 := by
  simp only [batch_sum,← sum_add_distrib]
  have h := L.zero
  unfold moment at h
  refine ⟨?_,?_,?_⟩
  · rw [← h]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : Even i <;> simp only [V,hi,↓reduceIte,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero] <;> ring
  · have hh := congrArg (fun z : ℤ => 3*z) h
    rw [mul_zero,mul_sum] at hh
    rw [← hh]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : Even i <;> simp only [U,R,hi,↓reduceIte,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero] <;> ring
  · rw [← h]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : Even i <;> simp only [U,Q,hi,↓reduceIte,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero] <;> ring

end Plan

def paritySign (i : ℕ) : ZP := if Even i then -1 else 1

def evenWave (s : ℕ) (u : ℕ → ℕ) : ZP :=
  ∑ i ∈ range s, paritySign i * (u i:ZP) * D s (↑(i+1:ℕ))

namespace Plan
variable (L : Plan s n)

def used (i : ℕ) := 4*n*L.b i
def usedP (i : ℕ) := n*L.p i
def fixedOdd := test (diff s) (pile s L.used)
def signal (p : Profile) :=
  p.J * L.fixedOdd + (if p.e = 2*s then 4*p.B*evenWave s L.usedP else 0)

private lemma one_offset (i : ℕ) (p : Profile) :
    let E := edge s p
    let x := switchSign s p
    let w := wt s i
    let I := fun z => (n:ZP) * (L.inside i:ZP) * E z z w
    let F := fun c a b => (n:ZP) * test (E a b) (copies w c)
    I 1 + I (-x) + F (L.V i) 1 (-x) +
      (I x + I (-1) + F (L.V i) x (-1)) +
      (F (L.U i) 1 x + F (L.R i) 1 (-1) + (F (L.Q i) (-x) x + F (L.U i) (-x) (-1))) =
      p.J * ((L.used i:ZP) * diff s w) +
      (if p.e = 2*s then 4*p.B*(paritySign i*(L.usedP i:ZP)*D s (↑(i+1:ℕ))) else 0) := by
  have hw : D s (↑(i+1:ℕ)) = D s (wt s i) := by
    rcases (show sg s i = 1 ∨ sg s i = -1 from neg_one_pow_eq_or _ _) with h|h <;> simp only [wt,h,one_mul,neg_mul,D_neg]
  have hd (w) : diff s w = jump s w - jump s (-w) := by unfold diff jump; ring
  dsimp only
  rw [hw,hd]
  by_cases h : Even i <;> by_cases he : p.e = 2*s <;>
    simp only [inside,U,V,R,Q,used,usedP,Plan.p,switchSign,paritySign,h,he,↓reduceIte,
      copies,map_add,test_copies,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_zero,edge,arc,Profile.J,neg_neg,D] <;> ring

/-- All six off-diagonal blocks and all four diagonal blocks. -/
theorem core (hs : 1024 ≤ s) (hf : Fits s n) (hp : 0 < n) :
    Sq s (labels s n) L.signal := by
  obtain ⟨hi,ha⟩ := L.capacity hs hf hp
  have hU : (batch s L.U).card ≤ n := by
    rw [batch_counts]
    have h : (∑ i ∈ range s, ((L.U i).1+(L.U i).2)) = 2*∑ i ∈ range s,L.inside i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by by_cases h : Even i <;> simp only [U,inside,h,↓reduceIte] <;> ring
    exact h.le.trans hi.le
  have hVRQ (c : ℕ → ℕ × ℕ) (h : ∀ i, (c i).1+(c i).2 = L.across i) :
      (batch s c).card ≤ n := by simpa only [batch_counts,h] using
        (show (∑ i ∈ range s, L.across i) ≤ n from ha)
  obtain ⟨u,hu⟩ := cyclic hp (bounded s L.U) hU
  obtain ⟨v,hv⟩ := cyclic hp (bounded s L.V) (hVRQ _ fun i => by
    by_cases h : Even i <;> simp only [V,across,Plan.p,h,↓reduceIte] <;> ring)
  obtain ⟨r,hr⟩ := cyclic hp (bounded s L.R) (hVRQ _ fun i => by
    by_cases h : Even i <;> simp only [R,across,Plan.p,h,↓reduceIte] <;> ring)
  obtain ⟨q,hq⟩ := cyclic hp (bounded s L.Q) (hVRQ _ fun i => by
    by_cases h : Even i <;> simp only [Q,across,Plan.p,h,↓reduceIte] <;> ring)
  have hsq (z : Sig) := cyclic_inside
    (U := pile s L.inside) (n := n) (s := s)
    (fun w h => (pile_range _ _ w h).2) (by rwa [pile_card]) z
  obtain ⟨hv0,hr0,hq0⟩ := L.balances
  let x := switchSign s
  have h₁ := (hsq 1).join (hsq (-x)) (straight hv hv0 _ _)
  have h₂ := (hsq x).join (hsq (-1)) (straight hv hv0 _ _)
  refine (h₁.join h₂ (four_lanes hu hr hq hr0 hq0 _ _ _ _)).congr ?_
  intro p
  have h := sum_congr (s₁ := range s) rfl (fun i _ => L.one_offset i p)
  dsimp only at h
  simp only [Pi.add_apply,Pi.one_apply,Pi.neg_apply,x,ledger,signal,fixedOdd,evenWave,
    batch,pile,map_sum,test_copies,nsmul_eq_mul]
  by_cases he : p.e = 2*s <;>
    simp only [he,↓reduceIte,sum_add_distrib,mul_sum,mul_assoc,add_zero] at h ⊢ <;> exact h

end Plan

/-! ## The main switch and residual quartets

In a quartet the two opposite row pairs can use different columns.
Giving the second pair the opposite column cancels the column contribution
entry by entry, including for a score with odd multiplicity.
-/

def packedCost (s w : ℕ) := 1 + w / (M s - 2*s)

private def pairLab (r : ℕ) (u : Sig) : Lab (Col r) := fun i p => u p * alt i.2

private lemma pair_ok (r : ℕ) (u : Sig) (hu : ∀ p, u p = 1 ∨ u p = -1)
    (hu' : ∀ e o a b, u ⟨e,o,a,b⟩ = u ⟨e,o,0,0⟩) :
    BalancedLab (pairLab r u) ∧ Stable (pairLab r u) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨i,b⟩ p
    rcases hu p with h|h <;> cases b <;> simp [pairLab,h,alt]
  · simp [pairLab,Fintype.sum_prod_type,alt]
  · intro i e o a b
    simp only [pairLab,hu']

private def contribution {r : ℕ} (u : Sig) (v : Fin r → Cube s → ℤ)
    (g : Lab (Cube s)) : Sig := fun p =>
  ∑ i, ∑ j, (p.D*g j p*D s (v i j) + p.J*u p*diff s (v i j))

private lemma opposite_rows {r : ℕ} (u : Sig) (v : Fin r → Cube s → ℤ)
    (hv : ∀ i, ∑ j, v i j = 0) (hb : ∀ i j, |v i j| ≤ s) (g : Lab (Cube s)) :
    Rect s (pairLab r u) g (contribution u v g) := by
  refine ⟨fun i j => if i.2 then -v i.1 j else v i.1 j,?_,?_,?_,fun p => ?_⟩
  · rintro ⟨i,b⟩
    cases b <;> simp [hv]
  · simp [Fintype.sum_prod_type]
  · rintro ⟨i,b⟩ j
    cases b <;> simp [hb]
  · simp only [Fintype.sum_prod_type,Fintype.sum_bool,contribution,↓reduceIte,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [edge,arc,pairLab,alt,Bool.false_eq_true,↓reduceIte,D,diff,jump,Profile.J,Profile.D,neg_neg]
    ring

private lemma hist_packed {r z : ℕ} {V : Bag} {v : Fin r → Cube s → ℤ}
    (he : (∑ i, ∑ j, ({v i j} : Bag)) = V + Multiset.replicate z 0) :
    ∑ i, ∑ j, diff s (v i j) = test (diff s) V := by
  have h := congrArg (test (diff s)) he
  simpa only [map_sum,test_single,map_add,test_copies,show diff s 0 = 0 by simp [diff],
    smul_zero,add_zero] using h

private lemma paired_columns (hn : M s ≤ 2*n) :
    ∃ (e f : Cube s ↪ Half n) (g : Lab (Cube s)),
      (∀ j, labels s n (.inl (e j)) = g j) ∧ (∀ j, labels s n (.inr (f j)) = (-g) j) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Cube s) (β := Half n) (by
    simp [Cube,Half]; unfold M at hn; omega)
  refine ⟨e,e.trans (Equiv.sumComm _ _).toEmbedding,fun j => labels s n (.inl (e j)),
    fun _ => rfl,fun j => ?_⟩
  funext p
  change labels s n (.inr ((Equiv.sumComm _ _) (e j))) p = - labels s n (.inl (e j)) p
  cases e j <;> simp [labels,constLab]

lemma odd_attachment (hs : 1024 ≤ s) (hn : M s ≤ 2*n)
    (j : ℕ) (V : Bag) (hz : V.sum = 0) (hb : ∀ w ∈ V, w ≠ 0 ∧ |w| ≤ s) :
    Attached s (labels s n) (4*packedCost s V.card)
      (fun p => if p.o = j then 2*p.J*test (diff s) V else 0) ∧
    Attached s (labels s n) (2*packedCost s V.card)
      (fun p => 2*p.J*act p.o j*test (diff s) V) := by
  obtain ⟨r,v,z,hr,hv,hb',he⟩ := zero_sum_packing (by omega : 3 ≤ s) V hz hb
  obtain ⟨e,f,g,he',hf'⟩ := paired_columns hn
  let u : Sig := fun p => act p.o j
  have h1 := pair_ok r 1 (fun _ => .inl rfl) (fun _ _ _ _ => rfl)
  have hu := pair_ok r u (fun p => by simp only [u,act]; split <;> simp) (fun _ _ _ _ => rfl)
  let a := fun i : Half n => labels s n (.inl i)
  let b := fun i : Half n => labels s n (.inr i)
  have lhs (t) : Rect s (pairLab r t) a (contribution t v g) :=
    (opposite_rows t v hv hb' g).pad e he'
  have rhs : Rect s (pairLab r u) b (contribution u v (-g)) :=
    (opposite_rows u v hv hb' (-g)).pad f hf'
  have hid (t : Sig) (p : Profile) :
      contribution t v g p + contribution u v (-g) p =
        p.J*(t p + u p)*test (diff s) V := by
    rw [← hist_packed he]
    simp only [contribution,Pi.neg_apply,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  change r ≤ packedCost s V.card at hr
  constructor
  · have h := ((lhs 1).cols (Rect.zero s (pairLab r 1) b)).add
      ((Rect.zero s (pairLab r u) a).cols rhs)
    refine ⟨Col r ⊕ Col r,inferInstance,_,0,_,?_,h1.1.add hu.1,h1.2.add hu.2,
      Sq.zero _ _,h,?_⟩
    · simp [Col,Pair]; omega
    · funext p
      simp only [Pi.add_apply,Pi.zero_apply,zero_add,add_zero]
      rw [hid]
      simp only [Pi.one_apply,u,act]
      split <;> ring
  · refine ⟨Col r,inferInstance,_,0,_,?_,hu.1,hu.2,Sq.zero _ _,(lhs u).cols rhs,?_⟩
    · simp [Col,Pair]; omega
    · funext p
      simp only [Pi.add_apply,Pi.zero_apply,zero_add]
      rw [hid]
      unfold u
      ring

namespace Plan
variable (L : Plan s n)

def halfUsed (i : ℕ) := 2*n*L.b i
def leftover (i : ℕ) := v s i - L.used i
def switchCost := 2*packedCost s (pile s L.halfUsed).card
def tailCost := 4*packedCost s (pile s L.leftover).card

lemma split_odd (hs : 1024 ≤ s) :
    pile s L.halfUsed + pile s L.halfUsed = pile s L.used ∧
    pile s L.used + pile s L.leftover = V_o s (top s) ∧
    (pile s L.halfUsed).sum = 0 ∧ (pile s L.leftover).sum = 0 := by
  have h1 : pile s L.halfUsed + pile s L.halfUsed = pile s L.used :=
    pile_split fun _ _ => by unfold halfUsed used; ring
  have h2 : pile s L.used + pile s L.leftover = V_o s (top s) := by
    rw [← show pile s (v s) = V_o s (top s) from (top_inventory (by omega)).symm]
    exact pile_split fun i hi => Nat.add_sub_of_le (L.odd_fit i hi)
  have h3 : (pile s L.halfUsed).sum = 0 := by
    rw [pile_sum]
    have h : moment s L.halfUsed = (2*n:ℤ)*moment s L.b := by
      rw [moment,moment,mul_sum]
      exact sum_congr rfl fun i _ => by simp [halfUsed]; ring
    rw [h,L.zero,mul_zero]
  refine ⟨h1,h2,h3,?_⟩
  have h := V_zero (top_odd (by omega : 1 ≤ s)) (by unfold top; omega) (Nat.sub_le _ _)
  rw [← h2,← h1,Multiset.sum_add,Multiset.sum_add,h3,add_zero,zero_add] at h
  exact h

lemma top_odd_rows (hs : 1024 ≤ s) (hn : M s ≤ 2*n) :
    Attached s (labels s n) (L.switchCost + L.tailCost)
      (fun p => (if p.o = top s then 2*p.J*H_k s (top s) else 0) - p.J*L.fixedOdd) := by
  obtain ⟨h1,h2,h3,h4⟩ := L.split_odd hs
  have a := (odd_attachment hs hn (top s) _ h3 (pile_range _ _)).2
  have b := (odd_attachment hs hn (top s) _ h4 (pile_range _ _)).1
  refine (a.add b).mono le_rfl (fun p => ?_)
  have h : test (diff s) (V_o s (top s)) = H_k s (top s) :=
    V_histogram (top_odd (by omega)) (Nat.sub_le _ _)
  rw [← h2,← h1,map_add,map_add] at h
  simp only [Pi.add_apply,act,← h,fixedOdd,← h1,map_add]
  split <;> ring

end Plan

/-! ## Checkerboards and the last four-cycle -/

def twoPairs (j r : ℕ) (δ : ZP) : Lab (Both r) :=
  Sum.elim (evenLabel j δ) (evenLabel j (-δ))

private lemma two_ok (j r : ℕ) {δ : ZP} (hd : δ = 1 ∨ δ = -1) :
    BalancedLab (twoPairs j r δ) ∧ Stable (twoPairs j r δ) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro (⟨i,c⟩|⟨i,c⟩) p <;> rcases hd with h'|h' <;> cases c <;>
      by_cases hp : p.e = j <;> simp [twoPairs,evenLabel,hp,h',alt]
  · intro p
    by_cases hp : p.e = j <;> simp [Fintype.sum_sum_type,Fintype.sum_prod_type,
      twoPairs,evenLabel,hp,alt]
  · rintro (i|i) <;> intros <;> rfl

private lemma even_sum (j r : ℕ) (δ : ZP) (i p) :
    labelSum (evenLabel (A := Fin r) j δ) i p = if p.e = j then 2*δ else 0 := by
  by_cases h : p.e = j <;> simp [labelSum,evenLabel,h,alt,two_mul]

lemma checkerboards (j : ℕ) (δ : ZP) (hd : δ = 1 ∨ δ = -1)
    (V : Bag) (hb : Bounded s V) {r : ℕ} (hc : V.card ≤ r*(n/2)) :
    Attached s (labels s n) (4*r)
      (fun p => if p.e = j then 8*p.B*δ*test (D s) V else 0) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Col (n/2)) (β := Fin n)
    (by simp [Col,Pair]; omega)
  let a : Col (n/2) ↪ Four n :=
    e.trans (Function.Embedding.inl.trans Function.Embedding.inl)
  let b : Col (n/2) ↪ Four n :=
    e.trans (Function.Embedding.inr.trans Function.Embedding.inr)
  have hc' : V.card ≤ Fintype.card (Fin r)*Fintype.card (Fin (n/2)) := by simpa
  have hu (z t : ZP) := cycles_between (H := fun p => if p.e = j then 2*z else 0)
    (I := fun _ => 2*t) (even_sum j r z)
    (g := uniform (A := Col (n/2)) t) (fun _ _ => by simp [labelSum,uniform,two_mul])
    V hb hc'
  have h1 := (hu δ 1).pad (k := labels s n) a (fun _ => rfl)
  have h2 := (hu (-δ) (-1)).pad (k := labels s n) b (fun _ => rfl)
  obtain ⟨hbal,hst⟩ := two_ok j r hd
  refine ⟨Both r,inferInstance,twoPairs j r δ,0,_,?_,hbal,hst,Sq.zero _ _,h1.add h2,?_⟩
  · simp [Both,Col,Pair]; omega
  · funext p
    simp only [Pi.add_apply,Pi.zero_apply,cycle]
    split <;> ring

/-- A single alternating cycle supplies the odd unit of the negative sign. -/
lemma four_cycle (j : ℕ) (w : ℤ) (hw : |w| ≤ s) (n : ℕ) :
    Attached s (labels s n) 4 (fun p => if p.e = j then -4*p.B*D s w else 0) := by
  have h := cycles_between (H := fun p => if p.e = j then 2*(1:ZP) else 0)
    (I := fun p => if p.e = j then 2*(-1:ZP) else 0)
    (even_sum j 1 1) (even_sum j 1 (-1)) {w} (by simpa [Bounded]) (by simp)
  obtain ⟨hbal,hst⟩ := two_ok j 1 (δ := 1) (.inl rfl)
  refine ⟨Both 1,inferInstance,twoPairs j 1 1,_,0,by simp [Both,Col,Pair],hbal,hst,
    (Sq.zero _ _).join (Sq.zero _ _) h,Rect.zero _ _ _,?_⟩
  funext p
  simp only [Pi.add_apply,Pi.zero_apply,test_single,cycle]
  split <;> ring

lemma one_remainder (j : ℕ) (w : ℤ) (hw : |w| ≤ s)
    (δ : ZP) (hd : δ = 1 ∨ δ = -1) {k : ℕ} (hk : k ≤ 2*n) (hn : 4 ≤ n) :
    Attached s (labels s n) 20 (fun p => if p.e = j then 4*p.B*(δ*k*D s w) else 0) := by
  classical
  let l := if δ = 1 then (k+1)/2 else k/2
  have hb : Bounded s (Multiset.replicate l w) := by
    intro x h
    rw [(Multiset.mem_replicate.mp h).2]
    exact hw
  have hc : (Multiset.replicate l w).card ≤ 4*(n/2) := by
    rw [Multiset.card_replicate]; unfold l; split <;> omega
  have ha := checkerboards j δ hd _ hb hc
  by_cases h : k % 2 = 0
  · have hl : (k:ZP) = 2*l := by exact_mod_cast (show k = 2*l by unfold l; split <;> omega)
    refine ha.mono (by decide) (fun p => ?_)
    rw [test_copies,nsmul_eq_mul,hl]
    split <;> ring
  · refine (ha.add (four_cycle j w hw n)).mono (by decide) (fun p => ?_)
    simp only [Pi.add_apply,test_copies,nsmul_eq_mul]
    have hl : 2*(l:ZP)*δ = δ*k+1 := by
      rcases hd with t|t
      · have ht : 2*(l:ZP) = k+1 := by
          exact_mod_cast (show 2*l = k+1 by simp [l,t]; omega)
        rw [t]; linear_combination ht
      · have ht : 2*(l:ZP)+1 = k := by
          exact_mod_cast (show 2*l+1 = k by simp [l,t,show (-1:ZP) ≠ 1 by norm_num]; omega)
        rw [t]; linear_combination -ht
    split
    · linear_combination 4*p.B*D s w*hl
    · ring

def highSign (s : ℕ) : ZP := (-1)^s

lemma wave_full (hs : 0 < 2*s) : evenWave s (P s) = highSign s * H_k s (2*s) := by
  rw [← even_hist (even_two_mul s) le_rfl hs,evenWave,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : highSign s * (sg s i:ZP) = paritySign i := by
    rw [sg_eq,highSign,eps,pow_succ]
    have h := neg_one_pow_eq_or ZP s
    unfold paritySign
    split <;> rcases h with t|t <;> rw [t] <;> ring
  rw [high_coeff (mem_range.mp hi),← he]
  push_cast
  ring


lemma Plan.top_even_rows (L : Plan s n) (hs : 1024 ≤ s) (hn : 4 ≤ n) :
    Attached s (labels s n) (20*s)
      (fun p => if p.e = 2*s then
        4*p.B*(highSign s*H_k s (2*s) - evenWave s L.usedP) else 0) := by
  let k := fun i => P s i - L.usedP i
  have hc (i) (hi : i ∈ range s) : k i ≤ 2*n := by
    have h : P s i ≤ L.usedP i + 2*n := L.even_loss _ (mem_range.mp hi)
    unfold k
    omega
  have hd (i) : paritySign i = 1 ∨ paritySign i = -1 := by unfold paritySign; split <;> simp
  have ha := Attached.sum (range s) (fun _ => 20)
    (fun i p => if p.e = 2*s then 4*p.B*(paritySign i*(k i:ZP)*D s (↑(i+1:ℕ))) else 0)
    (fun i hi => one_remainder (2*s) (↑(i+1:ℕ)) (by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast mem_range.mp hi)
      _ (hd i) (hc i hi) hn)
  have he : evenWave s k + evenWave s L.usedP = evenWave s (P s) := by
    simp only [evenWave,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have h : k i + L.usedP i = P s i := Nat.sub_add_cancel (L.even_fit i (mem_range.mp hi))
    rw [← add_mul,← mul_add,← Nat.cast_add,h]
  refine ha.mono (by simp [mul_comm]) (fun p => ?_)
  rw [← wave_full (by omega : 0 < 2*s),← he,add_sub_cancel_right]
  by_cases h : p.e = 2*s <;> simp [Finset.sum_apply,h,evenWave,mul_sum]

lemma even_attachment (hs : 1024 ≤ s) (hn : M s ≤ 2*n) (j : ℕ)
    (u : ℕ → ℤ) {w : ℕ} (hw : normH s u ≤ w) :
    Attached s (labels s n) (2*blockCost s w)
      (fun p => if p.e = j then 8*p.B*wave s u else 0) := by
  have hn' : M s ≤ 8*(n/2) := by have := (margins hs).1; omega
  have hp : 0 < n/2 := by have := M_pos s; omega
  have h (δ : ZP) (hd : δ = 1 ∨ δ = -1) (t : ℕ → ℕ) (ht : (stock s t).card ≤ w) :
      Attached s (labels s n) (blockCost s w)
        (fun p => if p.e = j then 8*p.B*δ*pulse s t else 0) :=
    (checkerboards j δ hd _ (stock_bound s t) (ht.trans (divide_room w hp))).mono
      (row_cost hn') (fun _ => rfl)
  have hsum := mass_split s u
  have h1 := h 1 (.inl rfl) (pos u) (by omega)
  have h2 := h (-1) (.inr rfl) (neg u) (by omega)
  refine (h1.add h2).mono (by omega) (fun p => ?_)
  simp only [Pi.add_apply,← wave_parts]
  split <;> ring

def middle (s j : ℕ) (p : Profile) :=
  (if p.e = j ∧ Even j then 8*p.B*wave s (restH s j) else 0) +
  (if p.o = j ∧ Odd j then 2*p.J*H_k s j else 0)

lemma middle_block (hs : 1024 ≤ s) (hn : M s ≤ 2*n) {j : ℕ} (hj : j ∈ indices s) :
    Attached s (labels s n) (2*blockCost s (mass s j)) (middle s j) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have hle : j ≤ 2*s := hu.trans (Nat.sub_le _ _)
  rcases Nat.even_or_odd j with h|h
  · have h1 : normH s (restH s j) ≤ mass s j := by
      by_cases hsp : special s j
      · simp [mass,hsp]
      have h3 : 3 ≤ j := by unfold special at hsp; omega
      simpa [mass,hsp,normH,restH,headH] using norm_even h h3 hle
    have ho : ¬Odd j := fun t => Nat.not_even_iff_odd.mpr t h
    exact (even_attachment hs hn j _ h1).mono le_rfl (fun p => by simp [middle,h,ho])
  · have he := Nat.not_even_iff_odd.mpr h
    have hf : Even (far s) := ⟨s-1,by unfold far; omega⟩
    have hsp : ¬special s j := by rintro (rfl|rfl); exact he even_two; exact he hf
    have h3 : 3 ≤ j := by unfold special at hsp; omega
    have hN : M s ≤ 8*(M s-2*s) := by have := (margins hs).1; omega
    have hq : 4*packedCost s (V_o s j).card ≤ blockCost s (mass s j) := by
      rw [V_card,show mass s j = p_o s j by simp [mass,hsp]]
      exact row_cost hN
    have htest : test (diff s) (V_o s j) = H_k s j := V_histogram h hle
    exact (odd_attachment hs hn j _ (V_zero h h3 hle) (V_range h hle)).1.mono
      (by omega) (fun p => by simp [middle,h,he,htest])

def headCost (s j : ℕ) := 2*blockCost s (normH s (headH s j))
def middleCost (s : ℕ) := extra s + (headCost s 2 + headCost s (far s))

def middleSignal (s : ℕ) (p : Profile) :=
  (if p.e ∈ indices s ∧ Even p.e then 8*p.B*H_k s p.e else 0) +
  (if p.o ∈ indices s ∧ Odd p.o then 2*p.J*H_k s p.o else 0)

lemma middle_rows (hs : 1024 ≤ s) (hn : M s ≤ 2*n) :
    Attached s (labels s n) (middleCost s) (middleSignal s) := by
  have hu := Attached.sum (indices s) (fun j => 2*blockCost s (mass s j)) (middle s)
    (fun _ hj => middle_block hs hn hj)
  have hh (j) := even_attachment hs hn j (headH s j) le_rfl
  refine (hu.add ((hh 2).add (hh (far s)))).mono le_rfl (fun p => ?_)
  have hsum : (∑ j ∈ indices s, middle s j) p =
      (if p.e ∈ indices s ∧ Even p.e then 8*p.B*wave s (restH s p.e) else 0) +
      (if p.o ∈ indices s ∧ Odd p.o then 2*p.J*H_k s p.o else 0) := by
    simp only [Finset.sum_apply,middle,sum_add_distrib,ite_and,sum_ite_eq]
  have hhead :
      (if p.e = 2 then 8*p.B*wave s (headH s 2) else 0) +
      (if p.e = far s then 8*p.B*wave s (headH s (far s)) else 0) =
      8*p.B*wave s (headH s p.e) := by
    have h := rewards hs p
    unfold reward at h
    split_ifs at h ⊢ <;> linear_combination 2*p.B*h
  simp only [Pi.add_apply,hsum,hhead,middleSignal]
  by_cases h : p.e ∈ indices s ∧ Even p.e
  · obtain ⟨h1,h2⟩ := mem_Icc.mp h.1
    have h3 : p.e ≤ 2*s := h2.trans (Nat.sub_le _ _)
    simp only [h,and_self,↓reduceIte]
    linear_combination 8*p.B * wave_eq h.2 h3 (by omega)
  · have hsp : ¬special s p.e := by
      have hf : Even (far s) := ⟨s-1,by unfold far; omega⟩
      have hu : 2 ≤ far s := by unfold far; omega
      rintro (he|he)
      · exact h ⟨mem_Icc.mpr (by omega),he.symm ▸ even_two⟩
      · exact h ⟨mem_Icc.mpr (by omega),he.symm ▸ hf⟩
    simp [h,wave,headH,hsp]

/-! ## Exact signed identity and inversion -/

def alpha (s j : ℕ) : ZP := if j = 2*s then highSign s else 2
def evTarget (s j : ℕ) :=
  if 2 ≤ j ∧ j ≤ 2*s ∧ Even j then alpha s j * H_k s j else 0
def odTarget (s j : ℕ) := if 3 ≤ j ∧ j < 2*s ∧ Odd j then H_k s j else 0
def target (s : ℕ) (p : Profile) :=
  4*p.B*evTarget s p.e + 2*p.J*odTarget s p.o

lemma target_eq (hs : 1024 ≤ s) (p : Profile) :
    (if p.e = 2*s then 4*p.B*(highSign s*H_k s (2*s)) else 0) +
    (if p.o = top s then 2*p.J*H_k s (top s) else 0) + middleSignal s p =
    target s p := by
  have hm (j : ℕ) : j ∈ indices s ↔ 2 ≤ j ∧ j ≤ 2*s-2 := mem_Icc
  have he : (if p.e = 2*s then 4*p.B*(highSign s*H_k s (2*s)) else 0) +
      (if p.e ∈ indices s ∧ Even p.e then 8*p.B*H_k s p.e else 0) =
      4*p.B*evTarget s p.e := by
    by_cases h : p.e = 2*s
    · simp [h,hm,evTarget,alpha,show 2 ≤ 2*s by omega,show ¬2*s ≤ 2*s-2 by omega]
    have hi : p.e ∈ indices s ∧ Even p.e ↔ 2 ≤ p.e ∧ p.e ≤ 2*s ∧ Even p.e := by
      rw [hm,Nat.even_iff]; omega
    simp only [evTarget,alpha,h,hi,↓reduceIte]
    split <;> ring
  have ho : (if p.o = top s then 2*p.J*H_k s (top s) else 0) +
      (if p.o ∈ indices s ∧ Odd p.o then 2*p.J*H_k s p.o else 0) =
      2*p.J*odTarget s p.o := by
    by_cases h : p.o = top s
    · have h1 : 3 ≤ top s ∧ top s < 2*s ∧ ¬top s ≤ 2*s-2 := by unfold top; omega
      simp [h,hm,odTarget,h1.1,h1.2.1,h1.2.2,top_odd (by omega : 1 ≤ s)]
    have hi : p.o ∈ indices s ∧ Odd p.o ↔ 3 ≤ p.o ∧ p.o < 2*s ∧ Odd p.o := by
      unfold top at h
      rw [hm,Nat.odd_iff]; omega
    simp only [odTarget,h,hi,↓reduceIte]
    split <;> ring
  unfold middleSignal target
  linear_combination he + ho

private lemma inversion (a b i j : Bool) (z : ZP) :
    4 * (if i = a ∧ j = b then z else 0) - z =
      (S a * S i + S b * S j + S a * S b * S i * S j) * z := by
  cases a <;> cases b <;> cases i <;> cases j <;> norm_num [S, sign] <;> ring


variable {A : Type} [Fintype A] {f : Lab A}

theorem signed_to_all_eq (hb : BalancedLab f) (hf : Stable f)
    (h : Sq s f (target s)) : ∃ W : A → A → ℤ, SimultaneousAllEqDiag s W := by
  obtain ⟨W,hw,hr,hc,hh⟩ := h
  choose b he hbal using balanced_selector hb
  let sel := fun (e o : ℕ) => b ⟨e,o,0,0⟩
  have hist (e o : ℕ) (a c : Bool) :
      4 * counts s W (sel e o) a c - globalCounts s W =
      4 * (S a * S c) * evTarget s e + 2 * (S a - S c) * odTarget s o := by
    let p : Profile := ⟨e,o,S a,S c⟩
    have hz : (∑ i, ∑ j, (p.u*f i p + p.v*f j p + p.B*f i p*f j p) * level s 0) = 0 := by
      simp only [← sum_mul, sum_add_distrib, ← mul_sum, hb.2, sum_const, card_univ,
        nsmul_eq_mul, mul_zero, zero_mul, add_zero]
    change _ = target s p
    have hp (i) : S (sel e o i) = f i p := by
      unfold sel p
      rw [he, hf i e o (S a) (S c)]
    rw [← hh]
    conv_rhs => rw [← add_zero (∑ _ ∈ _, _), ← hz, ← sum_add_distrib]
    simp only [counts, globalCounts, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [inversion, hp, hp]
    simp only [arc, jump, mul_sub, sub_add_cancel]
    rfl
  let base := counts s W (sel 0 0) false false
  have hg : globalCounts s W = 4 * base := by
    have h0 := hist 0 0 false false
    simp [evTarget,odTarget] at h0
    exact (sub_eq_zero.mp h0).symm
  have h2 (e o : ℕ) (a c : Bool) :
      2 * (counts s W (sel e o) a c - base) =
        2 * (S a * S c) * evTarget s e + (S a - S c) * odTarget s o := by
    apply mul_left_cancel₀ (show (2 : ZP) ≠ 0 by norm_num)
    have h := hist e o a c
    rw [hg] at h
    linear_combination h
  have symm (e o : ℕ) (a c : Bool) :
      counts s W (sel e o) a c + counts s W (sel e o) c a - 2*base =
        2 * (S a * S c) * evTarget s e := by
    apply mul_left_cancel₀ (show (2 : ZP) ≠ 0 by norm_num)
    linear_combination h2 e o a c + h2 e o c a
  have anti (e o : ℕ) :
      counts s W (sel e o) false true - counts s W (sel e o) true false =
        2 * odTarget s o := by
    apply mul_left_cancel₀ (show (2 : ZP) ≠ 0 by norm_num)
    have h := h2 e o false true
    have t := h2 e o true false
    simp [S, sign] at h t
    linear_combination h - t
  refine ⟨W,hw,hr,hc,base,hg,fun e o =>
    ⟨sel (evenIdx e) (oddIdx o), hbal _, ⟨?_, ?_⟩, ?_⟩⟩
  · cases e with
    | none => intro a c; rw [symm]; simp [evenIdx,evTarget]
    | some d =>
      let j := 2*(d.val+1)
      refine ⟨fun a c => 2 * (S a * S c) * alpha s j * (X+1)^(2*s-j), ?_, false, false, ?_⟩
      · intro a c
        rw [symm, evenIdx]
        simp only [evTarget,show 2 ≤ 2*(d.val+1) ∧ 2*(d.val+1) ≤ 2*s ∧ Even (2*(d.val+1)) from
          ⟨by omega,by omega,even_two_mul _⟩, and_self, ↓reduceIte, H_k]
        unfold j
        ring
      · unfold alpha
        split <;> simp [S,sign,eval_ofNat,highSign]
  · cases o with
    | none => apply sub_eq_zero.mp; rw [anti]; simp [oddIdx,odTarget]
    | some i =>
      refine ⟨2 * (X+1)^(2*s-orderO i), ?_, ?_⟩
      · rw [anti, oddIdx]
        simp only [odTarget,show 3 ≤ orderO i ∧ orderO i < 2*s ∧ Odd (orderO i) from
          ⟨by unfold orderO; omega,by unfold orderO; omega,⟨i.val+1,by unfold orderO; omega⟩⟩,
          and_self,↓reduceIte,H_k]
        ring
      · simp [eval_ofNat]
  · apply sub_eq_zero.mp
    apply mul_left_cancel₀ (show (2 : ZP) ≠ 0 by norm_num)
    have h₁ := h2 (evenIdx e) (oddIdx o) false false
    have h₂ := h2 (evenIdx e) (oddIdx o) true true
    rw [show S false = 1 by simp [S,sign]] at h₁
    rw [show S true = -1 by simp [S,sign]] at h₂
    linear_combination h₁ - h₂



def Plan.cost (L : Plan s n) := 4*n + (L.switchCost + L.tailCost + 20*s + middleCost s)

theorem Plan.build (L : Plan s n) (hs : 1024 ≤ s) (hf : Fits s n) (hn : M s ≤ 2*n) :
    ∃ (A : Type) (_ : Fintype A) (W : A → A → ℤ),
      Fintype.card A ≤ L.cost ∧ SimultaneousAllEqDiag s W := by
  have hn' : 4 ≤ n := by have := (margins hs).1; omega
  have ha := ((L.top_odd_rows hs hn).add (L.top_even_rows hs hn')).add (middle_rows hs hn)
  obtain ⟨B,ib,g,I,J,hq,hb,hst,hg,hr,heq⟩ := ha
  have hsq := hg.join (L.core hs hf (by omega)) hr
  have ht : Sq s (Sum.elim g (labels s n)) (target s) := by
    refine hsq.congr fun p => ?_
    have h := congrFun heq p
    have hu := target_eq hs p
    simp only [Pi.add_apply,Plan.signal] at h ⊢
    by_cases h' : p.e = 2*s <;> simp only [h',↓reduceIte] at h hu ⊢ <;>
      linear_combination h + hu
  obtain ⟨hb',hst'⟩ := labels_ok s n
  obtain ⟨W,hw⟩ := signed_to_all_eq (hb.add hb') (hst.add hst') ht
  refine ⟨B ⊕ Four n,inferInstance,W,?_,hw⟩
  simp only [Fintype.card_sum,Four,Half,Fintype.card_fin,cost]
  omega

def recipe (s : ℕ) (hs : 1024 ≤ s) : Plan s (quadrant s hs) :=
  Classical.choice (plan_exists hs (quadrant_spec hs).2.2.1
    (by have := (quadrant_spec hs).2.1; have := M_pos s; omega))

theorem construct (hs : 1024 ≤ s) :
    ∃ (A : Type) (_ : Fintype A) (W : A → A → ℤ),
      Fintype.card A ≤ (recipe s hs).cost ∧ SimultaneousAllEqDiag s W :=
  (recipe s hs).build hs (quadrant_spec hs).1 (quadrant_spec hs).2.1

def AlphabetEq (s : ℕ) (hs : 1024 ≤ s) := Classical.choose (construct hs)
instance finiteEq (hs : 1024 ≤ s) : Fintype (AlphabetEq s hs) :=
  Classical.choose (Classical.choose_spec (construct hs))

def W_eq_exact (s : ℕ) (hs : 1024 ≤ s) : AlphabetEq s hs → AlphabetEq s hs → ℤ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (construct hs)))

theorem W_eq_exact_simultaneous (hs : 1024 ≤ s) :
    SimultaneousAllEqDiag s (W_eq_exact s hs) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (construct hs)))).2

theorem feasible_eq (hs : 1024 ≤ s) :
    (feasibleAllEq s).Nonempty ∧ (feasibleTopEq s (by omega)).Nonempty ∧
    q_s_eq s (by omega) ≤ q_s_all_eq s ∧ q_s_all_eq s ≤ (recipe s hs).cost := by
  have hw := W_eq_exact_simultaneous hs
  have hm : Fintype.card (AlphabetEq s hs) ∈ feasibleAllEq s :=
    ⟨_,inferInstance,W_eq_exact s hs,rfl,hw⟩
  have ht : Fintype.card (AlphabetEq s hs) ∈ feasibleTopEq s (by omega) :=
    ⟨_,inferInstance,W_eq_exact s hs,rfl,allEq_imp_topEq _ hw⟩
  exact ⟨⟨_,hm⟩,⟨_,ht⟩,q_s_eq_le_q_s_all_eq _ ⟨_,hm⟩,(Nat.sInf_le hm).trans
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (construct hs)))).1⟩

/-! ## The letter count

The switch uses exactly two new vertices per packed row. Rounding
the matching counts costs O(s³) letters, absorbed by M/s. -/

lemma middle_bound (hs : 1024 ≤ s) : middleCost s * s ≤ 650200*M s := by
  have he : extra s * s ≤ 650000*M s := by
    have hu : (1:ℝ) ≤ √s := by
      rw [Real.one_le_sqrt]; exact_mod_cast (show 1 ≤ s by omega)
    have h := (le_mul_of_one_le_right (show 0 ≤ (extra s:ℝ)*s by positivity) hu).trans
      (extra_bound hs)
    exact_mod_cast h
  have hh (j) (hj : special s j) : headCost s j * s ≤ 100*M s := by
    have hm : s ≤ M s := by have := (margins hs).1; omega
    have ht : headCost s j * M s ≤ 8*M s + 64*normH s (headH s j) := by
      unfold headCost blockCost
      linarith only [Nat.div_mul_le_self (8*normH s (headH s j)) (M s)]
    apply le_of_mul_le_mul_right _ (M_pos s)
    linarith only [Nat.mul_le_mul_right s ht,head_bound hs hj,Nat.mul_le_mul_right (M s) hm,
      Nat.zero_le ((M s)^2)]
  unfold middleCost
  linarith only [he,hh 2 (.inl rfl),hh (far s) (.inr rfl)]

namespace Plan
variable (L : Plan s n)

lemma switch_bound (hs : 1024 ≤ s) :
    2*L.switchCost*M s ≤ T s + (4+8*s)*M s := by
  let k := (pile s L.halfUsed).card
  let z := k / (M s - 2*s)
  have hk : 4*k ≤ T s := by
    obtain ⟨h1,h2,_,_⟩ := L.split_odd hs
    have h : pile s L.used + pile s L.leftover = pile s (v s) :=
      h2.trans (top_inventory (by omega))
    rw [← h1] at h
    have hh := congrArg Multiset.card h
    rw [Multiset.card_add,Multiset.card_add,pile_card s (v s),← parity_add] at hh
    have ht := (v_totals (show 2 ≤ s by omega)).1
    unfold pF pC at ht
    unfold k
    omega
  have hm := (margins hs).1
  have hz : z*(M s - 2*s) ≤ k := Nat.div_mul_le_self _ _
  have hx : z*M s ≤ k + 2*s*z := by
    have h := congrArg (z * ·) (Nat.sub_add_cancel (show 2*s ≤ M s by omega))
    linarith only [hz,h]
  have hu : z ≤ M s := by
    apply le_of_mul_le_mul_right _ (M_pos s)
    linarith only [hx,hk,(margins hs).2.2.1,Nat.mul_le_mul_right z
      (show 4*s ≤ M s by omega),Nat.zero_le (T s),Nat.zero_le ((M s)^2)]
  change 2*(2*(1+z))*M s ≤ _
  linarith only [hx,hk,Nat.mul_le_mul_left s hu]

lemma tail_bound (hs : 1024 ≤ s) (hn : n ≤ M s) :
    L.tailCost ≤ 4 + 32*s*(1+s^2) := by
  have h (i) (hi : i ∈ range s) : L.leftover i ≤ 4*n*(1+s^2) := by
    have h1 := L.odd_loss i (mem_range.mp hi)
    unfold leftover used
    omega
  have hk := sum_le_sum h
  rw [sum_const,card_range,smul_eq_mul,← pile_card] at hk
  let k := (pile s L.leftover).card
  let z := k / (M s - 2*s)
  have hz : z*(M s - 2*s) ≤ k := Nat.div_mul_le_self _ _
  have hm := (margins hs).1
  have ht : z ≤ 8*s*(1+s^2) := by
    apply le_of_mul_le_mul_right _ (show 0 < M s - 2*s by omega)
    change k ≤ _ at hk
    linarith only [hz,hk,Nat.mul_le_mul_right (4*s*(1+s^2))
      (show n ≤ 2*(M s - 2*s) by omega)]
  change 4*(1+z) ≤ _
  linarith only [ht]

end Plan

lemma cost_bound (hs : 1024 ≤ s) :
    4*(recipe s hs).cost*M s*s ≤ 8*(M s)^2*s + 3*T s*s + 4*650201*(M s)^2 := by
  let L := recipe s hs
  obtain ⟨_,_,hn,hq⟩ := quadrant_spec hs
  obtain ⟨h1,h2,_⟩ := v_totals (show 2 ≤ s by omega)
  have hc : 4*(4*quadrant s hs)*M s ≤ 8*(M s)^2 + T s + 16*M s := by
    linarith only [h1,h2,hq]
  have hr : (6+24*s+L.tailCost)*s ≤ M s := by
    have hu := L.tail_bound hs hn
    have h0 : s ≤ s^4 := Nat.le_self_pow (by decide) _
    have h' : s^2 ≤ s^4 := Nat.pow_le_pow_right (by omega) (by decide)
    linarith only [Nat.mul_le_mul_right s hu,strong_exp hs,h0,h',Nat.zero_le (s^4)]
  change 4*L.cost*M s*s ≤ _
  unfold Plan.cost
  linarith only [Nat.mul_le_mul_right s hc,Nat.mul_le_mul_right s (L.switch_bound hs),
    Nat.mul_le_mul_right (M s) (middle_bound hs),Nat.mul_le_mul_right (M s) hr]

/-! ## From counts to the two minima -/

private lemma lower_algebra {q m t r : ℤ} (hm : 0 < m) (hr : 1 ≤ r)
    (ht : 0 ≤ t) (ht' : 32*t ≤ m^2) (ht2 : r*t^2 ≤ (m^2)^2)
    (hq : 2*m ≤ q)
    (hsmall : q^2 < 8*m^2 → ∃ h : ℤ, 0 ≤ h ∧ h*q ≤ q^2-4*m^2 ∧
        (3*(2*r-1)-1)*t ≤ (2*r-1)*(q^2-4*m^2+h^2)) :
    8*m^2*r + 3*t*r ≤ 4*q*m*r + 6*m^2 := by
  by_cases hu : t ≤ (q-2*m)*m
  · linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ r by omega),
      mul_nonneg ht (show 0 ≤ r by omega),sq_nonneg m]
  have hq' : 2*q ≤ 5*m := by
    apply le_of_mul_le_mul_right _ hm
    linarith only [hu,ht',ht]
  have hlt : q^2 < 8*m^2 := by
    linarith only [pow_le_pow_left₀ (show 0 ≤ 2*q by omega) hq' 2,pow_pos hm 2]
  obtain ⟨h,hh,hqH,hfin⟩ := hsmall hlt
  have hh' : h ≤ 2*(q-2*m) := by
    apply le_of_mul_le_mul_right _ (show 0 < q by omega)
    linarith only [hqH,sq_nonneg (q-2*m)]
  have he : r*(q-2*m)^2 ≤ m^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hm 2)
    have h := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hq) hm.le) (not_le.mp hu).le 2
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ r by omega),ht2]
  have hh2 : r*h^2 ≤ 4*m^2 := by
    linarith only [he,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hh' 2)
      (show 0 ≤ r by omega)]
  have hgap : r*(3*t - (q^2-4*m^2+h^2)) ≤ m^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*r-1 by omega)
    linarith only [mul_le_mul_of_nonneg_left hfin (show 0 ≤ r by omega),
      mul_le_mul_of_nonneg_left (show t ≤ m^2 by omega) (show 0 ≤ r by omega),
      mul_le_mul_of_nonneg_right (show r ≤ 2*r-1 by omega) (sq_nonneg m)]
  linarith only [hgap,hh2,he]

lemma lower_count (hs : 1024 ≤ s) :
    8*(M s)^2*s + 3*T s*s ≤ 4*q_s_eq s (by omega)*M s*s + 6*(M s)^2 := by
  have hm : q_s_eq s (by omega) ∈ feasibleTopEq s (by omega) :=
    Nat.sInf_mem (feasible_eq hs).2.1
  obtain ⟨A,inst,W,hc,hw⟩ := hm
  rw [← hc]
  have hq : 2*M s ≤ Fintype.card A :=
    simultaneous_lower (by omega : 3 ≤ s) (topEq_imp_simultaneous _ hw)
  have h := lower_algebra (q := (Fintype.card A:ℤ)) (m := (M s:ℤ))
    (t := (T s:ℤ)) (r := (s:ℤ)) (by exact_mod_cast M_pos s) (by omega)
    (Int.natCast_nonneg _) (by exact_mod_cast (margins hs).2.2.1)
    (by exact_mod_cast (margins hs).2.2.2) (by exact_mod_cast hq)
    (eq_diag_finite_lower (by omega) hw)
  exact_mod_cast h

lemma upper_count (hs : 1024 ≤ s) :
    4*q_s_all_eq s*M s*s ≤ 8*(M s)^2*s + 3*T s*s + 4*650201*(M s)^2 := by
  apply le_trans _ (cost_bound hs)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (feasible_eq hs).2.2.2))

/-- The Wallis bounds suffice for a uniform error on T/M² itself. -/
lemma central_approx (hs : 1024 ≤ s) :
    x s ≤ 1/√(π*s) ∧ 1/√(π*s) ≤ x s + 1/(s:ℝ) := by
  let a := √(π*s)
  have hr : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hp : (0:ℝ) < s := by linarith
  have ha : 1 ≤ a := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le
    (by linarith [two_le_pi]) hr)
  have hap : 0 < a := by linarith
  have ha2 : a^2 = π*s := sq_sqrt (by positivity)
  have hx := x_pos s
  obtain ⟨h1,h2⟩ := central_bounds s
  have hu : x s*a ≤ 1 := by
    have hh : (x s*a)^2 ≤ 1 := by rw [mul_pow,ha2]; linarith only [h1]
    nlinarith
  have hl : (s:ℝ) ≤ (s+1)*(x s*a)^2 := by
    rw [mul_pow,ha2]
    linarith only [mul_le_mul_of_nonneg_left h2 hp.le]
  have he : (s:ℝ) ≤ (s+1)*(x s*a) :=
    hl.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_pos hx hap]) (by positivity))
  change x s ≤ 1/a ∧ 1/a ≤ x s + 1/(s:ℝ)
  refine ⟨(le_div_iff₀ hap).mpr hu,(div_le_iff₀ hap).mpr ?_⟩
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,mul_add,mul_one_div,div_self hp.ne']
  linarith only [he,hu,ha]

def mainTerm (s : ℕ) := 2*(2:ℝ)^s + (3/4:ℝ)*(2:ℝ)^s / √(π*s)

theorem lower_estimate (hs : 1024 ≤ s) :
    mainTerm s - 3*(2:ℝ)^s / s ≤ (q_s_eq s (by omega):ℝ) := by
  have hm : 0 < (M s:ℝ) := by exact_mod_cast M_pos s
  have hp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hc : 8*(M s:ℝ)^2*s + 3*T s*(s:ℝ) ≤
      4*(q_s_eq s (by omega):ℝ)*M s*s + 6*(M s:ℝ)^2 := by exact_mod_cast lower_count hs
  have h : (2 + 3/4*x s)*(M s:ℝ) - 3/2*M s/s ≤ (q_s_eq s (by omega):ℝ) := by
    unfold x
    field_simp
    linarith only [hc]
  have ht := mul_le_mul_of_nonneg_right (central_approx hs).2 hm.le
  rw [mainTerm,show (2:ℝ)^s = M s by simp [M]]
  have hz := div_pos hm hp
  simp only [div_eq_mul_inv _ (s:ℝ),div_eq_mul_inv _ (√(π*s))] at ht h hz ⊢
  linarith only [ht,h,hz]

theorem upper_estimate (hs : 1024 ≤ s) :
    (q_s_all_eq s:ℝ) ≤ mainTerm s + 650201*(2:ℝ)^s/s := by
  have hm : 0 < (M s:ℝ) := by exact_mod_cast M_pos s
  have hp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hc : 4*(q_s_all_eq s:ℝ)*M s*s ≤
      8*(M s:ℝ)^2*s + 3*T s*(s:ℝ) + 4*650201*(M s:ℝ)^2 := by exact_mod_cast upper_count hs
  have h : (q_s_all_eq s:ℝ) ≤ (2 + 3/4*x s)*(M s:ℝ) + 650201*M s/s := by
    unfold x
    field_simp
    linarith only [hc]
  have ht := mul_le_mul_of_nonneg_right (central_approx hs).1 hm.le
  rw [mainTerm,show (2:ℝ)^s = M s by simp [M]]
  simp only [div_eq_mul_inv _ (√(π*s))] at ht ⊢
  linarith only [ht,h]

/-! ## The equal-diagonal asymptotics

The bound on the threshold in statements involving q_s_eq supplies
the proof argument required by that minimum. -/

theorem eq_diag_lower :
    ∃ C_lo : ℝ, 0 < C_lo ∧ ∃ s₀ : ℕ, ∃ h₀ : 2 ≤ s₀, ∀ (s : ℕ) (hs : s₀ ≤ s),
      2 * (2:ℝ)^s + (3 / 4 : ℝ) * (2:ℝ)^s / Real.sqrt (Real.pi * s) -
        C_lo * (2:ℝ)^s / s ≤ (q_s_eq s (h₀.trans hs) : ℝ) :=
  ⟨3, by norm_num, 1024, by decide, fun _ hs => lower_estimate hs⟩

theorem eq_diag_upper :
    ∃ C_hi : ℝ, 0 < C_hi ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
      (q_s_all_eq s : ℝ) ≤
        2 * (2:ℝ)^s + (3 / 4 : ℝ) * (2:ℝ)^s / Real.sqrt (Real.pi * s) +
          C_hi * (2:ℝ)^s / s :=
  ⟨650201, by norm_num, 1024, fun _ hs => upper_estimate hs⟩

lemma both_bounds (hs : 1024 ≤ s) :
    |(q_s_eq s (by omega) : ℝ) - mainTerm s| ≤ 650201*(2:ℝ)^s/s ∧
    |(q_s_all_eq s : ℝ) - mainTerm s| ≤ 650201*(2:ℝ)^s/s := by
  have hm : (q_s_eq s (by omega) : ℝ) ≤ q_s_all_eq s := by
    exact_mod_cast (feasible_eq hs).2.2.1
  have h : 3*(2:ℝ)^s/s ≤ 650201*(2:ℝ)^s/s :=
    div_le_div_of_nonneg_right (by gcongr; norm_num) (by positivity)
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [hm,h,lower_estimate hs,upper_estimate hs]

theorem eq_diag_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∃ s₀ : ℕ, ∃ h₀ : 2 ≤ s₀, ∀ (s : ℕ) (hs : s₀ ≤ s),
      |(q_s_eq s (h₀.trans hs) : ℝ) -
        (2 * (2:ℝ)^s + (3 / 4 : ℝ) * (2:ℝ)^s / Real.sqrt (Real.pi * s))|
        ≤ C * (2:ℝ)^s / s :=
  ⟨650201, by norm_num, 1024, by decide, fun _ hs => (both_bounds hs).1⟩

theorem all_eq_diag_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
      |(q_s_all_eq s : ℝ) -
        (2 * (2:ℝ)^s + (3 / 4 : ℝ) * (2:ℝ)^s / Real.sqrt (Real.pi * s))|
        ≤ C * (2:ℝ)^s / s :=
  ⟨650201, by norm_num, 1024, fun _ hs => (both_bounds hs).2⟩

private lemma normalized_limit (q : ℕ → ℝ)
    (h : ∀ s ≥ 1024, |q s - mainTerm s| ≤ 650201*(2:ℝ)^s/s) :
    Tendsto (fun s : ℕ => √(π*s) * (q s/(2:ℝ)^s - 2)) atTop (nhds (3/4:ℝ)) := by
  have ht : Tendsto (fun s : ℕ => √s) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun s : ℕ => 650201 * √π / √s) atTop (nhds 0) :=
    (tendsto_const_nhds (x := 650201 * √π)).div_atTop ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1024] with s hs
  have hp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hm : 0 < √(π*s) / (2:ℝ)^s := by positivity
  have he : √(π*s) * (q s/(2:ℝ)^s - 2) - 3/4 =
      √(π*s) / (2:ℝ)^s * (q s - mainTerm s) := by
    unfold mainTerm
    field_simp
    ring
  rw [Real.norm_eq_abs,he,abs_mul,abs_of_pos hm]
  apply (mul_le_mul_of_nonneg_left (h s hs) hm.le).trans
  apply le_of_eq
  rw [Real.sqrt_mul pi_pos.le]
  field_simp
  rw [Real.sq_sqrt hp.le]

theorem eq_diag_exact_limit :
    Filter.Tendsto
      (fun s : ℕ => if hs : 2 ≤ s then
        Real.sqrt (Real.pi * s) * ((q_s_eq s hs : ℝ) / (2:ℝ)^s - 2) else 0)
      Filter.atTop (nhds (3 / 4 : ℝ)) := by
  let q := fun s : ℕ => if hs : 2 ≤ s then (q_s_eq s hs : ℝ) else 0
  have h (s : ℕ) (hs : 1024 ≤ s) : |q s - mainTerm s| ≤ 650201*(2:ℝ)^s/s := by
    simp only [q,show 2 ≤ s by omega,↓reduceDIte]
    exact (both_bounds hs).1
  apply (normalized_limit q h).congr'
  filter_upwards [eventually_ge_atTop 2] with s hs
  simp only [q,hs,↓reduceDIte]

theorem all_eq_diag_exact_limit :
    Filter.Tendsto
      (fun s : ℕ => Real.sqrt (Real.pi * s) * ((q_s_all_eq s : ℝ) / (2:ℝ)^s - 2))
      Filter.atTop (nhds (3 / 4 : ℝ)) :=
  normalized_limit (fun s => q_s_all_eq s) (fun _ hs => (both_bounds hs).2)

#print axioms eq_diag_finite_lower
#print axioms W_eq_exact_simultaneous
#print axioms eq_diag_lower
#print axioms eq_diag_upper
#print axioms eq_diag_asymptotic
#print axioms all_eq_diag_asymptotic
#print axioms eq_diag_exact_limit
#print axioms all_eq_diag_exact_limit

end DetectionOrders.EqualDiagonalExact
end
