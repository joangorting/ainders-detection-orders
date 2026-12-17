import DetectionOrders.Bridge

/-!
# The unrestricted second-order bound

The two classes share their top even signal with the reverse entries of the
largest odd block. We count changes from the zero square. Three independent
polynomial weights track the row, column and product histograms together.
-/

noncomputable section
namespace DetectionOrders.SecondOrderCore
open Finset Polynomial AsymptoticUpper

variable {s d j : ℕ}

abbrev Poly := ℤ[X]

def D (s : ℕ) (w : ℤ) := level s w + level s (-w) - 2 * level s 0

@[simp] lemma D_neg (s : ℕ) (w : ℤ) : D s (-w) = D s w := by
  simp only [D, neg_neg, add_comm]

@[simp] lemma D_zero (s : ℕ) : D s 0 = 0 := by simp [D, two_mul]
@[simp] lemma diff_zero (s : ℕ) : diff s 0 = 0 := by simp [diff]
@[simp] lemma Sf : S false = 1 := by simp [S, sign]
@[simp] lemma St : S true = -1 := by simp [S, sign]

def gather {A R : Type} [AddCommMonoid R] (f : A → R) : Multiset A →+ R :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)

@[simp] lemma gather_one {A R : Type} [AddCommMonoid R] (f : A → R) (x : A) :
    gather f {x} = f x := by simp [gather]

lemma gather_rep {A R : Type} [AddCommMonoid R] (f : A → R) (n : ℕ) (x : A) :
    gather f (Multiset.replicate n x) = n • f x := by
  simp [gather, Multiset.map_replicate, Multiset.sum_replicate]

/-- Split the exponents into the center and pairs indexed by t = j + 1. -/
lemma split_sum {R : Type} [AddCommMonoid R] (s : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (2*s+1), f i =
      f s + ∑ j ∈ range s, (f (s+j+1) + f (s-1-j)) := by
  rw [show 2*s+1 = s+1+s by omega, sum_range_add, sum_range_succ, sum_add_distrib,
    sum_range_reflect]
  simp only [show ∀ j, s+1+j = s+j+1 from fun _ => by omega]
  ac_rfl

lemma deg (hj : j ≤ 2*s) : (H_k s j).natDegree = 2*s := by
  rw [H_k, natDegree_mul, natDegree_pow, natDegree_pow, ← C_1, natDegree_X_sub_C,
    natDegree_X_add_C, mul_one, mul_one, Nat.add_sub_of_le hj]
  · exact pow_ne_zero _ (by rw [← C_1]; exact X_sub_C_ne_zero _)
  · exact pow_ne_zero _ (by rw [← C_1]; exact X_add_C_ne_zero _)

lemma even_symm (he : Even j) (hj : j ≤ 2*s) {i : ℕ} (hi : i ≤ 2*s) :
    (H_k s j).coeff (2*s-i) = (H_k s j).coeff i := by
  have hm : (X - 1 : Poly).reverse = -(X - 1) := by
    have d : (X - 1 : Poly).natDegree = 1 := by rw [← C_1, natDegree_X_sub_C]
    rw [reverse, d, reflect_sub, reflect_one_X, reflect_one, pow_one, neg_sub]
  have hp : (X + 1 : Poly).reverse = X + 1 := by
    have d : (X + 1 : Poly).natDegree = 1 := by rw [← C_1, natDegree_X_add_C]
    rw [reverse, d, reflect_add, reflect_one_X, reflect_one, pow_one, add_comm]
  have rev (p : Poly) (k : ℕ) : (p^k).reverse = p.reverse ^ k := by
    induction k with
    | zero => simp [reverse, reflect_one]
    | succ k ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]
  have h : (H_k s j).reverse = H_k s j := by
    rw [H_k, reverse_mul_of_domain, rev, rev, hm, hp, he.neg_pow]
  simpa only [coeff_reverse, deg hj, revAt_le hi] using
    congrArg (fun p : Poly => p.coeff i) h

lemma even_expansion (he : Even j) (hj : j ≤ 2*s) (hp : 0 < j) :
    H_k s j = ∑ i ∈ range s, C ((H_k s j).coeff (s+i+1)) * D s (i+1 : ℕ) := by
  let p := H_k s j
  have hd : p.natDegree < 2*s+1 := by rw [deg hj]; omega
  have hz : ∑ i ∈ range (2*s+1), p.coeff i = 0 := by
    have h := eval_eq_sum_range' (x := (1 : ℤ)) hd
    simpa [p, H_k, zero_pow hp.ne'] using h.symm
  have hh : p = ∑ i ∈ range (2*s+1), C (p.coeff i) * (X^i - X^s) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← map_sum, hz, map_zero, zero_mul,
      sub_zero, ← p.as_sum_range_C_mul_X_pow' hd]
  rw [split_sum, sub_self, mul_zero, zero_add] at hh
  refine hh.trans (sum_congr rfl fun i hi => ?_)
  have := mem_range.mp hi
  rw [show s-1-i = 2*s-(s+i+1) by omega, even_symm he hj (by omega)]
  simp only [D, level, show ((s:ℤ)+(↑(i+1 : ℕ) : ℤ)).toNat = s+i+1 by omega,
    show ((s:ℤ) + -↑(i+1 : ℕ)).toNat = 2*s-(s+i+1) by omega, add_zero, Int.toNat_natCast]
  unfold p
  ring

/-! ## Binomial budgets -/

def M (s : ℕ) := 2^s
def T (s : ℕ) := (2*s).choose s
/-- Index i stands for positive score t = i+1. False denotes class A
(even exponent), and true denotes class B (odd exponent). -/
def side (s i : ℕ) : Bool := decide ((s+i+1)%2 = 1)
def tail (s i : ℕ) := (2*s-1).choose (s+i)
def v (s i : ℕ) := tail s i - tail s (i+1)
/-- The number of four-cycles in a class. Multiplying by four gives
the internal edge demand, repeated once across the classes. -/
def cycles (s : ℕ) (b : Bool) (i : ℕ) := if side s i = b then tail s (i+1) else 0
def slots (s : ℕ) (b : Bool) (i : ℕ) := if side s i = b then v s i else 0
def p (s : ℕ) (b : Bool) := ∑ i ∈ range s, slots s b i
def pMax (s : ℕ) := max (p s false) (p s true)
def w (b : Bool) (i : ℕ) : ℤ := sign b * ↑(i+1)

lemma half (hs : 2 ≤ s) : T s = 2 * tail s 0 := by
  have h := Nat.choose_succ_succ (2*s-1) (s-1)
  have he := Nat.choose_symm (show s ≤ 2*s-1 by omega)
  rw [show 2*s-1-s = s-1 by omega] at he
  rw [show (2*s-1).succ = 2*s by omega, show (s-1).succ = s by omega, he, ← two_mul] at h
  exact h

lemma tail_end (hs : 2 ≤ s) : tail s s = 0 := by
  exact Nat.choose_eq_zero_of_lt (by omega)

lemma decreasing (s i : ℕ) : tail s (i+1) ≤ tail s i := by
  unfold tail
  rw [← add_assoc]
  have h := Nat.choose_succ_right_eq (2*s-1) (s+i)
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (s+i))
  rw [h]
  exact Nat.mul_le_mul_left _ (by omega)

theorem cost_sharing (hs : 2 ≤ s) (i : ℕ) :
    4 * tail s (i+1) + 2 * v s i = 2 * (2*s).choose (s+i+1) := by
  have h := Nat.choose_succ_succ (2*s-1) (s+i)
  rw [show (2*s-1).succ = 2*s by omega, Nat.succ_eq_add_one] at h
  have := decreasing s i
  unfold v
  unfold tail at *
  rw [← add_assoc] at *
  omega

/-- The difference of adjacent binomial coefficients defining v is the
integer form of the top odd multiplicity t P_t / s. -/
theorem v_ratio {i : ℕ} (hi : i < s) :
    s * v s i = (i+1) * (2*s).choose (s+i+1) := by
  have he : (2*s).choose (s+i+1) = tail s i + tail s (i+1) := by
    have h := Nat.choose_succ_succ (2*s-1) (s+i)
    rw [show (2*s-1).succ = 2*s by omega, Nat.succ_eq_add_one, add_assoc s] at h
    exact h
  have hb : tail s (i+1) * (s+i+1) = tail s i * (2*s-1-(s+i)) := by
    unfold tail
    rw [← add_assoc, Nat.choose_succ_right_eq]
  have hv : v s i + tail s (i+1) = tail s i := Nat.sub_add_cancel (decreasing s i)
  have hk : 2*s-1-(s+i) + (s+i+1) = 2*s := by omega
  rw [he]
  linarith only [hb, congrArg (s * ·) hv, congrArg (tail s i * ·) hk]

lemma sum_v (hs : 2 ≤ s) : 2 * ∑ i ∈ range s, v s i = T s := by
  have he := sum_range_sub (fun i => -(tail s i : ℤ)) s
  rw [tail_end hs, Nat.cast_zero] at he
  have hv : (∑ i ∈ range s, v s i : ℕ) = tail s 0 := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_sum]
    convert he using 1
    · exact sum_congr rfl fun i _ => by have := decreasing s i; unfold v; omega
    · omega
  rw [hv, half hs]

lemma sum_cycles (hs : 2 ≤ s) :
    4 * ∑ i ∈ range s, tail s (i+1) + 2 * T s = (M s)^2 := by
  have h := Nat.sum_range_choose (2*s)
  rw [split_sum, mul_comm 2 s, pow_mul] at h
  have he : ∀ i ∈ range s, (s*2).choose (s+i+1) + (s*2).choose (s-1-i) =
      2 * (2*s).choose (s+i+1) := by
    intro i hi
    have := mem_range.mp hi
    rw [mul_comm s 2, show s-1-i = 2*s-(s+i+1) by omega, Nat.choose_symm (by omega), two_mul ((2*s).choose _)]
  rw [sum_congr rfl he, mul_comm s 2, ← sum_congr rfl (fun i _ => cost_sharing hs i),
    sum_add_distrib, ← mul_sum, ← mul_sum, sum_v hs] at h
  unfold M T at *
  omega


def lower (s i : ℕ) := (2*s-2).choose (s+i)
def firstClass (s : ℕ) := side s 0

lemma alternate (s i : ℕ) :
    (if side s i = firstClass s then (1:ℤ) else -1) = (-1)^i := by
  by_cases h : Even i
  · rw [h.neg_one_pow, ite_eq_left]
    obtain ⟨a, ha⟩ := h
    simp only [firstClass, side, decide_eq_decide]
    omega
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow, ite_eq_right]
    obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp h
    simp only [firstClass, side, decide_eq_decide]
    omega

lemma alternating_tail (hs : 2 ≤ s) :
    ∑ i ∈ range s, (-1:ℤ)^i * tail s (i+1) = lower s 0 := by
  have h := sum_range_sub (fun i => -((-1:ℤ)^i * lower s i)) s
  rw [show lower s s = 0 from Nat.choose_eq_zero_of_lt (by omega)] at h
  convert h using 1
  · refine sum_congr rfl fun i _ => ?_
    have he := Nat.choose_succ_succ (2*s-2) (s+i)
    rw [show (2*s-2).succ = 2*s-1 by omega, Nat.succ_eq_add_one, add_assoc s] at he
    unfold tail lower
    rw [he, pow_succ, Nat.cast_add]
    ring
  · simp

lemma alternating_v (hs : 2 ≤ s) :
    ∑ i ∈ range s, (-1:ℤ)^i * v s i = (tail s 0 : ℤ) - 2 * lower s 0 := by
  have h := sum_range_sub (fun i => -((-1:ℤ)^i * tail s i)) s
  rw [tail_end hs, Nat.cast_zero, mul_zero, neg_zero, pow_zero, one_mul, sub_neg_eq_add,
    zero_add] at h
  rw [← h, ← alternating_tail hs, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by
    rw [v, Nat.cast_sub (decreasing s i), pow_succ]; ring

lemma lower_margin (hs : 2 ≤ s) :
    2 * lower s 0 ≤ tail s 0 ∧ s * tail s 0 ≤ 2*s * lower s 0 + tail s 0 := by
  let c := (2*s-2).choose (s-1)
  have he : tail s 0 = c + lower s 0 := by
    have h := Nat.choose_succ_succ (2*s-2) (s-1)
    rw [show (2*s-2).succ = 2*s-1 by omega, show (s-1).succ = s by omega] at h
    exact h
  have hm : lower s 0 * s = c * (s-1) := by
    have h := Nat.choose_succ_right_eq (2*s-2) (s-1)
    rw [show s-1+1 = s by omega, show 2*s-2-(s-1) = s-1 by omega] at h
    exact h
  have hl : lower s 0 ≤ c :=
    Nat.le_of_mul_le_mul_right (hm.le.trans (Nat.mul_le_mul_left c (Nat.sub_le _ _))) (by omega)
  rw [he]
  have hx : c * (s-1) + c = c*s := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
  constructor <;> nlinarith

lemma class_diff (s : ℕ) (f : ℕ → ℕ) :
    (↑(∑ i ∈ range s, if side s i = firstClass s then f i else 0) : ℤ) -
      ↑(∑ i ∈ range s, if side s i = !(firstClass s) then f i else 0) =
    ∑ i ∈ range s, (-1:ℤ)^i * f i := by
  rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← alternate s]
  cases side s i <;> cases firstClass s <;> simp

lemma class_add (s : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range s, if side s i = firstClass s then f i else 0) +
      (∑ i ∈ range s, if side s i = !(firstClass s) then f i else 0) =
    ∑ i ∈ range s, f i := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases side s i <;> cases firstClass s <;> simp

theorem cycle_budget (hs : 2 ≤ s) (b : Bool) :
    8 * (∑ i ∈ range s, cycles s b i) + T s ≤ (M s)^2 := by
  have h₁ := (class_diff s (fun i => tail s (i+1))).trans (alternating_tail hs)
  have h₂ := class_add s (fun i => tail s (i+1))
  have h₃ := sum_cycles hs
  have h₄ := (lower_margin hs).1
  have h₅ := half hs
  rcases show b = firstClass s ∨ b = !(firstClass s) by
    cases b <;> cases firstClass s <;> decide with rfl | rfl <;> unfold cycles <;> omega

theorem imbalance_budget (hs : 2 ≤ s) :
    4 * pMax s * s ≤ T s * s + T s := by
  have h₁ : (p s (firstClass s) : ℤ) - p s (!(firstClass s)) =
      (tail s 0 : ℤ) - 2 * lower s 0 :=
    (class_diff s (v s)).trans (alternating_v hs)
  have h₂ : p s (firstClass s) + p s (!(firstClass s)) = tail s 0 := by
    have := sum_v hs
    rw [half hs] at this
    exact (class_add s (v s)).trans (by omega)
  obtain ⟨hl, hm⟩ := lower_margin hs
  have he : pMax s + lower s 0 = tail s 0 := by
    unfold pMax
    cases h : firstClass s <;> rw [h] at h₁ h₂ <;> simp at h₁ h₂ <;> omega
  rw [half hs]
  nlinarith [congrArg (s * ·) he]


lemma eps (s i : ℕ) (hi : i < s) :
    (-1:ℤ)^(2*s-(s+i+1)) = sign (side s i) := by
  by_cases h : Even (2*s-(s+i+1))
  · rw [h.neg_one_pow]; obtain ⟨a, ha⟩ := h
    simp [sign, side]; omega
  · have ho := Nat.not_even_iff_odd.mp h
    rw [ho.neg_one_pow]; obtain ⟨a, ha⟩ := ho
    simp [sign, side]; omega

lemma K_coeff {i : ℕ} (hi : i < s) :
    (H_k s (2*s)).coeff (s+i+1) = sign (side s i) * (2*s).choose (s+i+1) := by
  rw [H_k, Nat.sub_self, pow_zero, mul_one, sub_eq_add_neg X, ← C_1, ← C_neg,
    coeff_X_add_C_pow, eps s i hi]

lemma top_coeff (hs : 2 ≤ s) {i : ℕ} (hi : i < s) :
    (H_k s (2*s-1)).coeff (s+i+1) = sign (side s i) * v s i := by
  rw [H_k, show 2*s-(2*s-1) = 1 by omega, pow_one, mul_add, mul_one, coeff_add, coeff_mul_X,
    sub_eq_add_neg X, ← C_1, ← C_neg, coeff_X_add_C_pow, coeff_X_add_C_pow,
    show 2*s-1-(s+i) = 2*s-(s+i+1) by omega, ← eps s i hi, v,
    Nat.cast_sub (decreasing s i), tail, tail, ← add_assoc]
  have h : (-1:ℤ)^(2*s-1-(s+i+1)) * (2*s-1).choose (s+i+1) =
      -((-1:ℤ)^(2*s-(s+i+1)) * (2*s-1).choose (s+i+1)) := by
    by_cases h : s+i+1 = 2*s
    · simp [Nat.choose_eq_zero_of_lt (show 2*s-1 < s+i+1 by omega)]
    rw [show 2*s-(s+i+1) = 2*s-1-(s+i+1)+1 by omega, pow_succ]
    ring
  rw [h]; ring

def top (s : ℕ) (b : Bool) : Multiset ℤ :=
  ∑ i ∈ range s, Multiset.replicate (slots s b i) (w b i)

lemma top_card (s : ℕ) (b : Bool) : (top s b).card = p s b := by
  simp [top, p, Multiset.card_sum]

lemma top_range (s : ℕ) (b : Bool) (x : ℤ) (hx : x ∈ top s b) :
    x ≠ 0 ∧ |x| ≤ s ∧ (decide (x < 0)) = b := by
  obtain ⟨i, hi, he⟩ := Multiset.mem_sum.mp hx
  obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp he
  have := mem_range.mp hi
  cases b <;> simp [w, sign, abs_le] <;> omega

lemma top_eval {R : Type} [Ring R] (s : ℕ) (f : Bool → ℤ → R) :
    (∑ b, gather (f b) (top s b)) =
      ∑ i ∈ range s, (v s i : R) * f (side s i) (w (side s i) i) := by
  simp only [top, map_sum, gather_rep, nsmul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    simp only [slots]; cases side s i <;> simp

lemma odd_test {R : Type} [CommRing R] (hs : 2 ≤ s) (f : ℤ → R) :
    (∑ b, gather (fun x => f x - f (-x)) (top s b)) =
      ∑ i ∈ range (2*s+1), ((H_k s (2*s-1)).coeff i : R) * f ((i:ℤ)-s) := by
  have ho : Odd (2*s-1) := ⟨s-1, by omega⟩
  rw [top_eval s (fun _ x => f x - f (-x)), split_sum, H_odd_center ho (by omega),
    Int.cast_zero, zero_mul, zero_add]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [show s-1-i = 2*s-(s+i+1) by omega, H_odd_antirecip ho (by omega) (by omega),
    top_coeff hs h, show ((↑(s+i+1 : ℕ) : ℤ)-s) = ↑(i+1 : ℕ) by omega,
    show ((↑(2*s-(s+i+1) : ℕ) : ℤ)-s) = -↑(i+1 : ℕ) by omega]
  unfold w
  cases side s i <;> simp [sign] <;> ring

lemma top_zero (hs : 2 ≤ s) : (top s false + top s true).sum = 0 := by
  have h := odd_test hs (fun x => x)
  have he := H_first_moment (o := 2*s-1) (s := s) (by omega) (by omega)
  change (∑ b, ((top s b).map (fun x => x - -(id x))).sum) = _ at h
  simp only [Fintype.sum_bool,
    Multiset.sum_map_sub, Multiset.sum_map_neg, Multiset.map_id, Multiset.map_id', Int.cast_id, mul_comm] at h
  simp only [mul_comm] at he
  rw [Multiset.sum_add]; omega

lemma top_hist (hs : 2 ≤ s) : ∑ b, gather (diff s) (top s b) = H_k s (2*s-1) := by
  unfold diff
  rw [odd_test hs]
  conv_rhs => rw [as_sum_range_C_mul_X_pow' (H_k s (2*s-1)) (n := 2*s+1) (by rw [deg (by omega)]; omega)]
  exact sum_congr rfl fun i _ => by
    rw [level, show ((s:ℤ) + ((i:ℤ)-s)).toNat = i by omega]; simp


/-! ## Greedy packing

The induction removes one piece from the remaining multiset in the direction
of its imbalance. The closed rows and the entire remainder both have bounded
imbalance, so their difference (the open row) has at most twice that bound.
-/

section Greedy
variable {A : Type} [AddCommMonoid A] (size : A →+ ℕ) (imb : A →+ ℤ)
    (ok : A → Prop) {k m : ℕ}

lemma pick (P : Multiset A) (hn : P ≠ 0) (h : |imb P.sum| ≤ k)
    (hp : ∀ a ∈ P, |imb a| ≤ k) :
    ∃ a ∈ P, |imb P.sum - imb a| ≤ k := by
  rw [abs_le] at h
  by_cases h₀ : imb P.sum = 0
  · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hn
    exact ⟨a, ha, by rw [h₀, zero_sub, abs_neg]; exact hp a ha⟩
  rcases lt_or_gt_of_ne h₀ with h₀ | h₀
  · obtain ⟨a, ha, hneg⟩ : ∃ a ∈ P, imb a < 0 := by
      by_contra! h'
      rw [map_multiset_sum] at h₀
      exact h₀.not_ge (Multiset.sum_nonneg fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
        exact h' y hy)
    exact ⟨a, ha, abs_le.mpr (by have := abs_le.mp (hp a ha); omega)⟩
  obtain ⟨a, ha, hpos⟩ : ∃ a ∈ P, 0 < imb a := by
    by_contra! h'
    have hle : ((P.map (fun x => -imb x)).sum) ≥ 0 := by
      refine Multiset.sum_nonneg fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      exact neg_nonneg.mpr (h' y hy)
    rw [Multiset.sum_map_neg, ← map_multiset_sum] at hle
    omega
  exact ⟨a, ha, abs_le.mpr (by have := abs_le.mp (hp a ha); omega)⟩

lemma greedy (hz : ok 0) (ha : ∀ x y, ok x → ok y → ok (x+y)) (hm : k ≤ m)
    (P : Multiset A) (h : |imb P.sum| ≤ k)
    (hp : ∀ a ∈ P, ok a ∧ size a ≤ k ∧ |imb a| ≤ k) :
    ∃ (R : A) (L : List A), R + L.sum = P.sum ∧ |imb L.sum| ≤ k ∧
      (∀ U ∈ R :: L, ok U ∧ size U ≤ m ∧ |imb U| ≤ 2*(k:ℤ)) ∧
      L.length * (m-k+1) ≤ size L.sum := by
  induction P using Multiset.strongInductionOn with
  | _ P ih =>
    by_cases hn : P = 0
    · exact ⟨0, [], by simp [hn, hz]⟩
    obtain ⟨a, hmem, hnext⟩ := pick imb P hn h (fun x hx => (hp x hx).2.2)
    obtain ⟨hok, hsize, him⟩ := hp a hmem
    obtain ⟨Q, rfl⟩ := Multiset.exists_cons_of_mem hmem
    rw [Multiset.sum_cons, map_add, add_sub_cancel_left] at hnext
    obtain ⟨R, L, he, hl, hr, hc⟩ := ih Q (Multiset.lt_cons_self _ _) hnext
      (fun x hx => hp _ (Multiset.mem_cons_of_mem hx))
    obtain ⟨ho, hw, _⟩ := hr R (by simp)
    rw [Multiset.sum_cons, ← he] at h ⊢
    by_cases fit : size a + size R ≤ m
    · refine ⟨a+R, L, add_assoc _ _ _, hl, ?_, hc⟩
      intro U hu
      rcases List.mem_cons.mp hu with rfl | hu
      · refine ⟨ha _ _ hok ho, by rw [map_add]; exact fit, ?_⟩
        rw [← add_assoc, map_add, abs_le] at h
        rw [abs_le] at hl ⊢
        omega
      exact hr _ (List.mem_cons_of_mem _ hu)
    · refine ⟨a, R :: L, by rw [List.sum_cons], by rw [List.sum_cons, he]; exact hnext, ?_, ?_⟩
      · intro U hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨hok, hsize.trans hm, by omega⟩
        exact hr U hu
      rw [List.length_cons, Nat.succ_mul, List.sum_cons, map_add]
      omega

lemma packed (hz : ok 0) (ha : ∀ x y, ok x → ok y → ok (x+y)) (hm : k < m)
    (P : Multiset A) (h : |imb P.sum| ≤ k)
    (hp : ∀ a ∈ P, ok a ∧ size a ≤ k ∧ |imb a| ≤ k) :
    ∃ (r : ℕ) (U : Fin r → A), (∑ i, U i) = P.sum ∧
      (∀ i, ok (U i) ∧ size (U i) ≤ m ∧ |imb (U i)| ≤ 2*(k:ℤ)) ∧
      r ≤ 1 + size P.sum / (m-k+1) := by
  obtain ⟨R,L,he,_,hr,hc⟩ := greedy size imb ok hz ha hm.le P h hp
  refine ⟨_, (R::L).get, by rw [← List.sum_ofFn, List.ofFn_get, List.sum_cons, he],
    fun i => hr _ (List.get_mem _ i), ?_⟩
  rw [← he, map_add, List.length_cons, add_comm 1]
  exact Nat.succ_le_succ ((Nat.le_div_iff_mul_le (by omega)).mpr (hc.trans (Nat.le_add_left _ _)))

end Greedy

abbrev Line := Bool → Multiset ℤ
def weight : Line →+ ℕ where
  toFun x := (x false).card + (x true).card
  map_zero' := by simp
  map_add' := by intros; simp; omega

def imbalance : Line →+ ℤ where
  toFun x := ((x false).card : ℤ) - (x true).card
  map_zero' := by simp
  map_add' := by intros; simp; omega

def good (x : Line) := (x false).sum + (x true).sum = 0
def separate : Multiset ℤ →+ Line where
  toFun U b := U.filter (fun x => decide (x < 0) = b)
  map_zero' := by ext; simp
  map_add' := by intros; funext; simp [Multiset.filter_add]

lemma separate_add (U : Multiset ℤ) : separate U false + separate U true = U := by
  simpa [separate, add_comm] using Multiset.filter_add_not (fun x : ℤ => x < 0) U

def pad (b : Bool) : Line := fun c => if b = c then {0} else 0
def padding (s : ℕ) : Multiset Line :=
  ∑ b, Multiset.replicate (pMax s - p s b) (pad b)

lemma padding_sum (s : ℕ) (b : Bool) :
    (padding s).sum b = Multiset.replicate (pMax s - p s b) 0 := by
  simp only [padding, Fintype.sum_bool, Multiset.sum_add, Multiset.sum_replicate]
  cases b <;> simp [pad, ← Multiset.nsmul_singleton]

lemma separate_top (s : ℕ) (b : Bool) :
    separate (top s false + top s true) b = top s b := by
  have he (c : Bool) : separate (top s c) b = if c = b then top s c else 0 := by
    change Multiset.filter _ _ = _
    split
    next h => exact Multiset.filter_eq_self.mpr fun x hx => (top_range s c x hx).2.2.trans h
    next h =>
      by_contra hn
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hn
      obtain ⟨hm, he⟩ := Multiset.mem_filter.mp hx
      exact h ((top_range s c x hm).2.2.symm.trans he)
  rw [map_add, Pi.add_apply, he, he]
  cases b <;> simp


lemma enumerate {A : Type} [Fintype A] (U : Multiset ℤ) (hc : U.card ≤ Fintype.card A) :
    ∃ (v : A → ℤ) (z : ℕ), ∑ x, ({v x} : Multiset ℤ) = U + Multiset.replicate z 0 := by
  let z := Fintype.card A - U.card
  let V := U + Multiset.replicate z 0
  let e : A ≃ Fin V.toList.length := Fintype.equivOfCardEq (by simp [V, z, Nat.add_sub_of_le hc])
  refine ⟨fun x => V.toList.get (e x), z, ?_⟩
  rw [Equiv.sum_comp e (fun j => ({V.toList.get j} : Multiset ℤ)), ← List.sum_ofFn]
  have h := Multiset.sum_map_singleton (V.toList : Multiset ℤ)
  rw [Multiset.map_coe, Multiset.sum_coe, Multiset.coe_toList] at h
  convert h using 2
  change List.ofFn ((fun w => ({w} : Multiset ℤ)) ∘ V.toList.get) = _
  rw [← List.map_ofFn (f := V.toList.get) (g := fun w => ({w} : Multiset ℤ)), List.ofFn_get]

lemma realize {A : Type} [Fintype A] {r : ℕ} (U : Fin r → Multiset ℤ)
    (V : Multiset ℤ) (hc : ∀ i, (U i).card ≤ Fintype.card A)
    (he : ∃ z, ∑ i, U i = V + Multiset.replicate z 0)
    (hb : ∀ x ∈ V, |x| ≤ s) :
    ∃ v : Fin r → A → ℤ, (∀ i, ∑ x, v i x = (U i).sum) ∧ (∀ i x, |v i x| ≤ s) ∧
      ∀ f : ℤ → Poly, f 0 = 0 → ∑ i, ∑ x, f (v i x) = gather f V := by
  choose v z hv using fun i => enumerate _ (hc i)
  obtain ⟨n, hn⟩ := he
  have heq : ∑ i, ∑ x, ({v i x} : Multiset ℤ) = V + Multiset.replicate (n + ∑ i, z i) 0 := by
    simp only [hv, sum_add_distrib, hn, add_assoc, ← Multiset.nsmul_singleton, sum_smul, add_smul]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i
    have h := congrArg (gather id) (hv i)
    simp only [map_sum, map_add, gather_one, gather_rep, id_eq, smul_zero, add_zero] at h
    simpa [gather] using h
  · intro i x
    have hi : v i x ∈ ∑ j, ∑ y, ({v j y} : Multiset ℤ) :=
      Multiset.mem_sum.mpr ⟨i, mem_univ _, Multiset.mem_sum.mpr ⟨x, mem_univ _, by simp⟩⟩
    rw [heq, Multiset.mem_add, Multiset.mem_replicate] at hi
    rcases hi with h | ⟨_, h⟩
    · exact hb _ h
    · simp [h]
  · intro f hf
    simpa only [map_sum, map_add, gather_one, gather_rep, hf, smul_zero, add_zero] using
      congrArg (gather f) heq

abbrev Col (d : ℕ) := Fin d × Bool
abbrev Core (d : ℕ) := Bool × Col d

theorem top_packing (hs : 2 ≤ s) (hd : 3*s < 2*d) :
    ∃ (r : ℕ) (v : Fin r → Core d → ℤ), r ≤ 1 + pMax s / (2*d-3*s) ∧
      (∀ i, ∑ x, v i x = 0) ∧ (∀ i x, |v i x| ≤ s) ∧
      ∀ b (f : ℤ → Poly), f 0 = 0 → ∑ i, ∑ x, f (v i (b,x)) = gather f (top s b) := by
  obtain ⟨P, hp, hall⟩ := zero_sum_partition _ (top_zero hs) (s := s) (by
    intro x hx
    obtain ⟨b,hb⟩ : ∃ b, x ∈ top s b := (Multiset.mem_add.mp hx).elim
      (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    exact ⟨(top_range s b x hb).1,(top_range s b x hb).2.1⟩)
  let Q : Multiset Line := (P : Multiset _).map separate + padding s
  have he (b : Bool) : Q.sum b = top s b + Multiset.replicate (pMax s - p s b) 0 := by
    unfold Q
    rw [ Multiset.sum_add, ← map_multiset_sum, Multiset.sum_coe, hp,
      Pi.add_apply, separate_top, padding_sum]
  have hc (b : Bool) : (Q.sum b).card = pMax s := by
    rw [he, Multiset.card_add, top_card, Multiset.card_replicate, Nat.add_sub_of_le]
    cases b <;> simp [pMax]
  have hq (a : Line) (ha : a ∈ Q) : good a ∧ weight a ≤ 2*s ∧ |imbalance a| ≤ ↑(2*s : ℕ) := by
    suffices good a ∧ weight a ≤ 2*s by
      exact ⟨this.1, this.2, by
        have h := this.2
        simp only [weight, imbalance, AddMonoidHom.coe_mk, ZeroHom.coe_mk, abs_le] at *
        omega⟩
    rcases Multiset.mem_add.mp ha with ha | ha
    · obtain ⟨U, hu, rfl⟩ := Multiset.mem_map.mp ha
      obtain ⟨_,hz,hle⟩ := hall U (Multiset.mem_coe.mp hu)
      exact ⟨by rw [good, ← Multiset.sum_add, separate_add, hz], by
        change (separate U false).card + (separate U true).card ≤ _
        rw [← Multiset.card_add, separate_add]; exact hle⟩
    obtain ⟨b, _, hm⟩ := Multiset.mem_sum.mp ha
    obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hm
    cases b <;> simp [good, weight, pad] <;> omega
  obtain ⟨r,U,hU,hu,hr⟩ := packed weight imbalance good (by simp [good])
    (by intro a b h k; simp only [good, Pi.add_apply, Multiset.sum_add] at *; omega)
    (m := 4*d-4*s) (k := 2*s) (by omega) Q (by simp [imbalance, hc]) hq
  have cap (b : Bool) (i : Fin r) : (U i b).card ≤ Fintype.card (Col d) := by
    obtain ⟨_,hw,hi⟩ := hu i
    simp [weight, imbalance, abs_le, Col] at hw hi ⊢
    cases b <;> omega
  choose v hv hb hf using fun b => realize (fun i => U i b) (top s b) (cap b)
    ⟨_, by rw [← Finset.sum_apply, hU, he]⟩ (fun x hx => (top_range s b x hx).2.1)
  refine ⟨r, fun i x => v x.1 i x.2, ?_, ?_, fun i x => hb _ i _, hf⟩
  · have hw : weight Q.sum = 2 * pMax s := by simp [weight, hc, two_mul]
    have hr' := hr.trans (Nat.add_le_add_left (Nat.div_le_div_left (Nat.le_succ _) (by omega)) 1)
    rw [hw, show 4*d-4*s-2*s = 2*(2*d-3*s) by omega, Nat.mul_div_mul_left _ _ (by decide)] at hr'
    exact hr'
  intro i
  rw [Fintype.sum_prod_type, Fintype.sum_bool, hv, hv, add_comm]
  exact (hu i).1

lemma simple_packing {A : Type} [Fintype A] {k : ℕ} (hk : k < Fintype.card A)
    (V : Multiset ℤ) (P : Multiset (Multiset ℤ)) (he : P.sum = V)
    (ok : Multiset ℤ → Prop) (hz : ok 0) (ha : ∀ x y, ok x → ok y → ok (x+y))
    (hp : ∀ a ∈ P, ok a ∧ a.card ≤ k) (hb : ∀ x ∈ V, |x| ≤ s) :
    ∃ (r : ℕ) (v : Fin r → A → ℤ), r ≤ 1 + V.card / (Fintype.card A-k+1) ∧
      (∀ i, ∃ U, ok U ∧ ∑ x, v i x = U.sum) ∧ (∀ i x, |v i x| ≤ s) ∧
      ∀ f : ℤ → Poly, f 0 = 0 → ∑ i, ∑ x, f (v i x) = gather f V := by
  obtain ⟨r,U,hU,hu,hr⟩ := packed Multiset.cardHom 0 ok hz ha hk P (by simp)
    (fun a h => ⟨(hp a h).1, (hp a h).2, by simp⟩)
  rw [he] at hU hr
  obtain ⟨v,hv,hb,hf⟩ := realize U V (fun i => (hu i).2.1)
    ⟨0, by simp [hU]⟩ hb
  exact ⟨r,v,hr,fun i => ⟨U i, (hu i).1, hv i⟩,hb,hf⟩


/-! ## The cycle square -/

def triangle (d : ℕ) : Finset (Fin d × Fin d) := {x : Fin d × Fin d | x.1 < x.2}

lemma triangle_sum {R : Type} [AddCommMonoid R] (f : Fin d × Fin d → R) :
    (∑ x : ↥(triangle d), f x) = ∑ i, ∑ j, if i < j then f (i,j) else 0 := by
  rw [← sum_subtype (triangle d) (fun _ => Iff.rfl), triangle, sum_filter,
    Fintype.sum_prod_type]

lemma triangle_card (d : ℕ) :
    2 * Fintype.card ↥(triangle d) + d = d^2 := by
  have hc : Fintype.card ↥(triangle d) = ∑ i : Fin d, ∑ j : Fin d, if i < j then 1 else 0 := by
    simpa using triangle_sum (d := d) (fun _ => (1:ℕ))
  have hd : d = ∑ i : Fin d, ∑ j : Fin d, if i = j then 1 else 0 := by simp
  rw [two_mul, hc]
  conv_lhs =>
    lhs; rhs; rw [sum_comm]
  conv_lhs =>
    rhs; rw [hd]
  simp only [← sum_add_distrib]
  have h (x y : Fin d) : (if x < y then 1 else 0) + (if y < x then 1 else 0) +
      (if x = y then 1 else 0) = (1:ℕ) := by split_ifs <;> omega
  simp [h, sq]

def loadScores (s : ℕ) (b : Bool) : Multiset ℤ :=
  ∑ i ∈ range s, Multiset.replicate (cycles s b i) ↑(i+1)

structure Plan (s d : ℕ) where
  val : Bool → Fin d → Fin d → ℤ
  support : ∀ b i j, ¬i < j → val b i j = 0
  bound : ∀ b i j, |val b i j| ≤ s
  hist : ∀ b, ∑ i, ∑ j, D s (val b i j) =
    ∑ i ∈ range s, (cycles s b i : Poly) * D s ↑(i+1)

lemma plan_exists (hs : 2 ≤ s) (hc : M s ^ 2 + 2 * (2*d) ≤ (2*d)^2 + T s) :
    Nonempty (Plan s d) := by
  have cap (b : Bool) : (loadScores s b).card ≤ Fintype.card ↥(triangle d) := by
    rw [loadScores, Multiset.card_sum]
    simp only [Multiset.card_replicate]
    nlinarith only [triangle_card d, cycle_budget hs b, hc]
  choose u z hu using fun b => enumerate _ (cap b)
  let a (b : Bool) (x : Fin d × Fin d) : ℤ :=
    if h : x ∈ triangle d then u b ⟨x,h⟩ else 0
  refine ⟨fun b i j => a b (i,j), ?_, ?_, ?_⟩
  · intro b i j h
    exact dite_eq_right (by simpa [triangle] using h)
  · intro b i j
    unfold a
    split
    next h =>
      let x : ↥(triangle d) := ⟨(i,j),h⟩
      have hm : u b x ∈ ∑ y, ({u b y} : Multiset ℤ) :=
        Multiset.mem_sum.mpr ⟨x, mem_univ _, by simp⟩
      rw [hu, Multiset.mem_add] at hm
      change |u b x| ≤ _
      rcases hm with hm | hm
      · obtain ⟨k,hk,hv⟩ := Multiset.mem_sum.mp hm
        rw [(Multiset.mem_replicate.mp hv).2, abs_of_nonneg (by positivity)]
        exact_mod_cast mem_range.mp hk
      · rw [(Multiset.mem_replicate.mp hm).2]; simp
    · simp
  · intro b
    have hh := congrArg (gather (D s)) (hu b)
    simp only [loadScores, map_sum, map_add, gather_one, gather_rep, D_zero, smul_zero,
      add_zero, nsmul_eq_mul] at hh
    refine Eq.trans ?_ hh
    have ha (x : ↥(triangle d)) : D s (u b x) = D s (a b x) := by simp [a, x.property]
    rw [sum_congr rfl (fun x _ => ha x), triangle_sum (fun x => D s (a b x))]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      by_cases h : i < j <;> simp [h, a, triangle]

def ev (e : EvenOrder s) := e.elim 0 (fun i => 2*(i.val+1))
def od (o : OddOrder s) := o.elim 0 orderO
def high (e : EvenOrder s) := decide (ev e = 2*s)
def lab (h : Bool) (x : Core d) := if h then x.1 else x.2.2

/-- Each upper triangular slot uses the four edges between two partner
pairs. The destination class runs over both classes, giving one internal
cycle and one crossing cycle. -/
def forward (P : Plan s d) (x y : Core d) :=
  if x.2.2 = y.2.2 then P.val x.1 x.2.1 y.2.1 else -P.val x.1 x.2.1 y.2.1

def square (P : Plan s d) (x y : Core d) := forward P x y - forward P y x

lemma disjoint (P : Plan s d) (x y : Core d) : forward P x y = 0 ∨ forward P y x = 0 := by
  rcases le_total x.2.1 y.2.1 with h | h
  · right; simp [forward, P.support _ _ _ (not_lt.mpr h)]
  left; simp [forward, P.support _ _ _ (not_lt.mpr h)]

lemma square_bound (P : Plan s d) (x y : Core d) : |square P x y| ≤ s := by
  have h (x y : Core d) : |forward P x y| ≤ s := by
    unfold forward; split <;> simpa only [abs_neg] using P.bound x.1 x.2.1 y.2.1
  rcases disjoint P x y with he | he <;> simp [square, he, h]

lemma square_zero (P : Plan s d) (x : Core d) : ∑ y, square P x y = 0 := by
  simp only [Fintype.sum_prod_type]
  refine sum_eq_zero fun b _ => sum_eq_zero fun i _ => ?_
  cases hx : x.2.2 <;> simp [square, forward, hx]

def changeAt (s : ℕ) (a b c : Poly) (f g : Bool) (x : ℤ) :=
  (a*S f + b*S g + c*S f*S g) * (level s x - level s 0)

@[simp] lemma change_zero (s : ℕ) (a b c : Poly) (f g : Bool) :
    changeAt s a b c f g 0 = 0 := by simp [changeAt]

def edge (s : ℕ) (a b c : Poly) (f g : Bool) (x : ℤ) :=
  changeAt s a b c f g x + changeAt s a b c g f (-x)

def inside (s : ℕ) := ∑ b, S b * gather (D s) (loadScores s b)
def reverseMass (s : ℕ) := ∑ b, S b * gather (D s) (top s b)

lemma share (hs : 2 ≤ s) : 4 * inside s + 2 * reverseMass s = 2 * H_k s (2*s) := by
  rw [even_expansion (even_two_mul _) le_rfl (by omega)]
  simp only [inside, reverseMass, loadScores, top, map_sum, gather_rep, nsmul_eq_mul, mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := range s), ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [K_coeff (mem_range.mp hi)]
  have he : (4:Poly) * tail s (i+1) + 2 * v s i = 2 * ((2*s).choose (s+i+1) : Poly) := by
    exact_mod_cast cost_sharing hs i
  simp only [cycles, slots, w, Fintype.sum_bool]
  cases side s i <;>
    simp only [S, sign, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      neg_one_mul, one_mul, D_neg, map_neg, map_one, map_natCast, Nat.cast_zero]
  · linear_combination D s ↑(i+1) * he
  · linear_combination -D s ↑(i+1) * he


lemma cycle_hist (h f : Bool) (x : ℤ) (a b c : Poly) :
    (∑ g : Bool, ∑ t : Bool, ∑ u : Bool,
      edge s a b c (if h then f else t) (if h then g else u) (if t = u then x else -x)) =
      if h then (a+b)*4*S f*D s x else 0 := by
  cases h <;> simp only [Fintype.sum_bool, edge, changeAt, D, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, Sf, St, neg_neg] <;> ring

lemma square_hist (P : Plan s d) (h : Bool) (a b c : Poly) :
    (∑ x, ∑ y, changeAt s a b c (lab h x) (lab h y) (square P x y)) =
      if h then (a+b)*4*inside s else 0 := by
  have he (x y : Core d) :
      changeAt s a b c (lab h x) (lab h y) (square P x y) =
      changeAt s a b c (lab h x) (lab h y) (forward P x y) +
      changeAt s a b c (lab h x) (lab h y) (-forward P y x) := by
    rcases disjoint P x y with hz | hz <;> simp [square, hz]
  let F (x y : Core d) := edge s a b c (lab h x) (lab h y) (forward P x y)
  have hf (f : Bool) (i : Fin d) :
      ∑ t : Bool, ∑ y, F (f,i,t) y =
      ∑ j, if h then (a+b)*4*S f*D s (P.val f i j) else 0 := by
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    conv_lhs =>
      arg 2; ext g; rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => cycle_hist h f (P.val f i j) a b c
  calc
    _ = ∑ x, ∑ y, F x y := by
      simp only [he, F, edge, sum_add_distrib]
      exact congrArg (_ + ·) sum_comm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type (α₁ := Fin d) (α₂ := Bool), hf]
      cases h
      · simp
      simp only [↓reduceIte, ← mul_sum, P.hist, inside, loadScores, map_sum, gather_rep,
        nsmul_eq_mul, mul_assoc]

/-! ## Rectangles of appended letters -/

abbrev Four := Bool × Bool

structure Block (s d : ℕ) where
  score : Four → Core d → ℤ
  label : EvenOrder s → OddOrder s → Four → Bool
  bal : ∀ e o, ∑ u, S (label e o u) = 0
  row : ∀ u, ∑ x, score u x = 0
  col : ∀ x, ∑ u, score u x = 0
  bd : ∀ u x, |score u x| ≤ s

def Block.hist (e : EvenOrder s) (o : OddOrder s) (a b c : Poly) (B : Block s d) :=
  ∑ u, ∑ x, edge s a b c (B.label e o u) (lab (high e) x) (B.score u x)

def partner (x : Core d) : Core d := (x.1, x.2.1, !x.2.2)
def flipCol (d : ℕ) : Equiv.Perm (Core d) :=
  Function.Involutive.toPerm partner (by intro x; simp [partner])

def oddLabel (on : Bool) (u : Four) := if on then u.2 else u.1 ^^ u.2
def oddScore (v : Core d → ℤ) (u : Four) (x : Core d) :=
  let y := if u.1 then partner x else x
  if u.2 then -v y else v y

def oddBlock (j : ℕ) (v : Core d → ℤ) (hz : ∑ x, v x = 0) (hb : ∀ x, |v x| ≤ s) :
    Block s d where
  score := oddScore v
  label _ o := oddLabel (decide (od o = j))
  bal := by
    intro e o
    by_cases h : od o = j <;> simp [Fintype.sum_prod_type, oddLabel, h]
  row := by
    rintro ⟨t,u⟩
    have hh : ∑ x, v (partner x) = 0 := (Equiv.sum_comp (flipCol d) v).trans hz
    cases t <;> cases u <;> simp [oddScore, sum_neg_distrib, hz, hh]
  col := by intro x; simp [Fintype.sum_prod_type, oddScore]
  bd := by rintro ⟨t,u⟩ x; cases t <;> cases u <;> simp [oddScore, hb]

lemma odd_four (v : Core d → ℤ) (x : Core d) (h on : Bool) (a b c : Poly) :
    (∑ u : Bool, edge s a b c (oddLabel on (false,u)) (lab h x)
        (oddScore v (false,u) x)) +
    (∑ u : Bool, edge s a b c (oddLabel on (true,u)) (lab h (partner x))
        (oddScore v (true,u) (partner x))) =
    (if on then 2*(a-b)*diff s (v x) else 0) +
    (if h then 2*(a+b)*S x.1*D s (v x) else 0) := by
  obtain ⟨f,i,t⟩ := x
  cases h <;> cases on <;> cases t <;>
    simp [edge, D, diff, lab, oddLabel, oddScore, partner, changeAt] <;> ring

lemma odd_hist (j : ℕ) (v : Core d → ℤ) (hz : ∑ x, v x = 0) (hb : ∀ x, |v x| ≤ s)
    (e : EvenOrder s) (o : OddOrder s) (a b c : Poly) :
    Block.hist e o a b c (oddBlock j v hz hb) =
      (if od o = j then 2*(a-b)*∑ x, diff s (v x) else 0) +
      (if high e then 2*(a+b)*∑ x, S x.1 * D s (v x) else 0) := by
  let F (t : Bool) (x : Core d) := ∑ u, edge s a b c
    (oddLabel (decide (od o = j)) (t,u)) (lab (high e) x) (oddScore v (t,u) x)
  have hh : Block.hist e o a b c (oddBlock j v hz hb) =
      (∑ x, F false x) + ∑ x, F true (partner x) := by
    rw [show (∑ x, F true (partner x)) = ∑ x, F true x from Equiv.sum_comp (flipCol d) (F true)]
    rw [Block.hist, Fintype.sum_prod_type, Fintype.sum_bool, add_comm, sum_comm,
      sum_comm (s := (univ : Finset Bool)) (t := (univ : Finset (Core d)))]
    rfl
  rw [hh, ← sum_add_distrib]
  unfold F
  simp only [odd_four, decide_eq_true_eq, sum_add_distrib, ← mul_sum, mul_assoc,
    ← ite_sum_zero]


def evenLabel (on δ : Bool) (u : Four) := if on then δ ^^ u.1 else u.2
def evenScore (v : Fin d → ℤ) (u : Four) (x : Core d) :=
  if u.1 then 0 else if u.2 = x.2.2 then v x.2.1 else -v x.2.1

def evenBlock (j : ℕ) (δ : Bool) (v : Fin d → ℤ) (hb : ∀ i, |v i| ≤ s) :
    Block s d where
  score := evenScore v
  label e _ := evenLabel (decide (ev e = j)) δ
  bal := by
    intro e o
    by_cases h : ev e = j <;> cases δ <;> simp [Fintype.sum_prod_type, evenLabel, h]
  row := by
    rintro ⟨t,u⟩
    cases t <;> cases u <;> simp [Fintype.sum_prod_type, evenScore]
  col := by
    intro x
    cases h : x.2.2 <;> simp [Fintype.sum_prod_type, evenScore, h]
  bd := by
    intro u x
    unfold evenScore; split_ifs <;> simp [hb]

lemma even_four (v : Fin d → ℤ) (i : Fin d) (δ h on : Bool) (a b c : Poly) :
    (∑ u : Four, ∑ g : Bool, ∑ t : Bool,
      edge s a b c (evenLabel on δ u) (lab h (g,i,t)) (evenScore v u (g,i,t))) =
      if on then 4*(a+b)*S δ*D s (v i) else 0 := by
  cases h <;> cases on <;>
    simp [Fintype.sum_prod_type, edge, D, lab, evenLabel, evenScore, changeAt] <;> ring

lemma even_hist (j : ℕ) (δ : Bool) (v : Fin d → ℤ) (hb : ∀ i, |v i| ≤ s)
    (e : EvenOrder s) (o : OddOrder s) (a b c : Poly) :
    Block.hist e o a b c (evenBlock j δ v hb) =
      if ev e = j then 4*(a+b)*S δ*∑ i, D s (v i) else 0 := by
  unfold Block.hist
  simp only [evenBlock, Fintype.sum_prod_type (α₁ := Bool) (α₂ := Col d),
    Fintype.sum_prod_type (α₁ := Fin d) (α₂ := Bool)]
  conv_lhs =>
    arg 2; ext u; rw [sum_comm]
  rw [sum_comm]
  simp only [even_four, decide_eq_true_eq, ← ite_sum_zero, ← mul_sum]

def norm1 (s j : ℕ) := ∑ i ∈ range (2*s+1), ((H_k s j).coeff i).natAbs

lemma norm_eq (s j : ℕ) :
    (norm1 s j : ℤ) = ∑ i ∈ range (2*s+1), |(H_k s j).coeff i| := by
  simp [norm1]

def copies (s j : ℕ) (δ : Bool) (i : ℕ) :=
  (sign δ * (H_k s j).coeff (s+i+1)).toNat

def evenBag (s j : ℕ) (δ : Bool) : Multiset ℤ :=
  ∑ i ∈ range s, Multiset.replicate (copies s j δ i) ↑(i+1)

lemma evenBag_count (he : Even j) (hj : j ≤ 2*s) :
    2 * ∑ δ, (evenBag s j δ).card ≤ norm1 s j := by
  simp only [evenBag, Multiset.card_sum, Multiset.card_replicate]
  rw [sum_comm, norm1, split_sum, mul_sum]
  refine le_add_left (sum_le_sum fun i hi => ?_)
  have := mem_range.mp hi
  rw [show s-1-i = 2*s-(s+i+1) by omega, even_symm he hj (by omega)]
  simp [copies, sign]
  omega

lemma evenBag_hist (he : Even j) (hj : j ≤ 2*s) (hp : 0 < j) :
    ∑ δ, S δ * gather (D s) (evenBag s j δ) = H_k s j := by
  rw [even_expansion he hj hp]
  simp only [evenBag, map_sum, gather_rep, nsmul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h (z : ℤ) : (((-z).toNat : Poly) * (-1) + (z.toNat : Poly)) = C z := by
    have hz := congrArg (C (R := ℤ)) (show (z.toNat:ℤ) - (-z).toNat = z by omega)
    rw [map_sub, map_natCast, map_natCast] at hz
    rw [← hz]; ring
  simp only [copies, Fintype.sum_bool, Sf, St, sign, Bool.false_eq_true,
    ↓reduceIte, neg_one_mul, one_mul, ← h ((H_k s j).coeff (s+i+1))]
  ring

abbrev Bags (s d : ℕ) := Multiset (Block s d)
def rect (B : Bags s d) (e : EvenOrder s) (o : OddOrder s) (a b c : Poly) :=
  gather (Block.hist e o a b c) B

lemma even_blocks (hd : 2*s ≤ d) (he : Even j) (hj : j ≤ 2*s) (hp : 2 ≤ j) :
    ∃ B : Bags s d, B.card * d ≤ 2*d + norm1 s j ∧
      ∀ e o a b c, rect B e o a b c = if ev e = j then 4*(a+b)*H_k s j else 0 := by
  have one (δ : Bool) : ∃ B : Bags s d, B.card * d ≤ d + (evenBag s j δ).card ∧
      ∀ e o a b c, rect B e o a b c =
        if ev e = j then 4*(a+b)*(S δ*gather (D s) (evenBag s j δ)) else 0 := by
    let V := evenBag s j δ
    have hk : 1 < Fintype.card (Fin d) := by simp; omega
    obtain ⟨r,v,hr,_,hb,hf⟩ := simple_packing (s := s) hk V (V.map (fun x => {x}))
      (Multiset.sum_map_singleton V) (fun _ => True) trivial (by simp) (by
        intro a ha
        obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp ha
        simp) (by
        intro x hx
        obtain ⟨i,hi,hm⟩ := Multiset.mem_sum.mp hx
        rw [(Multiset.mem_replicate.mp hm).2, abs_of_nonneg (by positivity)]
        exact_mod_cast mem_range.mp hi)
    refine ⟨∑ i, {evenBlock j δ (v i) (hb i)}, ?_, ?_⟩
    · simp [Multiset.card_sum]
      rw [Fintype.card_fin, Nat.sub_add_cancel (by omega : 1 ≤ d)] at hr
      have hh := Nat.mul_le_mul_right d hr
      rw [add_mul, one_mul] at hh
      exact hh.trans (Nat.add_le_add_left (Nat.div_mul_le_self _ _) _)
    · intro e o a b c
      simp only [rect, map_sum, gather_one, even_hist, ← ite_sum_zero, ← mul_sum,
        hf _ (D_zero s), mul_assoc]
      rfl
  choose B hc hh using one
  refine ⟨∑ δ, B δ, ?_, ?_⟩
  · rw [Multiset.card_sum, sum_mul]
    refine (sum_le_sum (fun δ _ => hc δ)).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_bool, smul_eq_mul]
    have := evenBag_count he hj
    omega
  · intro e o a b c
    unfold rect at *
    simp only [map_sum, hh, ← ite_sum_zero, ← mul_sum, evenBag_hist he hj (by omega)]


lemma odd_blocks (hd : 2*s ≤ d) (ho : Odd j) (hj : j ≤ 2*s) (hp : 3 ≤ j) :
    ∃ B : Bags s d, B.card * d ≤ 2*d + norm1 s j ∧
      ∀ e o a b c, rect B e o a b c = if od o = j then 4*(a-b)*H_k s j else 0 := by
  obtain ⟨P,he,hp'⟩ := zero_sum_partition _ (V_zero ho hp hj) (V_range ho hj)
  have hk : 2*s < Fintype.card (Col d) := by simp [Col]; omega
  obtain ⟨r,v,hr,hz,hb,hf⟩ := simple_packing hk _ (P : Multiset _) (by
    rw [Multiset.sum_coe, he]) (fun U => U.sum = 0) (by simp)
    (by intro x y hx hy; rw [Multiset.sum_add, hx, hy, zero_add])
    (fun U h => (hp' U (Multiset.mem_coe.mp h)).2) (fun x hx => (V_range ho hj x hx).2)
  let u (i : Fin r) (x : Core d) := v i x.2
  have hu (i : Fin r) : ∑ x, u i x = 0 := by
    obtain ⟨U,hU,h⟩ := hz i
    simp only [u, Fintype.sum_prod_type (α₁ := Bool), h, hU, sum_const_zero]
  have hb' (i : Fin r) (x : Core d) : |u i x| ≤ s := hb _ _
  refine ⟨∑ i, {oddBlock j (u i) (hu i) (hb' i)}, ?_, ?_⟩
  · simp [Multiset.card_sum]
    rw [V_card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hr
    have hh := Nat.mul_le_mul_right d hr
    rw [add_mul, one_mul] at hh
    have hc := (Nat.mul_le_mul_left (p_o s j / (d*2-2*s+1))
      (show d ≤ d*2-2*s+1 by omega)).trans (Nat.div_mul_le_self _ _)
    have h := (twice_p_o hp hj).trans (norm_eq s j).symm
    omega
  · intro e o a b c
    have h : ∑ i, ∑ x, diff s (v i x) = H_k s j :=
      (hf _ (diff_zero s)).trans (V_histogram ho hj)
    have hh (i : Fin r) : ∑ x, S x.1 * D s (u i x) = 0 := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [St, Sf, u, neg_one_mul, one_mul, sum_neg_distrib, neg_add_cancel]
    simp only [rect, map_sum, gather_one, odd_hist, hh, mul_zero, ite_self, add_zero,
      ← ite_sum_zero, ← mul_sum]
    simp only [Fintype.sum_prod_type (α₁ := Bool) (α₂ := Col d), Fintype.sum_bool,
      u, sum_add_distrib, h]
    split <;> ring

lemma top_blocks (hs : 2 ≤ s) (hd : 3*s < 2*d) :
    ∃ B : Bags s d, B.card ≤ 1 + pMax s / (2*d-3*s) ∧
      ∀ e o a b c, rect B e o a b c =
        (if od o = 2*s-1 then 2*(a-b)*H_k s (2*s-1) else 0) +
        (if high e then 2*(a+b)*reverseMass s else 0) := by
  obtain ⟨r,v,hr,hz,hb,hf⟩ := top_packing hs hd
  refine ⟨∑ i, {oddBlock (2*s-1) (v i) (hz i) (hb i)}, by simpa [Multiset.card_sum], ?_⟩
  intro e o a b c
  have hh : ∑ i, ∑ x, diff s (v i x) = H_k s (2*s-1) := by
    simp only [Fintype.sum_prod_type (α₁ := Bool) (α₂ := Col d)]
    rw [sum_comm]
    simp only [hf _ _ (diff_zero s), top_hist hs]
  have hu : ∑ i, ∑ x, S x.1 * D s (v i x) = reverseMass s := by
    simp only [Fintype.sum_prod_type (α₁ := Bool) (α₂ := Col d)]
    rw [sum_comm]
    simp only [← mul_sum, hf _ _ (D_zero s), reverseMass]
  simp only [rect, map_sum, gather_one, odd_hist, sum_add_distrib,
    ← ite_sum_zero, ← mul_sum, hh, hu]

def middle (s : ℕ) := Icc 2 (2*s-2)
def mass (s : ℕ) := ∑ j ∈ middle s, norm1 s j

lemma middle_blocks (hd : 2*s ≤ d) :
    ∃ B : Bags s d, B.card * d ≤ 4*s*d + mass s ∧
      ∀ e o a b c, rect B e o a b c =
        (if ev e ∈ middle s then 4*(a+b)*H_k s (ev e) else 0) +
        (if od o ∈ middle s then 4*(a-b)*H_k s (od o) else 0) := by
  have he (e : EvenOrder s) : Even (ev e) := by
    cases e with
    | none => exact ⟨0,rfl⟩
    | some i => exact even_two_mul _
  have one (j : ℕ) (_ : j ∈ middle s) : ∃ B : Bags s d, B.card * d ≤ 2*d + norm1 s j ∧
      ∀ e o a b c, rect B e o a b c =
        (if ev e = j then 4*(a+b)*H_k s j else 0) +
        (if od o = j then 4*(a-b)*H_k s j else 0) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp ‹j ∈ middle s›
    rcases Nat.even_or_odd j with hj | hj
    · obtain ⟨B,hc,h⟩ := even_blocks hd hj (by omega) h₁
      refine ⟨B,hc,fun e o a b c => ?_⟩
      have hn : od o ≠ j := by
        cases o with
        | none => change 0 ≠ j; omega
        | some i =>
          obtain ⟨k,hk⟩ := hj
          change 2*i.val+3 ≠ j
          omega
      simp only [h, hn, ↓reduceIte, add_zero]
    · obtain ⟨B,hc,h⟩ := odd_blocks hd hj (by omega) (by obtain ⟨k,hk⟩ := hj; omega)
      refine ⟨B,hc,fun e o a b c => ?_⟩
      have hn : ev e ≠ j := fun hh => (Nat.not_even_iff_odd.mpr hj) (hh ▸ he e)
      simp only [h, hn, ↓reduceIte, zero_add]
  choose! B hc hh using one
  refine ⟨∑ j ∈ middle s, B j, ?_, ?_⟩
  · rw [Multiset.card_sum, sum_mul]
    refine (sum_le_sum hc).trans ?_
    rw [sum_add_distrib, sum_const, smul_eq_mul, mass]
    have hn : (middle s).card ≤ 2*s := by rw [middle,Nat.card_Icc]; omega
    apply Nat.add_le_add_right
    nlinarith
  · intro e o a b c
    unfold rect at *
    rw [map_sum, sum_congr rfl (fun j hj => hh j hj e o a b c), sum_add_distrib]
    simp


/-! ## A single square for all settings -/

def amp (k j : ℕ) : Poly := if j = k then 2 else 4

def Epart (e : EvenOrder s) : Poly :=
  match e with
  | none => 0
  | some i => amp (2*s) (2*(i.val+1)) * H_k s (2*(i.val+1))

def Opart (o : OddOrder s) : Poly :=
  match o with
  | none => 0
  | some i => amp (2*s-1) (orderO i) * H_k s (orderO i)

lemma even_total (hs : 2 ≤ s) (e : EvenOrder s) (a b : Poly) :
    (if high e then (a+b)*4*inside s else 0) +
    (if high e then 2*(a+b)*reverseMass s else 0) +
    (if ev e ∈ middle s then 4*(a+b)*H_k s (ev e) else 0) = (a+b)*Epart e := by
  cases e with
  | none => simp [ev, Epart, high, middle, show s ≠ 0 by omega]
  | some i =>
    by_cases h : 2*(i.val+1) = 2*s
    · have h' : 2*s ∉ middle s := by simp [middle]; omega
      simp only [high, ev, Option.elim_some, Epart, amp, h, h', decide_true, ↓reduceIte]
      linear_combination (a+b) * share hs
    · have h' : 2*(i.val+1) ∈ middle s := mem_Icc.mpr (by omega)
      simp [high, ev, Epart, amp, h, h']
      ring

lemma odd_total (hs : 2 ≤ s) (o : OddOrder s) (a b : Poly) :
    (if od o = 2*s-1 then 2*(a-b)*H_k s (2*s-1) else 0) +
    (if od o ∈ middle s then 4*(a-b)*H_k s (od o) else 0) = (a-b)*Opart o := by
  cases o with
  | none => simp [od, Opart, middle, show 0 ≠ 2*s-1 by omega]
  | some i =>
    by_cases h : orderO i = 2*s-1
    · have h' : 2*s-1 ∉ middle s := by simp [middle]; omega
      simp [od, Opart, amp, h, h']; ring
    · have h' : orderO i ∈ middle s := by
        unfold orderO at *
        exact mem_Icc.mpr (by omega)
      simp [od, Opart, amp, h, h']; ring

structure Design (s d : ℕ) where
  plan : Plan s d
  blocks : Bags s d
  cost : ∃ r n : ℕ, blocks.card = r+n ∧ r ≤ 1 + pMax s / (2*d-3*s) ∧
    n*d ≤ 4*s*d + mass s
  identity : ∀ (e : EvenOrder s) (o : OddOrder s) (a b c : Poly),
    (if high e then (a+b)*4*inside s else 0) + rect blocks e o a b c =
      (a+b)*Epart e + (a-b)*Opart o

lemma design_exists (hs : 2 ≤ s) (hd : 2*s ≤ d)
    (hc : M s ^ 2 + 2 * (2*d) ≤ (2*d)^2 + T s) : Nonempty (Design s d) := by
  obtain ⟨P⟩ := plan_exists hs hc
  obtain ⟨B,hb,hh⟩ := top_blocks hs (d := d) (by omega)
  obtain ⟨F,hf,hg⟩ := middle_blocks hd
  refine ⟨P, B+F, ⟨_,_,Multiset.card_add _ _,hb,hf⟩, ?_⟩
  intro e o a b c
  rw [show rect (B+F) e o a b c = rect B e o a b c + rect F e o a b c from
    map_add (gather _) _ _, hh, hg, ← even_total hs, ← odd_total hs]
  ac_rfl

namespace Design
variable (G : Design s d)

abbrev Letters := Core d ⊕ Fin G.blocks.toList.length × Four

def W : G.Letters → G.Letters → ℤ
  | .inl x, .inl y => square G.plan x y
  | .inl x, .inr u => -(G.blocks.toList.get u.1).score u.2 x
  | .inr u, .inl x => (G.blocks.toList.get u.1).score u.2 x
  | .inr _, .inr _ => 0

def labels (e : EvenOrder s) (o : OddOrder s) : G.Letters → Bool :=
  Sum.elim (lab (high e)) (fun u => (G.blocks.toList.get u.1).label e o u.2)

lemma card : Fintype.card G.Letters = 2*(2*d) + 4*G.blocks.card := by
  simp [Letters, Core, Col, Four]; ring

lemma skew (x y : G.Letters) : G.W x y = -G.W y x := by
  cases x <;> cases y <;> simp [W, square, neg_sub]

lemma bound (x y : G.Letters) : |G.W x y| ≤ s := by
  cases x <;> cases y <;> simp only [W, abs_neg]
  · exact square_bound _ _ _
  · exact Block.bd _ _ _
  · exact Block.bd _ _ _
  · simp

lemma row (x : G.Letters) : ∑ y, G.W x y = 0 := by
  rw [Fintype.sum_sum_type]
  cases x with
  | inl x =>
    simp only [W, square_zero, Fintype.sum_prod_type (α₁ := Fin _) (α₂ := Four),
      sum_neg_distrib, Block.col, neg_zero, sum_const_zero, add_zero]
  | inr u => simp only [W, Block.row, sum_const_zero, add_zero]

lemma bal (e : EvenOrder s) (o : OddOrder s) : ∑ x, S (G.labels e o x) = 0 := by
  have hc : ∑ x : Core d, S (lab (high e) x) = 0 := by
    cases high e <;> simp [lab, Fintype.sum_prod_type]
  rw [Fintype.sum_sum_type]
  simp only [labels, Sum.elim_inl, Sum.elim_inr, hc,
    Fintype.sum_prod_type (α₁ := Fin _) (α₂ := Four), Block.bal, sum_const_zero, add_zero]

lemma changes (e : EvenOrder s) (o : OddOrder s) (a b c : Poly) :
    ∑ x, ∑ y, changeAt s a b c (G.labels e o x) (G.labels e o y) (G.W x y) =
      (a+b)*Epart e + (a-b)*Opart o := by
  let f (x y : G.Letters) := changeAt s a b c (G.labels e o x) (G.labels e o y) (G.W x y)
  let A := Fin G.blocks.toList.length × Four
  have hc : (∑ x : Core d, ∑ y : Core d, f (.inl x) (.inl y)) =
      if high e then (a+b)*4*inside s else 0 := square_hist G.plan (high e) a b c
  have hz : (∑ x : A, ∑ y : A, f (.inr x) (.inr y)) = 0 := by simp [f, W]
  have hr : (∑ x : Core d, ∑ u : A, f (.inl x) (.inr u)) +
      (∑ u : A, ∑ x : Core d, f (.inr u) (.inl x)) = rect G.blocks e o a b c := by
    rw [sum_comm, add_comm, ← sum_add_distrib, Fintype.sum_prod_type]
    simp only [← sum_add_distrib]
    change (∑ i, Block.hist e o a b c (G.blocks.toList.get i)) = _
    rw [← List.sum_ofFn]
    change (List.ofFn (Block.hist e o a b c ∘ G.blocks.toList.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rfl
  change (∑ x, ∑ y, f x y) = _
  rw [← G.identity e o a b c]
  simp only [Fintype.sum_sum_type, sum_add_distrib, hc]
  rw [hz, ← hr]; ring

end Design


lemma balanced {A : Type} [Fintype A] (f : A → Bool) (hf : ∑ x, S (f x) = 0) (a : Bool) :
    #{x | f x = a} = Fintype.card A / 2 := by
  have he (x : A) : S (f x) = 2 * ↑(if f x = false then 1 else 0 : ℕ) - 1 := by
    cases f x <;> norm_num
  simp only [he, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, ← card_filter,
    sum_const, card_univ, nsmul_eq_mul, mul_one, sub_eq_zero] at hf
  have hn : 2 * #{x | f x = false} = Fintype.card A := by exact_mod_cast hf
  have h := card_filter_add_card_filter_not (s := univ) (fun x => f x = false)
  simp only [Bool.not_eq_false, card_univ] at h
  cases a <;> omega

lemma invert (f g x y : Bool) (p : Poly) :
    4 * (if x = f ∧ y = g then p else 0) - p =
      (S f * S x + S g * S y + S f * S g * S x * S y) * p := by
  cases f <;> cases g <;> cases x <;> cases y <;> simp <;> ring

namespace Design
variable (G : Design s d) (e : EvenOrder s) (o : OddOrder s)

theorem weighted (a b c : Poly) :
    (∑ x, ∑ y, (a*S (G.labels e o x) + b*S (G.labels e o y) +
      c*S (G.labels e o x)*S (G.labels e o y)) * level s (G.W x y)) =
      (a+b)*Epart e + (a-b)*Opart o := by
  have h := G.changes e o a b c
  simp only [changeAt, mul_sub, sum_sub_distrib] at h
  have hz : (∑ x, ∑ y, (a*S (G.labels e o x) + b*S (G.labels e o y) +
      c*S (G.labels e o x)*S (G.labels e o y)) * level s 0) = 0 := by
    simp only [← sum_mul, sum_add_distrib, ← mul_sum, G.bal, mul_zero, add_zero,
      sum_const, card_univ, nsmul_eq_mul, zero_mul, mul_assoc]
  rw [hz, sub_zero] at h
  exact h

theorem signed_histograms :
    (∑ x, ∑ y, S (G.labels e o x) * level s (G.W x y)) = Epart e + Opart o ∧
    (∑ x, ∑ y, S (G.labels e o x) * S (G.labels e o y) * level s (G.W x y)) = 0 := by
  constructor
  · simpa using G.weighted e o 1 0 0
  · simpa using G.weighted e o 0 0 1

theorem cells (f g : Bool) :
    4 * counts s G.W (G.labels e o) f g - globalCounts s G.W =
      (S f+S g)*Epart e + (S f-S g)*Opart o := by
  rw [← G.weighted e o (S f) (S g) (S f*S g)]
  simp only [counts, globalCounts, mul_sum, ← sum_sub_distrib, invert]

def base := counts s G.W (G.labels none none) false false

lemma global : globalCounts s G.W = 4 * G.base := by
  have h := G.cells none none false false
  simp only [Epart, Opart, mul_zero, add_zero, sub_eq_zero] at h
  exact h.symm

lemma pooled (f g : Bool) :
    2 * (counts s G.W (G.labels e o) f g + counts s G.W (G.labels e o) g f - 2*G.base) =
      (S f + S g) * Epart e := by
  have h₁ := G.cells e o f g
  have h₂ := G.cells e o g f
  rw [G.global] at h₁ h₂
  apply mul_left_cancel₀ (by norm_num : (2:Poly) ≠ 0)
  linear_combination h₁ + h₂

lemma mixed :
    counts s G.W (G.labels e o) false true - counts s G.W (G.labels e o) true false = Opart o := by
  have h₁ := G.cells e o false true
  have h₂ := G.cells e o true false
  simp only [Sf, St] at h₁ h₂
  apply mul_left_cancel₀ (by norm_num : (4:Poly) ≠ 0)
  linear_combination h₁ - h₂

theorem orders : HasOrders (counts s G.W (G.labels e o)) G.base e o := by
  constructor
  · cases e with
    | none =>
      intro f g
      apply mul_left_cancel₀ (by norm_num : (2:Poly) ≠ 0)
      rw [G.pooled, Epart, mul_zero, mul_zero]
    | some i =>
      let k := 2*(i.val+1)
      refine ⟨fun f g => (if f = g then S f else 0) * amp (2*s) k * (X+1)^(2*s-k), ?_, ?_⟩
      · intro f g
        apply mul_left_cancel₀ (by norm_num : (2:Poly) ≠ 0)
        rw [G.pooled, Epart, H_k]
        unfold k
        cases f <;> cases g <;> simp <;> ring
      · refine ⟨false,false,?_⟩
        unfold amp
        split_ifs <;> simp [eval_ofNat]
  · cases o with
    | none => exact sub_eq_zero.mp (G.mixed e none)
    | some i =>
      refine ⟨amp (2*s-1) (orderO i) * (X+1)^(2*s-orderO i), ?_, ?_⟩
      · rw [G.mixed, Opart, H_k]; ring
      · unfold amp
        split_ifs <;> simp [eval_ofNat]

theorem simultaneous : Simultaneous s G.W :=
  ⟨G.skew, G.row, G.bound, G.base, G.global, fun e o =>
    ⟨G.labels e o, balanced _ (G.bal e o), G.orders e o⟩⟩

end Design


/-! ## The least even width and the Stage 1 alphabet -/

lemma M_pos (s : ℕ) : 0 < M s := by unfold M; positivity

lemma margin (hs : 16 ≤ s) : s^2 ≤ M s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [M, pow_succ 2 n]
    unfold M at ih
    nlinarith

lemma central_upper (s : ℕ) : (s+1) * (T s)^2 ≤ (M s ^ 2)^2 := by
  change (s+1) * s.centralBinom^2 ≤ ((2^s)^2)^2
  induction s with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left (c := (n+1)^2) _ (by positivity)
    rw [mul_left_comm, ← mul_pow, Nat.succ_mul_centralBinom_succ, pow_succ 2 n]
    have h : (n+1+1)*(2*(2*n+1))^2 ≤ (n+1)^2*16*(n+1) := by nlinarith
    calc
      _ = ((n+1+1)*(2*(2*n+1))^2)*n.centralBinom^2 := by ring
      _ ≤ ((n+1)^2*16*(n+1))*n.centralBinom^2 := Nat.mul_le_mul_right _ h
      _ = (n+1)^2*16*((n+1)*n.centralBinom^2) := by ring
      _ ≤ (n+1)^2*16*((2^n)^2)^2 := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- L-1 is the smallest positive odd integer whose square exceeds M²-T. -/
def pairs (s : ℕ) := ((M s ^ 2 - T s).sqrt + 1)/2 + 1
def L (s : ℕ) := 2*pairs s

lemma width (hs : 16 ≤ s) :
    M s ^ 2 + 2 * L s ≤ L s ^ 2 + T s ∧
    L s ^ 2 + T s ≤ M s ^ 2 + 6*L s ∧ M s ≤ 2*L s ∧ L s ≤ 2*M s := by
  let N := M s ^ 2 - T s
  have ht : 2*T s ≤ M s ^ 2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    refine le_trans ?_ (central_upper s)
    nlinarith [Nat.mul_le_mul_right (T s ^ 2) (show 4 ≤ s+1 by omega)]
  have he : N + T s = M s ^ 2 := by unfold N; omega
  have hm := margin hs
  have h₁ := Nat.sqrt_le N
  have h₂ := Nat.lt_succ_sqrt N
  have hL : N.sqrt + 2 ≤ L s ∧ L s ≤ N.sqrt + 3 := by unfold L pairs N; omega
  have hc : M s ^ 2 + 2 * L s ≤ L s ^ 2 + T s := by
    have hh := Nat.mul_le_mul (show N.sqrt+1 ≤ L s-1 by omega) (show N.sqrt+1 ≤ L s-1 by omega)
    have hx : L s = L s-1+1 := by omega
    rw [hx]; nlinarith
  have hu : L s ^ 2 + T s ≤ M s ^ 2 + 6*L s := by
    nlinarith [Nat.mul_le_mul hL.2 hL.2]
  have hx : N.sqrt ≤ M s := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by nlinarith)
  have : 3 ≤ M s := by nlinarith
  exact ⟨hc,hu,by nlinarith,by omega⟩

theorem width_minimal (hs : 16 ≤ s) {k : ℕ}
    (hk : M s ^ 2 + 2*(2*k) ≤ (2*k)^2 + T s) : L s ≤ 2*k := by
  have ht : T s < M s ^ 2 := by
    have h := Nat.centralBinom_lt_four_pow (by omega : s ≠ 0)
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, mul_comm 2 s, pow_mul] at h
    exact h
  have hp : 1 ≤ 2*k := by
    by_contra! h
    rw [show k = 0 by omega] at hk
    simp at hk
    omega
  have he := Nat.sub_add_cancel ht.le
  have hc : (M s ^ 2 - T s).sqrt < 2*k-1 := by
    apply Nat.sqrt_lt.mpr
    have hu : 2*k = 2*k-1+1 := by omega
    rw [hu] at hk
    nlinarith
  unfold L pairs
  omega

lemma width_margin (hs : 16 ≤ s) : 2*s ≤ pairs s ∧ M s ≤ 4*(L s - 3*s) := by
  have := (width hs).2.2.1
  have hm : 16*s ≤ M s := by nlinarith [margin hs]
  unfold L at *
  omega

def stage1 (s : ℕ) (hs : 16 ≤ s) : Design s (pairs s) :=
  Classical.choice (design_exists (by omega) (width_margin hs).1 (width hs).1)

def W_stage1 (s : ℕ) (hs : 16 ≤ s) := (stage1 s hs).W

/-- The constructed size on the stated range. The zero value below
the threshold merely extends the function to all natural numbers. -/
def q_stage1 (s : ℕ) :=
  if hs : 16 ≤ s then Fintype.card (stage1 s hs).Letters else 0

theorem stage1_simultaneous (hs : 16 ≤ s) : Simultaneous s (W_stage1 s hs) :=
  (stage1 s hs).simultaneous

theorem stage1_feasible (hs : 16 ≤ s) : q_stage1 s ∈ feasible s :=
  ⟨_, inferInstance, W_stage1 s hs, by simp [q_stage1, hs], stage1_simultaneous hs⟩

theorem q_s_le_stage1 (hs : 16 ≤ s) : q_s s ≤ q_stage1 s :=
  Nat.sInf_le (stage1_feasible hs)


/-! ## The middle Krawtchouk norms

The existing character estimate starts at 3. Substitution of -X exchanges
orders 2 and 2s-2 and preserves the absolute coefficients.
-/

lemma norm_two (hs : 16 ≤ s) : norm1 s 2 = norm1 s (2*s-2) := by
  let φ : Poly →+* Poly := compRingHom (-X)
  have he : φ (H_k s 2) = H_k s (2*s-2) := by
    change (H_k s 2).comp (-X) = _
    have ho : Even (2*s-2) := ⟨s-1, by omega⟩
    rw [H_k, H_k, mul_comp, pow_comp, pow_comp, sub_comp, add_comp,
      X_comp, one_comp, show 2*s-(2*s-2) = 2 by omega,
      show (-X-1:Poly) = -(X+1) by ring, show (-X+1:Poly) = -(X-1) by ring,
      neg_sq, ho.neg_pow, mul_comm]
  unfold norm1
  refine sum_congr rfl fun i hi => ?_
  rw [← he]
  have hc : (φ (H_k s 2)).coeff i = (H_k s 2).coeff i * (-1)^i := by
    conv_lhs =>
      rw [as_sum_range_C_mul_X_pow' (H_k s 2) (n := 2*s+1) (by rw [deg (by omega)]; omega)]
    have h (x : ℤ) (j : ℕ) : φ (C x * X^j) = C (x*(-1)^j) * X^j := by
      change (C x * X^j).comp (-X) = _
      rw [mul_comp, C_comp, pow_comp, X_comp, map_mul, map_pow, map_neg, map_one,
        mul_assoc, ← mul_pow, neg_one_mul]
    simp only [map_sum, h, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, hi, ↓reduceIte]
  rw [hc, Int.natAbs_mul, Int.natAbs_pow]; simp

lemma norm_sq_aux (hj : 3 ≤ j) (hu : j ≤ 2*s) :
    norm1 s j ^ 2 * (2*s).choose j ≤ (M s ^ 2)^2 := by
  have he : norm1 s j = 2*p_o s j := by
    have := (twice_p_o hj hu).trans (norm_eq s j).symm
    omega
  have h := krawtchouk_l1_bound hj hu
  rw [show (4:ℝ)^s = ((2:ℝ)^s)^2 by rw [← pow_mul, mul_comm s, pow_mul]; norm_num] at h
  rw [he, M]
  exact_mod_cast h

lemma norm_sq (hs : 16 ≤ s) (hj : j ∈ middle s) :
    norm1 s j ^ 2 * (2*s).choose j ≤ (M s ^ 2)^2 := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  by_cases he : j = 2
  · rw [he, norm_two hs, ← Nat.choose_symm (by omega : 2 ≤ 2*s)]
    exact norm_sq_aux (by omega) (by omega)
  exact norm_sq_aux (by omega) (by omega)

lemma choose_middle {k : ℕ} (h : k ≤ j) (hu : j + k ≤ 2*s) :
    (2*s).choose k ≤ (2*s).choose j := by
  have inc (i : ℕ) (hl : k ≤ i) (hi : i ≤ s) : (2*s).choose k ≤ (2*s).choose i := by
    induction i, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases hj : j ≤ s
  · exact inc j h hj
  rw [← Nat.choose_symm (by omega : j ≤ 2*s)]
  exact inc _ (by omega) (by omega)

lemma choose_two (hs : 16 ≤ s) : s^2 ≤ (2*s).choose 2 := by
  have h := Nat.choose_succ_right_eq (2*s) 1
  rw [Nat.choose_one_right] at h
  nlinarith [Nat.mul_le_mul_left (2*s) (show s ≤ 2*s-1 by omega)]

lemma choose_four (hs : 16 ≤ s) : s^4 ≤ 16 * (2*s).choose 4 := by
  have h₃ := Nat.choose_succ_right_eq (2*s) 2
  have h₄ := Nat.choose_succ_right_eq (2*s) 3
  have h : s^3 ≤ (2*s).choose 3 * 3 := by
    rw [h₃, pow_succ]
    exact Nat.mul_le_mul (choose_two hs) (by omega)
  have h' := Nat.mul_le_mul h (show s ≤ 2*s-3 by omega)
  nlinarith

def ends (s : ℕ) : Finset ℕ := {2,3,2*s-3,2*s-2}

lemma norm_cost (hs : 16 ≤ s) (hj : j ∈ middle s) :
    norm1 s j * s * s ≤ 4 * (M s)^2 + (if j ∈ ends s then (M s)^2*s else 0) := by
  have hh := norm_sq hs hj
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  split
  next h =>
    apply le_add_left
    apply Nat.mul_le_mul_right
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ ((choose_two hs).trans (choose_middle hl (by omega)))).trans hh
  next h =>
    simp [ends] at h
    rw [add_zero]
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = (norm1 s j)^2 * s^4 := by ring
      _ ≤ (norm1 s j)^2 * (16 * (2*s).choose j) := by
        apply Nat.mul_le_mul_left
        exact (choose_four hs).trans (Nat.mul_le_mul_left _ (choose_middle (by omega) (by omega)))
      _ = 16 * ((norm1 s j)^2 * (2*s).choose j) := by ring
      _ ≤ 16 * ((M s)^2)^2 := Nat.mul_le_mul_left _ hh
      _ = _ := by ring

theorem mass_bound (hs : 16 ≤ s) : mass s * s ≤ 12 * (M s)^2 := by
  have h := sum_le_sum (s := middle s) (fun _ hj => norm_cost hs hj)
  rw [← sum_mul, ← sum_mul, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter,
    sum_const, smul_eq_mul] at h
  have hn : (middle s).card ≤ 2*s := by rw [middle,Nat.card_Icc]; omega
  have he : #{i ∈ middle s | i ∈ ends s} ≤ 4 := by
    apply (card_le_card (show {i ∈ middle s | i ∈ ends s} ⊆ ends s from
      fun _ h => (mem_filter.mp h).2)).trans
    unfold ends
    exact (card_insert_le _ _).trans (by
      have := card_insert_le 3 ({2*s-3,2*s-2} : Finset ℕ)
      have := card_insert_le (2*s-3) ({2*s-2} : Finset ℕ)
      simp only [card_singleton] at *
      omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < s by omega)
  refine h.trans ?_
  nlinarith [Nat.mul_le_mul_right (4 * M s ^ 2) hn, Nat.mul_le_mul_right (M s ^ 2*s) he]


/-! ## Cancellation of the first-order cost

After multiplication by L-3s the excess contains
L² + T - M² + (L-M)². The first term is rounding error and the
second is controlled by the squared central binomial estimate.
-/

lemma deviation {m l t u : ℝ} (hm : 0 < m) (hu : 1 ≤ u) (hs : u^2 ≤ m)
    (ht : u*t^2 ≤ (m^2)^2) (hc : m^2 ≤ l^2+t) (hl : 0 ≤ l) (ht' : 0 ≤ t)
    (hw : l^2+t ≤ m^2+6*l) :
    u*(l-m)^2 ≤ 36*m^2 := by
  have hu' : 0 ≤ u := by linarith
  rcases le_total l m with h | h
  · have hx : m*(m-l) ≤ t := by nlinarith [mul_nonneg hl (sub_nonneg.mpr h)]
    have hy := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg hm.le (sub_nonneg.mpr h)) hx 2) hu'
    apply le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
    nlinarith only [hy, ht, sq_nonneg (m^2)]
  · have hx : l ≤ m+6 := by nlinarith
    have hy : (l-m)^2 ≤ 36 := by nlinarith
    have hz : u ≤ m^2 := by
      have : u ≤ m := by nlinarith
      nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hy hu', hz]

lemma top_cost_real {m l t u r : ℝ} (hm : 0 < m) (hu : 1 ≤ u) (hs : u^2 ≤ m)
    (ht : u*t^2 ≤ (m^2)^2) (hc : m^2 ≤ l^2+t) (hl : 0 ≤ l) (ht' : 0 ≤ t)
    (hw : l^2+t ≤ m^2+6*l) (hle : l ≤ 2*m) (hm' : m ≤ 4*(l-3*u))
    (hr : 4*r*u*(l-3*u) ≤ 4*u*(l-3*u)+t*u+t) :
    (2*l+4*r)*u ≤ 2*m*u + 256*m := by
  have hu' : 0 ≤ u := by linarith
  have huv : u ≤ m := by nlinarith
  have h₁ := deviation hm hu hs ht hc hl ht' hw
  have h₂ : u*l ≤ 2*m^2 := by
    nlinarith only [mul_le_mul huv hle hl hm.le]
  have h₃ : t ≤ m^2 := by
    have := mul_le_mul_of_nonneg_right hu (sq_nonneg t)
    nlinarith
  have he : ((2*l+4*r)*u - 2*m*u)*(l-3*u) ≤ 64*m^2 := by
    have h₄ := mul_le_mul_of_nonneg_left hw hu'
    have h₅ := mul_le_mul_of_nonneg_right hs hm.le
    have h₆ := mul_nonneg (sq_nonneg u) hl
    linarith only [hr, h₁, h₂, h₃, h₄, h₅, h₆, sq_nonneg u, sq_nonneg m]
  apply le_of_mul_le_mul_right _ (show 0 < l-3*u by linarith)
  linarith only [he, mul_le_mul_of_nonneg_left hm' hm.le]

theorem top_cost (hs : 16 ≤ s) {r : ℕ} (hr : r ≤ 1 + pMax s / (L s-3*s)) :
    (2*L s+4*r)*s ≤ 2*M s*s + 256*M s := by
  have hc := Nat.mul_le_mul_right (L s-3*s) hr
  rw [add_mul, one_mul] at hc
  have h := hc.trans (Nat.add_le_add_left (Nat.div_mul_le_self _ _) _)
  have he : 4*r*s*(L s-3*s) ≤ 4*s*(L s-3*s)+T s*s+T s := by
    linarith only [Nat.mul_le_mul_right (4*s) h, imbalance_budget (by omega : 2 ≤ s)]
  have hu : 3*s ≤ L s := by unfold L; have := (width_margin hs).1; omega
  have he' : (4:ℝ)*r*s*(L s-3*s : ℕ) ≤ 4*s*(L s-3*s : ℕ)+(T s : ℝ)*s+T s := by
    exact_mod_cast he
  have hm' : (M s : ℝ) ≤ 4*(L s-3*s : ℕ) := by exact_mod_cast (width_margin hs).2
  rw [Nat.cast_sub hu, Nat.cast_mul, Nat.cast_ofNat] at he' hm'
  obtain ⟨hl,hw,_,hle⟩ := width hs
  have ht := (Nat.mul_le_mul_right (T s ^ 2) (Nat.le_succ s)).trans (central_upper s)
  have hh := top_cost_real (m := (M s : ℝ)) (l := L s) (t := T s) (u := s) (r := r)
    (by exact_mod_cast M_pos s) (by exact_mod_cast (show 1 ≤ s by omega))
    (by exact_mod_cast margin hs) (by exact_mod_cast ht)
    (by exact_mod_cast (Nat.le_add_right _ _).trans hl) (by positivity) (by positivity)
    (by exact_mod_cast hw) (by exact_mod_cast hle) hm' he'
  exact_mod_cast hh

lemma middle_cost (hs : 16 ≤ s) {n : ℕ} (hn : n*pairs s ≤ 4*s*pairs s + mass s) :
    n*s ≤ 52*M s := by
  have hm := (width hs).2.2.1
  unfold L at hm
  have hp : 0 < pairs s := by have := M_pos s; omega
  have he := Nat.mul_le_mul_right s hn
  have hh := Nat.mul_le_mul_right (pairs s) (margin hs)
  have ht := Nat.mul_le_mul_left (M s) hm
  apply Nat.le_of_mul_le_mul_right _ hp
  linarith only [he, hh, ht, mass_bound hs]

theorem stage1_size (hs : 16 ≤ s) :
    q_stage1 s * s ≤ 2*M s*s + 464*M s := by
  obtain ⟨r,n,he,hr,hn⟩ := (stage1 s hs).cost
  rw [q_stage1, dite_eq_left hs, Design.card, he]
  have hh := top_cost hs (r := r) hr
  unfold L at hh
  linarith only [hh, middle_cost hs hn]

theorem q_s_upper_explicit (hs : 16 ≤ s) :
    (q_s s : ℝ) ≤ 2 * (2:ℝ)^s + 464 * (2:ℝ)^s / s := by
  have h := (Nat.mul_le_mul_right s (q_s_le_stage1 hs)).trans (stage1_size hs)
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  rw [← sub_le_iff_le_add', le_div_iff₀ hs', sub_mul, sub_le_iff_le_add']
  unfold M at h
  exact_mod_cast h

theorem second_order_upper :
    ∃ C_hi : ℝ, 0 < C_hi ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
      (q_s s : ℝ) ≤ 2 * (2:ℝ)^s + C_hi * (2:ℝ)^s / (s : ℝ) :=
  ⟨464, by norm_num, 16, fun _ hs => q_s_upper_explicit hs⟩


/-! ## The lower estimate at the actual minimum -/

lemma delta_upper {q : ℕ} (h : 2*M s ≤ q) :
    4*SharpLowerBound.Delta q s + 4*(M s)^2 ≤ q^2 := by
  have hh : M s ≤ q/2 := by omega
  have he := Nat.sub_add_cancel (Nat.pow_le_pow_left hh 2)
  change 4*((q/2)^2-(M s)^2) + 4*(M s)^2 ≤ q^2
  rw [← mul_add, he]
  nlinarith [Nat.pow_le_pow_left (show 2*(q/2) ≤ q by omega) 2]

lemma lower_cost (hs : 3 ≤ s) : M s ≤ 180*s*(q_s s - 2*M s) := by
  obtain ⟨hl,ht⟩ := Bridge.q_s_strict hs
  rw [pow_succ'] at hl
  have hq : 2*M s ≤ q_s s := by unfold M; omega
  by_cases h : q_s s ≤ 3*M s
  · have hd : 4*SharpLowerBound.Delta (q_s s) s ≤ 5*M s*(q_s s - 2*M s) := by
      have he := Nat.sub_add_cancel hq
      have hh := Nat.mul_le_mul_right (q_s s - 2*M s)
        (show q_s s + 2*M s ≤ 5*M s by omega)
      have hi := congrArg (fun x => x * (q_s s + 2*M s)) he
      linarith only [delta_upper hq, hh, hi]
    have hm : 0 < (M s)^3 := pow_pos (M_pos s) _
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      _ = ((M s)^2)^2 := by ring
      _ ≤ 4*s*(2*s).choose s ^ 2 :=
        SharpLowerBound.central_binom_sq_lower (by omega)
      _ ≤ 4*s*(4*(q_s s)^2*SharpLowerBound.Delta (q_s s) s) :=
        Nat.mul_le_mul_left _ ht
      _ = 4*s*((q_s s)^2*(4*SharpLowerBound.Delta (q_s s) s)) := by ring
      _ ≤ 4*s*((3*M s)^2*(5*M s*(q_s s-2*M s))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left h 2) hd)
      _ = _ := by ring
  exact le_trans (by omega : M s ≤ q_s s-2*M s)
    (Nat.le_mul_of_pos_left _ (by omega))

theorem q_s_lower_explicit (hs : 3 ≤ s) :
    2 * (2:ℝ)^s + (1/180 : ℝ) * (2:ℝ)^s / s ≤ (q_s s : ℝ) := by
  have h : (M s : ℝ) ≤ 180*(s:ℝ)*↑(q_s s-2*M s) := by exact_mod_cast lower_cost hs
  have hq : 2*M s ≤ q_s s := (q_s_bounds hs).1
  rw [Nat.cast_sub hq] at h
  unfold M at h
  push_cast at h
  rw [← le_sub_iff_add_le', div_le_iff₀ (by exact_mod_cast (by omega : 0 < s) : (0:ℝ) < s)]
  linarith only [h]

/-- The excess in the unrestricted polynomial minimum has order 2^s / s. -/
theorem second_order_theta :
    ∃ c_lo C_hi : ℝ, 0 < c_lo ∧ 0 < C_hi ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
      2 * (2:ℝ)^s + c_lo * (2:ℝ)^s / (s : ℝ) ≤ (q_s s : ℝ) ∧
      (q_s s : ℝ) ≤ 2 * (2:ℝ)^s + C_hi * (2:ℝ)^s / (s : ℝ) :=
  ⟨1/180, 464, by norm_num, by norm_num, 16, fun _ hs =>
    ⟨q_s_lower_explicit (by omega), q_s_upper_explicit hs⟩⟩

#print axioms v_ratio
#print axioms cost_sharing
#print axioms cycle_budget
#print axioms imbalance_budget
#print axioms top_packing
#print axioms share
#print axioms square_hist
#print axioms Design.signed_histograms
#print axioms Design.global
#print axioms Design.orders
#print axioms width_minimal
#print axioms stage1_simultaneous
#print axioms stage1_feasible
#print axioms q_s_le_stage1
#print axioms mass_bound
#print axioms stage1_size
#print axioms q_s_upper_explicit
#print axioms second_order_upper
#print axioms q_s_lower_explicit
#print axioms second_order_theta

end DetectionOrders.SecondOrderCore
end

