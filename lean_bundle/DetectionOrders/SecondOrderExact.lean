import DetectionOrders.Bridge
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Second-order estimates for the unrestricted minimum

The normalization used here is the central coefficient divided by the full
binomial mass. The Wallis product in the proof of Stirling's formula gives
both the limit and a uniform bound on the error.
-/

noncomputable section
namespace DetectionOrders.SecondOrderExact

open Finset Filter Polynomial Real AsymptoticUpper

variable {s : ℕ}

def M (s : ℕ) := 2 ^ s
def T (s : ℕ) := (2*s).choose s
def x (s : ℕ) : ℝ := T s / (M s : ℝ)^2

lemma M_pos (s : ℕ) : 0 < M s := pow_pos (by decide) _
lemma T_pos (s : ℕ) : 0 < T s := Nat.choose_pos (by omega)

lemma x_pos (s : ℕ) : 0 < x s :=
  div_pos (by exact_mod_cast T_pos s) (pow_pos (by exact_mod_cast M_pos s) _)

/-- The exact factorial ratio shared by the Wallis and Stirling sequences. -/
lemma wallis_identity (s : ℕ) : Wallis.W s * (2*s + 1) * x s ^ 2 = 1 := by
  have hc := Nat.choose_mul_factorial_mul_factorial (show s ≤ 2*s by omega)
  rw [show 2*s-s = s by omega] at hc
  have ht : 0 < ((2*s).choose s : ℝ) := by exact_mod_cast T_pos s
  rw [Wallis.W_eq_factorial_ratio, ← hc, mul_comm 4 s, pow_mul]
  unfold x M T
  push_cast
  field_simp

/-- Stirling's formula in the normalization of the sharp lower bound. -/
theorem central_limit :
    Tendsto (fun s : ℕ => (s : ℝ) * ((2*s).choose s : ℝ)^2 / 16^s)
      atTop (nhds (1 / π)) := by
  have hw := Stirling.second_wallis_limit _ (sqrt_pos.mpr pi_pos).ne'
    Stirling.tendsto_stirlingSeq_sqrt_pi
  rw [sq_sqrt pi_pos.le] at hw
  have h := Stirling.tendsto_self_div_two_mul_self_add_one.div hw pi_div_two_pos.ne'
  rw [show (1:ℝ)/2 / (π/2) = 1/π by ring] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  have hid := wallis_identity s
  have hp := Wallis.W_pos s
  change (s : ℝ) / (2*s+1) / Wallis.W s = (s:ℝ) * ((2*s).choose s : ℝ)^2 / 16^s
  rw [show (16:ℝ)^s = ((2:ℝ)^s)^4 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  unfold x M T at hid
  push_cast at hid
  field_simp at hid ⊢
  linear_combination -(s : ℝ) * hid

/-- Explicit relative error at every dimension, with no unspecified
convergence threshold. -/
theorem central_bounds (s : ℕ) :
    π * s * x s ^ 2 ≤ 1 ∧ 1 ≤ π * (s+1) * x s ^ 2 := by
  have hh := mul_le_mul_of_nonneg_right (Wallis.W_le s)
    (show 0 ≤ (2*(s:ℝ)+1) * x s ^ 2 by positivity)
  have hl := mul_le_mul_of_nonneg_right (Wallis.le_W s)
    (show 0 ≤ (2*(s:ℝ)+1) * x s ^ 2 by positivity)
  rw [← mul_assoc, ← mul_assoc, wallis_identity] at hh hl
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hl
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 2*(s:ℝ)+2 by positivity)
    linarith only [hl, show 0 ≤ π * x s ^ 2 by positivity]
  · linarith only [hh, show 0 ≤ π * x s ^ 2 by positivity]

theorem central_relative_error (s : ℕ) :
    |π * s * ((2*s).choose s : ℝ)^2 / 16^s - 1| ≤ 1 / ((s:ℝ)+1) := by
  have ⟨hl,hu⟩ := central_bounds s
  rw [show π * s * ((2*s).choose s : ℝ)^2 / 16^s = π * s * x s ^ 2 by
    unfold x T M
    push_cast
    rw [show (16:ℝ)^s = ((2:ℝ)^s)^4 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    ring, abs_of_nonpos (sub_nonpos.mpr hl), le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) s)]

/-- Pass from the truncated natural-number expression for Δ to the
dimensionless excess. No parity assumption on the infimum is needed. -/
lemma bridge_normalized (hs : 3 ≤ s) :
    let z := (q_s s : ℝ) / M s - 2
    0 ≤ z ∧ x s ^ 2 ≤ z * (2+z)^2 * (4+z) := by
  obtain ⟨hmin,hb⟩ := Bridge.q_s_strict hs
  rw [pow_succ] at hmin
  have hm : 0 < (M s : ℝ) := by exact_mod_cast M_pos s
  have hh : M s ≤ q_s s / 2 := by unfold M; omega
  have hd : 4 * SharpLowerBound.Delta (q_s s) s + 4 * (M s)^2 ≤ (q_s s)^2 := by
    unfold M at hh ⊢
    rw [← mul_add, SharpLowerBound.Delta, Nat.sub_add_cancel (Nat.pow_le_pow_left hh 2)]
    convert Nat.pow_le_pow_left (Nat.div_mul_le_self (q_s s) 2) 2 using 1
    ring
  have hd' : 4 * (SharpLowerBound.Delta (q_s s) s : ℝ) + 4 * (M s : ℝ)^2 ≤ (q_s s : ℝ)^2 := by
    exact_mod_cast hd
  have hb' : (T s : ℝ)^2 ≤ 4 * (q_s s : ℝ)^2 * SharpLowerBound.Delta (q_s s) s := by
    exact_mod_cast hb
  dsimp only
  constructor
  · rw [sub_nonneg, le_div_iff₀ hm]
    exact_mod_cast (show 2 * M s ≤ q_s s by omega)
  · unfold x
    field_simp
    linarith only [hb', mul_le_mul_of_nonneg_left hd' (sq_nonneg (q_s s : ℝ))]

private lemma lower_algebra {n z t : ℝ} (hn : 1 ≤ n) (hz : 0 ≤ z)
    (hb : t ≤ z * (2+z)^2 * (4+z)) (hl : π * n * t ≤ 1)
    (hu : 1 ≤ π * (n+1) * t) : 1 / (16*π*n) - 2 / n^2 ≤ z := by
  have hn' : 0 < n := by linarith
  by_cases h : 1 ≤ n*z
  · have h' : 1 / (16*π*n) ≤ z := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [h, mul_le_mul_of_nonneg_right two_le_pi (mul_nonneg hn'.le hz)]
    exact (sub_le_self _ (by positivity)).trans h'
  have nz : 0 ≤ n*z := by positivity
  have h1 : z ≤ 1 := by nlinarith
  have h2 : (n*z)^2 ≤ 1 := by nlinarith
  have h3 : 20 + 8*z + z^2 ≤ 29 := by nlinarith
  have h4 : n^2 * (t - 16*z) ≤ 29 := by
    calc
      _ ≤ (n*z)^2 * (20 + 8*z + z^2) := by
        linear_combination n^2 * hb
      _ ≤ 1 * 29 := mul_le_mul h2 h3 (by positivity) (by norm_num)
      _ = _ := one_mul _
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hu hn'.le, hl,
    mul_le_mul_of_nonneg_left h4 pi_pos.le, two_le_pi]

/-- The lower estimate holds with a stronger, quadratic denominator. -/
theorem second_order_lower_sq (hs : 3 ≤ s) :
    2 * (2:ℝ)^s + (2:ℝ)^s / (16 * π * s) - 2 * (2:ℝ)^s / (s:ℝ)^2 ≤
      (q_s s : ℝ) := by
  obtain ⟨hz,hb⟩ := bridge_normalized hs
  have h := lower_algebra (by exact_mod_cast (show 1 ≤ s by omega)) hz hb
    (central_bounds s).1 (central_bounds s).2
  unfold M at h
  push_cast at h
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)] at h
  convert h using 1
  ring

theorem second_order_lower :
    ∃ C_lo : ℝ, 0 < C_lo ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
      2 * (2:ℝ)^s + (2:ℝ)^s / (16 * π * s) -
        C_lo * (2:ℝ)^s / ((s:ℝ) * √s) ≤ (q_s s : ℝ) := by
  refine ⟨2, by norm_num, 3, fun s hs => le_trans ?_ (second_order_lower_sq hs)⟩
  have hn : (3:ℝ) ≤ s := by exact_mod_cast hs
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
    (by positivity)


/-! ## Signed histograms and composition of disjoint rectangles -/

abbrev ZP := Polynomial ℤ

/-- Zero stands for an infinite order. The last two coordinates are the
two test signs for the cell inversion formula. -/
structure Profile where
  e : ℕ
  o : ℕ
  u : ZP
  v : ZP

abbrev Sig := Profile → ZP
abbrev Lab (A : Type) := A → Sig

def Profile.D (p : Profile) := p.u + p.v
def Profile.J (p : Profile) := p.u - p.v
def Profile.B (p : Profile) := p.u * p.v

def jump (s : ℕ) (w : ℤ) := level s w - level s 0
def D (s : ℕ) (w : ℤ) := jump s w + jump s (-w)

@[simp] lemma jump_zero (s : ℕ) : jump s 0 = 0 := sub_self _
@[simp] lemma D_zero (s : ℕ) : D s 0 = 0 := by simp [D]
@[simp] lemma D_neg (s : ℕ) (w : ℤ) : D s (-w) = D s w := by simp [D, add_comm]

def arc (s : ℕ) (p : Profile) (i j : ZP) (w : ℤ) :=
  (p.u*i + p.v*j + p.B*i*j) * jump s w

def edge (s : ℕ) (p : Profile) (i j : ZP) (w : ℤ) :=
  arc s p i j w + arc s p j i (-w)

@[simp] lemma edge_zero (s : ℕ) (p : Profile) (i j : ZP) :
    edge s p i j 0 = 0 := by simp [edge, arc]

variable {A B G : Type} [Fintype A] [Fintype B] [Fintype G]

def Sq (s : ℕ) (f : Lab A) (H : Sig) : Prop :=
  ∃ W : A → A → ℤ, (∀ i j, W i j = -W j i) ∧ (∀ i, ∑ j, W i j = 0) ∧
    (∀ i j, |W i j| ≤ s) ∧
    ∀ p : Profile, ∑ i, ∑ j, arc s p (f i p) (f j p) (W i j) = H p

def Rect (s : ℕ) (f : Lab A) (g : Lab B) (H : Sig) : Prop :=
  ∃ W : A → B → ℤ, (∀ i, ∑ j, W i j = 0) ∧ (∀ j, ∑ i, W i j = 0) ∧
    (∀ i j, |W i j| ≤ s) ∧
    ∀ p : Profile, ∑ i, ∑ j, edge s p (f i p) (g j p) (W i j) = H p

def BalancedLab (f : Lab A) : Prop :=
  (∀ i p, f i p = 1 ∨ f i p = -1) ∧ (∀ p, ∑ i, f i p = 0)

variable {f : Lab A} {g : Lab B} {k : Lab G} {H I J : Sig}

lemma Sq.zero (s : ℕ) (f : Lab A) : Sq s f 0 :=
  ⟨fun _ _ => 0, by simp [arc]⟩

lemma Rect.zero (s : ℕ) (f : Lab A) (g : Lab B) : Rect s f g 0 :=
  ⟨fun _ _ => 0, by simp⟩

lemma Sq.congr (h : Sq s f H) (e : ∀ p, H p = I p) : Sq s f I :=
  funext e ▸ h

lemma Rect.congr (h : Rect s f g H) (e : ∀ p, H p = I p) : Rect s f g I :=
  funext e ▸ h

lemma Sq.relabel (h : Sq s f H) (b : B ≃ A) (e : ∀ i, g i = f (b i)) : Sq s g H := by
  obtain ⟨W,hw,hr,hb,hh⟩ := h
  refine ⟨fun i j => W (b i) (b j), fun i j => hw _ _,
    fun i => (Equiv.sum_comp b (W (b i))).trans (hr _), fun i j => hb _ _, fun p => ?_⟩
  simp only [e]
  rw [← hh p, ← Equiv.sum_comp b]
  exact sum_congr rfl fun i _ => Equiv.sum_comp b
    (fun j => arc s p (f (b i) p) (f j p) (W (b i) j))

lemma Rect.relabel (h : Rect s f g H) (b : G ≃ A) (e : ∀ i, k i = f (b i)) :
    Rect s k g H := by
  obtain ⟨W,hr,hc,hb,hh⟩ := h
  refine ⟨fun i j => W (b i) j, fun i => hr _, fun j =>
    (Equiv.sum_comp b (fun i => W i j)).trans (hc _), fun i j => hb _ _, fun p => ?_⟩
  simp only [e]
  exact (Equiv.sum_comp b (fun i => ∑ j, edge s p (f i p) (g j p) (W i j))).trans (hh p)

lemma Rect.flip (h : Rect s f g H) : Rect s g f H := by
  obtain ⟨W,hr,hc,hb,hh⟩ := h
  refine ⟨fun i j => -W j i, by simp [hc], by simp [hr], by simpa using
    (show ∀ j i, |W i j| ≤ s from fun _ _ => hb _ _), fun p => ?_⟩
  rw [sum_comm, ← hh p]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [edge, add_comm]

lemma Rect.add (h : Rect s f k H) (h' : Rect s g k I) :
    Rect s (Sum.elim f g) k (H+I) := by
  obtain ⟨W,hr,hc,hb,hh⟩ := h
  obtain ⟨V,vr,vc,vb,vh⟩ := h'
  refine ⟨Sum.elim W V, ?_, ?_, ?_, ?_⟩
  · rintro (i|i)
    exact hr i
    exact vr i
  · simp [Fintype.sum_sum_type, hc, vc]
  · rintro (i|i) j
    exact hb i j
    exact vb i j
  · simp [Fintype.sum_sum_type, hh, vh]

lemma Rect.cols (h : Rect s k f H) (h' : Rect s k g I) :
    Rect s k (Sum.elim f g) (H+I) := (h.flip.add h'.flip).flip

lemma Sq.join (h : Sq s f H) (h' : Sq s g I) (r : Rect s f g J) :
    Sq s (Sum.elim f g) (H+I+J) := by
  obtain ⟨W,hw,hr,hb,hh⟩ := h
  obtain ⟨V,hv,vr,vb,vh⟩ := h'
  obtain ⟨U,ur,uc,ub,uh⟩ := r
  let Z : A ⊕ B → A ⊕ B → ℤ := Sum.elim (fun i => Sum.elim (W i) (U i))
    (fun j => Sum.elim (fun i => -U i j) (V j))
  refine ⟨Z, ?_, ?_, ?_, fun p => ?_⟩
  · rintro (i|i) (j|j) <;> simp [Z] <;> first | apply hw | apply hv
  · rintro (i|i) <;> simp [Z, Fintype.sum_sum_type, hr, vr, ur, uc]
  · rintro (i|i) (j|j) <;> simp [Z, hb, vb, ub]
  · have hu := uh p
    simp only [edge, sum_add_distrib] at hu
    simp only [Z, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_add_distrib,
      hh, vh, Pi.add_apply]
    rw [sum_comm (f := fun j i => arc s p (g j p) (f i p) (-U i j))]
    linear_combination hu

lemma Sq.add (h : Sq s f H) (h' : Sq s g I) : Sq s (Sum.elim f g) (H+I) := by
  simpa using h.join h' (Rect.zero s f g)

lemma BalancedLab.add (h : BalancedLab f) (h' : BalancedLab g) :
    BalancedLab (Sum.elim f g) := by
  constructor
  · rintro (i|i)
    exact h.1 i
    exact h'.1 i
  · simp [Fintype.sum_sum_type, h.2, h'.2]

lemma balanced_selector (h : BalancedLab f) (p : Profile) :
    ∃ b : A → Bool, (∀ i, S (b i) = f i p) ∧
      ∀ a, #{i | b i = a} = Fintype.card A / 2 := by
  classical
  let b := fun i => decide (f i p ≠ 1)
  have he (i) : S (b i) = f i p := by
    rcases h.1 i p with hi | hi <;> norm_num [b, hi, S, sign]
  have hz : ∑ i, sign (b i) = 0 := by
    apply C_injective
    rw [map_sum, map_zero]
    change ∑ i, S (b i) = 0
    simp [he, h.2]
  refine ⟨b,he,fun a => ?_⟩
  have ha := card_filter_add_card_filter_not (s := univ) (fun i => b i = true)
  have hd : (#{i | b i = false} : ℤ) - #{i | b i = true} = 0 := by
    rw [card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib, ← hz]
    exact sum_congr rfl fun i _ => by cases b i <;> norm_num [sign]
  simp only [Bool.not_eq_true, card_univ] at ha
  cases a <;> omega


def scalar (s j : ℕ) : ZP := if j = 2*s ∨ j = 2*s-1 then 1 else 2
def evenTarget (s j : ℕ) : ZP :=
  if 2 ≤ j ∧ j ≤ 2*s ∧ Even j then scalar s j * H_k s j else 0
def oddTarget (s j : ℕ) : ZP :=
  if 3 ≤ j ∧ j < 2*s ∧ Odd j then scalar s j * H_k s j else 0
def desired (s : ℕ) (p : Profile) :=
  2 * p.D * evenTarget s p.e + 2 * p.J * oddTarget s p.o

private lemma inversion (a b i j : Bool) (z : ZP) :
    4 * (if i = a ∧ j = b then z else 0) - z =
      (S a * S i + S b * S j + S a * S b * S i * S j) * z := by
  cases a <;> cases b <;> cases i <;> cases j <;> norm_num [S, sign] <;> ring

def evenIdx : EvenOrder s → ℕ
  | none => 0
  | some d => 2 * (d.val+1)

def oddIdx : OddOrder s → ℕ
  | none => 0
  | some i => orderO i

/-- Here the choice of a selector cannot depend on the test signs. -/
def Stable (f : Lab A) : Prop :=
  ∀ i e o u v, f i ⟨e,o,u,v⟩ = f i ⟨e,o,0,0⟩

omit [Fintype A] [Fintype B] in
lemma Stable.add (h : Stable f) (h' : Stable g) : Stable (Sum.elim f g) := by
  rintro (i|i)
  exact h i
  exact h' i

theorem signed_to_simultaneous (hb : BalancedLab f) (hf : Stable f)
    (h : Sq s f (desired s)) : ∃ W : A → A → ℤ, Simultaneous s W := by
  obtain ⟨W,hw,hr,hc,hh⟩ := h
  choose b he hbal using balanced_selector hb
  let sel := fun (e o : ℕ) => b ⟨e,o,0,0⟩
  have hist (e o : ℕ) (a c : Bool) :
      4 * counts s W (sel e o) a c - globalCounts s W =
      2 * (S a + S c) * evenTarget s e + 2 * (S a - S c) * oddTarget s o := by
    let p : Profile := ⟨e,o,S a,S c⟩
    have hz : (∑ i, ∑ j, (p.u*f i p + p.v*f j p + p.B*f i p*f j p) * level s 0) = 0 := by
      simp only [← sum_mul, sum_add_distrib, ← mul_sum, hb.2, sum_const, card_univ,
        nsmul_eq_mul, mul_zero, zero_mul, add_zero]
    change _ = desired s p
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
    simp [evenTarget,oddTarget] at h0
    exact (sub_eq_zero.mp h0).symm
  have h2 (e o : ℕ) (a c : Bool) :
      2 * (counts s W (sel e o) a c - base) =
        (S a + S c) * evenTarget s e + (S a - S c) * oddTarget s o := by
    apply mul_left_cancel₀ (show (2 : ZP) ≠ 0 by norm_num)
    have h := hist e o a c
    rw [hg] at h
    linear_combination h
  have symm (e o : ℕ) (a c : Bool) :
      counts s W (sel e o) a c + counts s W (sel e o) c a - 2*base =
        (S a + S c) * evenTarget s e := by
    apply mul_left_cancel₀ (show (2 : ZP) ≠ 0 by norm_num)
    linear_combination h2 e o a c + h2 e o c a
  have anti (e o : ℕ) :
      counts s W (sel e o) false true - counts s W (sel e o) true false =
        2 * oddTarget s o := by
    apply mul_left_cancel₀ (show (2 : ZP) ≠ 0 by norm_num)
    have h := h2 e o false true
    have t := h2 e o true false
    simp [S, sign] at h t
    linear_combination h - t
  refine ⟨W,hw,hr,hc,base,hg,fun e o =>
    ⟨sel (evenIdx e) (oddIdx o), hbal _, ?_, ?_⟩⟩
  · cases e with
    | none => intro a c; rw [symm]; simp [evenIdx,evenTarget]
    | some d =>
      let j := 2*(d.val+1)
      refine ⟨fun a c => (S a + S c) * scalar s j * (X+1)^(2*s-j), ?_, false, false, ?_⟩
      · intro a c
        rw [symm, evenIdx]
        simp only [evenTarget,show 2 ≤ 2*(d.val+1) ∧ 2*(d.val+1) ≤ 2*s ∧ Even (2*(d.val+1)) from
          ⟨by omega,by omega,even_two_mul _⟩, and_self, ↓reduceIte, H_k]
        unfold j
        ring
      · unfold scalar
        split <;> simp [S,sign,eval_ofNat]
  · cases o with
    | none => apply sub_eq_zero.mp; rw [anti]; simp [oddIdx,oddTarget]
    | some i =>
      refine ⟨2 * scalar s (orderO i) * (X+1)^(2*s-orderO i), ?_, ?_⟩
      · rw [anti, oddIdx]
        simp only [oddTarget,show 3 ≤ orderO i ∧ orderO i < 2*s ∧ Odd (orderO i) from
          ⟨by unfold orderO; omega,by unfold orderO; omega,⟨i.val+1,by unfold orderO; omega⟩⟩,
          and_self,↓reduceIte,H_k]
        ring
      · unfold scalar
        split <;> simp [eval_ofNat]


/-! ## Pair slots and four-cycles

An entry of the slot array is expanded to a two-by-two checkerboard.
The transpose rectangle uses its negative transpose. Thus a nonempty
slot gives the four arcs of one directed cycle, including all reverses.
-/

def test {R : Type} [AddCommMonoid R] (F : ℤ → R) : Multiset ℤ →+ R :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom F)

@[simp] lemma test_single {R : Type} [AddCommMonoid R] (F : ℤ → R) (w : ℤ) :
    test F {w} = F w := by simp [test]

@[simp] lemma test_copies {R : Type} [AddCommMonoid R] (F : ℤ → R) (n : ℕ) (w : ℤ) :
    test F (Multiset.replicate n w) = n • F w := by
  simp [test, Multiset.map_replicate, Multiset.sum_replicate]

def Bounded (s : ℕ) (U : Multiset ℤ) := ∀ w ∈ U, |w| ≤ s

lemma fill (U : Multiset ℤ) (hc : U.card ≤ Fintype.card A) (hb : Bounded s U) :
    ∃ w : A → ℤ, (∀ i, |w i| ≤ s) ∧
      ∀ (R : Type) [AddCommMonoid R] (F : ℤ → R), F 0 = 0 →
        ∑ i, F (w i) = test F U := by
  let V := U + Multiset.replicate (Fintype.card A - U.card) 0
  let e : A ≃ Fin V.toList.length := Fintype.equivOfCardEq
    (by simp [V, Nat.add_sub_of_le hc])
  refine ⟨fun i => V.toList.get (e i), ?_, fun R inst F hF => ?_⟩
  · intro i
    have h : V.toList.get (e i) ∈ V := by
      exact (Multiset.mem_toList.mp (List.get_mem V.toList (e i)))
    change V.toList.get (e i) ∈ U + Multiset.replicate _ (0:ℤ) at h
    rw [Multiset.mem_add, Multiset.mem_replicate] at h
    rcases h with h | ⟨_,h⟩
    · exact hb _ h
    · dsimp only; rw [h]; simp
  · rw [Equiv.sum_comp e (fun j => F (V.toList.get j)), ← List.sum_ofFn]
    change (List.ofFn (F ∘ V.toList.get)).sum = _
    rw [← List.map_ofFn (f := V.toList.get) (g := F), List.ofFn_get]
    have h : test F (V.toList : Multiset ℤ) = test F U := by simp [V,hF]
    exact h

abbrev Pair (A : Type) := A × Bool

def checkScore (w : ℤ) (a b : Bool) := if a = b then w else -w
def labelSum (f : Lab (Pair A)) (a : A) (p : Profile) :=
  f (a,false) p + f (a,true) p

def cycle (p : Profile) (u v : ZP) := p.D * (u+v) + p.B*u*v

private lemma cycle_ledger (s : ℕ) (p : Profile) (i j : Bool → ZP) (w : ℤ) :
    (∑ a, ∑ b, edge s p (i a) (j b) (checkScore w a b)) =
      cycle p (i false + i true) (j false + j true) * D s w := by
  simp only [Fintype.sum_bool, edge, arc, checkScore, Bool.true_eq_false,
    Bool.false_eq_true, ↓reduceIte, neg_neg, cycle, Profile.D, D]
  ring

private lemma regroup {R : Type} [AddCommMonoid R] (F : Pair A → Pair B → R) :
    (∑ i, ∑ j, F i j) = ∑ z : A × B, ∑ a, ∑ b, F (z.1,a) (z.2,b) := by
  simp only [Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_comm

set_option maxHeartbeats 1200000 in
lemma cycles_between {f : Lab (Pair A)} {g : Lab (Pair B)}
    (hf : ∀ i p, labelSum f i p = H p) (hg : ∀ j p, labelSum g j p = I p)
    (U : Multiset ℤ) (hb : Bounded s U) (hc : U.card ≤ Fintype.card A * Fintype.card B) :
    Rect s f g (fun p => cycle p (H p) (I p) * test (D s) U) := by
  obtain ⟨w,hw,ht⟩ := fill (A := A × B) U (by simpa using hc) hb
  refine ⟨fun i j => checkScore (w (i.1,j.1)) i.2 j.2, ?_, ?_, ?_, fun p => ?_⟩
  · rintro ⟨i,a⟩
    cases a <;> simp [Fintype.sum_prod_type, checkScore]
  · rintro ⟨i,a⟩
    cases a <;> simp [Fintype.sum_prod_type, checkScore]
  · intro i j
    simp only [checkScore]
    split <;> simpa using hw (i.1,j.1)
  · dsimp only
    rw [regroup, ← ht ZP (D s) (D_zero s), mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← hf z.1, ← hg z.2]
    exact cycle_ledger s p (fun a => f (z.1,a) p) (fun b => g (z.2,b) p) (w z)

def slots (n : ℕ) := (univ : Finset (Fin n × Fin n)).filter (fun z => z.1 < z.2)

lemma slots_card (n : ℕ) : (slots n).card = n.choose 2 := by
  rw [slots, card_filter, Fintype.sum_prod_type, sum_comm]
  have h (j : Fin n) : (∑ i : Fin n, if i < j then 1 else 0 : ℕ) = j.val := by
    rw [← card_filter, show univ.filter (fun i => i < j) = Iio j by ext; simp, Fin.card_Iio]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id, Nat.choose_two_right]

set_option maxHeartbeats 1200000 in
/-- Every unordered pair of distinct pairs occurs once. -/
lemma cycles_inside {n : ℕ} {f : Lab (Pair (Fin n))}
    (hf : ∀ i p, labelSum f i p = H p) (U : Multiset ℤ)
    (hb : Bounded s U) (hc : U.card ≤ n.choose 2) :
    Sq s f (fun p => cycle p (H p) (H p) * test (D s) U) := by
  obtain ⟨v,hv,ht⟩ := fill (A := ↥(slots n)) U (by simpa [slots_card] using hc) hb
  let w (z : Fin n × Fin n) := if h : z ∈ slots n then v ⟨z,h⟩ else 0
  have hw (z) : |w z| ≤ s := by unfold w; split; exact hv _; simp
  have hz (i j : Fin n) : w (i,j) = 0 ∨ w (j,i) = 0 := by
    by_cases h : i < j
    · right; simp [w, slots, not_lt_of_ge h.le]
    · left; simp [w, slots, h]
  let L (i j : Pair (Fin n)) := checkScore (w (i.1,j.1)) i.2 j.2
  have dis (i j) : L i j = 0 ∨ L j i = 0 := by
    rcases hz i.1 j.1 with h | h
    · left; simp [L,h,checkScore]
    · right; simp [L,h,checkScore]
  have hl (i j) : |L i j| ≤ s := by
    unfold L checkScore
    split <;> simpa using hw (i.1,j.1)
  refine ⟨fun i j => L i j - L j i, by simp, ?_, ?_, fun p => ?_⟩
  · rintro ⟨i,a⟩
    cases a <;> simp [sum_sub_distrib, Fintype.sum_prod_type, L, checkScore]
  · intro i j
    rcases dis i j with h | h
    · simpa [h] using hl j i
    · simpa [h] using hl i j
  · dsimp only
    have splitArc (i j) : arc s p (f i p) (f j p) (L i j - L j i) =
        arc s p (f i p) (f j p) (L i j) + arc s p (f i p) (f j p) (-L j i) := by
      rcases dis i j with h | h <;> simp [h,arc]
    have tw : ∑ z, D s (w z) = test (D s) U := by
      rw [← ht ZP (D s) (D_zero s)]
      have h : (∑ z, D s (w z)) = ∑ z ∈ slots n, D s (w z) := by
        rw [← sum_filter_of_ne (p := fun z => z ∈ slots n)
          (fun z _ h => by by_contra hn; simp [w,hn] at h)]
        simp
      rw [h, ← sum_finset_coe]
      exact sum_congr rfl fun z _ => by simp [w]
    calc
      _ = ∑ i, ∑ j, edge s p (f i p) (f j p) (L i j) := by
        simp only [splitArc, edge, sum_add_distrib]
        congr 1
        exact sum_comm
      _ = _ := by
        rw [regroup, ← tw, mul_sum]
        refine sum_congr rfl fun z _ => ?_
        conv_rhs => lhs; arg 2; rw [← hf z.1]
        conv_rhs => lhs; arg 3; rw [← hf z.2]
        exact cycle_ledger s p (fun a => f (z.1,a) p) (fun b => f (z.2,b) p) (w z)


/-! ## The three recovery families -/

def m (s : ℕ) := 4 * (T s / (32*M s))
def rho (s : ℕ) := 2*m s
def b4 (s : ℕ) := (m s).choose 2
def a4 (s : ℕ) := b4 s + (m s)^2
def b (s : ℕ) := 4*b4 s
def a (s : ℕ) := 4*a4 s

lemma budget_id (s : ℕ) :
    rho s = 8 * (T s / (32*M s)) ∧ b s = rho s * (rho s - 2) / 2 ∧
    a s = b s + rho s ^ 2 := by
  refine ⟨by unfold rho m; ring, ?_, by unfold a a4 b rho; ring⟩
  rw [b, b4, Nat.choose_two_right, rho]
  have h : 2 ∣ m s * (m s - 1) := dvd_mul_of_dvd_left
    (by unfold m; exact dvd_mul_of_dvd_left (by decide) _) _
  rw [show 2*m s-2 = 2*(m s-1) by omega, show 2*m s*(2*(m s-1)) =
    4*(m s*(m s-1)) by ring]
  omega

def eps (s : ℕ) : ZP := (-1)^(s+1)

lemma eps_sign (s : ℕ) : eps s = 1 ∨ eps s = -1 := neg_one_pow_eq_or _ _
lemma eps_sq (s : ℕ) : eps s ^ 2 = 1 := by rcases eps_sign s with h|h <;> rw [h] <;> ring

abbrev Quad (A : Type) := A × Bool × Bool

def alt (r : Bool) : ZP := if r then -1 else 1
def act (j l : ℕ) : ZP := if j = l then 1 else -1
def oddLab (j : ℕ) : Lab (Quad A) := fun i p =>
  if i.2.1 then act p.o j * alt i.2.2 else alt i.2.2

lemma odd_bal (j : ℕ) : BalancedLab (oddLab (A := A) j) := by
  constructor
  · rintro ⟨i,c,d⟩ p
    by_cases h : p.o = j <;> cases c <;> cases d <;> simp [oddLab,alt,act,h]
  · intro p
    rw [Fintype.sum_prod_type]
    exact sum_eq_zero fun _ _ => by simp [Fintype.sum_prod_type,oddLab,alt]

abbrev U (s : ℕ) := Pair (Fin (m s))
def uniform (z : ZP) : Lab A := fun _ _ => z
def mixed (j : ℕ) : Lab (Pair A) := fun i p => act p.o j * alt i.2
def recovered (s : ℕ) (p : Profile) := p.D * eps s * a s * D s 1

private def reorder (r : Bool) (A : Type) : Quad A ≃ ((A ⊕ A) ⊕ Pair A) where
  toFun i := if i.2.1 then .inr (i.1,i.2.2)
    else if i.2.2 = r then .inl (.inl i.1) else .inl (.inr i.1)
  invFun := Sum.elim (Sum.elim (fun i => (i,false,r)) (fun i => (i,false,!r)))
    (fun i => (i.1,true,i.2))
  left_inv := by rintro ⟨i,c,d⟩; cases c <;> cases d <;> cases r <;> rfl
  right_inv := by rintro ((i|i)|⟨i,d⟩) <;> cases r <;> rfl

set_option maxHeartbeats 1500000 in
theorem recovery_cycles (hs : 1 ≤ s) (j : ℕ) :
    Sq s (oddLab (A := U s) j) (recovered s) := by
  let f : Lab (U s) := uniform (eps s)
  let g : Lab (U s) := uniform (-eps s)
  let k : Lab (Pair (U s)) := mixed j
  have hf (i p) : labelSum f i p = 2*eps s := by simp [labelSum,f,uniform,two_mul]
  have hg (i p) : labelSum g i p = -(2*eps s) := by simp [labelSum,g,uniform,two_mul]
  have hk (i p) : labelSum k i p = 0 := by simp [labelSum,k,mixed,alt]
  have one (n : ℕ) : Bounded s (Multiset.replicate n 1) := by
    intro w hw
    rw [(Multiset.mem_replicate.mp hw).2, abs_one]
    exact_mod_cast hs
  have h1 := cycles_inside (H := fun _ => 2*eps s) hf _ (one (b4 s))
    (by simp [b4])
  have h2 := cycles_between (H := fun _ => 2*eps s) (I := fun _ => -(2*eps s))
    hf hg _ (one (b4 s)) (by
      simp only [Multiset.card_replicate, Fintype.card_fin, b4, Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  have h3 := cycles_between (H := fun _ => 2*eps s) (I := fun _ => 0)
    hf hk _ (one (2*(m s)^2)) (by simp [U, Pair]; exact le_of_eq (by ring))
  have h := (h1.join (Sq.zero s g) h2).join (Sq.zero s k) (h3.add (Rect.zero s g k))
  obtain ⟨r,hr⟩ : ∃ r, alt r = eps s := by
    rcases eps_sign s with t|t
    · exact ⟨false,t.symm⟩
    · exact ⟨true,t.symm⟩
  refine (h.relabel (g := oddLab j) (reorder r _) ?_).congr ?_
  · rintro ⟨i,c,d⟩
    funext p
    cases c <;> cases d <;> cases r <;>
      simp [reorder,oddLab,f,g,k,uniform,mixed,← hr,alt]
  · intro p
    simp only [Pi.add_apply, Pi.zero_apply, test_copies, nsmul_eq_mul, cycle,
      recovered, a, a4, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    ring

theorem recovery (hs : 1 ≤ s) (j : ℕ) {r : ℕ} (hr : rho s ≤ r) :
    Sq s (oddLab (A := Fin r) j) (recovered s) := by
  let e : Fin r ≃ U s ⊕ Fin (r-rho s) := Fintype.equivOfCardEq (by
    change Fintype.card (Fin r) = Fintype.card ((Fin (m s) × Bool) ⊕ Fin (r-2*m s))
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    unfold rho at hr
    omega)
  have h := (recovery_cycles hs j).add (Sq.zero s (oddLab (A := Fin (r-rho s)) j))
  rw [add_zero] at h
  refine h.relabel ((Equiv.prodCongr e (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)) ?_
  rintro ⟨i,t⟩
  change _ = Sum.elim _ _ (Equiv.sumProdDistrib _ _ _ (e i,t))
  cases e i <;> rfl


/-! ## Two-sided packing

Measure the two remaining loads separately. The crossed inequalities
allow a discrepancy of one piece. On the less loaded side the next
piece consumes at most half its length. This proves the bound with
denominator N − 3s directly, without introducing dummy singletons.
-/

abbrev Bag := Multiset ℤ
def plusBag : Bag →+ Bag where
  toFun := Multiset.filter (0 < ·)
  map_zero' := by simp
  map_add' := Multiset.filter_add _

def minusBag : Bag →+ Bag where
  toFun := Multiset.filter (fun w => ¬0 < w)
  map_zero' := by simp
  map_add' := Multiset.filter_add _

lemma splitBag (V : Bag) : plusBag V + minusBag V = V :=
  Multiset.filter_add_not _ _

def posLoad := (Multiset.cardHom (α := ℤ)).comp plusBag
def negLoad := (Multiset.cardHom (α := ℤ)).comp minusBag

lemma load_sum (V : Bag) : posLoad V + negLoad V = V.card := by
  change (plusBag V).card + (minusBag V).card = _
  rw [← Multiset.card_add, splitBag]

def Pieces (s : ℕ) (P : Multiset Bag) :=
  ∀ U ∈ P, U.sum = 0 ∧ U.card ≤ 2*s

private lemma heavy_piece {P : Multiset Bag} (u v : Bag →+ ℕ)
    (h : v P.sum ≤ u P.sum) (hp : 0 < u P.sum) : ∃ U ∈ P, v U ≤ u U := by
  have hn : P ≠ 0 := by intro e; simp [e] at hp
  obtain ⟨U,hu⟩ := Multiset.exists_mem_of_ne_zero hn
  by_contra! h'
  rw [map_multiset_sum, map_multiset_sum] at h
  exact h.not_gt (Multiset.sum_lt_sum (fun i hi => (h' i hi).le) ⟨U,hu,h' U hu⟩)

set_option maxHeartbeats 1800000 in
private lemma take_row (P : Multiset Bag) (hp : Pieces s P) (V : Bag) (hz : V.sum = 0)
    (N K : ℕ) (h1 : posLoad V ≤ N) (h2 : negLoad V ≤ N)
    (h3 : posLoad V + posLoad P.sum + 3*s ≤ N+K)
    (h4 : negLoad V + negLoad P.sum + 3*s ≤ N+K)
    (h5 : posLoad V + negLoad P.sum + s ≤ N+K)
    (h6 : negLoad V + posLoad P.sum + s ≤ N+K) :
    ∃ (R : Bag) (Q : Multiset Bag), Pieces s Q ∧ R + Q.sum = V + P.sum ∧
      R.sum = 0 ∧ posLoad R ≤ N ∧ negLoad R ≤ N ∧ posLoad Q.sum ≤ K ∧ negLoad Q.sum ≤ K := by
  induction P using Multiset.strongInductionOn generalizing V with
  | _ P ih =>
    by_cases h : posLoad P.sum ≤ K ∧ negLoad P.sum ≤ K
    · exact ⟨V,P,hp,rfl,hz,h1,h2,h⟩
    have choosePiece : ∃ U ∈ P,
        (negLoad P.sum ≤ posLoad P.sum ∧ negLoad U ≤ posLoad U) ∨
        (posLoad P.sum ≤ negLoad P.sum ∧ posLoad U ≤ negLoad U) := by
      rcases le_total (negLoad P.sum) (posLoad P.sum) with t|t
      · obtain ⟨U,u,v⟩ := heavy_piece _ _ t (by omega)
        exact ⟨U,u,.inl ⟨t,v⟩⟩
      · obtain ⟨U,u,v⟩ := heavy_piece _ _ t (by omega)
        exact ⟨U,u,.inr ⟨t,v⟩⟩
    obtain ⟨U,hu,hU⟩ := choosePiece
    obtain ⟨hu0,huc⟩ := hp _ hu
    obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem hu
    have hq : Pieces s Q := fun _ ht => hp _ (Multiset.mem_cons_of_mem ht)
    have hsum := load_sum U
    simp only [Multiset.sum_cons, map_add] at h h3 h4 h5 h6 hU
    rw [Multiset.sum_cons, ← add_assoc]
    exact ih Q (Multiset.lt_cons_self _ _) hq (V+U) (by rw [Multiset.sum_add,hz,hu0,add_zero])
      (by rw [map_add]; omega) (by rw [map_add]; omega)
      (by rw [map_add]; omega) (by rw [map_add]; omega)
      (by rw [map_add]; omega) (by rw [map_add]; omega)

private lemma pack_pieces {N r : ℕ} (hN : 3*s < N) (P : Multiset Bag) (hp : Pieces s P)
    (hu : posLoad P.sum ≤ r * (N-3*s)) (hv : negLoad P.sum ≤ r * (N-3*s)) :
    ∃ R : Fin r → Bag, (∑ i, R i) = P.sum ∧
      ∀ i, (R i).sum = 0 ∧ posLoad (R i) ≤ N ∧ negLoad (R i) ≤ N := by
  induction r generalizing P with
  | zero =>
    have := load_sum P.sum
    simp only [zero_mul] at hu hv
    have he : P.sum = 0 := Multiset.card_eq_zero.mp (by omega)
    exact ⟨fun _ => 0, by simp [he]⟩
  | succ r ih =>
    rw [Nat.succ_mul] at hu hv
    obtain ⟨V,Q,hq,he,hz,ha,hb,hc,hd⟩ := take_row P hp 0 (by simp) N (r*(N-3*s))
      (by simp) (by simp) (by rw [map_zero]; omega) (by rw [map_zero]; omega)
      (by rw [map_zero]; omega) (by rw [map_zero]; omega)
    obtain ⟨R,hr,hR⟩ := ih Q hq hc hd
    refine ⟨Fin.cons V R, ?_, ?_⟩
    · simpa [Fin.sum_univ_succ,hr] using he
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨hz,ha,hb⟩
      | succ i => exact hR i

theorem pack_two_sides {N r : ℕ} (hN : 3*s < N) (V : Bag) (hz : V.sum = 0)
    (hb : ∀ w ∈ V, w ≠ 0 ∧ |w| ≤ s)
    (hu : posLoad V ≤ r * (N-3*s)) (hv : negLoad V ≤ r * (N-3*s)) :
    ∃ R : Fin r → Bag, (∑ i, R i) = V ∧
      ∀ i, (R i).sum = 0 ∧ posLoad (R i) ≤ N ∧ negLoad (R i) ≤ N := by
  obtain ⟨P,hP,hp⟩ := zero_sum_partition V hz hb
  have he : (P : Multiset Bag).sum = V := by rwa [Multiset.sum_coe]
  have hs : Pieces s P := fun i hi => (hp i hi).2
  rw [← he] at hu hv ⊢
  exact pack_pieces hN _ hs hu hv

lemma subBound {V W : Bag} (h : Bounded s V) (hle : W ≤ V) : Bounded s W :=
  fun _ hw => h _ (Multiset.mem_of_le hle hw)

lemma rowBound {V : Bag} {R : A → Bag} (h : Bounded s V) (he : ∑ i, R i = V)
    (i : A) : Bounded s (R i) := by
  intro w hw
  apply h
  rw [← he]
  exact Multiset.mem_sum.mpr ⟨i,mem_univ _,hw⟩


/-! ## Rectangles from the appended rows -/

lemma Rect.pad (h : Rect s f g H) (e : B ↪ G) (he : ∀ i, k (e i) = g i) :
    Rect s f k H := by
  classical
  let c := fun j => j ∈ Set.range e
  let z : B ⊕ {i // ¬c i} ≃ G :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans (Equiv.sumCompl c)
  have h' := h.flip.add (Rect.zero s (fun i : {i // ¬c i} => k i) f)
  rw [add_zero] at h'
  apply Rect.flip
  refine h'.relabel z.symm ?_
  intro i
  obtain ⟨j,rfl⟩ := z.surjective i
  rw [z.symm_apply_apply]
  cases j with
  | inl i => exact he i
  | inr i => rfl

abbrev Col (n : ℕ) := Pair (Fin n)
abbrev Both (n : ℕ) := Col n ⊕ Col n

def high (s : ℕ) (p : Profile) (z : ZP) := if p.e = 2*s then z else 0
def normal (s n : ℕ) (z : ZP) : Lab (Col n) :=
  fun i p => if p.e = 2*s then z else alt i.2
def normals (s n : ℕ) (z : ZP) : Lab (Both n) :=
  Sum.elim (normal s n z) (normal s n (-z))

def mate (n : ℕ) : Equiv.Perm (Col n) :=
  Equiv.prodCongr (Equiv.refl _) (show Bool ≃ Bool from ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩)

def partner (n : ℕ) := Equiv.sumCongr (mate n) (mate n)

private lemma partner_inv {n : ℕ} (i : Both n) : partner n (partner n i) = i := by
  rcases i with ⟨i,c⟩ | ⟨i,c⟩ <;> cases c <;> rfl

private lemma col_pair {n : ℕ} (z : ZP) (p : Profile) (i : Both n) :
    normals s n z i p + normals s n z (partner n i) p =
      2 * high s p (Sum.elim (fun _ => z) (fun _ => -z) i) := by
  rcases i with ⟨i,c⟩ | ⟨i,c⟩ <;> cases c <;>
    simp [normals, normal, partner,mate,high,alt,two_mul] <;> split <;> ring

private lemma opposite (s : ℕ) (p : Profile) (i j : ZP) (w : ℤ) :
    edge s p i j w + edge s p (-i) j (-w) =
      p.J * i * diff s w + p.D * j * D s w := by
  simp only [edge,arc,neg_neg,D,jump,diff,Profile.J,Profile.D]
  ring

def oddEntry (s j : ℕ) (p : Profile) (z : ZP) (w : ℤ) :=
  p.J * (1 + act p.o j) * diff s w + p.D * (2 * high s p z) * D s w

@[simp] lemma oddEntry_zero (s j : ℕ) (p : Profile) (z : ZP) :
    oddEntry s j p z 0 = 0 := by simp [oddEntry,diff]

set_option maxHeartbeats 1400000 in
lemma odd_rect {n r : ℕ} (z : ZP) (j : ℕ) (v : Fin r → Both n → ℤ)
    (hz : ∀ i, ∑ c, v i c = 0) (hb : ∀ i c, |v i c| ≤ s) :
    Rect s (oddLab (A := Fin r) j) (normals s n z)
      (fun p => ∑ i, ((∑ c, oddEntry s j p z (v i (.inl c))) +
        (∑ c, oddEntry s j p (-z) (v i (.inr c))))) := by
  let W (i : Quad (Fin r)) (c : Both n) :=
    let w := v i.1 (if i.2.1 then partner n c else c)
    if i.2.2 then -w else w
  refine ⟨W, ?_, ?_, ?_, fun p => ?_⟩
  · rintro ⟨i,a,b⟩
    have ht := (Equiv.sum_comp (partner n) (v i)).trans (hz i)
    cases a <;> cases b <;> simp [W,hz,ht]
  · intro c
    simp [Fintype.sum_prod_type, W]
  · rintro ⟨i,a,b⟩ c
    cases b <;> simp [W,hb]
  · dsimp only
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    let F (d : Bool × Bool) (c : Both n) :=
      edge s p (oddLab j (i,d) p) (normals s n z c p) (W (i,d) c)
    let G (c : Both n) := (F (false,false) c + F (false,true) c) +
      (F (true,false) (partner n c) + F (true,true) (partner n c))
    have hg (c) : G c = oddEntry s j p (Sum.elim (fun _ => z) (fun _ => -z) c) (v i c) := by
      simp only [G,F,W,oddLab,alt,Bool.false_eq_true,↓reduceIte,partner_inv,mul_one,
        mul_neg,opposite,oddEntry]
      rw [← col_pair]
      ring
    calc
      _ = ∑ c, G c := by
        change (∑ d, ∑ c, F d c) = _
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, G, sum_add_distrib,
          Equiv.sum_comp (partner n) (F (true,false)), Equiv.sum_comp (partner n) (F (true,true))]
        ring
      _ = _ := by simp only [hg,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

/-- Fill two equally long halves and retain the separate histograms. -/
lemma fill_sides {n r : ℕ} (V : Bag) (hb : Bounded s V) (R : Fin r → Bag)
    (he : ∑ i, R i = V)
    (hr : ∀ i, (R i).sum = 0 ∧ posLoad (R i) ≤ 2*n ∧ negLoad (R i) ≤ 2*n) :
    ∃ v : Fin r → Both n → ℤ, (∀ i, ∑ c, v i c = 0) ∧ (∀ i c, |v i c| ≤ s) ∧
      ∀ F G : ℤ → ZP, F 0 = 0 → G 0 = 0 →
      (∑ i, ((∑ c, F (v i (.inl c))) + ∑ c, G (v i (.inr c)))) =
        test F (plusBag V) + test G (minusBag V) := by
  have side (i) := rowBound hb he i
  have card : Fintype.card (Col n) = 2*n := by simp [Col,Pair,mul_comm]
  choose u hu eu using fun i => fill (A := Col n) (plusBag (R i))
    (card.symm ▸ (hr i).2.1 : (plusBag (R i)).card ≤ Fintype.card (Col n))
    (subBound (side i) (Multiset.filter_le _ _))
  choose v hv ev using fun i => fill (A := Col n) (minusBag (R i))
    (card.symm ▸ (hr i).2.2 : (minusBag (R i)).card ≤ Fintype.card (Col n))
    (subBound (side i) (Multiset.filter_le _ _))
  refine ⟨fun i => Sum.elim (u i) (v i), ?_, ?_, ?_⟩
  · intro i
    rw [Fintype.sum_sum_type]
    have h := congrArg (test id) (splitBag (R i))
    rw [map_add, ← eu i ℤ id rfl, ← ev i ℤ id rfl] at h
    exact h.trans (by simpa [test] using (hr i).1)
  · rintro i (c|c)
    exact hu i c
    exact hv i c
  · intro F G hF hG
    simp only [Sum.elim_inl,Sum.elim_inr,eu _ ZP F hF,ev _ ZP G hG,sum_add_distrib,
      ← map_sum,he]


/-- An independent set of appended rows, together with a bound on the
number of letters. Blocks share columns but have disjoint row sets. -/
def Attached (s : ℕ) (g : Lab B) (q : ℕ) (H : Sig) :=
  ∃ (A : Type) (_ : Fintype A) (f : Lab A) (I J : Sig),
    Fintype.card A ≤ q ∧ BalancedLab f ∧ Stable f ∧ Sq s f I ∧ Rect s f g J ∧ I+J = H

variable {q t : ℕ}

lemma Attached.mono (h : Attached s g q H) (hqt : q ≤ t) (e : ∀ p, H p = I p) :
    Attached s g t I := by
  obtain ⟨A,i,f,l,j,c,r⟩ := h
  rw [← funext e]
  exact ⟨A,i,f,l,j,c.trans hqt,r⟩

lemma Attached.add (h : Attached s g q H) (h' : Attached s g t I) :
    Attached s g (q+t) (H+I) := by
  obtain ⟨A,ia,f,l,j,c,hb,hf,hs,hr,rfl⟩ := h
  obtain ⟨A',ib,k,l',j',c',hb',hf',hs',hr',rfl⟩ := h'
  exact ⟨A ⊕ A',inferInstance,Sum.elim f k,_,_,by rw [Fintype.card_sum]; omega,
    hb.add hb',hf.add hf',hs.add hs',hr.add hr',by abel⟩

lemma Attached.zero (s q : ℕ) (g : Lab B) : Attached s g q 0 := by
  let f : Lab Empty := fun i => nomatch i
  exact ⟨Empty,inferInstance,f,0,0,by simp,⟨(fun i => nomatch i),by simp⟩,
    (fun i => nomatch i),Sq.zero _ _,Rect.zero _ _ _,zero_add _⟩

lemma Attached.sum {ι : Type} (u : Finset ι) (w : ι → ℕ) (L : ι → Sig)
    (h : ∀ i ∈ u, Attached s g (w i) (L i)) :
    Attached s g (∑ i ∈ u, w i) (∑ i ∈ u, L i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using Attached.zero s 0 g
  | @insert i u hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (mem_insert_of_mem hj))

def blockCost (s w : ℕ) := 4 * (1 + 8*w / M s)

lemma row_cost {n w : ℕ} (h : M s ≤ 8*n) :
    4 * (1 + w/n) ≤ blockCost s w := by
  have hh : w/n ≤ 8*w / M s := (Nat.le_div_iff_mul_le (M_pos s)).mpr (by
    calc
      _ ≤ w/n*(8*n) := Nat.mul_le_mul_left _ h
      _ = 8*(w/n*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
  unfold blockCost
  omega

lemma divide_room (w : ℕ) {n : ℕ} (hn : 0 < n) :
    w ≤ (1+w/n)*n := by have := Nat.mod_add_div w n; have := Nat.mod_lt w hn
                        rw [add_mul,one_mul,mul_comm (w/n)]; omega

lemma ordinary_odd {n j : ℕ} (hn : M s ≤ 8*(n-3*s)) (hj : Odd j) (h3 : 3 ≤ j)
    (hle : j ≤ 2*s) (z : ZP) :
    Attached s (normals s n z) (blockCost s (p_o s j))
      (fun p => if p.o = j then 4*p.J*H_k s j else 0) := by
  let V := V_o s j
  let r := 1 + V.card/(n-3*s)
  have hc : 3*s < n := by have := M_pos s; omega
  have h := divide_room V.card (Nat.sub_pos_of_lt hc)
  have hl := load_sum V
  have hb := V_range hj hle
  obtain ⟨R,he,hr⟩ := pack_two_sides (r := r) hc V (V_zero hj h3 hle) hb
    (by unfold r; omega) (by unfold r; omega)
  have hb' : Bounded s V := fun i hi => (hb _ hi).2
  choose v hv ht using fun i => fill (A := Col n) (R i) (by
    have := load_sum (R i)
    obtain ⟨_,h1,h2⟩ := hr i
    simp [Col,Pair]
    omega) (rowBound hb' he i)
  have hz (i) : ∑ c, v i c = 0 := by
    exact (ht i ℤ id rfl).trans (by simpa [test] using (hr i).1)
  have u := odd_rect z j (fun i => Sum.elim (v i) (v i))
    (by simp [Fintype.sum_sum_type,hz]) (by rintro i (c|c) <;> exact hv i c)
  refine ⟨Quad (Fin r),inferInstance,oddLab j,0,_,?_,odd_bal j,
    fun _ _ _ _ _ => rfl,Sq.zero _ _,u,?_⟩
  · have hh := row_cost (w := V.card) hn
    rw [show V.card = p_o s j from V_card _ _] at hh
    simpa [Quad,r,V,V_card,mul_comm,mul_left_comm,mul_assoc] using hh
  · funext p
    have ht' : ∑ i, ∑ c, diff s (v i c) = H_k s j := by
      simp only [ht _ ZP (diff s) (by simp [diff]), ← map_sum,he]
      exact V_histogram hj hle
    have hpair (w) : oddEntry s j p z w + oddEntry s j p (-z) w =
        (2*p.J*(1+act p.o j)) * diff s w := by
      unfold oddEntry high
      split <;> ring
    simp only [zero_add, Sum.elim_inl,Sum.elim_inr,← sum_add_distrib,hpair,
      ← mul_sum,ht']
    by_cases hp : p.o = j <;> simp only [act,hp,↓reduceIte] <;> ring

def evenLabel (j : ℕ) (δ : ZP) : Lab (Pair A) := fun i p =>
  if p.e = j then δ else alt i.2

lemma normal_sum (s n : ℕ) (z : ZP) (i p) :
    labelSum (normal s n z) i p = 2*high s p z := by
  by_cases h : p.e = 2*s <;> simp [labelSum,normal,high,alt,h]
  ring

lemma ordinary_even {n j : ℕ} (hn : M s ≤ 8*n) (z δ : ZP) (hd : δ = 1 ∨ δ = -1)
    (V : Bag) (hb : Bounded s V) :
    Attached s (normals s n z) (blockCost s V.card)
      (fun p => if p.e = j then 4*p.D*δ*test (D s) V else 0) := by
  let r := 1 + V.card/n
  let f : Lab (Col r) := evenLabel j δ
  let g : Lab (Col r) := evenLabel j (-δ)
  let L : Sig := fun p => if p.e = j then 2*δ else 0
  have hf (i p) : labelSum f i p = L p := by
    by_cases h : p.e = j <;> simp [labelSum,L,f,evenLabel,h,alt,two_mul]
  have hc : V.card ≤ Fintype.card (Fin r)*Fintype.card (Fin n) := by
    rw [Fintype.card_fin,Fintype.card_fin]
    exact divide_room _ (by have := M_pos s; omega)
  have fillClass (u : ZP) := cycles_between (H := L) (I := fun p => 2*high s p u)
    hf (normal_sum s n u) V hb hc
  have h := ((fillClass z).cols (fillClass (-z))).add (Rect.zero s g (normals s n z))
  refine ⟨Col r ⊕ Col r,inferInstance,Sum.elim f g,0,_,?_,⟨?_,?_⟩,?_,Sq.zero _ _,h,?_⟩
  · have := row_cost (w := V.card) hn
    simp [Col,Pair,r]
    omega
  · rintro (⟨i,c⟩|⟨i,c⟩) p <;> rcases hd with h'|h' <;> cases c <;>
      by_cases hp : p.e = j <;> simp [f,g,evenLabel,hp,h',alt]
  · intro p
    by_cases hp : p.e = j <;> simp [Fintype.sum_sum_type,Fintype.sum_prod_type,
      f,g,evenLabel,hp,alt]
  · rintro (i|i) <;> intros <;> rfl
  · funext p
    simp only [Pi.add_apply,Pi.zero_apply,cycle,L,high]
    split_ifs <;> ring


/-! ## Polynomial identities at the positive offsets

Indices in a sum over `range s` are zero based. Index i refers to score
i + 1 and exponent s + i + 1. -/

def P (s i : ℕ) := (2*s).choose (s+i+1)
def h (s j i : ℕ) := (H_k s j).coeff (s+i+1)
def sg (s i : ℕ) : ℤ := (-1)^(s+i+1)
def c (s i : ℕ) := (2*s-1).choose (s+i+1)
def v (s i : ℕ) := P s i - 2*c s i
def top (s : ℕ) := 2*s-1
def far (s : ℕ) := 2*s-2

private lemma degreeH {j : ℕ} (hj : j ≤ 2*s) : (H_k s j).natDegree = 2*s := by
  rw [H_k, natDegree_mul, natDegree_pow, natDegree_pow, ← C_1, natDegree_X_sub_C,
    natDegree_X_add_C, mul_one, mul_one, Nat.add_sub_of_le hj]
  · exact pow_ne_zero _ (by rw [← C_1]; exact X_sub_C_ne_zero _)
  · exact pow_ne_zero _ (by rw [← C_1]; exact X_add_C_ne_zero _)

private lemma rev_pow (Q : ZP) (k : ℕ) : (Q^k).reverse = Q.reverse ^ k := by
  induction k with
  | zero => simp [reverse,reflect_one]
  | succ k ih => rw [pow_succ,reverse_mul_of_domain,ih,pow_succ]

lemma even_coeff {j k : ℕ} (he : Even j) (hj : j ≤ 2*s) (hk : k ≤ 2*s) :
    (H_k s j).coeff (2*s-k) = (H_k s j).coeff k := by
  have hm : (X - 1 : ZP).reverse = -(X-1) := by
    have d : (X-1 : ZP).natDegree = 1 := by rw [← C_1,natDegree_X_sub_C]
    rw [reverse,d,reflect_sub,reflect_one_X,reflect_one,pow_one,neg_sub]
  have hp : (X+1 : ZP).reverse = X+1 := by
    have d : (X+1 : ZP).natDegree = 1 := by rw [← C_1,natDegree_X_add_C]
    rw [reverse,d,reflect_add,reflect_one_X,reflect_one,pow_one,add_comm]
  have hr : (H_k s j).reverse = H_k s j := by
    rw [H_k,reverse_mul_of_domain,rev_pow,rev_pow,hm,hp,he.neg_pow]
  simpa only [coeff_reverse, degreeH hj, revAt_le hk] using
    congrArg (fun Q : ZP => Q.coeff k) hr

lemma split_center {R : Type} [AddCommMonoid R] (F : ℕ → R) :
    ∑ k ∈ range (2*s+1), F k =
      F s + ∑ i ∈ range s, (F (s+i+1) + F (2*s-(s+i+1))) := by
  rw [show 2*s+1 = s+1+s by omega, sum_range_add, sum_range_succ, sum_add_distrib]
  conv_lhs => lhs; lhs; rw [← sum_range_reflect]
  rw [add_comm _ (F s),add_assoc,add_comm (∑ i ∈ range s, F (s-1-i))]
  congr 1
  apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro i _ <;> congr 1 <;> omega

lemma sum_coeff {j : ℕ} (hj : j ≤ 2*s) :
    ∑ k ∈ range (2*s+1), (H_k s j).coeff k = if j = 0 then (M s : ℤ)^2 else 0 := by
  have h1 := eval_eq_sum_range' (p := H_k s j) (n := 2*s+1) (by rw [degreeH hj]; omega) (1:ℤ)
  simp only [one_pow,mul_one] at h1
  rw [← h1]
  by_cases e : j = 0
  · subst j
    simp [H_k,M,one_add_one_eq_two, mul_comm 2 s,pow_mul]
  · simp [H_k,e,zero_pow e]

lemma sum_even {j : ℕ} (he : Even j) (hj : j ≤ 2*s) :
    (H_k s j).coeff s + 2 * ∑ i ∈ range s, h s j i =
      if j = 0 then (M s : ℤ)^2 else 0 := by
  rw [← sum_coeff hj,split_center,mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [even_coeff he hj (by have := mem_range.mp hi; omega),two_mul,h]

lemma even_hist {j : ℕ} (he : Even j) (hj : j ≤ 2*s) (hj' : 0 < j) :
    ∑ i ∈ range s, (h s j i : ZP) * D s (↑(i+1 : ℕ)) = H_k s j := by
  let F (k : ℕ) := C ((H_k s j).coeff k) * (X^k - X^s)
  have hh : ∑ k ∈ range (2*s+1), F k = H_k s j := by
    simp only [F,mul_sub,sum_sub_distrib,← sum_mul,← map_sum,sum_coeff hj,hj'.ne',
      ↓reduceIte,map_zero,zero_mul,sub_zero]
    exact ((H_k s j).as_sum_range_C_mul_X_pow' (n := 2*s+1)
      (by rw [degreeH hj]; omega)).symm
  rw [split_center,show F s = 0 by simp [F],zero_add] at hh
  rw [← hh]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  unfold F D jump level h
  rw [even_coeff he hj (by omega),show ((s:ℤ) + ↑(i+1 : ℕ)).toNat = s+i+1 by omega,
    show ((s:ℤ) + -↑(i+1 : ℕ)).toNat = 2*s-(s+i+1) by omega]
  simp [mul_add]

lemma zero_coeff (s k : ℕ) : (H_k s 0).coeff k = (2*s).choose k := by
  simp [H_k,add_comm (X : ZP) 1,coeff_one_add_X_pow]

lemma last_coeff {k : ℕ} (hk : k ≤ 2*s) :
    (H_k s (2*s)).coeff k = (-1:ℤ)^k * (2*s).choose k := by
  have he : (-1:ℤ)^(2*s-k) = (-1)^k := by
    apply mul_right_cancel₀ (pow_ne_zero k (by norm_num : (-1:ℤ) ≠ 0))
    rw [← pow_add,Nat.sub_add_cancel hk,← pow_add]
    rw [(show Even (2*s) from even_two_mul s).neg_one_pow,
      (show Even (k+k) from ⟨k,rfl⟩).neg_one_pow]
  rw [H_k,Nat.sub_self,pow_zero,mul_one,sub_eq_add_neg X,← C_1,← C_neg,
    coeff_X_add_C_pow,he]

/- The three-term recurrence, proved by applying the centered Euler
operator to the generating polynomial. -/
set_option maxHeartbeats 1500000 in
lemma stepH {j : ℕ} (hj : j ≤ 2*s) (k : ℕ) :
    2*((k:ℤ)-s)*(H_k s j).coeff k =
    (j:ℤ)*(H_k s (j-1)).coeff k + ((2*s-j:ℕ):ℤ)*(H_k s (j+1)).coeff k := by
  let l := 2*s-j
  have hsum : (2*s : ℕ) = j+l := by unfold l; omega
  have hp : (2:ZP)*X*derivative (H_k s j) - ((2*s : ℕ):ZP)*H_k s j =
      (j:ZP) * H_k s (j-1) + (l:ZP) * H_k s (j+1) := by
    have hm : (j:ZP)*(X-1)^j = (j:ZP)*(X-1)^(j-1)*(X-1) := by
      cases j <;> simp [pow_succ,mul_assoc]
    have hn : (l:ZP)*(X+1)^l = (l:ZP)*(X+1)^(l-1)*(X+1) := by
      cases l <;> simp [pow_succ,mul_assoc]
    have hL : (j:ZP)*H_k s (j-1) = (j:ZP)*(X-1)^(j-1)*(X+1)^(l+1) := by
      by_cases hj0 : j = 0
      · simp [hj0]
      rw [H_k,show 2*s-(j-1) = l+1 by omega,mul_assoc]
    rw [hL, show H_k s (j+1) = (X-1)^(j+1)*(X+1)^(2*s-(j+1)) from rfl, show 2*s-(j+1) = l-1 by omega]
    change 2*X*derivative ((X-1)^j*(X+1)^l) - ((2*s : ℕ):ZP)*((X-1)^j*(X+1)^l) = _
    rw [derivative_mul,derivative_pow,derivative_pow,hsum,Nat.cast_add,pow_succ _ l,pow_succ _ j]
    simp only [derivative_sub,derivative_add, derivative_X,derivative_one,
      sub_zero,add_zero,mul_one,map_natCast]
    linear_combination -(X+1)^l * hm - (X-1)^j * hn
  have ht := congrArg (fun Q : ZP => Q.coeff k) hp
  rw [mul_assoc] at ht
  simp only [coeff_sub,coeff_add,coeff_ofNat_mul,coeff_natCast_mul] at ht
  have he : (X * derivative (H_k s j)).coeff k = (k:ℤ)*(H_k s j).coeff k := by
    cases k <;> simp [coeff_X_mul,coeff_derivative,mul_comm]
  rw [he,Nat.cast_mul,Nat.cast_ofNat] at ht
  change _ = _ + (l:ℤ) * _
  linear_combination ht


lemma offset_step {j : ℕ} (hj : j ≤ 2*s) (i : ℕ) :
    2*((i:ℤ)+1)*h s j i = (j:ℤ)*h s (j-1) i + ((2*s-j:ℕ):ℤ)*h s (j+1) i := by
  have hh := stepH hj (s+i+1)
  rw [show ((s+i+1:ℕ):ℤ) - s = i+1 by omega] at hh
  exact hh

variable {i : ℕ}

lemma inventory_id (hs : 1 ≤ s) (hi : i < s) :
    2*c s i + v s i = P s i ∧ s*v s i = (i+1)*P s i ∧
    v s i + c s i = (2*s-1).choose (s+i) := by
  have h1 := Nat.choose_mul_succ_eq (2*s-1) (s+i+1)
  have h2 := Nat.choose_succ_succ (2*s-1) (s+i)
  simp only [Nat.succ_eq_add_one] at h2
  rw [show 2*s-1+1 = 2*s by omega] at h1 h2
  change c s i * (2*s) = P s i * (2*s-(s+i+1)) at h1
  change P s i = _ + c s i at h2
  have hh : s*(2*c s i) + (i+1)*P s i = s * P s i := by
    have := congrArg (P s i * ·) (show 2*s-(s+i+1)+(i+1) = s by omega)
    rw [mul_add, ← h1] at this
    nlinarith
  have hc : 2*c s i ≤ P s i := le_of_mul_le_mul_left (by omega) hs
  have he : 2*c s i + v s i = P s i := Nat.add_sub_of_le hc
  exact ⟨he,by nlinarith,by omega⟩

lemma high_coeff (hi : i < s) : h s (2*s) i = sg s i * P s i :=
  last_coeff (by omega)

lemma top_coeff (hs : 1 ≤ s) (hi : i < s) : h s (top s) i = sg s i * v s i := by
  have ht := offset_step (s := s) (j := 2*s) le_rfl i
  rw [Nat.sub_self, high_coeff hi] at ht
  push_cast at ht
  have hv := congrArg (Nat.cast (R := ℤ)) (inventory_id hs hi).2.1
  push_cast at hv
  unfold top
  apply mul_left_cancel₀ (show (2:ℤ)*s ≠ 0 by positivity)
  linear_combination -ht - 2*sg s i * hv

lemma sg_eq (s i : ℕ) : (sg s i : ZP) = if Even i then eps s else -eps s := by
  unfold sg eps
  rw [show s+i+1 = s+1+i by omega,pow_add]
  push_cast
  rcases Nat.even_or_odd i with h|h
  · simp [h,h.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr h,h.neg_one_pow]

lemma top_odd (hs : 1 ≤ s) : Odd (top s) := ⟨s-1,by unfold top; omega⟩

def oneSide (s : ℕ) (u : Bool) (V : Bag) :=
  if eps s = 1 then (if u then plusBag V else minusBag V)
  else (if u then minusBag V else plusBag V)

def parityMass (s : ℕ) (u : Bool) (w : ℕ → ℕ) :=
  ∑ i ∈ range s, if decide (Even i) = u then w i else 0

def topV (s : ℕ) := V_o s (top s)

lemma top_inventory (hs : 1 ≤ s) :
    topV s = ∑ i ∈ range s, Multiset.replicate (v s i) (sg s i * ↑(i+1 : ℕ)) := by
  have ho : top s ≤ 2*s := Nat.sub_le _ _
  rw [topV, V_o, split_center, H_odd_center (top_odd hs) ho]
  simp only [Int.toNat_zero,Multiset.replicate_zero,zero_add]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [H_odd_antirecip (top_odd hs) ho (by omega),
    show (H_k s (top s)).coeff (s+i+1) = _ from top_coeff hs hi',
    show ((s+i+1:ℕ):ℤ) - s = ↑(i+1:ℕ) by omega,
    show ((2*s-(s+i+1):ℕ):ℤ) - s = -↑(i+1:ℕ) by omega]
  rcases (show sg s i = 1 ∨ sg s i = -1 from neg_one_pow_eq_or _ _) with h|h <;>
    simp [h]

def stock (s : ℕ) (w : ℕ → ℕ) : Bag :=
  ∑ i ∈ range s, Multiset.replicate (w i) (↑(i+1 : ℕ))

lemma stock_count (s : ℕ) (w : ℕ → ℕ) : (stock s w).card = ∑ i ∈ range s, w i := by
  simp [stock,Multiset.card_sum]

lemma stock_bound (s : ℕ) (w : ℕ → ℕ) : Bounded s (stock s w) := by
  intro t ht
  obtain ⟨i,hi,hu⟩ := Multiset.mem_sum.mp ht
  rw [(Multiset.mem_replicate.mp hu).2,abs_of_nonneg (by positivity)]
  exact_mod_cast mem_range.mp hi

def pulse (s : ℕ) (w : ℕ → ℕ) := test (D s) (stock s w)

lemma pulse_eq (s : ℕ) (w : ℕ → ℕ) :
    pulse s w = ∑ i ∈ range s, (w i : ZP) * D s (↑(i+1 : ℕ)) := by
  simp [pulse,stock,map_sum,nsmul_eq_mul]

def onSide (u : Bool) (w : ℕ → ℕ) (i : ℕ) :=
  if decide (Even i) = u then w i else 0

private lemma plus_one (z : ℤ) : plusBag {z} = if 0 < z then {z} else 0 := by
  change Multiset.filter (0 < ·) {z} = _
  by_cases hz : 0 < z <;> simp [hz]
  omega

private lemma minus_one (z : ℤ) : minusBag {z} = if 0 < z then 0 else {z} := by
  change Multiset.filter (fun t => ¬0 < t) {z} = _
  by_cases hz : 0 < z
  · simp [hz]
  · simp [hz,not_lt.mp hz]

lemma side_inventory (hs : 1 ≤ s) (u : Bool) :
    (oneSide s u (topV s)).card = parityMass s u (v s) ∧
    test (D s) (oneSide s u (topV s)) = pulse s (onSide u (v s)) := by
  let F : Bag →+ Bag := if eps s = 1 then (if u then plusBag else minusBag)
      else (if u then minusBag else plusBag)
  have he (V) : oneSide s u V = F V := by unfold oneSide F; split_ifs <;> rfl
  have hf (i : ℕ) :
      let U := F (Multiset.replicate (v s i) (sg s i * ↑(i+1 : ℕ)))
      U.card = onSide u (v s) i ∧ test (D s) U =
        (onSide u (v s) i : ZP) * D s (↑(i+1 : ℕ)) := by
    have hsg := sg_eq s i
    have hp : (0:ℤ) < (i:ℤ)+1 := by omega
    have hm := hp.not_gt
    dsimp only
    rw [← Multiset.nsmul_singleton,map_nsmul]
    rcases eps_sign s with e|e <;> by_cases hi : Even i <;>
      simp only [hi,e,↓reduceIte,neg_neg] at hsg <;>
      norm_cast at hsg <;> cases u <;>
      simp [F,plus_one,minus_one,hi,e,hsg,onSide,hp,hm, -neg_add_rev,
        show (-1:ZP) ≠ 1 by norm_num, Multiset.nsmul_singleton,nsmul_eq_mul]
  rw [he,top_inventory hs,map_sum,Multiset.card_sum,map_sum,pulse_eq]
  exact ⟨sum_congr rfl fun i _ => (hf i).1,sum_congr rfl fun i _ => (hf i).2⟩


lemma parity_add (w : ℕ → ℕ) :
    parityMass s true w + parityMass s false w = ∑ i ∈ range s, w i := by
  rw [parityMass,parityMass,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases decide (Even i) <;> simp

lemma parity_sub (w : ℕ → ℕ) :
    (parityMass s true w : ℤ) - parityMass s false w =
      ∑ i ∈ range s, (-1:ℤ)^i * w i := by
  unfold parityMass
  rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd i with h|h
  · simp [h,h.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr h,h.neg_one_pow]

lemma P_totals (hs : 1 ≤ s) :
    4 * parityMass s true (P s) = M s ^ 2 ∧
    4 * parityMass s false (P s) + 2*T s = M s ^ 2 := by
  have ha := sum_even (s := s) (j := 0) Even.zero (Nat.zero_le _)
  simp only [h,zero_coeff,↓reduceIte] at ha
  have hb := sum_even (s := s) (even_two_mul s) le_rfl
  have ht : 2*s ≠ 0 := by omega
  rw [last_coeff (by omega)] at hb
  simp only [ht,↓reduceIte] at hb
  have hc : (∑ i ∈ range s, h s (2*s) i) =
      -(-1:ℤ)^s * ((parityMass s true (P s) : ℤ) - parityMass s false (P s)) := by
    rw [parity_sub,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [high_coeff (mem_range.mp hi),sg,pow_succ,pow_add]
    ring
  rw [hc] at hb
  have hd : (T s:ℤ) = 2*((parityMass s true (P s) : ℤ) - parityMass s false (P s)) := by
    unfold T
    rcases neg_one_pow_eq_or ℤ s with e|e <;> rw [e] at hb <;> linarith
  have ha' : T s + 2 * ∑ i ∈ range s, P s i = M s ^ 2 := by exact_mod_cast ha
  rw [← parity_add] at ha'
  omega

lemma mid (hs : 1 ≤ s) : T s = 2*(2*s-1).choose s := by
  have h := Nat.choose_succ_succ (2*s-1) (s-1)
  have he := Nat.choose_symm (show s ≤ 2*s-1 by omega)
  rw [show 2*s-1-s = s-1 by omega] at he
  simp only [Nat.succ_eq_add_one,show 2*s-1+1 = 2*s by omega,
    show s-1+1 = s by omega,he] at h
  unfold T
  omega

def pF (s : ℕ) := parityMass s true (v s)
def pC (s : ℕ) := parityMass s false (v s)

lemma v_totals (hs : 2 ≤ s) :
    2*(pF s+pC s) = T s ∧ pC s ≤ pF s ∧
      2*(2*s-1)*(pF s-pC s) = T s := by
  have hs' : 1 ≤ s := by omega
  have hv (i) (hi : i ∈ range s) :
      (v s i : ℤ) = ((2*s-1).choose (s+i) : ℤ) - (2*s-1).choose (s+(i+1)) := by
    rw [← add_assoc]
    have := (inventory_id hs' (mem_range.mp hi)).2.2
    unfold c at this
    omega
  have ha : 2*(pF s+pC s) = T s := by
    rw [pF,pC,parity_add,mid hs']
    have hh := sum_congr rfl hv
    rw [sum_range_sub' (fun i => ((2*s-1).choose (s+i) : ℤ)),add_zero,
      Nat.choose_eq_zero_of_lt (by omega : 2*s-1 < s+s),Nat.cast_zero,sub_zero,
      ← Nat.cast_sum] at hh
    omega
  let G (i : ℕ) : ℤ := ((2*s-2).choose (s-1+i) : ℤ) - (2*s-2).choose (s+i)
  have hg (i) (hi : i ∈ range s) : (-1:ℤ)^i * v s i =
      (-1:ℤ)^i*G i - (-1:ℤ)^(i+1)*G (i+1) := by
    have hh (k : ℕ) : (2*s-1).choose (s+k) =
        (2*s-2).choose (s-1+k) + (2*s-2).choose (s+k) := by
      simpa only [Nat.succ_eq_add_one,show 2*s-2+1 = 2*s-1 by omega,
        show s-1+k+1 = s+k by omega] using Nat.choose_succ_succ (2*s-2) (s-1+k)
    rw [hv i hi,hh,hh (i+1),pow_succ]
    unfold G
    rw [show s-1+(i+1) = s+i by omega]
    push_cast
    ring
  have he : (pF s:ℤ) - pC s = G 0 := by
    rw [pF,pC,parity_sub,sum_congr rfl hg,sum_range_sub' (fun i => (-1:ℤ)^i*G i)]
    simp [G,Nat.choose_eq_zero_of_lt (by omega : 2*s-2 < s-1+s),
      Nat.choose_eq_zero_of_lt (by omega : 2*s-2 < s+s)]
  have he' : (2*(2*(s:ℤ)-1))*G 0 = T s := by
    have h2 := Nat.choose_succ_right_eq (2*s-2) (s-1)
    rw [show s-1+1 = s by omega,show 2*s-2-(s-1) = s-1 by omega] at h2
    have h4 := Nat.choose_succ_succ (2*s-2) (s-1)
    simp only [Nat.succ_eq_add_one,show 2*s-2+1 = 2*s-1 by omega,
      show s-1+1 = s by omega] at h4
    have h5 := congrArg (Nat.cast (R := ℤ)) h2
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hs',Nat.cast_one] at h5
    rw [mid hs',h4]
    simp only [G,add_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    linear_combination -4*h5
  rw [← he] at he'
  have hl : pC s ≤ pF s := by
    by_contra! hlt
    have := mul_neg_of_pos_of_neg (show (0:ℤ) < 2*(2*(s:ℤ)-1) by omega)
      (show (pF s:ℤ)-pC s < 0 by omega)
    omega
  refine ⟨ha,hl,?_⟩
  apply Nat.cast_injective (R := ℤ)
  push_cast [Nat.cast_sub hl,Nat.cast_sub (show 1 ≤ 2*s by omega)]
  exact he'


variable {i j q t : ℕ}

lemma special_coeff (hs : 4 ≤ s) (hi : i < s) :
    (s:ℤ)*(2*s-1)*h s 2 i = (2*((i:ℤ)+1)^2-s)*P s i ∧
    h s (far s) i = sg s i * h s 2 i := by
  have h0 := offset_step (s := s) (j := 0) (by omega) i
  have h1 := offset_step (s := s) (j := 1) (by omega) i
  have h2 := offset_step (s := s) (j := 2*s-1) (by omega) i
  have h3 := offset_step (s := s) (j := 2*s) le_rfl i
  have hP : h s 0 i = P s i := zero_coeff _ _
  rw [show 2*s-(2*s-1) = 1 by omega,show 2*s-1+1 = 2*s by omega,
    show 2*s-1-1 = far s by unfold far; omega,high_coeff hi] at h2
  rw [high_coeff hi] at h3
  norm_num [hP,Nat.cast_sub (show 1 ≤ 2*s by omega)] at h0 h1 h2 h3
  have h4 : (s:ℤ)*(2*s-1)*h s 2 i = (2*((i:ℤ)+1)^2-s)*P s i := by
    linear_combination - (s:ℤ)*h1 - ((i:ℤ)+1)*h0
  refine ⟨h4,?_⟩
  apply mul_left_cancel₀ (show (s:ℤ)*(2*s-1) ≠ 0 from
    mul_ne_zero (by positivity) (by omega))
  linear_combination -(s:ℤ)*h2 - ((i:ℤ)+1)*h3 - sg s i * h4

lemma special_abs (hs : 4 ≤ s) (hi : i < s) :
    (h s (far s) i).natAbs = (h s 2 i).natAbs ∧
    s*(2*s-1)*(h s 2 i).natAbs = (2*((i:ℤ)+1)^2-s).natAbs * P s i := by
  obtain ⟨h1,h2⟩ := special_coeff hs hi
  refine ⟨by rw [h2]; rcases (show sg s i = 1 ∨ sg s i = -1 from neg_one_pow_eq_or _ _) with t|t <;> simp [t], ?_⟩
  have h3 := congrArg Int.natAbs h1
  simpa [Int.natAbs_mul,show (2*(s:ℤ)-1).natAbs = 2*s-1 by omega] using h3

lemma special_le (hs : 4 ≤ s) (hi : i < s) : (h s 2 i).natAbs ≤ P s i := by
  apply le_of_mul_le_mul_left _ (show 0 < s*(2*s-1) by exact Nat.mul_pos (by omega) (by omega))
  rw [(special_abs hs hi).2]
  apply Nat.mul_le_mul_right
  have h1 : (i:ℤ)+1 ≤ s := by omega
  have h2 : (2*((i:ℤ)+1)^2-s).natAbs ≤ s*(2*s-1) := by
    have hu : 2*((i:ℤ)+1)^2-s ≤ (s:ℤ)*(2*s-1) := by nlinarith
    have hl : -((s:ℤ)*(2*s-1)) ≤ 2*((i:ℤ)+1)^2-s := by nlinarith
    have := abs_le.mpr ⟨hl,hu⟩
    rw [← Int.natCast_natAbs,← Nat.cast_one (R := ℤ),← Nat.cast_ofNat (R := ℤ) (n := 2),
      ← Nat.cast_mul,← Nat.cast_sub (by omega : 1 ≤ 2*s),← Nat.cast_mul] at this
    exact_mod_cast this
  exact h2

private lemma fourth_term (hs : 4 ≤ s) (k : ℕ) :
    (2*((k:ℤ)-s))^4 * (H_k s 0).coeff k =
    (12*(s:ℤ)^2-4*s)*(H_k s 0).coeff k +
    (2*(s:ℤ)*(2*s-1)*(12*(s:ℤ)-8))*(H_k s 2).coeff k +
    (2*(s:ℤ)*(2*s-1)*(2*s-2)*(2*s-3))*(H_k s 4).coeff k := by
  have h0 := stepH (s := s) (j := 0) (by omega) k
  have h1 := stepH (s := s) (j := 1) (by omega) k
  have h2 := stepH (s := s) (j := 2) (by omega) k
  have h3 := stepH (s := s) (j := 3) (by omega) k
  norm_num [Nat.cast_sub (by omega : 1 ≤ 2*s),Nat.cast_sub (by omega : 2 ≤ 2*s),
    Nat.cast_sub (by omega : 3 ≤ 2*s)] at h0 h1 h2 h3
  let y := 2*((k:ℤ)-s)
  let N := 2*(s:ℤ)
  linear_combination (y^3+N*y)*h0 + (N*y^2+N^2+2*N*(N-1))*h1 +
    N*(N-1)*y*h2 + N*(N-1)*(N-2)*h3

theorem fourth_moment (hs : 4 ≤ s) :
    32 * (∑ i ∈ range s, (i+1)^4*P s i) = (12*s^2-4*s)*(M s)^2 := by
  have hh := sum_congr (s₁ := range (2*s+1)) rfl (fun k _ => fourth_term hs k)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_coeff (j := 0) (by omega),sum_coeff (j := 2) (by omega),sum_coeff (j := 4) (by omega),
    split_center] at hh
  have he (i) (hi : i ∈ range s) :
      (2*(((s+i+1:ℕ):ℤ)-s))^4 * (H_k s 0).coeff (s+i+1) +
      (2*(((2*s-(s+i+1):ℕ):ℤ)-s))^4 * (H_k s 0).coeff (2*s-(s+i+1)) =
      32 * (((i:ℤ)+1)^4 * P s i) := by
    have := mem_range.mp hi
    rw [even_coeff Even.zero (by omega) (by omega),
      show ((2*s-(s+i+1):ℕ):ℤ)-s = -((i:ℤ)+1) by omega,zero_coeff,P]
    push_cast
    ring
  rw [sum_congr rfl he,← mul_sum] at hh
  norm_num at hh
  apply Nat.cast_injective (R := ℤ)
  push_cast [Nat.cast_sub (show 4*s ≤ 12*s^2 by nlinarith)]
  exact hh

def near (s i : ℕ) : Prop := 8*(i+1) ≤ s
instance (s i : ℕ) : Decidable (near s i) := Nat.decLe _ _

def special (s j : ℕ) : Prop := j = 2 ∨ j = far s
instance (s j : ℕ) : Decidable (special s j) := by unfold special; infer_instance

def headH (s j i : ℕ) := if special s j ∧ near s i then h s j i else 0
def restH (s j i : ℕ) := h s j i - headH s j i
def normH (s : ℕ) (u : ℕ → ℤ) := ∑ i ∈ range s, (u i).natAbs

lemma tail_mass (hs : 4 ≤ s) (hj : special s j) :
    s^2 * normH s (restH s j) ≤ 1536 * (M s)^2 := by
  have ht (i) (hi : i ∈ range s) : s^4 * (restH s j i).natAbs ≤ 4096*((i+1)^4*P s i) := by
    have hi' := mem_range.mp hi
    by_cases hn : near s i
    · simp [restH,headH,hj,hn]
    have h1 : s^4 ≤ (8*(i+1))^4 := Nat.pow_le_pow_left (by unfold near at hn; omega) _
    have h2 : (restH s j i).natAbs ≤ P s i := by
      simp only [restH,headH,hn,and_false,↓reduceIte,sub_zero]
      rcases hj with rfl|rfl
      · exact special_le hs hi'
      · rw [(special_abs hs hi').1]; exact special_le hs hi'
    exact (Nat.mul_le_mul h1 h2).trans (le_of_eq (by ring))
  have hu := sum_le_sum ht
  rw [← mul_sum,← mul_sum,show (4096:ℕ) = 128*32 by decide,mul_assoc,fourth_moment hs] at hu
  apply le_of_mul_le_mul_left _ (show 0 < s^2 by positivity)
  unfold normH
  linarith only [hu,Nat.mul_le_mul_right ((M s)^2) (Nat.sub_le (12*s^2) (4*s))]


lemma norm_even (he : Even j) (h3 : 3 ≤ j) (hj : j ≤ 2*s) :
    normH s (h s j) ≤ p_o s j := by
  have ht := twice_p_o h3 hj
  rw [split_center] at ht
  have hh (i) (hi : i ∈ range s) :
      |(H_k s j).coeff (s+i+1)| + |(H_k s j).coeff (2*s-(s+i+1))| =
        2*((h s j i).natAbs:ℤ) := by
    rw [even_coeff he hj (by have := mem_range.mp hi; omega),h,Int.natCast_natAbs,two_mul]
  rw [sum_congr rfl hh, ← mul_sum, ← Nat.cast_sum] at ht
  have := abs_nonneg ((H_k s j).coeff s)
  unfold normH
  omega

lemma kraw_nat (h3 : 3 ≤ j) (hj : j ≤ 2*s) :
    (2*p_o s j)^2*(2*s).choose j ≤ ((M s)^2)^2 := by
  have hh := krawtchouk_l1_bound h3 hj
  rw [show (4:ℝ)^s = ((2:ℝ)^s)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num] at hh
  unfold M
  exact_mod_cast hh

lemma head_bound (hs : 1024 ≤ s) (hj : special s j) :
    14*s*normH s (headH s j) ≤ 5*(M s)^2 := by
  have hf : 3 ≤ far s := by unfold far; omega
  have he : Even (far s) := ⟨s-1,by unfold far; omega⟩
  have hl : far s ≤ 2*s := Nat.sub_le _ _
  have hn : normH s (headH s j) ≤ p_o s (far s) := by
    apply le_trans _ (norm_even he hf hl)
    refine sum_le_sum fun i hi => ?_
    unfold headH
    split
    · rcases hj with rfl|rfl
      · exact (special_abs (by omega) (mem_range.mp hi)).1.ge
      · exact le_rfl
    · simp
  have hu := kraw_nat hf hl
  have hc : (2*s).choose (far s) = s*(2*s-1) := by
    rw [far,Nat.choose_symm (by omega),Nat.choose_two_right,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
  rw [hc] at hu
  have h1 : (14*s)^2 ≤ 100 * (s*(2*s-1)) := by
    have hh : s*(2*s-1)+s = 2*s^2 := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,show 2*s-1+1 = 2*s by omega]; ring
    nlinarith
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  apply (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hn 2)).trans
  linarith only [hu]

lemma near_supply (hs : 1024 ≤ s) (hi : i < s) (hn : near s i) :
    8*(h s 2 i).natAbs ≤ c s i := by
  have hspecial := (special_abs (show 4 ≤ s by omega) hi).2
  obtain ⟨ha,hb,_⟩ := inventory_id (by omega) hi
  unfold near at hn
  have hh : 32 * (2*((i:ℤ)+1)^2-s).natAbs ≤ s^2 := by
    have hu : 64*((i:ℤ)+1)^2 ≤ (s:ℤ)^2 := by
      exact_mod_cast (show 64*(i+1)^2 ≤ s^2 by nlinarith)
    have hl : 32*(s:ℤ) ≤ (s:ℤ)^2 := by exact_mod_cast (show 32*s ≤ s^2 by nlinarith)
    rw [← Int.ofNat_le, Nat.cast_mul,Int.natCast_natAbs,Nat.cast_ofNat,Nat.cast_pow]
    rcases le_total (0:ℤ) (2*((i:ℤ)+1)^2-s) with t|t
    · rw [abs_of_nonneg t]; linarith
    · rw [abs_of_nonpos t]; nlinarith
  have hp : 8*v s i ≤ P s i := by
    apply le_of_mul_le_mul_left _ (show 0 < s by omega)
    linarith only [hb,Nat.mul_le_mul_right (P s i) hn]
  have hw : 32*(h s 2 i).natAbs ≤ P s i := by
    apply le_of_mul_le_mul_left _ (show 0 < s^2 by positivity)
    have hh' : s^2 ≤ s*(2*s-1) := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
    linarith only [hspecial,Nat.mul_le_mul_right (P s i) hh,
      Nat.mul_le_mul_right (h s 2 i).natAbs hh']
  omega

lemma first_supply (hs : 1024 ≤ s) : T s ≤ 4*c s 0 := by
  obtain ⟨_,hv,hw⟩ := inventory_id (s := s) (i := 0) (by omega) (by omega)
  rw [add_zero] at hw
  have := mid (s := s) (by omega)
  have := (inventory_id (s := s) (i := 0) (by omega) (by omega)).1
  nlinarith


/-! ## The least even length and the six reserved groups -/

def fits (s d : ℕ) : Prop := M s ^ 2 + 4*d ≤ (2*d)^2 + T s + 2*a s
instance (s d : ℕ) : Decidable (fits s d) := by unfold fits; infer_instance

private lemma some_fit (s : ℕ) : ∃ d, fits s d := by
  refine ⟨M s+1,?_⟩
  unfold fits
  nlinarith

def d (s : ℕ) := Nat.find (some_fit s)
def L (s : ℕ) := 2*d s

lemma least_even (s : ℕ) : fits s (d s) ∧ ∀ k, fits s k → d s ≤ k :=
  ⟨Nat.find_spec (some_fit s),fun _ h => Nat.find_min' (some_fit s) h⟩

def up (w d : ℕ) := (w+d-1)/d
def width (s j : ℕ) := up (2*normH s (headH s j)) (d s)
def w0 (s : ℕ) := up (2*a4 s) (d s)
def cuts (s : ℕ) := 2*(w0 s + width s 2 + width s (far s))
def n (s : ℕ) := d s - cuts s
def N (s : ℕ) := 2*n s
def r (s : ℕ) := 1 + pF s / (N s-3*s)

lemma up_spec {d : ℕ} (hd : 0 < d) (w : ℕ) : w ≤ up w d * d ∧ up w d * d ≤ w+d := by
  have := Nat.mod_add_div (w+d-1) d
  have := Nat.mod_lt (w+d-1) hd
  unfold up
  rw [mul_comm _ d]
  omega

lemma exponential (hs : 1024 ≤ s) : 1024*s^3 ≤ M s := by
  have h : 32 ≤ s := by omega
  clear hs
  unfold M
  induction s,h using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have h1 := Nat.mul_le_mul_right (k^2) hk
    have h2 := Nat.mul_le_mul_right k hk
    linarith

lemma margins (hs : 1024 ≤ s) :
    1024*s ≤ M s ∧ 16*(M s)^2 ≤ s*T s ∧ 32*T s ≤ (M s)^2 ∧
    s*T s ^ 2 ≤ ((M s)^2)^2 := by
  have h1 : 1024*s ≤ M s := by
    exact (Nat.mul_le_mul_left 1024 (Nat.le_self_pow (by decide : 3 ≠ 0) _)).trans (exponential hs)
  have hl : ((M s)^2)^2 ≤ 4*s*T s ^ 2 :=
    SharpLowerBound.central_binom_sq_lower (by omega)
  have hu : s*T s ^ 2 ≤ ((M s)^2)^2 := by
    have hm : 0 < (M s : ℝ) := by exact_mod_cast M_pos s
    have hh := (central_bounds s).1
    unfold x at hh
    field_simp at hh
    have ht : (s:ℝ)*(T s:ℝ)^2 ≤ ((M s:ℝ)^2)^2 := by
      linarith only [hh,mul_le_mul_of_nonneg_right two_le_pi
        (show 0 ≤ (s:ℝ)*(T s:ℝ)^2 by positivity),show 0 ≤ (s:ℝ)*(T s:ℝ)^2 by positivity]
    exact_mod_cast ht
  refine ⟨h1,?_,?_,hu⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    linarith only [hl,Nat.mul_le_mul_right (s*T s^2) hs]
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    linarith only [hu,Nat.mul_le_mul_right (T s^2) hs]

lemma rho_round (s : ℕ) : 4*M s*rho s ≤ T s ∧ T s ≤ 4*M s*rho s+32*M s := by
  rw [(budget_id s).1]
  have h := Nat.mod_add_div (T s) (32*M s)
  have h' := Nat.mod_lt (T s) (show 0 < 32*M s by have := M_pos s; positivity)
  constructor <;> linarith [Nat.zero_le (T s % (32*M s))]

lemma twice_a (s : ℕ) : 2*a s + 2*rho s = 3*rho s ^ 2 := by
  rw [(budget_id s).2.2,(budget_id s).2.1]
  have h : 2 ∣ rho s*(rho s-2) := dvd_mul_of_dvd_left (by unfold rho; simp) _
  have hh := Nat.mul_div_cancel' h
  by_cases e : rho s = 0
  · simp [e]
  have hl : 2 ≤ rho s := by unfold rho at *; omega
  have he : rho s*(rho s-2)+2*rho s = rho s^2 := by
    rw [mul_comm 2 (rho s),← mul_add,Nat.sub_add_cancel hl,sq]
  linarith

lemma a_small (hs : 1024 ≤ s) : 32*s*a s ≤ 3*(M s)^2 ∧ 128*a s ≤ T s := by
  obtain ⟨_,hl,_,hu⟩ := margins hs
  have h1 := Nat.pow_le_pow_left (rho_round s).1 2
  have h2 := twice_a s
  have ha : 32*s*a s ≤ 3*(M s)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (M s)^2 by have := M_pos s; positivity)
    linarith only [Nat.mul_le_mul_left s h1,hu,
      congrArg (s*(M s)^2 * ·) h2, Nat.zero_le (s*(M s)^2*rho s)]
  exact ⟨ha,le_of_mul_le_mul_left (by linarith only [ha,hl,Nat.zero_le (M s^2)]) (show 0 < s by omega)⟩

lemma length_bounds (hs : 1024 ≤ s) :
    49*M s ≤ 100*d s ∧ L s ≤ M s ∧
      (M s)^2 ≤ L s ^ 2 + T s + 2*a s ∧
      L s ^ 2 + T s + 2*a s ≤ (M s)^2 + 6*M s := by
  obtain ⟨h1,h2,h3,_⟩ := margins hs
  obtain ⟨ha,hb⟩ := a_small hs
  have hm := M_pos s
  have ⟨hfit,hmin⟩ := least_even s
  unfold fits at hfit
  have hd : 49*M s ≤ 100*d s := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    linarith only [hfit,h3,hb,Nat.zero_le (d s),Nat.zero_le (M s^2)]
  have heven : 2*(M s / 2) = M s := Nat.mul_div_cancel'
    (dvd_pow_self _ (by omega : s ≠ 0))
  have ht : 2*M s ≤ T s := by
    apply le_of_mul_le_mul_left _ (show 0 < s by omega)
    linarith only [Nat.mul_le_mul_right (M s) h1,h2,Nat.zero_le (s*M s)]
  have hu : 2*d s ≤ M s := by
    have := hmin (M s/2) (by unfold fits; rw [heven]; omega)
    omega
  have hd' : d s-1 < d s := by omega
  have hn := Nat.find_min (some_fit s) (show d s-1 < d s from hd')
  unfold fits at hn
  have hp : d s-1+1 = d s := by omega
  refine ⟨hd,hu,by unfold L; omega,?_⟩
  unfold L
  nlinarith only [hn,hu,hp,Nat.zero_le (d s)]

lemma width_bound (hs : 1024 ≤ s) (hj : special s j) : 2*s*width s j ≤ 3*M s := by
  obtain ⟨hd,hu,_⟩ := length_bounds hs
  have hm := M_pos s
  have hd' : 0 < d s := by omega
  have hw := (up_spec hd' (2*normH s (headH s j))).2
  have h1 := (margins hs).1
  unfold L at hu
  unfold width
  apply le_of_mul_le_mul_left _ hm
  linarith only [head_bound hs hj,Nat.mul_le_mul_left s hw,
    Nat.mul_le_mul_right (s*up (2*normH s (headH s j)) (d s)) hd,
    Nat.mul_le_mul_left s hu,Nat.mul_le_mul_right (M s) h1,Nat.zero_le (M s^2)]

lemma normal_bounds (hs : 1024 ≤ s) :
    n s + cuts s = d s ∧ s*cuts s ≤ 7*M s ∧ M s ≤ 8*(n s-3*s) ∧
    N s ≤ M s ∧ rho s ≤ r s := by
  have ⟨hd,hu,_⟩ := length_bounds hs
  have hm := M_pos s
  have h1 := (margins hs).1
  have hd' : 0 < d s := by omega
  have hw := (up_spec hd' (2*a4 s)).2
  have ha := (a_small hs).1
  unfold a at ha
  unfold L at hu
  have hw0 : 2*s*w0 s ≤ M s := by
    unfold w0
    apply le_of_mul_le_mul_left _ hm
    linarith only [ha,Nat.mul_le_mul_left s hw,
      Nat.mul_le_mul_right (s*up (2*a4 s) (d s)) hd,Nat.mul_le_mul_left s hu,
      Nat.mul_le_mul_right (M s) h1,Nat.zero_le (M s^2)]
  have hc : s*cuts s ≤ 7*M s := by
    unfold cuts
    linarith only [hw0,width_bound hs (j := 2) (.inl rfl),
      width_bound hs (j := far s) (.inr rfl)]
  have ht := Nat.mul_le_mul_right (cuts s) hs
  have he : n s + cuts s = d s := by unfold n; omega
  have hn : M s ≤ 8*(n s-3*s) := by omega
  have hl : N s ≤ M s := by unfold N; omega
  refine ⟨he,hc,hn,hl,?_⟩
  have h2 := divide_room (pF s) (show 0 < N s-3*s by unfold N; omega)
  change pF s ≤ r s * (N s-3*s) at h2
  have ⟨h3,h4,_⟩ := v_totals (s := s) (by omega)
  apply le_of_mul_le_mul_left _ hm
  linarith only [(rho_round s).1,h2,h3,h4,
    Nat.mul_le_mul_left (r s) (show N s-3*s ≤ M s by omega)]


def cut (s i : ℕ) := if i = 0 then a4 s else 0
def rebudget (s i : ℕ) := c s i - cut s i
def demand (s j i : ℕ) := 2*(headH s j i).natAbs
def reserved (s i : ℕ) := demand s 2 i + demand s (far s) i + 2*cut s i
def free (s i : ℕ) := rebudget s i - reserved s i

lemma score_supply (hs : 1024 ≤ s) (hi : i < s) :
    cut s i + reserved s i ≤ c s i := by
  have ha := (a_small hs).2
  unfold a at ha
  have hc : 6*cut s i ≤ c s i := by
    unfold cut
    split
    · subst i; have := first_supply hs; omega
    · simp
  unfold reserved demand headH
  have hj : special s 2 := .inl rfl
  have hk : special s (far s) := .inr rfl
  by_cases hn : near s i
  · simp only [hj,hk,hn,and_self,↓reduceIte,(special_abs (by omega) hi).1]
    have := near_supply hs hi hn
    omega
  · simp [hn]; omega

lemma supply_eq (hs : 1024 ≤ s) (hi : i < s) :
    rebudget s i + cut s i = c s i ∧ free s i + reserved s i = rebudget s i := by
  have := score_supply hs hi
  unfold free rebudget
  omega

lemma cut_sum (hs : 1 ≤ s) : (∑ i ∈ range s, cut s i) = a4 s := by
  simp [cut,show 0 < s by omega]

lemma parity_budget (hs : 1024 ≤ s) (u : Bool) :
    2*(parityMass s u (rebudget s) + (if u then a4 s else 0)) +
      parityMass s u (v s) = parityMass s u (P s) := by
  have hh : (if u then a4 s else 0) = parityMass s u (cut s) := by
    rw [parityMass,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · cases u <;> simp [cut]
    · intro i _ hi; simp [cut,hi]
  rw [hh]
  simp only [parityMass,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  split
  · have := (supply_eq hs (mem_range.mp hi)).1
    have := (inventory_id (by omega : 1 ≤ s) (mem_range.mp hi)).1
    omega
  · simp

lemma choose_slots (k : ℕ) : 2*k.choose 2 + k = k^2 := by
  rw [Nat.choose_two_right]
  have h : 2 ∣ k*(k-1) := by
    rcases Nat.even_or_odd k with t | ⟨a,ha⟩
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp t) _
    · exact dvd_mul_of_dvd_right (by rw [ha]; simp) _
  rw [Nat.mul_div_cancel' h]
  cases k <;> simp
  ring

/- Slot counts are in units of four undirected edges. Only class C
loses internal slots. Every F pair remains available for crossings. -/
set_option maxHeartbeats 1500000 in
theorem capacity_1024 (hs : 1024 ≤ s) :
    parityMass s true (rebudget s) ≤ (d s).choose 2 ∧
    parityMass s false (rebudget s) ≤ (n s).choose 2 ∧
    (∑ i ∈ range s, free s i) ≤ n s*d s := by
  obtain ⟨hp,hq⟩ := P_totals (s := s) (by omega)
  obtain ⟨hv,hle,hD⟩ := v_totals (s := s) (by omega)
  have hF := parity_budget hs true
  have hC := parity_budget hs false
  change 2*(parityMass s true (rebudget s)+a4 s)+pF s = _ at hF
  change 2*(parityMass s false (rebudget s)+0)+pC s = _ at hC
  have hfit := (least_even s).1
  unfold fits a at hfit
  have hd := choose_slots (d s)
  have hn := choose_slots (n s)
  obtain ⟨he,hc,_,_,_⟩ := normal_bounds hs
  have hl := (length_bounds hs).2.1
  unfold L at hl
  have hloss : 16*M s*cuts s ≤ 7*T s := by
    apply le_of_mul_le_mul_left _ (show 0 < s by omega)
    linarith only [Nat.mul_le_mul_left (M s) hc,(margins hs).2.1]
  have hc1 : 16*(d s^2) ≤ 16*(n s^2)+7*T s := by
    have hl' : n s + d s ≤ M s := by omega
    nlinarith only [Nat.mul_le_mul_right (cuts s) hl',hloss,
      congrArg ((n s+d s)*·) he,Nat.zero_le (T s)]
  have hc2 : 32*d s^2 ≤ 32*n s*d s+7*T s := by
    linarith only [Nat.mul_le_mul_right (cuts s) hl,hloss,congrArg (d s*·) he]
  have ha := (a_small hs).2
  unfold a at ha
  have hdiff : 64*(pF s-pC s) ≤ T s :=
    (Nat.mul_le_mul_right (pF s-pC s) (by omega : 64 ≤ 2*(2*s-1))).trans hD.le
  have hsub := Nat.sub_add_cancel hle
  have hpos := Nat.zero_le (pF s-pC s)
  have hf : (∑ i ∈ range s, free s i) ≤ ∑ i ∈ range s, rebudget s i :=
    sum_le_sum fun i _ => Nat.sub_le _ _
  rw [← parity_add (rebudget s)] at hf
  refine ⟨?_,?_,?_⟩
  · linarith only [hv,hle,hp,hF,hfit,hd]
  · linarith only [hv,hq,hC,hfit,hn,ha,hsub,hdiff,hc1,
      Nat.zero_le (T s),show n s ≤ d s by omega]
  · linarith only [hv,hp,hq,hF,hC,hfit,ha,hc2,hf,Nat.zero_le (d s),Nat.zero_le (T s)]


variable {i j q t : ℕ}

def wave (s : ℕ) (u : ℕ → ℤ) := ∑ i ∈ range s, (u i : ZP) * D s (↑(i+1:ℕ))
def pos (u : ℕ → ℤ) (i : ℕ) := (u i).toNat
def neg (u : ℕ → ℤ) (i : ℕ) := (-u i).toNat

lemma wave_parts (s : ℕ) (u : ℕ → ℤ) :
    pulse s (pos u) - pulse s (neg u) = wave s u := by
  rw [pulse_eq,pulse_eq,wave,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : (pos u i : ℤ) - neg u i = u i := by unfold pos neg; omega
  rw [← sub_mul]
  congr 1
  exact_mod_cast h

lemma wave_eq (he : Even j) (hj : j ≤ 2*s) (hp : 0 < j) :
    wave s (headH s j) + wave s (restH s j) = H_k s j := by
  rw [wave,wave,← sum_add_distrib,← even_hist he hj hp]
  exact sum_congr rfl fun _ _ => by simp [restH,sub_mul]

lemma pulse_split {u w b : ℕ → ℕ} (he : ∀ i < s, u i + w i = b i) :
    pulse s u + pulse s w = pulse s b := by
  rw [pulse_eq,pulse_eq,pulse_eq,← sum_add_distrib]
  exact sum_congr rfl fun i hi => by rw [← he i (mem_range.mp hi),Nat.cast_add (u i) (w i),add_mul]

lemma mass_split (s : ℕ) (u : ℕ → ℤ) :
    (stock s (pos u)).card + (stock s (neg u)).card = normH s u := by
  rw [stock_count,stock_count,← sum_add_distrib,normH]
  exact sum_congr rfl fun i _ => by unfold pos neg; omega

def twice (u : ℕ → ℕ) (i : ℕ) := 2*u i

lemma twice_count (s : ℕ) (u : ℕ → ℕ) :
    (stock s (twice u)).card = 2*(stock s u).card := by
  simp only [stock_count,twice,mul_sum]

lemma pulse_twice (s : ℕ) (u : ℕ → ℕ) : pulse s (twice u) = 2*pulse s u := by
  simp only [pulse_eq,twice,Nat.cast_mul,Nat.cast_ofNat,mul_sum,mul_assoc]

lemma pulse_cut (hs : 1 ≤ s) : pulse s (cut s) = (a4 s:ZP)*D s 1 := by
  rw [pulse_eq,sum_eq_single_of_mem 0 (mem_range.mpr hs)]
  · simp [cut]
  · intro i _ hi; simp [cut,hi]

/-- Each component is confined to its own subset of C. Its total label
sum is zero in low mode, even when both partners receive the same label. -/
def Reservation (s w : ℕ) (V : ZP) (H : Sig) :=
  ∃ (A : Type) (_ : Fintype A) (f : Lab A),
    Fintype.card A = 4*w ∧ Stable f ∧ (∀ i p, f i p = 1 ∨ f i p = -1) ∧
    (∀ p, ∑ i, f i p = -(4*(w:ZP)*high s p (eps s))) ∧
    Rect s f (normal s (d s) (eps s))
      (fun p => if p.e = 2*s then -4*p.B*V else p.D * H p)

lemma Reservation.add {U V : ZP} (hu : Reservation s q U H) (hv : Reservation s t V I) :
    Reservation s (q+t) (U+V) (H+I) := by
  obtain ⟨A,ia,f,hc,hs,h1,h2,h3⟩ := hu
  obtain ⟨B,ib,g,kc,ks,k1,k2,k3⟩ := hv
  refine ⟨A ⊕ B,inferInstance,Sum.elim f g,by rw [Fintype.card_sum,hc,kc]; ring,
    hs.add ks,?_,?_,(h3.add k3).congr ?_⟩
  · rintro (i|i)
    exact h1 i
    exact k1 i
  · intro p
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,h2,k2,Nat.cast_add]
    ring
  · intro p
    simp only [Pi.add_apply]
    split <;> ring

def reservedLab (s w : ℕ) (δ : ZP) (on : ℕ → Bool) : Lab (Col w) :=
  fun i p => if p.e = 2*s then -eps s else if on p.e then δ else alt i.2

private lemma res_sign (s w : ℕ) {δ : ZP} (hd : δ = 1 ∨ δ = -1) (on : ℕ → Bool)
    (i : Col w) (p : Profile) :
    reservedLab s w δ on i p = 1 ∨ reservedLab s w δ on i p = -1 := by
  unfold reservedLab
  split
  · rcases eps_sign s with e|e <;> simp [e]
  split
  · exact hd
  cases i.2 <;> simp [alt]

set_option maxHeartbeats 1500000 in
lemma reserve_pair {w : ℕ} (δ : ZP) (hd : δ = 1 ∨ δ = -1) (on : ℕ → Bool)
    (u v : ℕ → ℕ) (hu : (stock s u).card ≤ w*d s) (hv : (stock s v).card ≤ w*d s) :
    Reservation s w (pulse s u + pulse s v)
      (fun p => if on p.e then 2*δ*(pulse s u - pulse s v) else 0) := by
  let f := reservedLab s w δ on
  let g := reservedLab s w (-δ) on
  let Z (z : ZP) (p : Profile) := if p.e = 2*s then -(2*eps s) else if on p.e then 2*z else 0
  have hh (z : ZP) (i p) : labelSum (reservedLab s w z on) i p = Z z p := by
    simp only [labelSum,reservedLab,Z,alt,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> ring
  have hu' := cycles_between (H := Z δ) (I := fun p => 2*high s p (eps s))
    (hh δ) (normal_sum s (d s) (eps s)) _ (stock_bound s u) (by simpa using hu)
  have hv' := cycles_between (H := Z (-δ)) (I := fun p => 2*high s p (eps s))
    (hh (-δ)) (normal_sum s (d s) (eps s)) _ (stock_bound s v) (by simpa using hv)
  refine ⟨Col w ⊕ Col w,inferInstance,Sum.elim f g,by simp [Col,Pair]; ring,
    ?_,?_,?_,(hu'.add hv').congr ?_⟩
  · rintro (i|i) <;> intros <;> rfl
  · rintro (i|i) p
    · exact res_sign s w hd on i p
    exact res_sign s w (δ := -δ) (by rcases hd with e|e <;> simp [e]) on i p
  · intro p
    have hu'' (z : ZP) : (∑ i, reservedLab s w z on i p) = (w:ZP)*Z z p := by
      rw [Fintype.sum_prod_type]
      have ht (i : Fin w) : ∑ b, reservedLab s w z on (i,b) p = Z z p := by
        rw [Fintype.sum_bool,add_comm]
        exact hh z i p
      simp only [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,f,g,hu'',Z,high]
    split_ifs <;> ring
  · intro p
    simp only [Pi.add_apply,cycle,Z,high,pulse]
    rcases eps_sign s with e|e <;> rw [e] <;> split_ifs <;> ring

def reward (s j : ℕ) (p : Profile) :=
  if p.e = j then 4*wave s (headH s j) else 0

lemma special_reserve (hs : 1024 ≤ s) (j : ℕ) :
    Reservation s (width s j) (pulse s (demand s j)) (reward s j) := by
  have hd : 0 < d s := by have := (length_bounds hs).1; have := M_pos s; omega
  let u := headH s j
  have ht := (up_spec hd (2*normH s u)).1
  change 2*normH s u ≤ width s j * d s at ht
  have hc := mass_split s u
  have hr := reserve_pair (s := s) (w := width s j) 1 (.inl rfl) (fun e => decide (e = j))
    (twice (pos u)) (twice (neg u)) (by rw [twice_count]; omega) (by rw [twice_count]; omega)
  rw [pulse_split (b := demand s j) (by
    intro i _
    unfold demand twice pos neg u
    omega)] at hr
  have he : (fun p : Profile => if decide (p.e = j) then
      2*(1:ZP)*(pulse s (twice (pos u))-pulse s (twice (neg u))) else 0) =
      reward s j := by
    funext p
    simp only [reward,decide_eq_true_eq,pulse_twice,← mul_sub,wave_parts,u]
    split <;> ring
  exact he ▸ hr

lemma low_reserve (hs : 1024 ≤ s) :
    Reservation s (w0 s) (pulse s (twice (cut s))) (fun _ => -eps s*a s*D s 1) := by
  have hd : 0 < d s := by have := (length_bounds hs).1; have := M_pos s; omega
  have h0 : pulse s (fun _ => 0) = 0 := by simp [pulse_eq]
  have hr := reserve_pair (s := s) (w := w0 s) (-eps s)
    (by rcases eps_sign s with e|e <;> simp [e]) (fun _ => true) (twice (cut s))
    (fun _ => 0) (by
      rw [twice_count,stock_count,cut_sum (by omega)]
      exact (up_spec hd _).1) (by simp [stock_count])
  rw [h0,add_zero] at hr
  convert hr using 1
  funext p
  simp only [pulse_twice,pulse_cut (by omega : 1 ≤ s),↓reduceIte,a,Nat.cast_mul,Nat.cast_ofNat]
  ring

def resSignal (s : ℕ) (p : Profile) :=
  reward s 2 p + reward s (far s) p - eps s * a s * D s 1

lemma all_reservations (hs : 1024 ≤ s) :
    Reservation s (w0 s + width s 2 + width s (far s))
      (pulse s (reserved s)) (resSignal s) := by
  have h := ((low_reserve hs).add (special_reserve hs 2)).add (special_reserve hs (far s))
  have he : pulse s (reserved s) =
      pulse s (twice (cut s)) + pulse s (demand s 2) + pulse s (demand s (far s)) := by
    simp only [pulse_eq,← sum_add_distrib,reserved,twice,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  convert h using 1
  funext p
  simp only [resSignal,Pi.add_apply]
  ring


def internal (s : ℕ) (u : Bool) := pulse s (onSide u (rebudget s))

def coreSignal (s : ℕ) (p : Profile) :=
  if p.e = 2*s then 4*p.D*eps s*(internal s true - internal s false)
  else p.D * resSignal s p

lemma cross_total (hs : 1024 ≤ s) :
    pulse s (free s) + pulse s (reserved s) = internal s true + internal s false := by
  rw [pulse_split (b := rebudget s) (fun _ hi => (supply_eq hs hi).2)]
  symm
  apply pulse_split
  intro i _
  unfold onSide
  cases decide (Even i) <;> simp

lemma normal_total (s n : ℕ) (z : ZP) (p : Profile) :
    ∑ i, normal s n z i p = (2:ZP)*n*high s p z := by
  have hh (i : Fin n) : ∑ b, normal s n z (i,b) p = 2*high s p z := by
    rw [Fintype.sum_bool,add_comm]
    exact normal_sum _ _ _ _ _
  rw [Fintype.sum_prod_type]
  simp only [hh,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
  ring

lemma normal_sign (s n : ℕ) {z : ZP} (hz : z = 1 ∨ z = -1) (i p) :
    normal s n z i p = 1 ∨ normal s n z i p = -1 := by
  unfold normal
  split
  · exact hz
  cases i.2 <;> simp [alt]

/- Supply the normal columns in positive, negative order. -/
omit [Fintype A] in
private lemma embed_normal {n d : ℕ} (hn : n ≤ d) (k : Lab A) (s : ℕ) :
    ∃ e : Both n ↪ (Col n ⊕ A) ⊕ Col d, ∀ i,
      Sum.elim (Sum.elim (normal s n (-eps s)) k) (normal s d (eps s)) (e i) =
        normals s n 1 i := by
  let e : Col n ↪ Col d := ⟨fun i => (Fin.castLE hn i.1,i.2), by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    simpa [Fin.ext_iff] using h⟩
  rcases eps_sign s with he|he
  · refine ⟨⟨Sum.elim (fun i => Sum.inr (e i)) (fun i => Sum.inl (Sum.inl i)),?_⟩,?_⟩
    · rintro (i|i) (j|j) <;> simp
    · rintro (i|i) <;> rw [he] <;> rfl
  · refine ⟨⟨Sum.elim (fun i => Sum.inl (Sum.inl i)) (fun i => Sum.inr (e i)),?_⟩,?_⟩
    · rintro (i|i) (j|j) <;> simp
    · rintro (i|i) <;> rw [he,neg_neg] <;> rfl

set_option maxHeartbeats 2400000 in
theorem core (hs : 1024 ≤ s) :
    ∃ (A : Type) (_ : Fintype A) (f : Lab A) (e : Both (n s) ↪ A),
      Fintype.card A = 2*L s ∧ BalancedLab f ∧ Stable f ∧ Sq s f (coreSignal s) ∧
        ∀ i, f (e i) = normals s (n s) 1 i := by
  obtain ⟨A,ia,k,hc,hk,h1,h2,h3⟩ := all_reservations hs
  obtain ⟨hf,hu,hx⟩ := capacity_1024 hs
  have he := (normal_bounds hs).1
  let C := normal s (n s) (-eps s)
  let F := normal s (d s) (eps s)
  let V := fun u => stock s (onSide u (rebudget s))
  have hC := cycles_inside (H := fun p => 2*high s p (-eps s)) (normal_sum s (n s) (-eps s))
    (V false) (stock_bound _ _) (by unfold V; rw [stock_count]; exact hu)
  have hF := cycles_inside (H := fun p => 2*high s p (eps s)) (normal_sum s (d s) (eps s))
    (V true) (stock_bound _ _) (by unfold V; rw [stock_count]; exact hf)
  have hX := cycles_between (H := fun p => 2*high s p (-eps s))
    (I := fun p => 2*high s p (eps s)) (normal_sum s (n s) (-eps s))
    (normal_sum s (d s) (eps s)) _ (stock_bound s (free s))
    (by rw [stock_count,Fintype.card_fin,Fintype.card_fin]; exact hx)
  obtain ⟨e,he'⟩ := embed_normal (show n s ≤ d s by omega) k s
  refine ⟨(Col (n s) ⊕ A) ⊕ Col (d s),inferInstance,Sum.elim (Sum.elim C k) F,e,?_,
    ⟨?_,?_⟩,?_,((hC.add (Sq.zero s k)).join hF (hX.add h3)).congr ?_,he'⟩
  · simp only [Fintype.card_sum,Col,Pair,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,hc,L]
    unfold cuts at he
    omega
  · rintro ((i|i)|i) p
    · exact normal_sign _ _ (by rcases eps_sign s with l|l <;> simp [l]) i p
    · exact h1 _ _
    · exact normal_sign _ _ (eps_sign s) i p
  · intro p
    have hz : (n s : ZP)+2*(w0 s+width s 2+width s (far s) : ℕ) = d s := by
      unfold cuts at he
      exact_mod_cast he
    simp only [C,F,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,normal_total,h2,high]
    split
    · linear_combination -2 * eps s * hz
    · ring
  · exact Stable.add (Stable.add (fun _ _ _ _ _ => rfl) hk) (fun _ _ _ _ _ => rfl)
  · intro p
    have ht := cross_total hs
    unfold internal pulse at ht
    simp only [Pi.add_apply,Pi.zero_apply,cycle,coreSignal,V,high,internal,pulse]
    by_cases h : p.e = 2*s
    · simp only [h,↓reduceIte]
      rcases eps_sign s with l|l <;> rw [l] <;> linear_combination -4*p.B*ht
    · simp [h]


variable {i j q t : ℕ}

def share (s : ℕ) :=
  pulse s (onSide true (v s)) - pulse s (onSide false (v s))

def topSignal (s : ℕ) (p : Profile) :=
  recovered s p + (if p.o = top s then 2*p.J*H_k s (top s) else 0) +
    (if p.e = 2*s then 2*p.D*eps s*share s else 0)

lemma reverse_share (hs : 1 ≤ s) :
    test (D s) (plusBag (topV s)) - test (D s) (minusBag (topV s)) =
      eps s * share s := by
  rw [share, ← (side_inventory hs true).2, ← (side_inventory hs false).2]
  rcases eps_sign s with he|he <;> norm_num [oneSide,he]

lemma odd_test (s j : ℕ) (p : Profile) (z : ZP) (V : Bag) :
    test (oddEntry s j p z) V =
    p.J * (1+act p.o j)*test (diff s) V + p.D*(2*high s p z)*test (D s) V := by
  induction V using Multiset.induction_on with
  | empty => simp
  | cons a V ih =>
    rw [← Multiset.singleton_add]
    simp only [map_add,test_single,ih,oddEntry]
    ring

set_option maxHeartbeats 1800000 in
theorem top_block (hs : 1024 ≤ s) :
    Attached s (normals s (n s) 1) (4*r s) (topSignal s) := by
  have ht : 1 ≤ s := by omega
  have hj : 3 ≤ top s := by unfold top; omega
  have hl : top s ≤ 2*s := Nat.sub_le _ _
  have ⟨_,_,hm,_,hr⟩ := normal_bounds hs
  have hn : 3*s < 2*n s := by have := M_pos s; omega
  have hroom : pF s ≤ r s * (2*n s-3*s) := divide_room _ (Nat.sub_pos_of_lt hn)
  have hc : posLoad (topV s) ≤ pF s ∧ negLoad (topV s) ≤ pF s := by
    change (plusBag (topV s)).card ≤ pF s ∧ (minusBag (topV s)).card ≤ pF s
    have hu := (side_inventory ht true).1
    have hv := (side_inventory ht false).1
    change _ = pF s at hu
    change _ = pC s at hv
    have := (v_totals (s := s) (by omega)).2.1
    by_cases h : eps s = 1 <;> simp [oneSide,h] at hu hv <;> omega
  have hb := V_range (top_odd ht) hl
  obtain ⟨R,he,hR⟩ := pack_two_sides hn (topV s) (V_zero (top_odd ht) hj hl) hb
    (hc.1.trans hroom) (hc.2.trans hroom)
  obtain ⟨v,hz,hb',hv⟩ := fill_sides _ (fun i hi => (hb i hi).2) R he hR
  have hrect := odd_rect (s := s) 1 (top s) v hz hb'
  refine ⟨Quad (Fin (r s)),inferInstance,oddLab (top s),_,_,
    by simp [Quad]; exact le_of_eq (by ring),odd_bal _,fun _ _ _ _ _ => rfl,
    recovery ht _ hr,hrect,?_⟩
  funext p
  simp only [Pi.add_apply,topSignal,hv _ _ (oddEntry_zero _ _ _ _) (oddEntry_zero _ _ _ _),
    odd_test]
  have h1 : test (diff s) (plusBag (topV s)) + test (diff s) (minusBag (topV s)) =
      H_k s (top s) := by
    rw [← map_add,splitBag]
    exact V_histogram (top_odd ht) hl
  have h2 := reverse_share ht
  simp only [topV] at h1 h2 ⊢
  unfold high act
  split_ifs <;> first
    | ring1
    | linear_combination 2*p.J*h1
    | linear_combination 2*p.D*h2
    | linear_combination 2*p.J*h1 + 2*p.D*h2

lemma high_total (hs : 1024 ≤ s) :
    4*eps s*(internal s true-internal s false) + eps s*a s*D s 1 +
      2*eps s*share s = 2*H_k s (2*s) := by
  have hcut : (a s:ZP)*D s 1 = 4*pulse s (cut s) := by
    rw [pulse_cut (by omega),a,Nat.cast_mul,Nat.cast_ofNat]; ring
  rw [mul_assoc (eps s) (a s:ZP),hcut,
    ← even_hist (even_two_mul s) le_rfl (by omega : 0 < 2*s)]
  simp only [internal,share,pulse_eq,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hv := (inventory_id (by omega) hi').1
  rw [← (supply_eq hs hi').1] at hv
  rw [high_coeff hi',Int.cast_mul,sg_eq,Int.cast_natCast,← hv]
  by_cases he : Even i
  · simp only [onSide,he,decide_true,↓reduceIte,Bool.true_eq_false,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero]; ring
  · have hc : cut s i = 0 := by
      have hi0 : i ≠ 0 := fun h => he (h.symm ▸ Even.zero)
      simp [cut,hi0]
    simp only [onSide,he,decide_false,↓reduceIte,Bool.false_eq_true,hc,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero]; ring

def bulkSignal (s : ℕ) (p : Profile) :=
  (if p.e = 2*s then 2*p.D*H_k s (2*s) else
    p.D*(reward s 2 p + reward s (far s) p)) +
  (if p.o = top s then 2*p.J*H_k s (top s) else 0)

lemma bulk_identity (hs : 1024 ≤ s) (p : Profile) :
    coreSignal s p + topSignal s p = bulkSignal s p := by
  simp only [coreSignal,topSignal,bulkSignal,resSignal,recovered]
  by_cases he : p.e = 2*s
  · simp only [he,↓reduceIte]
    linear_combination p.D * high_total hs
  · simp only [he,↓reduceIte]; ring


def indices (s : ℕ) := Icc 2 (far s)
def mass (s j : ℕ) :=
  if special s j then normH s (restH s j) else p_o s j

def other (s j : ℕ) (p : Profile) :=
  (if p.e = j ∧ Even j then 4*p.D*wave s (restH s j) else 0) +
  (if p.o = j ∧ Odd j then 4*p.J*H_k s j else 0)

lemma other_block (hs : 1024 ≤ s) (hj : j ∈ indices s) :
    Attached s (normals s (n s) 1) (2*blockCost s (mass s j)) (other s j) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have hn := (normal_bounds hs).2.2.1
  have hN : M s ≤ 8*n s := by omega
  have hle : j ≤ 2*s := hu.trans (Nat.sub_le _ _)
  have he : Even (far s) := ⟨s-1,by unfold far; omega⟩
  rcases Nat.even_or_odd j with h|h
  · have h1 : normH s (restH s j) ≤ mass s j := by
      by_cases hsp : special s j
      · simp [mass,hsp]
      have h3 : 3 ≤ j := by unfold special at hsp; omega
      simpa [mass,hsp,normH,restH,headH] using norm_even h h3 hle
    have hc := mass_split s (restH s j)
    have hpos := ordinary_even (j := j) hN 1 1 (.inl rfl) _ (stock_bound s (pos (restH s j)))
    have hneg := ordinary_even (j := j) hN 1 (-1) (.inr rfl) _ (stock_bound s (neg (restH s j)))
    refine (hpos.add hneg).mono ?_ ?_
    · have hmono (k : ℕ) (hk : k ≤ mass s j) : blockCost s k ≤ blockCost s (mass s j) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left
          (Nat.div_le_div_right (Nat.mul_le_mul_left _ hk)) _)
      have := hmono (stock s (pos (restH s j))).card (by omega)
      have := hmono (stock s (neg (restH s j))).card (by omega)
      omega
    · intro p
      have ho : ¬Odd j := fun t => Nat.not_even_iff_odd.mpr t h
      simp only [Pi.add_apply,other,ho,h,and_true,and_false,↓reduceIte,
        ← wave_parts,pulse]
      split <;> ring
  · have he' := Nat.not_even_iff_odd.mpr h
    have hn' : special s j → Even j := by
      rintro (rfl|rfl)
      · exact even_two
      · exact he
    have hsp : ¬special s j := fun a => he' (hn' a)
    have h3 : 3 ≤ j := by unfold special at hsp; omega
    exact (ordinary_odd hn h h3 hle 1).mono (by simp [mass,hsp]; omega)
      (fun p => by simp [other,h,he'])

lemma rewards (hs : 1024 ≤ s) (p : Profile) :
    reward s 2 p + reward s (far s) p = 4*wave s (headH s p.e) := by
  have hne : 2 ≠ far s := by unfold far; omega
  by_cases h : p.e = 2
  · simp [reward,h,hne]
  by_cases h' : p.e = far s
  · simp [reward,h',hne.symm]
  have h0 : ¬special s p.e := by simp [special,h,h']
  simp [reward,h,h',wave,headH,h0]

lemma other_sum (s : ℕ) (p : Profile) :
    (∑ j ∈ indices s, other s j) p =
      (if p.e ∈ indices s ∧ Even p.e then 4*p.D*wave s (restH s p.e) else 0) +
      (if p.o ∈ indices s ∧ Odd p.o then 4*p.J*H_k s p.o else 0) := by
  simp only [Finset.sum_apply,other,sum_add_distrib,ite_and,sum_ite_eq]

lemma even_identity (hs : 1024 ≤ s) (p : Profile) :
    (if p.e = 2*s then 2*p.D*H_k s (2*s) else
      p.D*(reward s 2 p + reward s (far s) p)) +
    (if p.e ∈ indices s ∧ Even p.e then 4*p.D*wave s (restH s p.e) else 0) =
      2*p.D*evenTarget s p.e := by
  have hf : Even (far s) := ⟨s-1,by unfold far; omega⟩
  have hu : 2 ≤ far s ∧ far s < 2*s := by unfold far; omega
  have hm : p.e ∈ indices s ↔ 2 ≤ p.e ∧ p.e ≤ far s := mem_Icc
  by_cases ht : p.e = 2*s
  · have hn : 2*s ∉ indices s := by unfold indices far; rw [mem_Icc]; omega
    simp [ht,hn,evenTarget,scalar,show 2 ≤ 2*s by omega]
  rw [rewards hs]
  by_cases h : p.e ∈ indices s ∧ Even p.e
  · obtain ⟨h1,h2⟩ := hm.mp h.1
    have h3 := h2.trans hu.2.le
    have h4 : p.e ≠ 2*s-1 := by unfold far at h2; omega
    simp only [ht,h,evenTarget,h1,h3,scalar,h4,and_self,or_self,↓reduceIte]
    linear_combination 4*p.D * wave_eq h.2 h3 (by omega)
  · have hn : ¬(2 ≤ p.e ∧ p.e ≤ 2*s ∧ Even p.e) := by
      rintro ⟨h1,h2,h3⟩
      exact h ⟨hm.mpr ⟨h1, by unfold far; rw [Nat.even_iff] at h3; omega⟩,h3⟩
    have hsp : ¬special s p.e := by
      rintro (he|he)
      · exact h ⟨hm.mpr (by omega),he.symm ▸ even_two⟩
      · exact h ⟨hm.mpr (by omega),he.symm ▸ hf⟩
    simp [ht,h,evenTarget,hn,wave,headH,hsp]

lemma odd_identity (hs : 1024 ≤ s) (p : Profile) :
    (if p.o = top s then 2*p.J*H_k s (top s) else 0) +
    (if p.o ∈ indices s ∧ Odd p.o then 4*p.J*H_k s p.o else 0) =
    2*p.J*oddTarget s p.o := by
  have hm : p.o ∈ indices s ↔ 2 ≤ p.o ∧ p.o ≤ 2*s-2 := mem_Icc
  unfold top
  by_cases ht : p.o = 2*s-1
  · have hn : p.o ∉ indices s := by rw [hm]; omega
    have h1 : Odd (2*s-1) := top_odd (s := s) (by omega)
    rw [ht] at hn ⊢
    simp [hn,oddTarget,show 3 ≤ 2*s-1 by omega,show 2*s-1 < 2*s by omega,h1,scalar]
  by_cases h : p.o ∈ indices s ∧ Odd p.o
  · have ho := h.2
    have h1 : 3 ≤ p.o := by have := hm.mp h.1; rw [Nat.odd_iff] at ho; omega
    have h2 : p.o < 2*s := by have := hm.mp h.1; omega
    simp only [ht,h,oddTarget,h1,h2,and_self,scalar,h2.ne,or_self,↓reduceIte]
    ring
  · have hn : ¬(3 ≤ p.o ∧ p.o < 2*s ∧ Odd p.o) := by
      rintro ⟨h1,h2,h3⟩
      exact h ⟨hm.mpr (by omega),h3⟩
    simp only [ht,h,oddTarget,hn,↓reduceIte,add_zero,mul_zero]

def extra (s : ℕ) := ∑ j ∈ indices s, 2*blockCost s (mass s j)
def budget (s : ℕ) := 2*L s + 4*r s + extra s

set_option maxHeartbeats 1800000 in
theorem build (hs : 1024 ≤ s) :
    ∃ (A : Type) (_ : Fintype A) (W : A → A → ℤ),
      Fintype.card A ≤ budget s ∧ Simultaneous s W := by
  obtain ⟨A,ia,f,e,hcard,hb,hs',hcore,he⟩ := core hs
  have hall := Attached.sum (indices s) (fun j => 2*blockCost s (mass s j)) (other s)
    (fun _ hj => other_block hs hj)
  obtain ⟨B,ib,g,I,J,hq,hb',hs'',hg,hr,heq⟩ := (top_block hs).add hall
  have hsq := hcore.join hg (hr.pad e he).flip
  have hf : Sq s (Sum.elim f g) (desired s) := by
    refine hsq.congr fun p => ?_
    have h1 := congrFun heq p
    simp only [Pi.add_apply,other_sum] at h1
    simp only [Pi.add_apply,desired]
    have h2 := bulk_identity hs p
    unfold bulkSignal at h2
    linear_combination h1 + h2 + even_identity hs p + odd_identity hs p
  obtain ⟨W,hw⟩ := signed_to_simultaneous (hb.add hb') (hs'.add hs'') hf
  refine ⟨A ⊕ B,inferInstance,W,?_,hw⟩
  rw [Fintype.card_sum,hcard,budget,add_assoc]
  exact Nat.add_le_add_left hq _

def AlphabetSharp (s : ℕ) (hs : 1024 ≤ s) := Classical.choose (build hs)
noncomputable instance sharpFinite (hs : 1024 ≤ s) : Fintype (AlphabetSharp s hs) :=
  Classical.choose (Classical.choose_spec (build hs))

def W_sharp (s : ℕ) (hs : 1024 ≤ s) : AlphabetSharp s hs → AlphabetSharp s hs → ℤ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (build hs)))

def q_sharp (s : ℕ) := if hs : 1024 ≤ s then Fintype.card (AlphabetSharp s hs) else q_asymp s

theorem stage3_simultaneous (hs : 1024 ≤ s) : Simultaneous s (W_sharp s hs) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (build hs)))).2

theorem stage3_size (hs : 1024 ≤ s) : q_s s ≤ q_sharp s ∧ q_sharp s ≤ budget s := by
  simp only [q_sharp,hs,↓reduceDIte]
  have h : Fintype.card (AlphabetSharp s hs) ∈ feasible s :=
    ⟨_,inferInstance,W_sharp s hs,rfl,stage3_simultaneous hs⟩
  exact ⟨Nat.sInf_le h,
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (build hs)))).1⟩


#print axioms central_limit
#print axioms central_relative_error
#print axioms second_order_lower_sq
#print axioms second_order_lower
#print axioms recovery_cycles
#print axioms fourth_moment
#print axioms capacity_1024
#print axioms stage3_simultaneous
#print axioms stage3_size


/-! ## Summing the cost away from the top two orders -/

variable {i j : ℕ}

private lemma choose_inc {a b : ℕ} (hab : a ≤ b) (hb : b ≤ s) :
    (2*s).choose a ≤ (2*s).choose b := by
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma choose_floor {k : ℕ} (hl : k ≤ j) (hu : j+k ≤ 2*s) :
    s^k ≤ k.factorial * (2*s).choose j := by
  have hh : (2*s).choose k ≤ (2*s).choose j := by
    by_cases hj : j ≤ s
    · exact choose_inc hl hj
    rw [← Nat.choose_symm (show j ≤ 2*s by omega)]
    exact choose_inc (by omega) (by omega)
  calc
    _ ≤ (2*s+1-k)^k := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2*s).descFactorial k := Nat.pow_sub_le_descFactorial _ _
    _ ≤ _ := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ hh

private lemma scaled_cost {a : ℝ} (hj : 3 ≤ j) (hj' : j ≤ 2*s)
    (h : a^2*s ≤ 144*((2*s).choose j:ℝ)) :
    (p_o s j:ℝ) * a * √s ≤ 6*(M s:ℝ)^2 := by
  have hk : (2*(p_o s j:ℝ))^2*((2*s).choose j:ℝ) ≤ ((M s:ℝ)^2)^2 :=
    by exact_mod_cast kraw_nat hj hj'
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [hk,mul_le_mul_of_nonneg_left h (sq_nonneg (p_o s j:ℝ))]

def boundary (s : ℕ) : Finset ℕ := {2,3,4,2*s-4,2*s-3,2*s-2}

lemma boundary_card (s : ℕ) : (boundary s).card ≤ 6 := by
  unfold boundary
  repeat' first | exact card_singleton _ | apply (card_insert_le _ _).trans; apply Nat.succ_le_succ
  simp

private lemma mass_point (hs : 1024 ≤ s) (hj : j ∈ indices s) :
    (mass s j:ℝ)*s^2*√s ≤ 6*(M s:ℝ)^2 +
      (if j ∈ boundary s then 1536*(M s:ℝ)^2*s else 0) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  unfold far at hu
  have hs' : (1024:ℝ) ≤ s := by exact_mod_cast hs
  have hmid : 3 ≤ j → j+3 ≤ 2*s → (p_o s j:ℝ)*s*√s ≤ 6*(M s:ℝ)^2 := by
    intro h3 h3'
    apply scaled_cost h3 (by omega)
    have h : (s:ℝ)^3 ≤ 6*((2*s).choose j:ℝ) := by
      exact_mod_cast (show s^3 ≤ 6*(2*s).choose j from choose_floor h3 h3')
    linarith only [h,Nat.cast_nonneg (α := ℝ) ((2*s).choose j)]
  by_cases hb : j ∈ boundary s
  · simp only [hb,↓reduceIte]
    apply le_add_of_nonneg_of_le (by positivity)
    by_cases he : special s j
    · have h : (s:ℝ)^2 * mass s j ≤ 1536*(M s:ℝ)^2 := by
        simp only [mass,he,↓reduceIte]
        exact_mod_cast tail_mass (by omega : 4 ≤ s) he
      rw [mul_comm (mass s j:ℝ)]
      exact mul_le_mul h (sqrt_le_left (by positivity) |>.mpr (by nlinarith))
        (by positivity) (by positivity)
    · have h3 : 3 ≤ j ∧ j+3 ≤ 2*s := by unfold special far at he; omega
      simp only [mass,he,↓reduceIte]
      linarith only [mul_le_mul_of_nonneg_right (hmid h3.1 h3.2) (Nat.cast_nonneg (α := ℝ) s),
        show 0 ≤ (M s:ℝ)^2*s by positivity]
  · have hb' := hb
    simp [boundary] at hb'
    have h5 : 5 ≤ j ∧ j+5 ≤ 2*s := by omega
    have hn : ¬special s j := by unfold special far; omega
    simp only [hb,↓reduceIte,add_zero,mass,hn]
    apply scaled_cost (by omega) (by omega)
    have h : (s:ℝ)^5 ≤ 120*((2*s).choose j:ℝ) := by
      exact_mod_cast (show s^5 ≤ 120*(2*s).choose j from choose_floor h5.1 h5.2)
    linarith only [h,Nat.cast_nonneg (α := ℝ) ((2*s).choose j)]

lemma indices_card (s : ℕ) : (indices s).card ≤ 2*s := by
  rw [indices,Nat.card_Icc,far]
  omega

lemma sum_mass (hs : 1024 ≤ s) :
    (∑ j ∈ indices s, (mass s j:ℝ))*s*√s ≤ 10000*(M s:ℝ)^2 := by
  have h := sum_le_sum (s := indices s) (fun j hj => mass_point hs hj)
  rw [← sum_mul,← sum_mul,sum_add_distrib,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at h
  have h1 : ((indices s).card:ℝ) ≤ 2*s := by exact_mod_cast indices_card s
  have h2 : (((indices s).filter (· ∈ boundary s)).card:ℝ) ≤ 6 := by
    exact_mod_cast (card_le_card (show (indices s).filter (· ∈ boundary s) ⊆ boundary s
      from fun i hi => (mem_filter.mp hi).2)).trans (boundary_card s)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < s by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right h1 (sq_nonneg (M s:ℝ)),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ (M s:ℝ)^2*s by positivity),
    show 0 ≤ (M s:ℝ)^2*s by positivity]

lemma extra_bound (hs : 1024 ≤ s) :
    (extra s:ℝ)*s*√s ≤ 650000*(M s:ℝ) := by
  have he : extra s * M s ≤ 16*s*M s + 64 * ∑ j ∈ indices s, mass s j := by
    have h (j : ℕ) : 2*blockCost s (mass s j)*M s ≤ 8*M s + 64*mass s j := by
      unfold blockCost
      linarith only [Nat.div_mul_le_self (8*mass s j) (M s)]
    have hu := sum_le_sum (s := indices s) (fun j _ => h j)
    rw [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum (a := 64)] at hu
    unfold extra
    linarith only [hu,Nat.mul_le_mul_right (M s) (indices_card s)]
  have he' : (extra s:ℝ)*M s ≤ 16*s*M s + 64 * ∑ j ∈ indices s, (mass s j:ℝ) :=
    by exact_mod_cast he
  have ht : (1024:ℝ) ≤ s := by exact_mod_cast hs
  have hl : (s:ℝ)^3 ≤ M s := by exact_mod_cast (show s^3 ≤ M s by have := exponential hs; omega)
  have ho : (s:ℝ)^2*√s ≤ M s := by
    have hr : √s ≤ (s:ℝ) := (sqrt_le_left (by positivity)).mpr (by nlinarith)
    linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (s:ℝ)),hl]
  have hm : 0 < (M s:ℝ) := by exact_mod_cast M_pos s
  apply le_of_mul_le_mul_right _ hm
  linarith only [mul_le_mul_of_nonneg_right he' (show 0 ≤ (s:ℝ)*√s by positivity),
    mul_le_mul_of_nonneg_right ho hm.le,sum_mass hs,sq_nonneg (M s:ℝ)]


/-! ## Exact second-order cancellation

We work with the dimensionless quantities t = 1/√s, x = T/M²,
y = L/M and g = (N−3s)/M. All remainder inequalities are uniform.
-/

def scale (s : ℕ) : ℝ := 1/√s
def y (s : ℕ) : ℝ := (L s:ℝ)/M s
def gLen (s : ℕ) : ℝ := ((N s-3*s:ℕ):ℝ)/M s
def rowRatio (s : ℕ) : ℝ := 4*(r s:ℝ)/M s

lemma scale_sq (hs : 1024 ≤ s) : scale s ^ 2 * s = 1 := by
  have hp : (0:ℝ) < s := by positivity
  rw [scale,div_pow,sq_sqrt hp.le,one_pow,one_div,inv_mul_cancel₀ hp.ne']

lemma scale_cube (hs : 1024 ≤ s) : scale s ^ 3 * ((s:ℝ)*√s) = 1 := by
  have hp : (0:ℝ) < s := by positivity
  rw [pow_succ,← mul_assoc, mul_right_comm (scale s ^ 2),scale_sq hs,one_mul,
    scale,one_div,inv_mul_cancel₀ (sqrt_pos.mpr hp).ne']

lemma scale_bounds (hs : 1024 ≤ s) :
    0 < scale s ∧ scale s ≤ 1 ∧ x s ≤ scale s ∧ 1 ≤ (M s:ℝ)*scale s^3 ∧
    (s:ℝ) ≤ (M s:ℝ)*scale s^2 := by
  have hn : (1024:ℝ) ≤ s := by exact_mod_cast hs
  have hp : (0:ℝ) < s := by linarith
  have ht : 0 < scale s := by unfold scale; positivity
  have hu : scale s ≤ 1 := (div_le_one (by positivity : 0 < √s)).mpr
    (one_le_sqrt.mpr (by linarith))
  have hm : (s:ℝ)^3 ≤ M s := by
    exact_mod_cast (show s^3 ≤ M s by have := exponential hs; omega)
  have he : (s:ℝ)^2 ≤ M s := by nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (s:ℝ))]
  have hl : (s:ℝ)*√s ≤ M s := by
    have hr : √s ≤ (s:ℝ) := (sqrt_le_left hp.le).mpr (by nlinarith)
    nlinarith
  refine ⟨ht,hu,?_,?_,?_⟩
  · apply le_of_sq_le_sq _ ht.le
    apply le_of_mul_le_mul_right _ hp
    rw [scale_sq hs]
    linarith only [(central_bounds s).1,mul_le_mul_of_nonneg_right two_le_pi
      (show 0 ≤ (s:ℝ)*x s ^ 2 by positivity),show 0 ≤ (s:ℝ)*x s ^ 2 by positivity]
  · linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg ht.le 3),scale_cube hs]
  · apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc,scale_sq hs,mul_one,← sq]
    exact he

private lemma rho_error (hs : 1024 ≤ s) :
    32*a s*(M s)^2 ≤ 3*(T s)^2 ∧
    3*(T s)^2 ≤ 32*a s*(M s)^2+224*(M s)^3 := by
  obtain ⟨hl,hu⟩ := rho_round s
  have hm := M_pos s
  have hb : T s ≤ (M s)^2 := by have := (margins hs).2.2.1; omega
  have hr : rho s ≤ M s := le_of_mul_le_mul_left (by
    linarith only [hl,hb,Nat.zero_le (T s)]) hm
  have h := congrArg (· * (M s)^2) (twice_a s)
  have h1 := Nat.pow_le_pow_left hl 2
  have h2 := Nat.mul_le_mul_right (T s+4*M s*rho s) hu
  have h3 := Nat.mul_le_mul_right (32*M s) (show T s+4*M s*rho s ≤ 2*(M s)^2 by omega)
  constructor
  · linarith only [h1,h,Nat.zero_le (rho s*(M s)^2)]
  · linarith only [h,h2,h3,Nat.mul_le_mul_right ((M s)^2) hr]

lemma length_square (hs : 1024 ≤ s) :
    1 ≤ y s ^ 2 + x s + 3*x s ^ 2/16 ∧
    y s ^ 2 + x s + 3*x s ^ 2/16 ≤ 1 + 20*scale s ^ 3 := by
  obtain ⟨_,_,hl,hu⟩ := length_bounds hs
  obtain ⟨ha,hb⟩ := rho_error hs
  have hl' : 16*M s^4 ≤ 16*(L s)^2*(M s)^2+16*T s*(M s)^2+3*(T s)^2 := by
    linarith only [ha,Nat.mul_le_mul_right (M s^2) hl]
  have hu' : 16*(L s)^2*(M s)^2+16*T s*(M s)^2+3*(T s)^2 ≤
      16*M s^4+320*M s^3 := by
    linarith only [hb,Nat.mul_le_mul_right (M s^2) hu]
  have hm : (0:ℝ) < M s := by exact_mod_cast M_pos s
  have h1 : (16:ℝ)*M s^4 ≤ 16*(L s:ℝ)^2*(M s:ℝ)^2+16*T s*(M s:ℝ)^2+3*(T s:ℝ)^2 :=
    by exact_mod_cast hl'
  have h2 : (16:ℝ)*(L s:ℝ)^2*(M s:ℝ)^2+16*T s*(M s:ℝ)^2+3*(T s:ℝ)^2 ≤
      16*(M s:ℝ)^4+320*(M s:ℝ)^3 := by exact_mod_cast hu'
  have h3 := (scale_bounds hs).2.2.2.1
  unfold y x
  constructor
  · field_simp
    linarith only [h1]
  · field_simp
    linarith only [h2,mul_le_mul_of_nonneg_left h3 (pow_nonneg hm.le 3)]

lemma usable_length (hs : 1024 ≤ s) :
    1/2 ≤ y s ∧ y s ≤ 1 ∧ 1/8 ≤ gLen s ∧ gLen s ≤ y s ∧
    y s - gLen s ≤ 17*scale s ^ 2 := by
  have hm : (0:ℝ) < M s := by exact_mod_cast M_pos s
  have hs' : (0:ℝ) < s := by positivity
  obtain ⟨hd,hL,_⟩ := length_bounds hs
  obtain ⟨he,hc,hn,_,_⟩ := normal_bounds hs
  have hp := M_pos s
  have hN : 3*s ≤ N s := by unfold N; omega
  have hd' : L s = (N s-3*s) + 2*cuts s + 3*s := by unfold L N; unfold N at hN; omega
  have hu : M s ≤ 8*(N s-3*s) := by unfold N; omega
  have hL' : M s ≤ 2*L s := by unfold L; omega
  unfold y gLen
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hm,one_mul,mul_comm]
    exact_mod_cast hL'
  · exact (div_le_one hm).mpr (by exact_mod_cast hL)
  · rw [div_le_div_iff₀ (by norm_num) hm,one_mul,mul_comm]
    exact_mod_cast hu
  · exact div_le_div_of_nonneg_right (by exact_mod_cast (show N s-3*s ≤ L s by omega)) hm.le
  · have hc' : (s:ℝ)*cuts s ≤ 7*M s := by exact_mod_cast hc
    have hl : (cuts s:ℝ) ≤ 7*M s*scale s^2 := by
      apply le_of_mul_le_mul_right _ hs'
      rw [mul_assoc (7*(M s:ℝ)),scale_sq hs,mul_one,mul_comm]
      exact hc'
    rw [← sub_div,div_le_iff₀ hm,hd',Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    push_cast
    linarith only [hl,(scale_bounds hs).2.2.2.2]

lemma rows_rounded (hs : 1024 ≤ s) :
    rowRatio s * gLen s ≤ x s + 5*scale s^3 := by
  have hm : (0:ℝ) < M s := by exact_mod_cast M_pos s
  have ht : (0:ℝ) < s := by positivity
  have ⟨_,_,_,hL,_⟩ := normal_bounds hs
  obtain ⟨hv,hle,hD⟩ := v_totals (s := s) (by omega)
  have hp : 4*s*pF s ≤ (s+1)*T s := by
    have hh := Nat.mul_le_mul_right (pF s-pC s) (by omega : s ≤ 2*s-1)
    have h1 := congrArg (s*·) (Nat.sub_add_cancel hle)
    linarith only [hD,hh,h1,congrArg (s*·) hv]
  have h1 : 4*r s*(N s-3*s) ≤ 4*M s+4*pF s := by
    unfold r
    linarith only [Nat.div_mul_le_self (pF s) (N s-3*s),show N s-3*s ≤ M s by omega]
  have h1' : 4*(r s:ℝ)*(↑(N s-3*s:ℕ):ℝ) ≤ 4*M s+4*pF s := by exact_mod_cast h1
  have hp' : 4*(s:ℝ)*pF s ≤ ((s:ℝ)+1)*T s := by exact_mod_cast hp
  have hr : rowRatio s*gLen s ≤ 4/(M s:ℝ) + x s + x s*scale s^2 := by
    apply le_of_mul_le_mul_right _ ht
    rw [add_mul,mul_assoc (x s),scale_sq hs]
    unfold rowRatio gLen x
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h1' ht.le,hp']
  have hscl := scale_bounds hs
  have hm' : 4/(M s:ℝ) ≤ 4*scale s^3 := by
    rw [div_le_iff₀ hm]
    linarith only [hscl.2.2.2.1]
  linarith only [hr,hm',mul_le_mul_of_nonneg_right hscl.2.2.1 (sq_nonneg (scale s))]


/-- The factor 1/16 comes from subtracting 3x²/16 from the square
of the length deficit. Keeping the denominator y until the last step
avoids a Taylor expansion with an implicit remainder. -/
private lemma cancellation {t x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxt : x ≤ t)
    (hy : 1/2 ≤ y) (hy' : y ≤ 1) (hl : 1 ≤ y^2+x+3*x^2/16)
    (hu : y^2+x+3*x^2/16 ≤ 1+20*t^3) :
    2*y + x/y ≤ 2 + x^2/16 + 54*t^3 := by
  let e := 1-y
  have he : 0 ≤ e := sub_nonneg.mpr hy'
  have he' : e ≤ 1 := by unfold e; linarith
  have h1 : 2*e ≤ x+3*x^2/16+e^2 := by unfold e; linarith
  have h2 : x+3*x^2/16+e^2 ≤ 2*e+20*t^3 := by unfold e; linarith
  have h3 : e ≤ 2*x := by
    rcases le_total x 1 with h|h
    · nlinarith
    · linarith
  have h4 : 2*e-x ≤ 5*x^2 := by nlinarith
  have h5 : 2*e+x ≤ 5*x := by linarith
  have h6 : 4*e^2-x^2 ≤ 25*t^3 := by
    linarith only [mul_le_mul_of_nonneg_right h4 (show 0 ≤ 2*e+x by positivity),
      mul_le_mul_of_nonneg_left h5 (sq_nonneg x),pow_le_pow_left₀ hx hxt 3]
  have h7 : e*x^2 ≤ 2*t^3 := by
    linarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg x),pow_le_pow_left₀ hx hxt 3]
  have hyp : 0 < y := by linarith
  rw [← le_sub_iff_add_le',div_le_iff₀ hyp]
  unfold e at h2 h6 h7
  linarith only [h2,h6,h7,mul_le_mul_of_nonneg_right hy (pow_nonneg ht.le 3),
    pow_nonneg ht.le 3]

private lemma column_loss {t x y g z : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hxt : x ≤ t)
    (hy : 1/2 ≤ y) (hy' : y ≤ 1) (hg : 1/8 ≤ g)
    (hd : y-g ≤ 17*t^2) (hz : z*g ≤ x + 5*t^3) :
    z ≤ x/y + 352*t^3 := by
  have hp : 0 < y := by linarith
  have hg' : 0 < g := by linarith
  have hl : 1/16 ≤ g*y := by nlinarith
  rw [← sub_le_iff_le_add,le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ hg'
  linarith only [mul_le_mul_of_nonneg_right hz hp.le, mul_le_mul_of_nonneg_left hd hx,
    mul_le_mul_of_nonneg_right hxt (sq_nonneg t),mul_le_mul_of_nonneg_left hy' (pow_nonneg ht.le 3),
    mul_le_mul_of_nonneg_right hl (pow_nonneg ht.le 3)]

lemma core_cost (hs : 1024 ≤ s) :
    2*y s + rowRatio s ≤ 2 + x s ^ 2/16 + 406*scale s^3 := by
  obtain ⟨ht,_,hx,_⟩ := scale_bounds hs
  obtain ⟨hy,hy',hg,_,hd⟩ := usable_length hs
  have hl := length_square hs
  linarith only [cancellation ht (x_pos s).le hx hy hy' hl.1 hl.2,
    column_loss ht (x_pos s).le hx hy hy' hg hd (rows_rounded hs)]

theorem stage3_bound (hs : 1024 ≤ s) :
    (budget s:ℝ) ≤ 2 * (2:ℝ)^s + (2:ℝ)^s / (16*π*s) +
      651000 * (2:ℝ)^s / ((s:ℝ)*√s) := by
  have hm : (0:ℝ) < M s := by exact_mod_cast M_pos s
  have ht : (0:ℝ) < s := by positivity
  have hx : x s ^ 2 / 16 ≤ 1/(16*π*s) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [(central_bounds s).1]
  have hu := core_cost hs
  unfold y rowRatio at hu
  have hu' : 2*(L s:ℝ) + 4*(r s:ℝ) ≤
      (2 + 1/(16*π*s) + 406*scale s^3) * M s := by
    rw [← div_le_iff₀ hm,add_div,mul_div_assoc 2]
    linarith only [hu,hx]
  have he : (extra s:ℝ) ≤ 650000*(M s:ℝ)*scale s^3 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < s*√s by positivity)
    rw [mul_assoc (650000*(M s:ℝ)),scale_cube hs,mul_one]
    linarith only [extra_bound hs]
  have hd : 1/((s:ℝ)*√s) = scale s^3 :=
    (div_eq_iff (by positivity : (s:ℝ)*√s ≠ 0)).mpr (scale_cube hs).symm
  have hm' : (2:ℝ)^s = M s := by simp [M]
  rw [hm',budget]
  push_cast
  rw [← mul_one_div (651000*(M s:ℝ)),hd,← mul_one_div (M s:ℝ)]
  have hscl := (scale_bounds hs).1
  linarith only [hu',he,show 0 ≤ (M s:ℝ)*scale s^3 by positivity]

theorem second_order_upper :
    ∃ C_hi : ℝ, 0 < C_hi ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
      (q_s s:ℝ) ≤ 2 * (2:ℝ)^s + (2:ℝ)^s / (16*π*s) +
        C_hi * (2:ℝ)^s / ((s:ℝ)*√s) := by
  refine ⟨651000, by norm_num, 1024, fun s hs => ?_⟩
  have h := stage3_size hs
  exact (Nat.cast_le.mpr (h.1.trans h.2)).trans (stage3_bound hs)


/-- A single error bound for the actual minimum. -/
theorem second_order_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∃ s₀ : ℕ, ∀ s ≥ s₀,
      |(q_s s:ℝ) - (2 * (2:ℝ)^s + (2:ℝ)^s / (16*π*s))| ≤
        C * (2:ℝ)^s / ((s:ℝ)*√s) := by
  obtain ⟨cl,hcl,sl,hl⟩ := second_order_lower
  obtain ⟨cu,hcu,su,hu⟩ := second_order_upper
  refine ⟨cl+cu,add_pos hcl hcu,max sl su,fun s hs => ?_⟩
  have hl' := hl s (le_trans (le_max_left _ _) hs)
  have hu' := hu s (le_trans (le_max_right _ _) hs)
  rw [abs_le,add_mul,add_div]
  constructor
  · linarith only [hl',show 0 ≤ cu * (2:ℝ)^s / ((s:ℝ)*√s) by positivity]
  · linarith only [hu',show 0 ≤ cl * (2:ℝ)^s / ((s:ℝ)*√s) by positivity]

theorem second_order_exact_limit :
    Tendsto (fun s : ℕ => (s : ℝ) * ((q_s s : ℝ) / (2 : ℝ)^s - 2))
      atTop (nhds (1 / (16 * π))) := by
  obtain ⟨C,_,s₀,h⟩ := second_order_asymptotic
  have ht : Tendsto (fun s : ℕ => √s) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun s : ℕ => C / √s) atTop (nhds 0) :=
    (tendsto_const_nhds (x := C)).div_atTop ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop s₀,eventually_ge_atTop 1] with s hs hs'
  have hp : (0:ℝ) < s := by exact_mod_cast (show 0 < s from hs')
  have hm : (0:ℝ) < (s:ℝ)/(2:ℝ)^s := by positivity
  have he : (s:ℝ) * ((q_s s:ℝ)/(2:ℝ)^s-2) - 1/(16*π) =
      (s:ℝ)/(2:ℝ)^s * ((q_s s:ℝ) - (2*(2:ℝ)^s+(2:ℝ)^s/(16*π*s))) := by
    field_simp
    ring
  rw [Real.norm_eq_abs,he,abs_mul,abs_of_pos hm]
  apply (mul_le_mul_of_nonneg_left (h s hs) hm.le).trans
  exact le_of_eq (by field_simp)

#print axioms stage3_bound
#print axioms second_order_upper
#print axioms second_order_asymptotic
#print axioms second_order_exact_limit

end DetectionOrders.SecondOrderExact
end

