import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The gcd criterion for full blindness

Theorem 3 (stated in Section 1 and proved in Section 5 of the paper). A finite output type allows both `Fin r`
and Boolean channels. The histogram experiment pools the ordered output masses.
-/

noncomputable section
namespace DetectionOrders
open Finset

variable {q n : ℕ} {C : Type} [Fintype C] [DecidableEq C]

/-- Number of input letters of color `j`. -/
def k (f : Fin q → C) (j : C) : ℕ := #{a | f a = j}

/-- Common divisor used as the size of each monochromatic group. -/
def g (f : Fin q → C) : ℕ := univ.gcd (k f)

/-- Number of groups in the partition of the input alphabet. -/
def d (f : Fin q → C) : ℕ := q / g f

def ZeroLineSums (w : (Fin n → Fin q) → ℝ) : Prop :=
  ∀ (m : Fin n) (x : Fin n → Fin q), ∑ a, w (Function.update x m a) = 0

/-- The product-weighted sum vanishes for every shared letter weight. -/
def StochLinearInvisible (w : (Fin n → Fin q) → ℝ) : Prop :=
  ∀ p : Fin q → ℝ, ∑ x, (∏ i, p (x i)) * w x = 0

/-- Every ordered output keeps its baseline mass under every exponential tilt. -/
def FullBlind (f : Fin q → C) (w : (Fin n → Fin q) → ℝ) : Prop :=
  ∀ (θ : ℝ) (y : Fin n → C),
    (∑ x : Fin n → Fin q, if (fun i => f (x i)) = y then Real.exp (θ * w x) else 0) *
      (q : ℝ) ^ n = (∏ i, (k f (y i) : ℝ)) * ∑ x, Real.exp (θ * w x)

def histogram (y : Fin n → C) (j : C) : ℕ := #{i | y i = j}

/-- Sum the ordered masses over all words with the specified histogram. -/
def PooledFullBlind (f : Fin q → C) (w : (Fin n → Fin q) → ℝ) : Prop :=
  ∀ (θ : ℝ) (c : C → ℕ),
    (∑ y : Fin n → C with histogram y = c,
      ∑ x : Fin n → Fin q, if (fun i => f (x i)) = y then Real.exp (θ * w x) else 0) *
        (q : ℝ) ^ n =
      (∑ y : Fin n → C with histogram y = c, ∏ i, (k f (y i) : ℝ)) *
        ∑ x, Real.exp (θ * w x)

variable {f : Fin q → C} {w : (Fin n → Fin q) → ℝ}

theorem FullBlind.pooled (h : FullBlind f w) : PooledFullBlind f w := by
  intro θ c
  rw [sum_mul, sum_mul]
  exact sum_congr rfl fun y _ => h θ y

section Inversion
variable {A : Type} [Fintype A]

private theorem group_levels (z a : A → ℝ) (φ : ℝ → ℝ) :
    ∑ x, a x * φ (z x) =
      ∑ t ∈ univ.image z, (∑ x with z x = t, a x) * φ t := by
  rw [← sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem z) (fun x => a x * φ (z x))]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

/-- At the nonnegative integer tilts the system is Vandermonde in `exp t`. -/
private theorem exp_sum_iff (z a : A → ℝ) :
    (∀ θ : ℝ, ∑ x, a x * Real.exp (θ * z x) = 0) ↔
      ∀ t : ℝ, ∑ x with z x = t, a x = 0 := by
  let s := univ.image z
  let e := s.equivFin.symm
  let b := fun t => ∑ x with z x = t, a x
  constructor
  · intro h t
    have hinj : Function.Injective (fun j => Real.exp (e j)) :=
      Real.exp_injective.comp (Subtype.val_injective.comp e.injective)
    have hz : (fun j => b (e j)) = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj
      intro i
      have hi := h i.val
      simp only [Real.exp_nat_mul] at hi
      rw [group_levels z a (fun u => Real.exp u ^ i.val), sum_subtype s (fun _ => Iff.rfl)] at hi
      exact (e.sum_comp (fun u => b u * Real.exp u ^ i.val)).trans hi
    by_cases ht : t ∈ s
    · simpa [e, b] using congrFun hz (s.equivFin ⟨t, ht⟩)
    · apply sum_eq_zero
      intro x hx
      exact (ht (mem_image.mpr ⟨x, mem_univ _, (mem_filter.mp hx).2⟩)).elim
  · intro h θ
    rw [group_levels z a (fun u => Real.exp (θ * u))]
    exact sum_eq_zero fun t _ => by rw [h, zero_mul]

private theorem event_iff (z : A → ℝ) (P : A → Prop) [DecidablePred P] (N K : ℕ) :
    (∀ θ : ℝ, (∑ x, if P x then Real.exp (θ * z x) else 0) * (N : ℝ) =
      (K : ℝ) * ∑ x, Real.exp (θ * z x)) ↔
    ∀ t : ℝ, N * #{x | P x ∧ z x = t} = K * #{x | z x = t} := by
  let a := fun x => (if P x then (N : ℝ) else 0) - (K : ℝ)
  refine Iff.trans ?_ ((exp_sum_iff z a).trans ?_)
  · apply forall_congr'
    intro θ
    simp only [a, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sub_eq_zero,
      mul_sum, mul_comm (N : ℝ)]
    rw [sum_mul]
    simp only [ite_mul, zero_mul]
  · apply forall_congr'
    intro t
    simp only [a, sum_sub_distrib, ← sum_filter, filter_filter, and_comm,
      sum_const, nsmul_eq_mul, sub_eq_zero, mul_comm _ (N : ℝ), mul_comm _ (K : ℝ)]
    norm_cast

end Inversion

omit [Fintype C] in
/-- Independence of the score and ordered output, expressed in integer counts. -/
theorem fullBlind_iff_level_counts :
    FullBlind f w ↔ ∀ (y : Fin n → C) (t : ℝ),
      q ^ n * #{x : Fin n → Fin q | (fun i => f (x i)) = y ∧ w x = t} =
        (∏ i, k f (y i)) * #{x | w x = t} := by
  unfold FullBlind
  rw [forall_comm]
  apply forall_congr'
  intro y
  simpa only [Nat.cast_prod, Nat.cast_pow] using
    event_iff w (fun x => (fun i => f (x i)) = y) (q ^ n) (∏ i, k f (y i))

private theorem mono_histogram (j : C) :
    (univ.filter fun y : Fin n → C => histogram y = histogram (fun _ : Fin n => j)) =
      ({fun _ => j} : Finset (Fin n → C)) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨fun h => ?_, fun h => congrArg histogram h⟩
  have hc := congrFun h j
  simp only [histogram, filter_true] at hc
  exact funext fun i => card_filter_eq_iff.mp hc i (mem_univ i)

/-- The only pooled events needed for necessity are the monochromatic ones. -/
theorem mono_blind_implies_level_div (h : PooledFullBlind f w) (t : ℝ) (j : C) :
    q ^ n * #{x : Fin n → Fin q | (∀ i, f (x i) = j) ∧ w x = t} =
      k f j ^ n * #{x | w x = t} := by
  refine (event_iff w (fun x => ∀ i, f (x i) = j) (q ^ n) (k f j ^ n)).mp ?_ t
  intro θ
  have H := h θ (histogram fun _ : Fin n => j)
  rw [mono_histogram, sum_singleton, sum_singleton] at H
  simpa only [funext_iff, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow] using H

/-! ## The arithmetic obstruction -/

private theorem sum_k (f : Fin q → C) : ∑ j, k f j = q := by
  simpa [k] using sum_card_fiberwise_eq_card_filter univ univ f

theorem g_dvd_q (f : Fin q → C) : g f ∣ q := by
  have h : g f ∣ ∑ j, k f j := dvd_sum fun _ hj => gcd_dvd hj
  rwa [sum_k] at h

private theorem two_mul_g_le (hr : 2 ≤ Fintype.card C) (hk : ∀ j, 0 < k f j) :
    2 * g f ≤ q := by
  calc
    2 * g f ≤ Fintype.card C * g f := Nat.mul_le_mul_right _ hr
    _ = ∑ _ : C, g f := by simp
    _ ≤ ∑ j, k f j := sum_le_sum fun j hj => Nat.le_of_dvd (hk j) (gcd_dvd hj)
    _ = q := sum_k f

/-- After division by the gcd, no prime divides all the powers. -/
private theorem reduced_powers_gcd (hr : 2 ≤ Fintype.card C) (hk : ∀ j, 0 < k f j)
    (n : ℕ) : univ.gcd (fun j => (k f j / g f) ^ n) = 1 := by
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card C by omega)
  have he : univ.gcd (fun i => k f i / g f) = 1 :=
    gcd_div_eq_one (f := k f) (mem_univ j) (hk j).ne'
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  apply hp.not_dvd_one
  rw [← he]
  exact dvd_gcd fun _ hi => hp.dvd_of_dvd_pow (hd.trans (gcd_dvd hi))

/-- Monochromatic counts force a common divisor of all level sizes. -/
theorem level_card_dvd (hq : 2 ≤ q) (hr : 2 ≤ Fintype.card C)
    (hk : ∀ j, 0 < k f j) (h : PooledFullBlind f w) (t : ℝ) :
    d f ^ n ∣ #{x | w x = t} := by
  have hg := Nat.pos_of_dvd_of_pos (g_dvd_q f) (show 0 < q by omega)
  let M := #{x | w x = t}
  have hdiv : d f ^ n ∣ univ.gcd (fun j => (k f j / g f) ^ n * M) := by
    refine dvd_gcd fun j hj => ?_
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (n := n) hg)
    rw [← mul_assoc, ← mul_pow, ← mul_pow, d, Nat.mul_div_cancel' (g_dvd_q f),
      Nat.mul_div_cancel' (show g f ∣ k f j from gcd_dvd hj)]
    exact ⟨_, (mono_blind_implies_level_div h t j).symm⟩
  rw [Finset.gcd_mul_right, reduced_powers_gcd hr hk, one_mul] at hdiv
  simpa only [normalize_eq, M] using hdiv

private theorem both_signs (hn : 2 ≤ n) (hl : ZeroLineSums w) (hw : ∃ x, w x ≠ 0) :
    (∃ x, 0 < w x) ∧ (∃ x, w x < 0) := by
  obtain ⟨x, hx⟩ := hw
  let m : Fin n := ⟨0, by omega⟩
  constructor
  · by_contra! h
    have hz := (sum_eq_zero_iff_of_nonpos (fun a _ => h (Function.update x m a))).mp
      (hl m x) (x m) (mem_univ _)
    exact hx (by simpa using hz)
  · by_contra! h
    have hz := (sum_eq_zero_iff_of_nonneg (fun a _ => h (Function.update x m a))).mp
      (hl m x) (x m) (mem_univ _)
    exact hx (by simpa using hz)

/-- Two nonempty levels of opposite signs already force the sharp support bound. -/
theorem gcd_necessity_and_min_support (hq : 2 ≤ q) (hn : 2 ≤ n)
    (hr : 2 ≤ Fintype.card C) (hk : ∀ j, 0 < k f j)
    (hl : ZeroLineSums w) (hw : ∃ x, w x ≠ 0) (h : PooledFullBlind f w) :
    2 ≤ g f ∧ 2 * d f ^ n ≤ #{x | w x ≠ 0} := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := both_signs hn hl hw
  let L := fun t => univ.filter fun x => w x = t
  have hL (x) : d f ^ n ≤ #(L (w x)) :=
    Nat.le_of_dvd (card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)
      (level_card_dvd hq hr hk h _)
  have hdis : Disjoint (L (w u)) (L (w v)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (hv.trans hu).ne ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2)
  have hmin : 2 * d f ^ n ≤ #{x | w x ≠ 0} := by
    rw [two_mul]
    refine (Nat.add_le_add (hL u) (hL v)).trans ?_
    rw [← card_union_of_disjoint hdis]
    apply card_le_card
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with ha | hb
    · exact (mem_filter.mp ha).2.trans_ne hu.ne'
    · exact (mem_filter.mp hb).2.trans_ne hv.ne
  refine ⟨?_, hmin⟩
  have hmax := (card_le_univ (univ.filter fun x => w x ≠ 0))
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hmax
  have hq' : 0 < q := by omega
  have hg := Nat.pos_of_dvd_of_pos (g_dvd_q f) hq'
  by_contra! hlt
  rw [d, show g f = 1 by omega, Nat.div_one] at hmin
  have : 0 < q ^ n := Nat.pow_pos hq'
  omega

/-- At prime alphabet size any nonconstant Boolean coding detects a nonzero table. -/
theorem prime_forbids_full_blindness (hq : Nat.Prime q) (hn : 2 ≤ n)
    {f : Fin q → Bool} (ht : ∃ a, f a = true) (hf : ∃ b, f b = false)
    (hl : ZeroLineSums w) (hw : ∃ x, w x ≠ 0) :
    ¬ PooledFullBlind f w ∧ ¬ FullBlind f w := by
  have hk : ∀ j, 0 < k f j := by
    intro j
    obtain ⟨a, ha⟩ : ∃ a, f a = j := by cases j <;> assumption
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  have hr : 2 ≤ Fintype.card Bool := by simp
  have hno : ¬ PooledFullBlind f w := by
    intro hb
    have hmin := (gcd_necessity_and_min_support hq.two_le hn hr hk hl hw hb).1
    have hmax := two_mul_g_le hr hk
    have := hq.eq_one_or_self_of_dvd _ (g_dvd_q f)
    omega
  exact ⟨hno, fun h => hno h.pooled⟩

/-! ## Splitting the alphabet and placing the two signed cells in each block -/

private theorem split_letters (hg : 2 ≤ g f) :
    ∃ (E : Fin q ≃ Fin (d f) × Fin (g f)) (color : Fin (d f) → C),
      ∀ a, f a = color (E a).1 := by
  let B := fun j => Fin (k f j / g f)
  let e (j) : {a // f a = j} ≃ B j × Fin (g f) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Nat.div_mul_cancel (show g f ∣ k f j from gcd_dvd (mem_univ j))]
      rfl)
  let e' : Fin q ≃ (Σ j, B j) × Fin (g f) :=
    ((Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight e)).trans
      (Equiv.sigmaProdDistrib B (Fin (g f))).symm
  have hc := Fintype.card_congr e'
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
  let labels : (Σ j, B j) ≃ Fin (d f) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin]
      exact Nat.mul_right_cancel (by omega : 0 < g f)
        (hc.symm.trans (Nat.div_mul_cancel (g_dvd_q f)).symm))
  refine ⟨e'.trans (Equiv.prodCongr labels (Equiv.refl _)), fun i => (labels.symm i).1, ?_⟩
  intro a
  change f a = (labels.symm (labels (e' a).1)).1
  rw [Equiv.symm_apply_apply]
  rfl

variable {D G : ℕ}

/-- `pos u` and `neg u` are the copy words in the block indexed by the group word `u`.
The first pairing matches copies along lines. The second permutes whole letters. -/
private structure Placement (n D G : ℕ) where
  pos : (Fin n → Fin D) → Fin n → Fin G
  neg : (Fin n → Fin D) → Fin n → Fin G
  distinct : ∀ u, pos u ≠ neg u
  lines : ∀ (m : Fin n) (u : Fin n → Fin D), ∃ e : Equiv.Perm (Fin D),
    ∀ a, pos (Function.update u m a) = neg (Function.update u m (e a))
  pairing : ∃ τ : Equiv.Perm (Fin n → Fin D), ∀ u, ∃ σ : Equiv.Perm (Fin n),
    τ u = u ∘ σ ∧ neg (τ u) = pos u ∘ σ

namespace Placement

variable (P : Placement n D G) (E : Fin q ≃ Fin D × Fin G)

private def score (u : Fin n → Fin D) (v : Fin n → Fin G) : ℝ :=
  (if v = P.pos u then 1 else 0) - (if v = P.neg u then 1 else 0)

private def table (x : Fin n → Fin q) : ℝ :=
  P.score (fun i => (E (x i)).1) (fun i => (E (x i)).2)

private theorem values (x : Fin n → Fin q) :
    P.table E x = -1 ∨ P.table E x = 0 ∨ P.table E x = 1 := by
  unfold table score
  split_ifs <;> norm_num

private theorem zero_lines : ZeroLineSums (P.table E) := by
  intro m x
  let u := fun i => (E (x i)).1
  let v := fun i => (E (x i)).2
  obtain ⟨e, he⟩ := P.lines m u
  have h (z : Fin D × Fin G) :
      P.table E (Function.update x m (E.symm z)) =
        P.score (Function.update u m z.1) (Function.update v m z.2) := by
    change P.score ((fun a => (E a).1) ∘ Function.update x m (E.symm z))
      ((fun a => (E a).2) ∘ Function.update x m (E.symm z)) = _
    rw [Function.comp_update, Function.comp_update, E.apply_symm_apply]
    rfl
  rw [← E.symm.sum_comp (fun a => P.table E (Function.update x m a))]
  simp only [h, Fintype.sum_prod_type, score, sum_sub_distrib, sub_eq_zero]
  simp_rw [he]
  exact Equiv.sum_comp e (fun a => ∑ b, if Function.update v m b = P.neg (Function.update u m a)
    then (1 : ℝ) else 0)

/-- Reindex all words by their group and copy coordinates. -/
private theorem sum_words {R : Type} [AddCommMonoid R] (F : (Fin n → Fin q) → R) :
    ∑ x, F x = ∑ u : Fin n → Fin D, ∑ v : Fin n → Fin G, F (fun i => E.symm (u i, v i)) := by
  let e := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin D) (fun _ => Fin G)).symm.trans
    (Equiv.arrowCongr (Equiv.refl _) E.symm)
  rw [← e.sum_comp F, Fintype.sum_prod_type]
  rfl

private theorem table_block (u : Fin n → Fin D) (v : Fin n → Fin G) :
    P.table E (fun i => E.symm (u i, v i)) = P.score u v := by
  simp only [table, E.apply_symm_apply]

private theorem invisible : StochLinearInvisible (P.table E) := by
  intro p
  let F := fun (u : Fin n → Fin D) (v : Fin n → Fin G) => ∏ i, p (E.symm (u i, v i))
  rw [sum_words E]
  simp only [P.table_block E, score, mul_sub, mul_ite, mul_one, mul_zero,
    sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sub_eq_zero]
  change ∑ u, F u (P.pos u) = ∑ u, F u (P.neg u)
  obtain ⟨τ, hτ⟩ := P.pairing
  rw [← Equiv.sum_comp τ (fun u => F u (P.neg u))]
  refine sum_congr rfl fun u _ => ?_
  obtain ⟨σ, hu, hv⟩ := hτ u
  rw [hv, hu]
  exact (Equiv.prod_comp σ (fun i => p (E.symm (u i, P.pos u i)))).symm

/-- The sum of any test function in one block is independent of the group word. -/
private def blockSum (n G : ℕ) (φ : ℝ → ℝ) : ℝ :=
  (G : ℝ) ^ n * φ 0 + (φ 1 - φ 0) + (φ (-1) - φ 0)

private theorem test_sum (φ : ℝ → ℝ) (u : Fin n → Fin D) :
    ∑ v, φ (P.score u v) = blockSum n G φ := by
  have he (v : Fin n → Fin G) :
      φ (P.score u v) = φ 0 + (if v = P.pos u then φ 1 - φ 0 else 0) +
        (if v = P.neg u then φ (-1) - φ 0 else 0) := by
    by_cases hp : v = P.pos u
    · subst v
      simp [score, P.distinct u]
    by_cases hn : v = P.neg u
    · simp [score, hn, (P.distinct u).symm]
    simp [score, hp, hn]
  simp only [he, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, blockSum]

private theorem support : #{x | P.table E x ≠ 0} = 2 * D ^ n := by
  let φ := fun t : ℝ => if t ≠ 0 then (1 : ℝ) else 0
  have h : ∑ x, φ (P.table E x) = 2 * (D : ℝ) ^ n := by
    rw [sum_words E]
    simp only [table_block, P.test_sum, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    norm_num [blockSum, φ]
    ring
  unfold φ at h
  rw [sum_boole] at h
  exact_mod_cast h

omit [Fintype C] [DecidableEq C] in
private theorem tested_output (color : Fin D → C) (hf : ∀ a, f a = color (E a).1)
    (L : (Fin n → C) → ℝ) (φ : ℝ → ℝ) :
    ∑ x, L (fun i => f (x i)) * φ (P.table E x) =
      (∑ u : Fin n → Fin D, L (fun i => color (u i))) * blockSum n G φ := by
  rw [sum_words E, sum_mul]
  simp only [table_block, hf, E.apply_symm_apply, ← mul_sum, P.test_sum]

omit [Fintype C] in
private theorem output_card (f : Fin q → C) (y : Fin n → C) :
    (∑ x : Fin n → Fin q, if (fun i => f (x i)) = y then (1 : ℝ) else 0) =
      ∏ i, (k f (y i) : ℝ) := by
  have he : (univ.filter fun x : Fin n → Fin q => (fun i => f (x i)) = y) =
      Fintype.piFinset (fun i => univ.filter fun a => f a = y i) := by
    ext x
    simp [Fintype.mem_piFinset, funext_iff]
  rw [sum_boole, he, Fintype.card_piFinset, Nat.cast_prod]
  rfl

omit [Fintype C] in
private theorem blind (color : Fin D → C) (hf : ∀ a, f a = color (E a).1) :
    FullBlind f (P.table E) := by
  intro θ y
  let L := fun z : Fin n → C => if z = y then (1 : ℝ) else 0
  let φ := fun t : ℝ => Real.exp (θ * t)
  have he := P.tested_output E color hf L φ
  have hL := P.tested_output E color hf L (fun _ => 1)
  have hφ := P.tested_output E color hf (fun _ => 1) φ
  have h1 := P.tested_output E color hf (fun _ => 1) (fun _ => 1)
  simp only [L, φ, ite_mul, one_mul, zero_mul] at he
  simp only [L, mul_one, output_card] at hL
  simp only [φ, one_mul] at hφ
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, mul_one] at h1 hφ
  rw [he, output_card color, h1, hL, hφ]
  ring

end Placement

/-! ## The cycle construction -/

private theorem cycle_coloring [NeZero D] (hn : 2 ≤ n) (hd : 2 ≤ D)
    (h : 3 ≤ n ∨ Even D) :
    ∃ c : Fin D → Fin n, ∀ i, c i ≠ c (i + 1) := by
  rw [Nat.even_iff] at h
  let c (i : Fin D) : Fin n :=
    ⟨if D % 2 = 1 ∧ i.val + 1 = D then 2 else i.val % 2, by split <;> omega⟩
  refine ⟨c, fun i => Fin.ne_of_val_ne ?_⟩
  dsimp only [c]
  by_cases hi : i.val + 1 = D
  · rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hd, hi, Nat.mod_self]
    split_ifs <;> omega
  · rw [Fin.val_add_one_of_lt' (by omega : i.val + 1 < D)]
    split_ifs <;> omega

private theorem fin_one_ne_zero [NeZero G] (hg : 2 ≤ G) : (1 : Fin G) ≠ 0 := by
  apply Fin.ne_of_val_ne
  rw [Fin.val_one', Nat.mod_eq_of_lt hg, Fin.val_zero]
  decide

/-- Only the axis selected by the coloring uses the second copy. -/
private def marked [NeZero G] (a : Fin n) (i : Fin n) : Fin G := if i = a then 1 else 0

private theorem cyclic_placement [NeZero D] [NeZero G] (hn : 2 ≤ n) (hd : 2 ≤ D)
    (hg : 2 ≤ G) (h : 3 ≤ n ∨ Even D) : Nonempty (Placement n D G) := by
  obtain ⟨c, hc⟩ := cycle_coloring hn hd h
  let H := fun u : Fin n → Fin D => ∑ i, u i
  let σ := fun u => Equiv.swap (c (H u)) (c (H u + 1))
  let T := fun u => u ∘ σ u
  have hH (u) : H (T u) = H u := Equiv.sum_comp (σ u) u
  have hT : Function.Involutive T := by
    intro u
    change T u ∘ σ (T u) = u
    have hs : σ (T u) = σ u := by simp only [σ, hH]
    rw [hs]
    funext i
    simp only [T, Function.comp_apply, σ, Equiv.swap_apply_self]
  refine ⟨⟨fun u => marked (c (H u)), fun u => marked (c (H u + 1)), ?_, ?_, ?_⟩⟩
  · intro u he
    have he' := congrFun he (c (H u))
    simp only [marked, hc, ite_false, ite_true] at he'
    exact fin_one_ne_zero hg he'
  · intro m u
    refine ⟨Equiv.subRight 1, fun a => ?_⟩
    have he : H (Function.update u m (a - 1)) + 1 = H (Function.update u m a) := by
      unfold H
      rw [sum_update_of_mem (mem_univ m), sum_update_of_mem (mem_univ m),
        add_right_comm, sub_add_cancel]
    rw [Equiv.subRight_apply, he]
  · refine ⟨hT.toPerm T, fun u => ⟨σ u, rfl, ?_⟩⟩
    change marked (G := G) (c (H (T u) + 1)) = marked (c (H u)) ∘ σ u
    rw [hH]
    funext i
    simp only [marked, Function.comp_apply, σ, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

/-! ## Two axes and an odd number of groups -/

section OddPairs
variable [NeZero D] [NeZero G]

/-- Copy pair of the positive arc from group `i` to group `i + s`.
Differences `0, 1, D-1` give the three sides of the oriented triangles.
For steps from `2` to `(D-1)/2` the forward chord uses copy zero and
the backward chord uses copy one. -/
private def arc (s : Fin D) : Fin 2 → Fin G :=
  if s = 0 then ![0, 1]
  else if s = 1 then ![1, 0]
  else if s.val = D - 1 ∨ s.val ≤ (D - 1) / 2 then ![0, 0]
  else ![1, 1]

private def flipAxes : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- Reversing the copy pair exchanges the first two triangle differences
and fixes all diagonal copy pairs. -/
private theorem arc_flip (hd : 2 ≤ D) (s : Fin D) :
    arc (G := G) (Equiv.swap 0 1 s) = arc s ∘ flipAxes := by
  have h10 := fin_one_ne_zero hd
  by_cases h0 : s = 0
  · subst s
    funext i
    fin_cases i <;> simp [arc, flipAxes, h10]
  by_cases h1 : s = 1
  · subst s
    funext i
    fin_cases i <;> simp [arc, flipAxes, h10]
  rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
  simp only [arc, h0, h1, ite_false]
  split <;> funext i <;> fin_cases i <;> simp [flipAxes]

private theorem arc_distinct (hd : 2 ≤ D) (hg : 2 ≤ G) (ho : Odd D) (s : Fin D) :
    arc (G := G) s ≠ arc (-s) ∘ flipAxes := by
  rw [Nat.odd_iff] at ho
  intro he
  have hz : s = 0 ↔ s.val = 0 := by simp
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp only [Function.comp_apply, flipAxes, Equiv.swap_apply_left, Equiv.swap_apply_right,
    arc, Fin.ext_iff, Fin.val_neg, hz, Fin.val_one', Nat.mod_eq_of_lt hd, Fin.val_zero] at h0 h1
  split_ifs at h0 h1 <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_one', Nat.mod_eq_of_lt hg, Fin.val_zero] at h0 h1 <;> omega

private def diff (u : Fin 2 → Fin D) := u 1 - u 0

omit [NeZero G] in
private theorem diff_perm (m : Fin 2) (u : Fin 2 → Fin D) :
    ∃ e : Equiv.Perm (Fin D), ∀ a, diff (Function.update u m a) = e a := by
  fin_cases m
  · exact ⟨Equiv.subLeft (u 1), fun a => by simp [diff]⟩
  · exact ⟨Equiv.subRight (u 0), fun a => by simp [diff]⟩

private theorem odd_placement (hd : 2 ≤ D) (hg : 2 ≤ G) (ho : Odd D) :
    Nonempty (Placement 2 D G) := by
  refine ⟨⟨fun u => arc (diff u), fun u => arc (-diff u) ∘ flipAxes,
    fun u => arc_distinct hd hg ho (diff u), ?_, ?_⟩⟩
  · intro m u
    -- Varying the free group runs through every difference. Pair difference
    -- s with -swap(0,1)(s) so the reversed arc has the original copies.
    obtain ⟨e, he⟩ := diff_perm m u
    refine ⟨((e.trans (Equiv.swap 0 1)).trans (Equiv.neg _)).trans e.symm, fun a => ?_⟩
    rw [he, he]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.neg_apply, neg_neg,
      arc_flip hd, Function.comp_assoc]
    funext i
    simp only [Function.comp_apply, flipAxes, Equiv.swap_apply_self]
  · let T := fun u : Fin 2 → Fin D => u ∘ flipAxes
    have hT : Function.Involutive T := by
      intro u
      funext i
      simp only [T, Function.comp_apply, flipAxes, Equiv.swap_apply_self]
    refine ⟨hT.toPerm T, fun u => ⟨flipAxes, rfl, ?_⟩⟩
    have he : -diff (T u) = diff u := by
      simp only [diff, T, Function.comp_apply, flipAxes, Equiv.swap_apply_left,
        Equiv.swap_apply_right, neg_sub]
    change arc (G := G) (-diff (T u)) ∘ flipAxes = _
    rw [he]

end OddPairs

/-- The minimum is attained with just two signed cells in every group block.
The same table works for both observation schemes. -/
theorem gcd_sufficiency_exact_support (hq : 2 ≤ q) (hn : 2 ≤ n)
    (hr : 2 ≤ Fintype.card C) (hk : ∀ j, 0 < k f j) (hg : 2 ≤ g f) :
    ∃ w : (Fin n → Fin q) → ℝ,
      (∀ x, w x = -1 ∨ w x = 0 ∨ w x = 1) ∧
      ZeroLineSums w ∧ StochLinearInvisible w ∧ FullBlind f w ∧ PooledFullBlind f w ∧
      #{x | w x ≠ 0} = 2 * d f ^ n := by
  obtain ⟨E, color, hf⟩ := split_letters hg
  have hg' := Nat.pos_of_dvd_of_pos (g_dvd_q f) (show 0 < q by omega)
  have hd : 2 ≤ d f := (Nat.le_div_iff_mul_le hg').mpr (two_mul_g_le hr hk)
  let : NeZero (g f) := ⟨hg'.ne'⟩
  let : NeZero (d f) := ⟨by omega⟩
  have hex : Nonempty (Placement n (d f) (g f)) := by
    by_cases h : 3 ≤ n ∨ Even (d f)
    · exact cyclic_placement hn hd hg h
    · push Not at h
      obtain rfl : n = 2 := by omega
      exact odd_placement hd hg (Nat.not_even_iff_odd.mp h.2)
  obtain ⟨P⟩ := hex
  have hb := P.blind E color hf
  exact ⟨P.table E, P.values E, P.zero_lines E, P.invisible E, hb, hb.pooled, P.support E⟩

/-- The existence threshold is identical for ordered and pooled outputs. -/
theorem exists_blind_iff (hq : 2 ≤ q) (hn : 2 ≤ n)
    (hr : 2 ≤ Fintype.card C) (hk : ∀ j, 0 < k f j) :
    ((∃ w : (Fin n → Fin q) → ℝ, ZeroLineSums w ∧ (∃ x, w x ≠ 0) ∧ FullBlind f w) ↔
      2 ≤ g f) ∧
    ((∃ w : (Fin n → Fin q) → ℝ, ZeroLineSums w ∧ (∃ x, w x ≠ 0) ∧ PooledFullBlind f w) ↔
      2 ≤ g f) := by
  have ht (hg : 2 ≤ g f) :
      ∃ w : (Fin n → Fin q) → ℝ, ZeroLineSums w ∧ (∃ x, w x ≠ 0) ∧ FullBlind f w := by
    obtain ⟨w, _, hl, _, hb, _, hs⟩ := gcd_sufficiency_exact_support hq hn hr hk hg
    have hd : 2 ≤ d f := (Nat.le_div_iff_mul_le (by omega : 0 < g f)).mpr (two_mul_g_le hr hk)
    have hpos : 0 < #{x | w x ≠ 0} := by
      rw [hs]
      exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    exact ⟨w, hl, ⟨x, (mem_filter.mp hx).2⟩, hb⟩
  refine ⟨⟨?_, ht⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨w, hl, hw, hb⟩
    exact (gcd_necessity_and_min_support hq hn hr hk hl hw hb.pooled).1
  · rintro ⟨w, hl, hw, hb⟩
    exact (gcd_necessity_and_min_support hq hn hr hk hl hw hb).1
  · intro hg
    obtain ⟨w, hl, hw, hb⟩ := ht hg
    exact ⟨w, hl, hw, hb.pooled⟩

#print axioms FullBlind.pooled
#print axioms fullBlind_iff_level_counts
#print axioms mono_blind_implies_level_div
#print axioms g_dvd_q
#print axioms level_card_dvd
#print axioms gcd_necessity_and_min_support
#print axioms prime_forbids_full_blindness
#print axioms gcd_sufficiency_exact_support
#print axioms exists_blind_iff

end DetectionOrders

