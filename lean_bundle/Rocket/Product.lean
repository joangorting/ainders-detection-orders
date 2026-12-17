import Mathlib.Tactic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Sym.Card

/-! Block products, primitive circuits and factorial tilts. -/
namespace Rocket
open Finset
noncomputable section

def Lines {I : Type} [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
    {R : Type} [AddCommMonoid R] (z : ((i : I) → A i) → R) : Prop :=
  ∀ i u, ∑ a, z (Function.update u i a) = 0

section Tables
variable {X : Type} [Fintype X] [DecidableEq X]

def endpoint (w : X → ℤ) (j : X) (t : ℕ) (i : X) : ℕ :=
  (w i).toNat + if i = j then t else 0

def diff (x y : X → ℕ) (i : X) : ℤ := x i - (y i : ℤ)

omit [Fintype X] in
theorem endpoint_diff (w : X → ℤ) (j : X) (t : ℕ) :
    diff (endpoint w j t) (endpoint (-w) j t) = w := by
  funext i
  simp only [diff, endpoint, Pi.neg_apply]
  omega

def denom (x : X → ℕ) : ℕ := ∏ i, (x i).factorial
def weight (x : X → ℕ) : ℚ := 1 / (denom x : ℚ)

omit [DecidableEq X] in
theorem weight_pos (x : X → ℕ) : 0 < weight x := by
  have h : 0 < denom x := prod_pos fun _ _ => Nat.factorial_pos _
  unfold weight
  positivity

def base (w : X → ℤ) := ∏ i, (w i).toNat.factorial

theorem shift_denom (w : X → ℤ) (j : X) (t : ℕ) :
    denom (endpoint w j t) =
    (t + (w j).toNat).choose (w j).toNat * t.factorial * base w := by
  unfold denom base
  rw [← prod_erase_mul _ _ (mem_univ j),
      ← prod_erase_mul _ (fun i => (w i).toNat.factorial) (mem_univ j)]
  have he : (∏ i ∈ univ.erase j, (endpoint w j t i).factorial) =
      ∏ i ∈ univ.erase j, (w i).toNat.factorial :=
    prod_congr rfl fun i hi => by simp [endpoint, (mem_erase.mp hi).1]
  rw [he, show endpoint w j t j = t + (w j).toNat by simp [endpoint, add_comm],
      ← Nat.add_choose_mul_factorial_mul_factorial]
  ring

theorem likelihood (w : X → ℤ) (j : X) (t r : ℕ) (hj : w j = r) :
    weight (endpoint (-w) j t) / weight (endpoint w j t) =
      (Nat.choose (t+r) r : ℚ) * base w / base (-w) := by
  have ht : (t.factorial : ℚ) ≠ 0 := by positivity
  unfold weight
  rw [shift_denom, shift_denom]
  simp only [Pi.neg_apply, hj, Int.toNat_natCast, Int.toNat_neg_natCast, add_zero,
    Nat.choose_zero_right, one_mul, Nat.cast_mul, one_div, inv_div_inv]
  rw [mul_comm _ (t.factorial : ℚ), mul_assoc, mul_div_mul_left _ _ ht]

theorem balanced_ratio (w : X → ℤ) (j : X) (t r : ℕ) (hj : w j = r)
    (s : Equiv.Perm X) (hs : ∀ i, w (s i) = -w i) :
    weight (endpoint (-w) j t) / weight (endpoint w j t) =
      (Nat.choose (t+r) r : ℚ) := by
  have h : base (-w) = base w :=
    Fintype.prod_equiv s _ _ fun i => by simp [hs]
  have hp : 0 < base w := prod_pos fun _ _ => Nat.factorial_pos _
  rw [likelihood w j t r hj, h, mul_div_cancel_right₀ _ (by positivity)]
end Tables

abbrev Cells {D : Type} (C : D → Type) := (i : D) → C i

section Blocks
variable {I J : Type} [DecidableEq I] [DecidableEq J]
  {A : I → Type} {B : J → Type} [∀ i, Fintype (A i)] [∀ j, Fintype (B j)]
local notation "X" => Cells A
local notation "Y" => Cells B

def Circuit [Fintype I] (z : X → ℤ) : Prop :=
  Lines z ∧ (∃ b : X → ℤ, ∑ a, b a * z a = 1) ∧
  ∀ v : X → ℤ, Lines v → (∀ a, z a = 0 → v a = 0) →
    v = 0 ∨ ∀ a, v a = 0 → z a = 0

def Graver (z : Y → ℤ) : Prop :=
  z ≠ 0 ∧ Lines z ∧ ∀ d, Lines d →
    (∀ u, min 0 (z u) ≤ d u ∧ d u ≤ max 0 (z u)) → d = 0 ∨ d = z

def tensor (z : X → ℤ) (v : Y → ℤ) (p : X × Y) := z p.1 * v p.2
def BlockLines (w : X × Y → ℤ) : Prop :=
  (∀ u, Lines fun a => w (a,u)) ∧ ∀ a, Lines fun u => w (a,u)

theorem tensor_lines {z : X → ℤ} {v : Y → ℤ} (hz : Lines z) (hv : Lines v) :
    BlockLines (tensor z v) := by
  constructor
  · intro u i a
    simp [tensor, ← sum_mul, hz i a]
  · intro a i u
    simp [tensor, ← mul_sum, hv i u]

theorem proportional [Fintype I] {z : X → ℤ} (hz : Circuit z)
    (v : X → ℤ) (hv : Lines v) (sub : ∀ a, z a = 0 → v a = 0) :
    ∃ c : ℤ, ∀ a, v a = z a * c := by
  obtain ⟨hl, ⟨b,hb⟩, hmin⟩ := hz
  have hn : ∃ a, z a ≠ 0 := by
    by_contra! h
    simp [h] at hb
  obtain ⟨a,ha⟩ := hn
  let d := fun x => z a * v x - v a * z x
  have hd : Lines d := by
    intro i u
    simp only [d, sum_sub_distrib, ← mul_sum, hv i u, hl i u, mul_zero, sub_zero]
  have he : d = 0 := (hmin d hd (fun x hx => by simp [d, hx, sub x hx])).resolve_right
    (fun h => ha (h a (by simp [d, mul_comm])))
  have cross (x) : z a * v x = v a * z x := sub_eq_zero.mp (congrFun he x)
  refine ⟨∑ x, b x * v x, fun y => mul_left_cancel₀ ha ?_⟩
  have aux : z a * (∑ x, b x * v x) = v a := by
    conv => rhs; rw [← mul_one (v a), ← hb]
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun x _ => by rw [mul_left_comm, cross, mul_left_comm]
  rw [cross, mul_left_comm, aux, mul_comm]

def BothSigns (z : X → ℤ) : Prop :=
  ∀ a, (∃ b, b ≠ a ∧ 0 < z b) ∧ ∃ b, b ≠ a ∧ z b < 0

theorem trap {p n d v : ℤ} (hp : 0 < p) (hn : n < 0)
    (h₁ : p*d ≤ ((p*v).toNat : ℤ)) (h₂ : n*d ≤ ((n*v).toNat : ℤ)) :
    min 0 v ≤ d ∧ d ≤ max 0 v := by
  have ep : ((p*v).toNat : ℤ) = p * max 0 v := by
    rcases le_total v 0 with h|h
    · rw [max_eq_left h, Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le h)]
      simp
    · rw [max_eq_right h, Int.toNat_of_nonneg (mul_nonneg hp.le h)]
  have en : ((n*v).toNat : ℤ) = n * min 0 v := by
    rcases le_total v 0 with h|h
    · rw [min_eq_right h, Int.toNat_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hn.le h)]
    · rw [min_eq_left h, Int.toNat_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hn.le h)]
      simp
  rw [ep] at h₁
  rw [en] at h₂
  refine ⟨?_, (mul_le_mul_iff_right₀ hp).mp h₁⟩
  apply (mul_le_mul_iff_right₀ (neg_pos.mpr hn)).mp
  simpa only [neg_mul, neg_le_neg_iff] using h₂

theorem exact_product [Fintype I] [DecidableEq (X × Y)] [Nonempty J]
    {z : X → ℤ} {v : Y → ℤ} (hz : Circuit z) (hs : BothSigns z) (hv : Graver v)
    {j : X × Y} (hj : 0 < tensor z v j) (t : ℕ) (y : X × Y → ℕ) :
    BlockLines (diff (endpoint (tensor z v) j t) y) ↔
      y = endpoint (tensor z v) j t ∨ y = endpoint (-tensor z v) j t := by
  let w := tensor z v
  let x := endpoint w j t
  let D := diff x y
  constructor
  · intro hy
    have H : BlockLines D := hy
    have off (a) (ha : z a = 0) (u) : D (a,u) = 0 := by
      have ne (s : Y) : (a,s) ≠ j := by
        rintro rfl
        simp [tensor, ha] at hj
      let i : J := Classical.arbitrary J
      have neg (c : B i) (_ : c ∈ univ) : D (a, Function.update u i c) ≤ 0 := by
        simp [D, diff, x, endpoint, w, tensor, ha, ne]
      simpa using (sum_eq_zero_iff_of_nonpos neg).mp (H.2 a i u) (u i) (mem_univ _)
    choose d hd using fun u => proportional hz _ (H.1 u) (fun a ha => off a ha u)
    obtain ⟨⟨a,na,pa⟩,⟨b,nb,pb⟩⟩ := hs j.1
    have ld : Lines d := by
      intro i u
      apply mul_left_cancel₀ pa.ne'
      rw [mul_zero, mul_sum]
      simpa only [hd] using H.2 a i u
    have bound (u : Y) (c : X) (hc : c ≠ j.1) :
        z c * d u ≤ ((z c * v u).toNat : ℤ) := by
      have ne : (c,u) ≠ j := fun h => hc (congrArg Prod.fst h)
      have e := hd u c
      simp only [D, diff, x, endpoint, w, tensor, ite_eq_right ne, add_zero] at e
      omega
    have box (u) := trap pa pb (bound u a na) (bound u b nb)
    rcases hv.2.2 d ld box with h | h
    · left
      funext p
      have e := hd p.2 p.1
      simp only [D, diff, h, Pi.zero_apply, mul_zero] at e
      change (x p : ℤ) - y p = 0 at e
      change y p = x p
      omega
    · right
      funext p
      have e : diff x y p = w p := by
        have e' := hd p.2 p.1
        rw [h] at e'
        exact e'
      have g := congrFun (endpoint_diff w j t) p
      change (x p : ℤ) - y p = w p at e
      change (x p : ℤ) - endpoint (-w) j t p = w p at g
      change y p = endpoint (-w) j t p
      omega
  · rintro (rfl | rfl)
    · simp [BlockLines, Lines, diff]
    · rw [endpoint_diff]
      exact tensor_lines hz.1 hv.2.1
end Blocks
end
end Rocket
