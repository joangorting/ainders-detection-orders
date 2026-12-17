import Rocket.Singleton

/-! Singleton curvature and a balanced channel that erases the entire tilt. -/

namespace Rocket.BalancedBlind
open Finset Real
noncomputable section

def uniform {A : Type} [Fintype A] (_ : A) : ℝ := 1 / Fintype.card A

theorem uniform_prob {A : Type} [Fintype A] [Nonempty A] : Prob (uniform (A := A)) := by
  have h : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  exact ⟨fun _ => (div_pos one_pos h).le, by simp [uniform, h.ne']⟩

/-- Apply Cauchy–Schwarz off the isolated cell, then restore its contribution. -/
theorem isolated_energy {B : Type} [Fintype B] {P d : B → ℝ} (b : B)
    (hp : ∀ y, 0 < P y) (hn : ∑ y, P y = 1) (hz : ∑ y, d y = 0)
    {D m : ℝ} (hD : 1 < D) (hb : P b = 1 / D) (hd : d b = -(P b * m)) :
    m ^ 2 / (D - 1) ≤ energy P d := by
  classical
  have cs := sq_sum_div_le_sum_sq_div (univ.erase b) d (g := P) (fun i _ => hp i)
  rw [sum_erase_eq_sub (mem_univ b), sum_erase_eq_sub (mem_univ b), hz, hn, hd] at cs
  unfold energy
  rw [← sum_erase_add _ _ (mem_univ b), hd]
  refine le_trans (le_of_eq ?_) (add_le_add_left cs _)
  rw [hb]
  have h : 0 < D := by linarith
  have h' : 0 < D - 1 := by linarith
  field_simp
  ring

section Shared
variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q]

theorem uniform_first (w : (I → Q) → ℝ) (p : Q → ℝ) (y : I → Bool) :
    first uniform w (response p y) = (1 / (Fintype.card (I → Q) : ℝ)) *
      push w p y := by
  simp only [first, uniform, push, contract, mul_sum, mul_assoc]
  rfl

variable [Nontrivial Q] [DecidableEq Q]

/-- At the uniform null each singleton output has positive mass. -/
theorem singleton_pos (a : Q) (y : I → Bool) :
    0 < avg uniform (response (singletonMap a) y) := by
  obtain ⟨b, hb⟩ := exists_ne a
  let x : I → Q := fun i => if y i then a else b
  have hx : response (singletonMap a) y x = 1 := by
    apply prod_eq_one
    intro i _
    cases h : y i <;> simp [bern, singletonMap, x, h, hb]
  have hu (z : I → Q) : 0 < uniform z := by unfold uniform; positivity
  refine sum_pos' (fun z _ => mul_nonneg (hu z).le ?_) ⟨x, mem_univ _, by rw [hx, mul_one]; exact hu x⟩
  apply prod_nonneg
  intro i _
  unfold bern singletonMap
  split_ifs <;> norm_num

/-- The variance of the conditional second moment is the energy of the bends.
The bound holds for every singleton, with no restriction on the magnitudes of w. -/
theorem singleton_variance [Nonempty I] {w : (I → Q) → ℝ} (h : w ≠ 0) (hl : Lines w)
    (hi : ∀ s : Finset Q, push w (det s) = 0) (a : Q) :
    let K := response (I := I) (singletonMap a)
    let L := (second uniform w 1) ^ 2 / ((Fintype.card Q : ℝ) ^ Fintype.card I - 1)
    0 < L ∧ L ≤ energy (fun y => avg uniform (K y)) (fun y => bend uniform w (K y)) := by
  intro K L
  let b : I → Bool := fun _ => true
  have hc : first uniform w 1 = 0 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    simp only [first, uniform, Pi.one_apply, mul_one, ← mul_sum]
    rw [show ∑ x, w x = 0 by simpa using drop_axis hl i (fun _ => 1) (by intros; rfl), mul_zero]
  have hs : first uniform w (K b) = 0 := by
    have e : singletonMap a = det {a} := by ext; simp [singletonMap, det]
    simp only [K, uniform_first, e, hi, Pi.zero_apply, mul_zero]
  obtain ⟨hd, hn⟩ := singleton_bend uniform_prob (by intro x; unfold uniform; positivity) h hc a hs
  have hD : 1 < (Fintype.card Q : ℝ) ^ Fintype.card I :=
    one_lt_pow₀ (by exact_mod_cast Fintype.one_lt_card) Fintype.card_pos.ne'
  constructor
  · have hm : second uniform w 1 ≠ 0 := by intro he; simp [he] at hn
    exact div_pos (sq_pos_of_ne_zero hm) (sub_pos.mpr hD)
  have hp : ∑ y, avg uniform (K y) = 1 := by
    unfold avg
    rw [sum_comm]
    simp only [K, response, ← mul_sum, normalized, mul_one]
    exact uniform_prob.2
  have hz : ∑ y, bend uniform w (K y) = 0 := by
    simp only [bend, sum_sub_distrib, ← sum_mul, hp, one_mul]
    unfold second
    rw [sum_comm]
    simp only [K, response, ← mul_sum, normalized, Pi.one_apply, sub_self]
  have hb : avg uniform (K b) = uniform (fun _ : I => a) := by
    simp [avg, K, b, singleton_event]
  apply isolated_energy b (singleton_pos a) hp hz hD
  · rw [hb, uniform, Fintype.card_fun, Nat.cast_pow]
  · rw [hb]
    exact (general_bend uniform_prob hc (K b)).unique hd

end Shared

/-! The four-cycle on two axes. -/

abbrev Word := Fin 2 → Fin 4
abbrev Bits := Fin 2 → Bool

def M (a b : Fin 4) : ℝ :=
  ![![0,1,0,-1], ![-1,0,1,0], ![0,-1,0,1], ![1,0,-1,0]] a b

def move (x : Word) : ℝ := M (x 0) (x 1)

theorem M_ne_zero : M ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  norm_num [M] at this

theorem skew (a b : Fin 4) : M a b = -M b a := by
  fin_cases a <;> fin_cases b <;> simp [M]

theorem row_sum (a : Fin 4) : ∑ b, M a b = 0 := by
  fin_cases a <;> norm_num [Fin.sum_univ_four, M]

theorem col_sum (b : Fin 4) : ∑ a, M a b = 0 := by
  simp_rw [skew _ b, sum_neg_distrib, row_sum, neg_zero]

theorem lines : Lines move := by
  intro i x
  fin_cases i
  · simpa [move] using col_sum (x 1)
  · simpa [move] using row_sum (x 0)

theorem anti (x : Word) : move (x ∘ Equiv.swap 0 1) = -move x := skew (x 1) (x 0)

/-- Encode the true row of a deterministic binary channel. -/
def bit (f : Fin 4 → Bool) (a : Fin 4) : ℝ := if f a then 1 else 0

theorem additive_blind (f : Fin 4 → Bool) : push move (bit f) = 0 :=
  antisymmetric lines (Equiv.swap 0 1) anti _

def f_0011 : Fin 4 → Bool := ![false, false, true, true]

theorem enumerate (g : Word → ℝ) :
    ∑ x, g x = ∑ a : Fin 4, ∑ b : Fin 4, g ![a,b] := by
  let e : (Fin 4 × Fin 4) ≃ Word :=
    ⟨fun p => ![p.1,p.2], fun x => (x 0, x 1), fun _ => rfl,
      by intro x; ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp g, Fintype.sum_prod_type]
  rfl

/-- Each of the four blocks has two zeros and one of each sign. -/
theorem block_sum (y : Bits) (g : ℝ → ℝ) :
    ∑ x, response (bit f_0011) y x * g (move x) = 2 * g 0 + g 1 + g (-1) := by
  rw [enumerate]
  cases h₀ : y 0 <;> cases h₁ : y 1 <;>
    simp [Fin.sum_univ_four, response, channel, Fin.prod_univ_two, bern, bit,
      f_0011, move, M, h₀, h₁] <;> ring

theorem block_exp (y : Bits) (t : ℝ) :
    raw uniform move (response (bit f_0011) y) t = (2 + exp t + exp (-t)) / 16 := by
  simp only [raw, uniform, mul_assoc, ← mul_sum]
  rw [block_sum y (fun z => exp (t * z))]
  norm_num [Word, Fintype.card_fun]
  ring

theorem total_sum (g : ℝ → ℝ) :
    ∑ x, g (move x) = 4 * (2 * g 0 + g 1 + g (-1)) := by
  rw [enumerate]
  simp [Fin.sum_univ_four, move, M]
  ring

/-- Equality of the entire observed distribution, for all real tilts. -/
theorem all_order_blind (t : ℝ) :
    observed uniform move (response (bit f_0011)) t = fun _ => 1 / 4 := by
  funext y
  have hz : raw uniform move 1 t = (2 + exp t + exp (-t)) / 4 := by
    simp only [raw, uniform, Pi.one_apply, mul_one, ← mul_sum]
    rw [total_sum (fun z => exp (t * z))]
    norm_num [Word, Fintype.card_fun]
    ring
  rw [observed, tilt, block_exp, hz, div_eq_iff (by positivity)]
  ring

/-- The all-true cell bends down for every choice of isolated letter. -/
theorem singleton_curvature (a : Fin 4) :
    let k := response (I := Fin 2) (singletonMap a) (fun _ => true)
    HasDerivAt (deriv (tilt uniform move k)) (-(1 / 32)) 0 ∧
      deriv (deriv (tilt uniform move k)) 0 < 0 := by
  intro k
  have h : move ≠ 0 := by
    intro he
    exact M_ne_zero (by funext i j; exact congrFun he ![i,j])
  have hc : first uniform move 1 = 0 :=
    weighted_center (Equiv.swap 0 1) (fun _ => rfl) anti
  have hs : first uniform move k = 0 := by
    rw [uniform_first, antisymmetric lines (Equiv.swap 0 1) anti]
    simp
  have hm : second uniform move 1 = 1 / 2 := by
    simp only [second, uniform, Pi.one_apply, mul_one, ← mul_sum]
    rw [total_sum (fun z => z ^ 2)]
    norm_num [Word, Fintype.card_fun]
  obtain ⟨hd, hn⟩ := singleton_bend uniform_prob (by intro x; unfold uniform; positivity) h hc a hs
  refine ⟨?_, hd.deriv.symm ▸ hn⟩
  norm_num [hm, uniform, Word, Fintype.card_fun] at hd
  exact hd

end
end Rocket.BalancedBlind
