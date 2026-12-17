import Rocket.Rate

namespace Rocket.Witness
open Finset
noncomputable section
abbrev T := Fin 3
abbrev Bits := Fin 3 → Bool

def cycle (i j : T) : ℝ := ![![0,1,-1],![-1,0,1],![1,-1,0]] i j
def w (x : Trip) : ℝ := cycle (x 0) (x 1) * ![1,-1,0] (x 2)
def flat (_ : Trip) : ℝ := 1/27
def s : Equiv.Perm T := Equiv.swap 0 1

def words : (T × T × T) ≃ Trip where
  toFun x := ![x.1,x.2.1,x.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i <;> rfl

theorem enumerate (f : Trip → ℝ) :
    ∑ x, f x = ∑ a : T, ∑ b : T, ∑ c : T, f ![a,b,c] := by
  rw [← Equiv.sum_comp words f]
  simp only [Fintype.sum_prod_type]
  rfl

theorem unit : UnitMove w := by
  intro x
  unfold w
  generalize x 0 = i
  generalize x 1 = j
  generalize x 2 = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [cycle]

theorem anti (x : Trip) : w (x ∘ s) = -w x := by
  have hc (i j : T) : cycle j i = -cycle i j := by
    fin_cases i <;> fin_cases j <;> simp [cycle]
  change cycle (x 1) (x 0) * ![1,-1,0] (x 2) = - (cycle (x 0) (x 1) * ![1,-1,0] (x 2))
  rw [hc,neg_mul]

theorem lines : Lines w := by
  have h₁ (i : T) : cycle 0 i + cycle 1 i + cycle 2 i = 0 := by
    fin_cases i <;> simp [cycle]
  have h₂ (i : T) : cycle i 0 + cycle i 1 + cycle i 2 = 0 := by
    fin_cases i <;> simp [cycle]
  intro i x
  fin_cases i
  · simp [Fin.sum_univ_three,w,← add_mul,h₁]
  · simp [Fin.sum_univ_three,w,← add_mul,h₂]
  · simp [Fin.sum_univ_three,w]

theorem flat_prob : Prob flat := by
  constructor
  · intro x
    norm_num [flat]
  · norm_num [enumerate,Fin.sum_univ_three,flat]

theorem flat_lines : Lines (flat*w) := by
  intro i x
  simp only [Pi.mul_apply,flat,← mul_sum,lines i x,mul_zero]

theorem flat_center : first flat w 1 = 0 := weighted_center s (fun _ => rfl) anti

theorem flat_blind (a : T → ℝ) (y : Bits) : first flat w (response a y) = 0 :=
  weighted_blind s (fun _ => rfl) anti flat_lines a y

def pair (a : T → ℝ) (x : Trip) := a (x 0) * a (x 1)
def spread (a : T → ℝ) :=
  (a 0 - a 1)^2 + (a 0 - a 2)^2 + (a 1 - a 2)^2

theorem marginal_pair (a : T → ℝ) (x : Trip) :
    pair a x = response a ![true,true,false] x + response a ![true,true,true] x := by
  simp [pair,response,channel,bern,Fin.prod_univ_three]
  ring

theorem pair_score (a : T → ℝ) : first flat w (pair a) = 0 := by
  have h := flat_blind a ![true,true,false]
  have e := flat_blind a ![true,true,true]
  simp only [first,marginal_pair,mul_add,sum_add_distrib] at *
  rw [h,e,add_zero]

set_option maxHeartbeats 3000000 in
theorem pair_bend (a : T → ℝ) : bend flat w (pair a) = -(2/81) * spread a := by
  unfold bend second avg
  simp only [enumerate,Fin.sum_univ_three,Pi.one_apply]
  norm_num [flat,w,cycle,pair,spread]
  ring

theorem generic_curvature (a : T → ℝ) (h : ¬ (a 0 = a 1 ∧ a 0 = a 2)) :
    HasDerivAt (deriv (tilt flat w (pair a))) (-(2/81) * spread a) 0 ∧
    -(2/81) * spread a < 0 := by
  constructor
  · rw [← pair_bend]
    exact curvature flat_prob.1 flat_prob.2 unit flat_center (pair_score a)
  · apply mul_neg_of_neg_of_pos (by norm_num)
    unfold spread
    by_cases e : a 0 = a 1
    · have h' : a 0 ≠ a 2 := fun he => h ⟨e,he⟩
      have := sq_pos_of_ne_zero (sub_ne_zero.mpr h')
      positivity
    · have := sq_pos_of_ne_zero (sub_ne_zero.mpr e)
      positivity

theorem visible_cell (a : T → ℝ) (h : ¬ (a 0 = a 1 ∧ a 0 = a 2)) :
    ∃ b : Bits, bend flat w (response a b) ≠ 0 := by
  by_contra! hall
  have e : bend flat w (pair a) =
      bend flat w (response a ![true,true,false]) +
      bend flat w (response a ![true,true,true]) := by
    simp only [bend,second,avg,marginal_pair,mul_add,sum_add_distrib]
    ring
  rw [pair_bend,hall,hall] at e
  linarith [(generic_curvature a h).2]

theorem pos_channel (a : T → ℝ) (ha : ∀ i, a i ∈ Set.Ioo (0:ℝ) 1) (x : Trip) (b : Bits) :
    0 < response a b x := by
  unfold response channel
  apply prod_pos
  intro i _
  unfold bern
  split
  · exact (ha _).1
  · exact sub_pos.mpr (ha _).2

theorem canonical_rate (a : T → ℝ) (ha : ∀ i, a i ∈ Set.Ioo (0:ℝ) 1)
    (h : ¬ (a 0 = a 1 ∧ a 0 = a 2)) :
    let P := fun i : Bits => avg flat (response a i)
    let d := fun i : Bits => bend flat w (response a i)
    ∃ b : Bits, d b ≠ 0 ∧ ∀ t : ℝ, t^2 ≤ 1 → ∀ N : ℕ,
    let Q := observed flat w (response a) t
    (∀ φ : (Fin N → Bits) → ℝ, valid φ →
      1 - √(N * t^4 * energy P d) ≤ risk (sample P N) (sample Q N) φ) ∧
    risk (sample P N) (sample Q N) (lr (sample P N) (sample Q N)) ≤
      1 / (1 + N * (t^4 / 16 * d b ^ 2 / 8)) := by
  intro P d
  obtain ⟨b,hb⟩ := visible_cell a h
  have hk (x : Trip) : Prob (fun b : Bits => response a b x) :=
    ⟨fun y => (pos_channel a ha x y).le,normalized a x⟩
  have hp (y : Bits) : 0 < avg flat (response a y) :=
    sum_pos (fun x _ => mul_pos (by norm_num [flat]) (pos_channel a ha x y)) univ_nonempty
  exact ⟨b,hb,fun _ ht N => fourth_root flat_prob unit flat_center hk (flat_blind a) hp ht b N⟩

/-- Two extra units on a swap orbit break the weighted line condition. -/
def skew (x : Trip) : ℝ :=
  if (x 0 = 0 ∧ x 1 = 1 ∨ x 0 = 1 ∧ x 1 = 0) ∧ x 2 = 0 then 2/29 else 1/29

theorem exchangeable (x : Trip) : skew (x ∘ s) = skew x := by
  unfold skew
  change (if (x 1 = 0 ∧ x 0 = 1 ∨ x 1 = 1 ∧ x 0 = 0) ∧ x 2 = 0 then _ else _) = _
  congr 1
  all_goals first | rfl | apply propext; tauto

set_option maxHeartbeats 3000000 in
theorem counter_score :
    (∀ x, 0 < skew x) ∧ (∑ x, skew x = 1) ∧
    deriv (tilt skew w (response ![1,0,0] ![true,false,true])) 0 = 1/29 := by
  have hn : ∑ x, skew x = 1 := by norm_num [enumerate,Fin.sum_univ_three,skew]
  refine ⟨fun x => by unfold skew; split <;> norm_num,hn,?_⟩
  rw [(tilt_derivative _ _ _ hn).deriv,weighted_center s exchangeable anti,mul_zero,sub_zero]
  unfold first
  rw [enumerate]
  norm_num [Fin.sum_univ_three,skew,w,cycle,response,channel,bern,Fin.prod_univ_three]
end
end Rocket.Witness
