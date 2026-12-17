import Rocket.Rate

namespace Rocket
open Finset Real
noncomputable section
variable {A : Type} [Fintype A] {p w : A → ℝ}

theorem tilted_slope (p w k : A → ℝ) (t : ℝ) :
    HasDerivAt (raw p w k) (raw p w (k*w) t) t := by
  unfold raw
  apply HasDerivAt.fun_sum
  intro i _
  convert (((hasDerivAt_id' t).mul_const (w i)).exp.const_mul (p i * k i)) using 1
  simp only [Pi.mul_apply]
  ring

theorem general_bend (hp : Prob p) (hc : first p w 1 = 0)
    (k : A → ℝ) : HasDerivAt (deriv (tilt p w k)) (bend p w k) 0 := by
  have hn : raw p w 1 0 = 1 := by simp [raw,hp.2]
  have hz (t : ℝ) : raw p w 1 t ≠ 0 := by
    intro he
    have H := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun x => p x * (1 : A → ℝ) x * exp (t*w x))
      (fun x _ => mul_nonneg (mul_nonneg (hp.1 x) zero_le_one) (exp_pos _).le)).mp he
    have h : ∑ x, p x = 0 := sum_eq_zero fun x hx => by
      simpa only [Pi.one_apply,mul_one] using
        (mul_eq_zero.mp (H x hx)).resolve_right (exp_pos _).ne'
    linarith [hp.2]
  have he : deriv (tilt p w k) = fun t =>
      (raw p w (k*w) t * raw p w 1 t - raw p w k t * raw p w (1*w) t) /
        raw p w 1 t ^2 := by
    funext t
    exact ((tilted_slope p w k t).fun_div (tilted_slope p w 1 t) (hz t)).deriv
  rw [he]
  have H := (((raw_derivative p w (k*w)).mul (raw_derivative p w 1)).sub
    ((raw_derivative p w k).mul (raw_derivative p w (1*w)))).div
    ((raw_derivative p w 1).pow 2) (by simp [hn])
  have hd (g : A → ℝ) : first p w (g*w) = second p w g := by
    exact sum_congr rfl fun x _ => by simp only [Pi.mul_apply]; ring
  have h₀ (g : A → ℝ) : raw p w (g*w) 0 = first p w g := by
    simp [raw,first,mul_comm,mul_left_comm]
  have h₁ : raw p w k 0 = avg p k := by simp [raw,avg]
  simp only [hd,h₀,h₁,hn,hc,one_pow,mul_one,mul_zero,Pi.pow_apply,add_zero,zero_add,sub_zero,
    div_one] at H
  exact H

variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]

def singletonMap (a : Q) (b : Q) : ℝ := if b = a then 1 else 0

omit [DecidableEq I] [Fintype Q] in
theorem singleton_event (a : Q) (x : I → Q) :
    response (singletonMap a) (fun _ => true) x =
      if x = (fun _ => a) then 1 else 0 := by
  simp [response,channel,bern,singletonMap,prod_boole,funext_iff]

theorem singleton_bend {p w : (I → Q) → ℝ} (hp : Prob p) (hpos : ∀ i, 0 < p i)
    (h : w ≠ 0) (hc : first p w 1 = 0) (a : Q)
    (hs : first p w (response (singletonMap a) (fun _ => true)) = 0) :
    let k := response (singletonMap a) (fun _ : I => true)
    HasDerivAt (deriv (tilt p w k)) (-(p (fun _ => a) * second p w 1)) 0 ∧
      -(p (fun _ => a) * second p w 1) < 0 := by
  intro k
  have hd : w (fun _ => a) = 0 := by
    simp [first,singleton_event] at hs
    exact hs.resolve_left (hpos _).ne'
  have he : bend p w k = -(p (fun _ => a) * second p w 1) := by
    unfold bend
    have h₁ : second p w k = 0 := by simp [second,k,singleton_event,hd]
    have h₂ : avg p k = p (fun _ => a) := by simp [avg,k,singleton_event]
    rw [h₁,h₂,zero_sub]
  have hm : 0 < second p w 1 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp h
    simp only [second,Pi.one_apply,mul_one]
    exact sum_pos' (fun y _ => mul_nonneg (hp.1 y) (sq_nonneg _))
      ⟨x,mem_univ _,mul_pos (hpos x) (sq_pos_of_ne_zero hx)⟩
  exact ⟨he ▸ general_bend hp hc k,neg_neg_of_pos (mul_pos (hpos _) hm)⟩
end
end Rocket
