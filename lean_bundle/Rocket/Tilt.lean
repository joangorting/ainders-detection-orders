import Rocket.Channels
import Rocket.Recoding

namespace Rocket
open Finset Real
noncomputable section
variable {A : Type} [Fintype A]

def avg (p k : A → ℝ) := ∑ x, p x * k x
def first (p w k : A → ℝ) := ∑ x, p x * w x * k x
def second (p w k : A → ℝ) := ∑ x, p x * w x ^ 2 * k x
def raw (p w k : A → ℝ) (t : ℝ) := ∑ x, p x * k x * exp (t * w x)
def tilt (p w k : A → ℝ) (t : ℝ) := raw p w k t / raw p w 1 t

theorem raw_derivative (p w k : A → ℝ) : HasDerivAt (raw p w k) (first p w k) 0 := by
  unfold raw first
  apply HasDerivAt.fun_sum
  intro x _
  simpa [mul_right_comm] using
    ((((hasDerivAt_id' (0 : ℝ)).mul_const (w x)).exp).const_mul (p x * k x))

theorem tilt_derivative (p w k : A → ℝ) (h : ∑ x, p x = 1) :
    HasDerivAt (tilt p w k) (first p w k - avg p k * first p w 1) 0 := by
  have he : raw p w 1 0 = 1 := by simp [raw,h]
  simpa only [he,one_pow,mul_one,div_one,show raw p w k 0 = avg p k by simp [raw,avg]]
    using! (raw_derivative p w k).fun_div (raw_derivative p w 1) (by rw [he]; norm_num)

theorem centered (p w : A → ℝ) (s : Equiv.Perm A)
    (hp : ∀ x, p (s x) = p x) (hw : ∀ x, w (s x) = -w x) : first p w 1 = 0 := by
  have e : first p w 1 = -first p w 1 := by
    unfold first
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv s
    intro x
    simp [hp,hw]
  linarith

def level (m t : ℝ) := (cosh t - 1) / (1 + m * (cosh t - 1))
def bend (p w k : A → ℝ) := second p w k - avg p k * second p w 1
def UnitMove (w : A → ℝ) := ∀ x, w x = 0 ∨ w x = 1 ∨ w x = -1

theorem unit_raw {w : A → ℝ} (hw : UnitMove w) (p k : A → ℝ) (t : ℝ) :
    raw p w k t = avg p k + sinh t * first p w k + (cosh t - 1) * second p w k := by
  unfold raw avg first second
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases hw x with h|h|h
  · simp [h]
  · rw [h,mul_one,← cosh_add_sinh]; ring
  · rw [h,mul_neg_one,← cosh_sub_sinh]; ring

theorem level_pos_denom {m : ℝ} (hm : 0 ≤ m) (t : ℝ) : 0 < 1 + m * (cosh t - 1) := by
  have := sub_nonneg.mpr (one_le_cosh t)
  positivity

theorem second_nonneg {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (w : A → ℝ) :
    0 ≤ second p w 1 := by
  simp only [second,Pi.one_apply,mul_one]
  exact sum_nonneg fun a _ => mul_nonneg (hp a) (sq_nonneg _)

theorem profile {p w : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hn : ∑ x, p x = 1)
    (hw : UnitMove w) (hc : first p w 1 = 0) {k : A → ℝ} (hk : first p w k = 0)
    (t : ℝ) : tilt p w k t = avg p k + level (second p w 1) t * bend p w k := by
  have hd := (level_pos_denom (second_nonneg hp w) t).ne'
  have e : avg p 1 = 1 := by simp [avg,hn]
  rw [tilt,unit_raw hw,unit_raw hw,hc,hk,e,mul_zero,add_zero,add_zero,mul_comm (cosh t - 1) (second p w 1),level,bend]
  rw [div_eq_iff hd, add_mul, mul_right_comm _ (second p w k - _) _, div_mul_cancel₀ _ hd]
  ring

theorem level_derivative {m : ℝ} (hm : 0 ≤ m) (t : ℝ) :
    HasDerivAt (level m) (sinh t / (1 + m * (cosh t - 1))^2) t := by
  have h := (hasDerivAt_cosh t).sub_const 1
  rw [show sinh t = sinh t * (1 + m * (cosh t - 1)) - (cosh t - 1) * (m * sinh t) by ring]
  exact h.fun_div ((h.const_mul m).const_add 1) (level_pos_denom hm t).ne'

theorem curvature {p w : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hn : ∑ x, p x = 1)
    (hw : UnitMove w) (hc : first p w 1 = 0) {k : A → ℝ} (hk : first p w k = 0) :
    HasDerivAt (deriv (tilt p w k)) (bend p w k) 0 := by
  have hm := second_nonneg hp w
  let m := second p w 1
  have he : deriv (tilt p w k) =
      fun t => sinh t / (1 + m * (cosh t - 1))^2 * bend p w k := by
    funext t
    rw [show tilt p w k = _ from funext (profile hp hn hw hc hk)]
    exact (((level_derivative hm t).mul_const _).const_add _).deriv
  rw [he]
  have h := ((((hasDerivAt_cosh 0).sub_const 1).const_mul m).const_add 1).pow 2
  simpa using ((hasDerivAt_sinh 0).fun_div h (by simp)).mul_const (bend p w k)

theorem cosh_bounds (t : ℝ) (ht : t^2 ≤ 1) :
    t^2 / 2 ≤ cosh t - 1 ∧ cosh t - 1 ≤ t^2 := by
  constructor
  · have hs := self_le_sinh_iff.mpr (show 0 ≤ |t| / 2 by positivity)
    have h := pow_le_pow_left₀ (by positivity) hs 2
    have e := cosh_two_mul (|t| / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), cosh_abs] at e
    rw [div_pow,sq_abs] at h
    nlinarith [sinh_sq (|t|/2)]
  · have h := (cosh_le_exp_half_sq t).trans
      (exp_bound_div_one_sub_of_interval (by positivity) (by linarith))
    rw [le_div_iff₀ (by linarith : 0 < 1 - t^2/2)] at h
    have hz := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht)
    nlinarith

theorem level_bounds {m t : ℝ} (hm : 0 ≤ m) (hM : m ≤ 1) (ht : t^2 ≤ 1) :
    t^2 / 4 ≤ level m t ∧ level m t ≤ t^2 := by
  obtain ⟨hl,hu⟩ := cosh_bounds t ht
  have hp := sub_nonneg.mpr (one_le_cosh t)
  have he := mul_le_of_le_one_left hp hM
  rw [level,le_div_iff₀ (level_pos_denom hm t),div_le_iff₀ (level_pos_denom hm t)]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (he.trans (hu.trans ht)) (sq_nonneg t)]
  · nlinarith [mul_nonneg (sq_nonneg t) (mul_nonneg hm hp)]

section Shared
variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q]
  {p w : (I → Q) → ℝ}

def response (a : Q → ℝ) (y : I → Bool) (x : I → Q) := channel a x y

theorem weighted_center (s : Equiv.Perm I) (hp : ∀ x, p (x ∘ s) = p x)
    (hw : ∀ x, w (x ∘ s) = -w x) : first p w 1 = 0 := by
  let e : Equiv.Perm (I → Q) :=
    ⟨fun x => x ∘ s, fun x => x ∘ s.symm, by intro x; ext; simp, by intro x; ext; simp⟩
  exact centered _ _ e hp hw

theorem weighted_blind (s : Equiv.Perm I) (hp : ∀ x, p (x ∘ s) = p x)
    (hw : ∀ x, w (x ∘ s) = -w x) (hl : Lines (p*w)) (a : Q → ℝ) (y : I → Bool) :
    first p w (response a y) = 0 :=
  congrFun (antisymmetric hl s (by intro x; simp [hp,hw]) a) y

theorem zero_score (s : Equiv.Perm I) (hp : ∀ x, p (x ∘ s) = p x)
    (hw : ∀ x, w (x ∘ s) = -w x) (hl : Lines (p*w)) (hn : ∑ x, p x = 1)
    (a : Q → ℝ) (y : I → Bool) :
    HasDerivAt (tilt p w (response a y)) 0 0 := by
  simpa only [weighted_center s hp hw,weighted_blind s hp hw hl,mul_zero,sub_zero]
    using tilt_derivative p w (response a y) hn

def fisher (p w : (I → Q) → ℝ) (a : Q → ℝ) :=
  ∑ y : I → Bool, (deriv (tilt p w (response a y)) 0)^2 / tilt p w (response a y) 0

theorem fisher_zero (s : Equiv.Perm I) (hp : ∀ x, p (x ∘ s) = p x)
    (hw : ∀ x, w (x ∘ s) = -w x) (hl : Lines (p*w)) (hn : ∑ x, p x = 1)
    (a : Q → ℝ) : fisher p w a = 0 := by
  unfold fisher
  exact sum_eq_zero fun y _ => by simp [(zero_score s hp hw hl hn a y).deriv]

theorem even_shared (s : Equiv.Perm I) (hp : ∀ x, p (x ∘ s) = p x)
    (hw : ∀ x, w (x ∘ s) = -w x) (hl : Lines (p*w)) (hn : ∑ x, p x = 1)
    (hpos : ∀ x, 0 ≤ p x) (hu : UnitMove w) (a : Q → ℝ) (y : I → Bool) (t : ℝ) :
    tilt p w (response a y) (-t) = tilt p w (response a y) t := by
  simp only [profile hpos hn hu (weighted_center s hp hw) (weighted_blind s hp hw hl a y),
    level,cosh_neg]
end Shared
end
end Rocket
