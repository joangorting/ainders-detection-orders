import Rocket.Rate

namespace Rocket
open Finset Real
noncomputable section
variable {A : Type} [Fintype A] {p w : A → ℝ}

def full (p w : A → ℝ) (t : ℝ) (x : A) := p x * exp (t * w x) / raw p w 1 t

theorem normalizer (hp : Prob p) (hw : UnitMove w) (hc : first p w 1 = 0) (t : ℝ) :
    raw p w 1 t = 1 + second p w 1 * (cosh t - 1) := by
  rw [unit_raw hw,hc,show avg p 1 = 1 by simpa [avg] using hp.2]
  ring

theorem normalizer_bounds (hp : Prob p) (hw : UnitMove w) (hc : first p w 1 = 0)
    (t : ℝ) : 1 ≤ raw p w 1 t ∧ raw p w 1 t ≤ cosh t := by
  have H : second p w 1 ≤ 1 := by
    apply le_trans _ hp.2.le
    apply sum_le_sum
    intro x _
    rcases hw x with h|h|h <;> simp [h,hp.1]
  rw [normalizer hp hw hc]
  have h := sub_nonneg.mpr (one_le_cosh t)
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (second_nonneg hp.1 w) h)
  · linarith [mul_le_of_le_one_left h H]

theorem full_prob (hp : Prob p) (hw : UnitMove w) (hc : first p w 1 = 0) (t : ℝ) :
    Prob (full p w t) := by
  have hz : 0 < raw p w 1 t := zero_lt_one.trans_le (normalizer_bounds hp hw hc t).1
  refine ⟨fun i => div_nonneg (mul_nonneg (hp.1 _) (exp_pos _).le) hz.le,?_⟩
  unfold full
  rw [← sum_div,div_eq_iff hz.ne']
  simp [raw]

theorem full_chi (hp : Prob p) (hw : UnitMove w) (hc : first p w 1 = 0) (t : ℝ) :
    chi (full p w t) p = raw p w 1 (2*t) / raw p w 1 t ^2 - 1 := by
  let Z := raw p w 1 t
  have hz : 0 < Z := zero_lt_one.trans_le (normalizer_bounds hp hw hc t).1
  have e (x : A) : (full p w t x - p x)^2 / p x =
      p x * exp (2*t*w x) / Z^2 - 2 * full p w t x + p x := by
    unfold full
    rw [mul_assoc, two_mul, Real.exp_add]
    by_cases h : p x = 0
    · simp [h]
    · change (p x * _ / Z - _)^2 / _ = _ - 2 * (p x * _ / Z) + _
      field_simp
      ring
  unfold chi
  simp only [e,sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,
    (full_prob hp hw hc t).2,hp.2]
  simp only [raw, Pi.one_apply,mul_one,Z]
  ring

theorem full_gap (hp : Prob p) (hpos : ∀ i, 0 < p i) (hw : UnitMove w)
    (hc : first p w 1 = 0) {t : ℝ} (ht : t^2 ≤ 1) :
    gap p (full p w t) ≤ 3 * t^2 := by
  have h := gap_upper hp (full_prob hp hw hc t) hpos
  rw [full_chi hp hw hc] at h
  have hl := (normalizer_bounds hp hw hc t).1
  have hu := (normalizer_bounds hp hw hc (2*t)).2
  have h₁ := (cosh_bounds t ht).2
  rw [cosh_two_mul,sinh_sq] at hu
  have hs : cosh t ^ 2 ≤ 1 + 3*t^2 := by
    nlinarith [one_le_cosh t,mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht)]
  have he : raw p w 1 (2*t) / raw p w 1 t ^2 ≤ raw p w 1 (2*t) :=
    div_le_self (by linarith [(normalizer_bounds hp hw hc (2*t)).1]) (one_le_pow₀ hl)
  linarith

theorem full_gap_lower (hp : Prob p) (hw : UnitMove w) (hc : first p w 1 = 0)
    {t : ℝ} (ht : t^2 ≤ 1) (x : A) (hx : t * w x = -|t|) :
    p x ^ 2 * t^2 / 32 ≤ gap p (full p w t) := by
  have h₁ : |t| ≤ 1 := by nlinarith [sq_abs t]
  have h₂ : exp (-|t|) ≤ 1 - |t|/2 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp |t|)
      (show 0 ≤ 1 - |t|/2 by linarith), abs_nonneg t]
  have hu : full p w t x ≤ p x * (1 - |t|/2) := by
    rw [full,hx]
    exact (div_le_self (mul_nonneg (hp.1 x) (exp_pos _).le)
      (normalizer_bounds hp hw hc t).1).trans (mul_le_mul_of_nonneg_left h₂ (hp.1 x))
  have hl : p x * |t| / 2 ≤ p x - full p w t x := by linarith
  have H := pow_le_pow_left₀ (div_nonneg (mul_nonneg (hp.1 x) (abs_nonneg t))
    (by norm_num : (0 : ℝ) ≤ 2)) hl 2
  rw [div_pow,mul_pow,sq_abs] at H
  nlinarith [gap_lower hp (full_prob hp hw hc t) x]

theorem square_root (hp : Prob p) (hpos : ∀ i, 0 < p i)
    (hw : UnitMove w) (hc : first p w 1 = 0)
    (a b : A) (ha : w a = 1) (hb : w b = -1)
    {t : ℝ} (ht : t^2 ≤ 1) (N : ℕ) :
    let Q := full p w t
    let m := min (p a ^ 2) (p b ^ 2)
    (∀ φ : (Fin N → A) → ℝ, valid φ →
      1 - √(2 * N * (3 * t^2)) ≤ risk (sample p N) (sample Q N) φ) ∧
    risk (sample p N) (sample Q N) (lr (sample p N) (sample Q N)) ≤
      1 / (1 + N * (m * t^2 / 32)) := by
  intro Q m
  have hq := full_prob hp hw hc t
  have hg : m * t^2 / 32 ≤ gap p Q := by
    rcases le_total t 0 with h|h
    · apply le_trans _ (full_gap_lower hp hw hc ht a (by rw [ha,mul_one,abs_of_nonpos h,neg_neg]))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (sq_nonneg _)) (by norm_num)
    · apply le_trans _ (full_gap_lower hp hw hc ht b (by rw [hb,mul_neg_one,abs_of_nonneg h]))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (sq_nonneg _)) (by norm_num)
  constructor
  · intro φ hφ
    exact le_trans (sub_le_sub_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (full_gap hp hpos hw hc ht) (by positivity : 0 ≤ 2 * (N : ℝ)))) 1) (le_cam hp hq N hφ)
  · apply le_trans (matching_test hp hq N)
    apply one_div_le_one_div_of_le (by unfold m; positivity)
    exact add_le_add_right (mul_le_mul_of_nonneg_left hg (by positivity)) _
end
end Rocket
