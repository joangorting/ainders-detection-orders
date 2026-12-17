import Rocket.Product

namespace Rocket
open Finset Real
noncomputable section
variable {B : Type} [Fintype B] {p q : B → ℝ}

def Prob (p : B → ℝ) := (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1
def aff (p q : B → ℝ) := ∑ b, √(p b) * √(q b)
def gap (p q : B → ℝ) := 1 - aff p q
def chi (q p : B → ℝ) := ∑ b, (q b - p b)^2 / p b
def sample (p : B → ℝ) (N : ℕ) (y : Fin N → B) := ∏ i, p (y i)
def risk (p q φ : B → ℝ) := ∑ b, (p b * φ b + q b * (1 - φ b))
def lr (p q : B → ℝ) (b : B) : ℝ := if p b ≤ q b then 1 else 0
def valid (φ : B → ℝ) := ∀ b, φ b ∈ Set.Icc (0 : ℝ) 1

theorem sample_prob (hp : Prob p) (N : ℕ) : Prob (sample p N) := by
  refine ⟨fun _ => prod_nonneg (fun _ _ => hp.1 _), ?_⟩
  unfold sample
  rw [← Fintype.prod_sum (fun _ : Fin N => p)]
  simp [hp.2]

theorem affinity_product (hp : Prob p) (hq : Prob q) (N : ℕ) :
    aff (sample p N) (sample q N) = aff p q ^ N := by
  unfold aff sample
  have he (r : B → ℝ) (h : Prob r) (y : Fin N → B) :
      √(∏ i, r (y i)) = ∏ i, √(r (y i)) := by
    exact Real.sqrt_prod _ (fun _ _ => h.1 _)
  simp only [he p hp,he q hq,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin N => fun b => √(p b) * √(q b))]
  simp

theorem gap_identity (hp : Prob p) (hq : Prob q) :
    ∑ b, (√(p b) - √(q b))^2 = 2 * gap p q := by
  have he (b) : (√(p b) - √(q b))^2 = p b + q b - 2 * (√(p b) * √(q b)) := by
    nlinarith [sq_sqrt (hp.1 b),sq_sqrt (hq.1 b)]
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,hp.2,hq.2,gap,aff]
  ring

theorem aff_bounds (hp : Prob p) (hq : Prob q) : 0 ≤ aff p q ∧ aff p q ≤ 1 := by
  refine ⟨sum_nonneg (fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)), ?_⟩
  have h : 0 ≤ 2 * gap p q := by
    rw [← gap_identity hp hq]
    exact sum_nonneg fun _ _ => sq_nonneg _
  unfold gap at h
  linarith

theorem gap_lower (hp : Prob p) (hq : Prob q) (b : B) :
    (q b - p b)^2 ≤ 8 * gap p q := by
  have he (r : B → ℝ) (hr : Prob r) : √(r b) ≤ 1 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num, by simpa [hr.2] using
      (single_le_sum (f := r) (fun i _ => hr.1 i) (mem_univ b))⟩
  have h₁ : (√(p b) + √(q b))^2 ≤ 2^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [he p hp,he q hq]) 2
  have h₂ : (√(p b) - √(q b))^2 ≤ 2 * gap p q := by
    rw [← gap_identity hp hq]
    exact single_le_sum (f := fun i => (√(p i) - √(q i))^2) (fun _ _ => sq_nonneg _) (mem_univ b)
  rw [show q b - p b = -((√(p b) - √(q b)) * (√(p b) + √(q b))) by
    nlinarith [sq_sqrt (hp.1 b),sq_sqrt (hq.1 b)],neg_sq,mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (√(p b) - √(q b)))]

theorem gap_upper (hp : Prob p) (hq : Prob q) (hpos : ∀ b, 0 < p b) :
    2 * gap p q ≤ chi q p := by
  rw [← gap_identity hp hq]
  apply sum_le_sum
  intro b _
  rw [le_div_iff₀ (hpos b)]
  have he : (q b - p b)^2 = (√(p b) - √(q b))^2 * (√(p b) + √(q b))^2 := by
    rw [← mul_pow,mul_comm (√(p b) - √(q b)), ← sq_sub_sq, sq_sqrt (hp.1 b),sq_sqrt (hq.1 b)]
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith [sq_sqrt (hp.1 b),mul_nonneg (sqrt_nonneg (p b)) (sqrt_nonneg (q b)),
    sq_nonneg (√(q b))]

theorem lower_risk (hp : Prob p) (hq : Prob q) {φ : B → ℝ} (hφ : valid φ) :
    1 - √(2 * gap p q) ≤ risk p q φ := by
  let d := fun b => |√(p b) - √(q b)|
  let s := fun b => √(p b) + √(q b)
  have he : ∑ b, d b ^ 2 = 2 * gap p q := by simp only [d,sq_abs,gap_identity hp hq]
  have hs : ∑ b, s b ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ b, (2 * p b + 2 * q b) := by
        apply sum_le_sum
        intro b _
        unfold s
        nlinarith [sq_sqrt (hp.1 b),sq_sqrt (hq.1 b),sq_nonneg (√(p b) - √(q b))]
      _ = 4 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum,hp.2,hq.2]; norm_num
  have hd : 0 ≤ 2 * gap p q := he ▸ sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs := sum_mul_sq_le_sq_mul_sq univ d s
  rw [he] at hcs
  have hb : (∑ b, d b * s b) ≤ 2 * √(2 * gap p q) := by
    nlinarith [mul_le_mul_of_nonneg_left hs hd, sq_sqrt hd,sqrt_nonneg (2 * gap p q)]
  have h : (∑ b, (p b + q b - d b * s b)) ≤ 2 * risk p q φ := by
    unfold risk
    rw [mul_sum]
    apply sum_le_sum
    intro b _
    obtain ⟨hl,hu⟩ := hφ b
    have e : d b * s b = |p b - q b| := by
      unfold d s
      rw [← abs_of_nonneg (show 0 ≤ √(p b) + √(q b) by positivity),← abs_mul,
        mul_comm (√(p b) - √(q b)), ← sq_sub_sq,sq_sqrt (hp.1 b),sq_sqrt (hq.1 b)]
    rw [e]
    rcases le_total (p b) (q b) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith
  rw [sum_sub_distrib,sum_add_distrib,hp.2,hq.2] at h
  linarith

omit [Fintype B] in
theorem lr_valid (p q : B → ℝ) : valid (lr p q) := by
  intro b
  unfold lr
  split <;> simp

theorem upper_risk (hp : Prob p) (hq : Prob q) : risk p q (lr p q) ≤ aff p q := by
  apply sum_le_sum
  intro b _
  unfold lr
  split
  · rename_i h
    simpa [← sq, sq_sqrt (hp.1 b)] using
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg (p b)))
  · rename_i h
    simpa [← sq, sq_sqrt (hq.1 b)] using
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (le_of_not_ge h)) (sqrt_nonneg (q b)))

theorem le_cam (hp : Prob p) (hq : Prob q) (N : ℕ) {φ : (Fin N → B) → ℝ}
    (hφ : valid φ) :
    1 - √(2 * N * gap p q) ≤ risk (sample p N) (sample q N) φ := by
  apply le_trans _ (lower_risk (sample_prob hp N) (sample_prob hq N) hφ)
  apply sub_le_sub_left
  apply sqrt_le_sqrt
  unfold gap
  rw [affinity_product hp hq]
  have h := one_add_mul_le_pow (show -2 ≤ aff p q - 1 by linarith [(aff_bounds hp hq).1]) N
  rw [show 1 + (aff p q - 1) = aff p q by ring] at h
  linarith

theorem matching_test (hp : Prob p) (hq : Prob q) (N : ℕ) :
    risk (sample p N) (sample q N) (lr (sample p N) (sample q N)) ≤
      1 / (1 + N * gap p q) := by
  apply le_trans (upper_risk (sample_prob hp N) (sample_prob hq N))
  rw [affinity_product hp hq]
  obtain ⟨ha,hb⟩ := aff_bounds hp hq
  have hg : 0 ≤ gap p q := sub_nonneg.mpr hb
  rw [le_div_iff₀ (by positivity : 0 < 1 + N * gap p q)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (one_add_mul_le_pow (show -2 ≤ gap p q by linarith) N) (pow_nonneg ha N))
  rw [← mul_pow]
  apply pow_le_one₀ (by positivity)
  unfold gap
  nlinarith [sq_nonneg (1 - aff p q)]
end
end Rocket
