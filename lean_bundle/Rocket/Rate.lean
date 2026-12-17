import Rocket.Tilt
import Rocket.Testing

namespace Rocket
open Finset Real
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] {p q : B → ℝ}

def energy (p d : B → ℝ) := ∑ b, (d b)^2 / p b

theorem scaled_chi (d : B → ℝ) (u : ℝ) (h : ∀ b, q b = p b + u * d b) :
    chi q p = u^2 * energy p d := by
  unfold chi energy
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by rw [h]; ring

theorem detection (hp : Prob p) (hq : Prob q) (hpos : ∀ b, 0 < p b)
    (d : B → ℝ) {u L U : ℝ} (h : ∀ b, q b = p b + u * d b)
    (lo : L ≤ u^2) (hi : u^2 ≤ U) (hl : 0 ≤ L) (b : B) (N : ℕ) :
    (∀ φ : (Fin N → B) → ℝ, valid φ →
      1 - √(N * U * energy p d) ≤ risk (sample p N) (sample q N) φ) ∧
    risk (sample p N) (sample q N) (lr (sample p N) (sample q N)) ≤
      1 / (1 + N * (L * d b ^ 2 / 8)) := by
  constructor
  · intro φ hφ
    apply le_trans _ (le_cam hp hq N hφ)
    apply sub_le_sub_left
    apply sqrt_le_sqrt
    have H := gap_upper hp hq hpos
    rw [scaled_chi d u h] at H
    have hd : 0 ≤ energy p d :=
      sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hpos i).le
    have hu := H.trans (mul_le_mul_of_nonneg_right hi hd)
    rw [mul_assoc (N : ℝ),mul_comm 2 (N : ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  · apply le_trans (matching_test hp hq N)
    apply one_div_le_one_div_of_le (by positivity)
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have H := gap_lower hp hq b
    rw [h,add_sub_cancel_left,mul_pow] at H
    linarith [mul_le_mul_of_nonneg_right lo (sq_nonneg (d b))]

def observed (p w : A → ℝ) (K : B → A → ℝ) (t : ℝ) (b : B) := tilt p w (K b) t

theorem observed_prob {p : A → ℝ} (hp : Prob p) (w : A → ℝ)
    {K : B → A → ℝ} (hk : ∀ a, Prob (fun b => K b a)) (t : ℝ) :
    Prob (observed p w K t) := by
  let Z := raw p w 1 t
  have hz : 0 < Z := by
    have ex : ∃ a, 0 < p a := by
      by_contra! h
      have hh := sum_nonpos (s := univ) (f := p) (fun a _ => h a)
      linarith [hp.2]
    obtain ⟨a,ha⟩ := ex
    exact sum_pos' (fun i _ => mul_nonneg (mul_nonneg (hp.1 i) zero_le_one)
      (exp_pos _).le) ⟨a,mem_univ _,by simpa using mul_pos ha (exp_pos (t*w a))⟩
  constructor
  · intro b
    exact div_nonneg (sum_nonneg fun a _ => mul_nonneg
      (mul_nonneg (hp.1 a) ((hk a).1 b)) (exp_pos _).le) hz.le
  · unfold observed tilt
    rw [← sum_div]
    have h : ∑ b, raw p w (K b) t = raw p w 1 t := by
      unfold raw
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [← sum_mul,← mul_sum,(hk a).2]
      rfl
    rw [h,div_self hz.ne']

theorem fourth_root {p w : A → ℝ} (hp : Prob p) (hw : UnitMove w)
    (hc : first p w 1 = 0) {K : B → A → ℝ} (hk : ∀ a, Prob (fun b => K b a))
    (hf : ∀ b, first p w (K b) = 0) (hpos : ∀ b, 0 < avg p (K b))
    {t : ℝ} (ht : t^2 ≤ 1) (b : B) (N : ℕ) :
    let P := fun i => avg p (K i)
    let Q := observed p w K t
    let d := fun i => bend p w (K i)
    (∀ φ : (Fin N → B) → ℝ, valid φ →
      1 - √(N * t^4 * energy P d) ≤ risk (sample P N) (sample Q N) φ) ∧
    risk (sample P N) (sample Q N) (lr (sample P N) (sample Q N)) ≤
      1 / (1 + N * (t^4 / 16 * d b ^ 2 / 8)) := by
  intro P Q d
  have hP : Prob P := by
    have e : P = observed p w K 0 := by
      funext i
      simp only [P,observed,profile hp.1 hp.2 hw hc (hf i)]
      simp [level]
    rw [e]
    exact observed_prob hp w hk _
  have hm : second p w 1 ≤ 1 := by
    apply le_trans _ hp.2.le
    apply sum_le_sum
    intro x _
    rcases hw x with h|h|h <;> simp [h,hp.1]
  obtain ⟨h₁,h₂⟩ := level_bounds (second_nonneg hp.1 w) hm ht
  apply detection hP (observed_prob hp w hk t) hpos d
    (fun i => profile hp.1 hp.2 hw hc (hf i) t) _ _ (by positivity) b N
  · nlinarith [pow_le_pow_left₀ (by positivity) h₁ 2]
  · nlinarith [pow_le_pow_left₀ (le_trans (by positivity) h₁) h₂ 2]
end
end Rocket
