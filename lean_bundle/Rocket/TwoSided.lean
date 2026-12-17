import Rocket.Composite
import Rocket.Full

namespace Rocket
open Finset Real
noncomputable section
variable {A : Type} [Fintype A] {p w : A → ℝ}

theorem tilt_order (hp : Prob p) (hw : UnitMove w) (hc : first p w 1 = 0)
    (x : A) (s t : ℝ) (h : ∀ y, s * (w x - w y) ≤ t * (w x - w y)) :
    full p w s x ≤ full p w t x := by
  have hs := zero_lt_one.trans_le (normalizer_bounds hp hw hc s).1
  have ht := zero_lt_one.trans_le (normalizer_bounds hp hw hc t).1
  rw [full,full,div_le_div_iff₀ hs ht,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hp.1 _)
  unfold raw
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro y _
  rw [mul_left_comm,mul_left_comm (exp (t*w x)),← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [h y]))
    (mul_nonneg (hp.1 y) zero_le_one)

theorem tail_order (hp : Prob p) (hw : UnitMove w) (hc : first p w 1 = 0)
    (s t : ℝ) (h : (0 ≤ s ∧ s ≤ t) ∨ (t ≤ s ∧ s ≤ 0)) (x : A) :
    (p x - full p w s x) * (full p w t x - full p w s x) ≤ 0 := by
  have hu (y : A) : -1 ≤ w y ∧ w y ≤ 1 := by
    rcases hw y with he | he | he <;> norm_num [he]
  have h₀ : full p w 0 x = p x := by simp [full,raw,hp.2]
  have up (g : ∀ y, 0 ≤ s * (w x - w y))
      (f : ∀ y, s * (w x - w y) ≤ t * (w x - w y)) :
      (p x - full p w s x) * (full p w t x - full p w s x) ≤ 0 := by
    have H := tilt_order hp hw hc x 0 s (fun y => by simpa only [zero_mul] using g y)
    rw [h₀] at H
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr H)
      (sub_nonneg.mpr (tilt_order hp hw hc x s t f))
  have down (g : ∀ y, s * (w x - w y) ≤ 0)
      (f : ∀ y, t * (w x - w y) ≤ s * (w x - w y)) :
      (p x - full p w s x) * (full p w t x - full p w s x) ≤ 0 := by
    have H := tilt_order hp hw hc x s 0 (fun y => by simpa only [zero_mul] using g y)
    rw [h₀] at H
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr H)
      (sub_nonpos.mpr (tilt_order hp hw hc x t s f))
  rcases hw x with hx|hx|hx
  · have hs := (normalizer_bounds hp hw hc s).1
    have he : |s| ≤ |t| := by
      rcases h with ⟨hl,hr⟩|⟨hl,hr⟩
      · rwa [abs_of_nonneg hl,abs_of_nonneg (hl.trans hr)]
      · rw [abs_of_nonpos hr,abs_of_nonpos (hl.trans hr),neg_le_neg_iff]
        exact hl
    have hz : raw p w 1 s ≤ raw p w 1 t := by
      rw [normalizer hp hw hc,normalizer hp hw hc]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (by linarith [cosh_le_cosh.mpr he]) (second_nonneg hp.1 w)) _
    simp only [full,hx,mul_zero,exp_zero,mul_one]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (div_le_self (hp.1 x) hs))
      (sub_nonpos.mpr (div_le_div_of_nonneg_left (hp.1 x) (zero_lt_one.trans_le hs) hz))
  · have ge (y) : 0 ≤ w x - w y := sub_nonneg.mpr (hx.symm ▸ (hu y).2)
    rcases h with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact up (fun y => mul_nonneg hl (ge y)) (fun y => mul_le_mul_of_nonneg_right hr (ge y))
    · exact down (fun y => mul_nonpos_of_nonpos_of_nonneg hr (ge y))
        (fun y => mul_le_mul_of_nonneg_right hl (ge y))
  · have le (y) : w x - w y ≤ 0 := sub_nonpos.mpr (hx.symm ▸ (hu y).1)
    rcases h with ⟨hl,hr⟩|⟨hl,hr⟩
    · exact down (fun y => mul_nonpos_of_nonneg_of_nonpos hl (le y))
        (fun y => mul_le_mul_of_nonpos_right hr (le y))
    · exact up (fun y => mul_nonneg_of_nonpos_of_nonpos hr (le y))
        (fun y => mul_le_mul_of_nonpos_right hl (le y))

theorem union_risk {r f g : A → ℝ} (hp : Prob p) (hr : Prob r) (hf : valid f) (hg : valid g) :
    risk p r (fun x => max (f x) (g x)) ≤ risk p r f + ∑ x, p x * g x := by
  unfold risk
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  dsimp only
  rcases le_total (g x) (f x) with h|h
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (mul_nonneg (hp.1 x) (hg x).1)
  · rw [max_eq_right h]
    linarith [mul_nonneg (hp.1 x) (hf x).1,mul_le_mul_of_nonneg_left h (hr.1 x)]

theorem full_composite (hp : Prob p) (hpos : ∀ i, 0 < p i)
    (hw : UnitMove w) (hc : first p w 1 = 0)
    (a b : A) (ha : w a = 1) (hb : w b = -1)
    {ρ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ^2 ≤ 1) (N : ℕ) :
    let m := min (p a ^ 2) (p b ^ 2)
    ∃ φ : (Fin N → A) → ℝ, valid φ ∧ ∀ t : ℝ, ρ ≤ |t| →
      risk (sample p N) (sample (full p w t) N) φ ≤ 4 / (1 + N * (m * ρ^2 / 32)) := by
  intro m
  let P := sample p N
  let Q := fun t => sample (full p w t) N
  let f := fun t => lr P (Q t)
  let C := 2 / (1 + N * (m * ρ^2 / 32))
  have hp' : Prob P := sample_prob hp N
  have hq (t) : Prob (Q t) := sample_prob (full_prob hp hw hc t) N
  have vf (t) : valid (f t) := lr_valid _ _
  have bound (s t : ℝ) (hs : s = ρ ∨ s = -ρ)
      (ht : (0 ≤ s ∧ s ≤ t) ∨ (t ≤ s ∧ s ≤ 0)) :
      risk P (Q t) (f s) ≤ C := by
    have he (x) : 0 < full p w s x := div_pos (mul_pos (hpos x) (exp_pos _))
      (zero_lt_one.trans_le (normalizer_bounds hp hw hc s).1)
    have hg : m * ρ^2 / 32 ≤ gap p (full p w s) := by
      rcases hs with rfl|hs
      · apply le_trans _ (full_gap_lower hp hw hc hr' b
          (by rw [hb,mul_neg_one,abs_of_nonneg hr]))
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (min_le_right _ _) (sq_nonneg _)) (by norm_num)
      · rw [hs]
        have e := full_gap_lower hp hw hc (t := -ρ) (by rwa [neg_sq]) a
          (by rw [ha,mul_one,abs_neg,abs_of_nonneg hr])
        rw [neg_sq] at e
        exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (min_le_left _ _) (sq_nonneg _)) (by norm_num)) e
    apply le_trans (robust_test hp (full_prob hp hw hc s) (full_prob hp hw hc t)
      he (tail_order hp hw hc s t ht) N)
    exact div_le_div_of_nonneg_left (by norm_num) (by unfold m; positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left hg (by positivity)) _)
  have size (s) (hs : s = ρ ∨ s = -ρ) : ∑ x, P x * f s x ≤ C := by
    have hss : (0 ≤ s ∧ s ≤ s) ∨ (s ≤ s ∧ s ≤ 0) := by
      rcases le_total 0 s with h|h
      · exact Or.inl ⟨h,le_rfl⟩
      · exact Or.inr ⟨le_rfl,h⟩
    apply le_trans _ (bound s s hs hss)
    exact sum_le_sum fun x _ => le_add_of_nonneg_right
      (mul_nonneg ((hq s).1 x) (sub_nonneg.mpr ((vf s) x).2))
  refine ⟨fun x => max (f ρ x) (f (-ρ) x), fun x =>
    ⟨((vf ρ) x).1.trans (le_max_left _ _), max_le ((vf ρ) x).2 ((vf (-ρ)) x).2⟩,?_⟩
  intro t ht
  change risk P (Q t) _ ≤ _
  rw [show (4:ℝ) = 2+2 by norm_num, add_div]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at ht
    exact (union_risk hp' (hq t) (vf ρ) (vf (-ρ))).trans
      (add_le_add (bound ρ t (Or.inl rfl) (Or.inl ⟨hr,ht⟩)) (size _ (Or.inr rfl)))
  · rw [abs_of_nonpos h] at ht
    simp only [max_comm (f ρ _) (f (-ρ) _)]
    exact (union_risk hp' (hq t) (vf (-ρ)) (vf ρ)).trans
      (add_le_add (bound (-ρ) t (Or.inr rfl) (Or.inr ⟨by linarith,by linarith⟩))
        (size _ (Or.inl rfl)))
end
end Rocket
