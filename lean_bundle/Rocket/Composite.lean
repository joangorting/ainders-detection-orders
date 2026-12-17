import Rocket.Witness

namespace Rocket
open Finset Real
noncomputable section
variable {B : Type} [Fintype B] {p q r : B → ℝ}

/-- Weight used for the type II error of a test designed at q but evaluated at r. -/
def cross (p q r : B → ℝ) := ∑ b, r b * (√(p b) / √(q b))

theorem cross_product (hp : Prob p) (hq : Prob q) (r : B → ℝ) (N : ℕ) :
    cross (sample p N) (sample q N) (sample r N) = cross p q r ^ N := by
  have he (f : B → ℝ) (h : Prob f) (y : Fin N → B) :
      √(∏ i, f (y i)) = ∏ i, √(f (y i)) :=
    Real.sqrt_prod _ (fun _ _ => h.1 _)
  unfold cross sample
  simp only [he p hp,he q hq,← prod_div_distrib,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin N => fun b => r b * (√(p b) / √(q b)))]
  simp

theorem beyond (_hp : Prob p) (hq : Prob q) (hr : Prob r) (hq' : ∀ b, 0 < q b)
    (h : ∀ b, (p b - q b) * (r b - q b) ≤ 0) : cross p q r ≤ aff p q := by
  have e : ∑ b, (r b - q b) = 0 := by rw [sum_sub_distrib,hr.2,hq.2,sub_self]
  unfold cross aff
  conv => rhs; rw [← add_zero (∑ b, √(p b) * √(q b)),← e,← sum_add_distrib]
  apply sum_le_sum
  intro b _
  have hb := sqrt_pos_of_pos (hq' b)
  have he : q b * (√(p b) / √(q b)) = √(p b) * √(q b) := by
    rw [← mul_div_assoc,div_eq_iff hb.ne',mul_assoc,← sq,sq_sqrt (hq.1 b),mul_comm]
  rw [← he]
  rcases lt_trichotomy (p b) (q b) with lt|eq|gt
  · have hh : 0 ≤ r b - q b := by
      by_contra! h'
      exact (h b).not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr lt) h')
    have hl := (div_le_one hb).mpr (sqrt_le_sqrt lt.le)
    nlinarith
  · rw [eq,div_self hb.ne']
    linarith
  · have hh : r b - q b ≤ 0 := by
      by_contra! h'
      exact (h b).not_gt (mul_pos (sub_pos.mpr gt) h')
    have hl := (one_le_div hb).mpr (sqrt_le_sqrt gt.le)
    nlinarith

theorem robust_test (hp : Prob p) (hq : Prob q) (hr : Prob r) (hq' : ∀ b, 0 < q b)
    (h : ∀ b, (p b - q b) * (r b - q b) ≤ 0) (N : ℕ) :
    risk (sample p N) (sample r N) (lr (sample p N) (sample q N)) ≤
      2 / (1 + N * gap p q) := by
  have one {D : Type} [Fintype D] (P Q R : D → ℝ) (hP : Prob P) (_hQ : Prob Q) (hR : Prob R)
      (pos : ∀ i, 0 < Q i) : risk P R (lr P Q) ≤ aff P Q + cross P Q R := by
    unfold risk aff cross
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold lr
    split
    · rename_i hle
      simp only [mul_one,sub_self,mul_zero,add_zero]
      have h' := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hle) (sqrt_nonneg (P i))
      rw [← sq,sq_sqrt (hP.1 i)] at h'
      exact h'.trans (le_add_of_nonneg_right (mul_nonneg (hR.1 i) (by positivity)))
    · rename_i hn
      simp only [mul_zero,sub_zero,mul_one,zero_add]
      have he := (one_le_div (sqrt_pos_of_pos (pos i))).mpr (sqrt_le_sqrt (le_of_not_ge hn))
      exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right (hR.1 i) he)
  have H := one (sample p N) (sample q N) (sample r N) (sample_prob hp N)
    (sample_prob hq N) (sample_prob hr N) (fun _ => prod_pos fun _ _ => hq' _)
  rw [affinity_product hp hq,cross_product hp hq] at H
  have hc : 0 ≤ cross p q r := sum_nonneg fun i _ => mul_nonneg (hr.1 i) (by positivity)
  have he := pow_le_pow_left₀ hc (beyond hp hq hr hq' h) N
  obtain ⟨ha,hb⟩ := aff_bounds hp hq
  have hg : 0 ≤ gap p q := sub_nonneg.mpr hb
  have H' : aff p q ^ N * (1 + N * gap p q) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (one_add_mul_le_pow (show -2 ≤ gap p q by linarith) N) (pow_nonneg ha N))
    rw [← mul_pow]
    apply pow_le_one₀ (by positivity)
    unfold gap
    nlinarith [sq_nonneg (1 - aff p q)]
  rw [le_div_iff₀ (by positivity : 0 < 1 + N * gap p q)]
  nlinarith [mul_le_mul_of_nonneg_right (show
    risk (sample p N) (sample r N) (lr (sample p N) (sample q N)) ≤ 2 * aff p q ^ N by
      linarith) (show 0 ≤ 1 + N * gap p q by positivity)]

theorem level_mono {m t u : ℝ} (hm : 0 ≤ m) (h : |t| ≤ |u|) :
    level m t ≤ level m u := by
  unfold level
  rw [div_le_div_iff₀ (level_pos_denom hm _) (level_pos_denom hm _)]
  nlinarith [cosh_le_cosh.mpr h]

namespace Witness

theorem composite_rate (a : T → ℝ) (ha : ∀ i, a i ∈ Set.Ioo (0:ℝ) 1)
    (h : ¬ (a 0 = a 1 ∧ a 0 = a 2)) :
    let P := fun i : Bits => avg flat (response a i)
    let d := fun i : Bits => bend flat w (response a i)
    let Q := fun t => observed flat w (response a) t
    ∃ b : Bits, d b ≠ 0 ∧ ∀ ρ : ℝ, ρ^2 ≤ 1 → ∀ N : ℕ,
      ∃ φ : (Fin N → Bits) → ℝ, valid φ ∧ ∀ t : ℝ, |ρ| ≤ |t| →
        risk (sample P N) (sample (Q t) N) φ ≤ 2 / (1 + N * (ρ^4 / 16 * d b ^ 2 / 8)) := by
  intro P d Q
  obtain ⟨b,hb⟩ := visible_cell a h
  refine ⟨b,hb,fun ρ hρ N => ⟨lr (sample P N) (sample (Q ρ) N),lr_valid _ _,?_⟩⟩
  have hk (x : Trip) : Prob (fun b : Bits => response a b x) :=
    ⟨fun y => (pos_channel a ha x y).le,normalized a x⟩
  have hQ (u : ℝ) : Prob (Q u) := observed_prob flat_prob w hk u
  have e (u : ℝ) (i : Bits) : Q u i = P i + level (second flat w 1) u * d i :=
    profile flat_prob.1 flat_prob.2 unit flat_center (flat_blind a i) u
  have hP : Prob P := by
    rw [show P = Q 0 by ext i; rw [e]; simp [level]]
    exact hQ _
  have hpos (i) : 0 < Q ρ i := by
    unfold Q observed tilt raw
    apply div_pos
    · exact sum_pos (fun x _ => mul_pos (mul_pos (by norm_num [flat])
        (pos_channel a ha x i)) (exp_pos _)) univ_nonempty
    · exact sum_pos (fun x _ => mul_pos (by norm_num [flat]) (exp_pos _)) univ_nonempty
  have hm := second_nonneg flat_prob.1 w
  have hM : second flat w 1 ≤ 1 := by
    apply le_trans _ flat_prob.2.le
    apply sum_le_sum
    intro x _
    rcases unit x with hx|hx|hx <;> simp [hx,flat_prob.1]
  have hl := (level_bounds hm hM hρ).1
  have hg := gap_lower hP (hQ ρ) b
  rw [e,add_sub_cancel_left,mul_pow] at hg
  have hg' : ρ^4 / 16 * d b ^ 2 / 8 ≤ gap P (Q ρ) := by
    have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 2) (sq_nonneg (d b))
    linarith
  intro t ht
  have hr (i : Bits) : (P i - Q ρ i) * (Q t i - Q ρ i) ≤ 0 := by
    rw [e,e]
    have hn := mul_nonneg (mul_nonneg (le_trans (by positivity) hl)
      (sub_nonneg.mpr (level_mono hm ht))) (sq_nonneg (d i))
    linarith
  apply le_trans (robust_test hP (hQ ρ) (hQ t) hpos hr N)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_left hg' (by positivity)) _)
end Witness
end
end Rocket
