import Rocket.BasuCriterion
import Rocket.TwoSided

/- A test chosen once at a radius works for both signs throughout a local annulus.
   Compare p with two auxiliary alternatives obtained by moving probability mass
   between two coordinates with opposite leading coefficients. -/
namespace Rocket.Basu.Radius
open Finset Filter Topology
noncomputable section

variable {B : Type} [Fintype B] {P : B → ℝ} {a b : B} {u : ℝ}

theorem one_direction (hP : Prob P) (hpos : ∀ x, 0 < P x)
    (hne : a ≠ b) (hu : 0 < u) (hub : u < P b) (N : ℕ) :
    ∃ f : (Fin N → B) → ℝ, valid f ∧
      (∑ x, sample P N x * f x) ≤ 2 / (1 + N * (u^2/8)) ∧
      ∀ R, Prob R → u ≤ R a - P a → u ≤ P b - R b →
        risk (sample P N) (sample R N) f ≤ 2 / (1 + N * (u^2/8)) := by
  classical
  let Q := fun x => P x + (if x = a then u else 0) - (if x = b then u else 0)
  have ha : Q a = P a + u := by simp [Q, hne]
  have hb : Q b = P b - u := by simp [Q, hne.symm]
  have hQpos (x) : 0 < Q x := by
    by_cases h : x = b
    · rw [h, hb]; exact sub_pos.mpr hub
    simp only [Q, ite_eq_right h, sub_zero]
    split <;> linarith [hpos x]
  have hQ : Prob Q := by
    refine ⟨fun x => (hQpos x).le, ?_⟩
    simp [Q, sum_sub_distrib, sum_add_distrib, hP.2]
  let f := lr (sample P N) (sample Q N)
  have hf : valid f := lr_valid _ _
  have bound (R) (hr : Prob R) (hu₁ : u ≤ R a - P a) (hu₂ : u ≤ P b - R b) :
      risk (sample P N) (sample R N) f ≤ 2 / (1 + N * (u^2/8)) := by
    have hc (x) : (P x - Q x) * (R x - Q x) ≤ 0 := by
      by_cases h : x = a
      · rw [h, ha]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      by_cases k : x = b
      · rw [k, hb]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      simp [Q, h, k]
    apply (robust_test hP hQ hr hQpos hc N).trans
    have hg : u^2 / 8 ≤ gap P Q := by
      have H := gap_lower hP hQ a
      rw [ha, add_sub_cancel_left] at H
      linarith
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg N)) _)
  refine ⟨f, hf, ?_, bound⟩
  apply le_trans _ (bound Q hQ (by rw [ha]; linarith) (by rw [hb]; linarith))
  exact sum_le_sum fun x _ => le_add_of_nonneg_right
    (mul_nonneg ((sample_prob hQ N).1 x) (sub_nonneg.mpr (hf x).2))

theorem both_directions (hP : Prob P) (hpos : ∀ x, 0 < P x)
    (hne : a ≠ b) (hu : 0 < u) (hua : u < P a) (hub : u < P b) (N : ℕ) :
    ∃ f : (Fin N → B) → ℝ, valid f ∧
      ∀ R, Prob R →
        ((u ≤ R a - P a ∧ u ≤ P b - R b) ∨ (u ≤ R b - P b ∧ u ≤ P a - R a)) →
        risk (sample P N) (sample R N) f ≤ 4 / (1 + N * (u^2/8)) := by
  obtain ⟨f,hf,Hf,F⟩ := one_direction hP hpos hne hu hub N
  obtain ⟨g,hg,Hg,G⟩ := one_direction hP hpos hne.symm hu hua N
  refine ⟨fun x => max (f x) (g x), fun x =>
    ⟨le_max_of_le_left (hf x).1, max_le (hf x).2 (hg x).2⟩, ?_⟩
  intro R hr h
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · apply (union_risk (sample_prob hP N) (sample_prob hr N) hf hg).trans
    apply (add_le_add (F R hr h₁ h₂) Hg).trans
    ring_nf
    exact le_rfl
  · simp_rw [max_comm (f _) (g _)]
    apply (union_risk (sample_prob hP N) (sample_prob hr N) hg hf).trans
    apply (add_le_add (G R hr h₁ h₂) Hf).trans
    ring_nf
    exact le_rfl

/-- The order of the quantifiers matters. One test per (ρ, N) covers the entire
    local annulus, including both signs. The constants are local to the model. -/
def UniformUpper (P : B → ℝ) (Q : ℝ → B → ℝ) (e : ℕ) : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ ρ : ℝ, 0 < ρ → ρ < d → ∀ N : ℕ,
    ∃ φ : (Fin N → B) → ℝ, valid φ ∧ ∀ t : ℝ, ρ ≤ |t| → |t| < d →
      risk (sample P N) (sample (Q t) N) φ ≤ 4 / (1 + N * (c * ρ ^ e))

/-- This needs only opposite leading coefficients at two positive cells. -/
theorem from_two_coordinates {Q : ℝ → B → ℝ} {r : ℕ} {v z : ℝ}
    (hP : Prob P) (hpos : ∀ x, 0 < P x) (hQ : ∀ t, Prob (Q t)) (hne : a ≠ b)
    (hv : 0 < v) (hz : z < 0)
    (ha : Tendsto (fun t => (Q t a - P a) / t^r) (𝓝[≠] (0:ℝ)) (𝓝 v))
    (hb : Tendsto (fun t => (Q t b - P b) / t^r) (𝓝[≠] (0:ℝ)) (𝓝 z)) :
    UniformUpper P Q (2*r) := by
  let c := min (min v (-z)) (min (P a) (P b)) / 2
  have hc : 0 < c := div_pos (lt_min (lt_min hv (neg_pos.mpr hz))
    (lt_min (hpos a) (hpos b))) (by norm_num)
  have H := min_le_left (min v (-z)) (min (P a) (P b))
  have J := min_le_right (min v (-z)) (min (P a) (P b))
  have cv : c < v := by unfold c; linarith [min_le_left v (-z)]
  have cz : z < -c := by unfold c; linarith [min_le_right v (-z)]
  have ca : c < P a := by unfold c; linarith [min_le_left (P a) (P b), hpos a]
  have cb : c < P b := by unfold c; linarith [min_le_right (P a) (P b), hpos b]
  have E : {t : ℝ | c < (Q t a - P a) / t^r ∧ (Q t b - P b) / t^r < -c}
      ∈ 𝓝[≠] (0:ℝ) := (ha.eventually_const_lt cv).and (hb.eventually_lt_const cz)
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhdsWithin_iff.mp E
  refine ⟨c^2/8, min d 1, by positivity, by positivity, ?_⟩
  intro ρ hρ hρ' N
  have Hu : c*ρ^r ≤ c := mul_le_of_le_one_right hc.le
    (pow_le_one₀ hρ.le (lt_min_iff.mp hρ').2.le)
  obtain ⟨f,hf,h⟩ := both_directions hP hpos hne
    (show 0 < c*ρ^r by positivity) (Hu.trans_lt ca) (Hu.trans_lt cb) N
  refine ⟨f,hf,?_⟩
  intro t ht ht'
  have ht0 : t ≠ 0 := abs_pos.mp (hρ.trans_le ht)
  have he : c < (Q t a - P a) / t^r ∧ (Q t b - P b) / t^r < -c :=
    hd' (a := t) ⟨by simpa [Metric.mem_ball, Real.dist_eq] using (lt_min_iff.mp ht').1, ht0⟩
  have Hpow : c * ρ^r ≤ c * |t^r| := by
    rw [abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le ht r) hc.le
  rw [show c^2/8 * ρ^(2*r) = (c*ρ^r)^2/8 by rw [mul_comm 2 r, pow_mul]; ring]
  apply h _ (hQ t)
  rcases lt_or_gt_of_ne (pow_ne_zero r ht0) with hneg|hpos'
  · rw [abs_of_neg hneg] at Hpow
    have H₁ := (lt_div_iff_of_neg hneg).mp he.1
    have H₂ := (div_lt_iff_of_neg hneg).mp he.2
    exact Or.inr ⟨by linarith, by linarith⟩
  · rw [abs_of_pos hpos'] at Hpow
    have H₁ := (lt_div_iff₀ hpos').mp he.1
    have H₂ := (div_lt_iff₀ hpos').mp he.2
    exact Or.inl ⟨by linarith, by linarith⟩

variable {A : Type} [Fintype A] {p w : A → ℝ} {K : B → A → ℝ}

theorem sum_delta (hp : Prob p) (hk : ∀ x, Prob (fun b => K b x)) (r : ℕ) :
    ∑ y, delta p w (K y) r = 0 := by
  let P := fun y => avg p (K y)
  have he : P = observed p w K 0 := by ext a; simp [P, observed, tilt, raw, hp.2, avg]
  have hP : ∑ y, avg p (K y) = 1 := (show Prob P by rw [he]; exact observed_prob hp w hk _).2
  simp only [delta, residual_joint, sum_sub_distrib, ← sum_mul, hP, one_mul]
  apply sub_eq_zero.mpr
  unfold joint
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have hx : ∑ b, K b x = 1 := (hk x).2
  rw [← sum_mul, ← mul_sum, hx, Pi.one_apply]

theorem opposite {D : B → ℝ} (hs : ∑ y, D y = 0) (hn : ∃ y, D y ≠ 0) :
    ∃ a b, a ≠ b ∧ 0 < D a ∧ D b < 0 := by
  obtain ⟨y,hy⟩ := hn
  have pos : ∃ a, 0 < D a := by
    by_contra! h
    have H := sum_neg' (s := univ) (f := D) (fun i _ => h i)
      ⟨y,mem_univ _,lt_of_le_of_ne (h y) hy⟩
    exact H.ne hs
  have neg : ∃ b, D b < 0 := by
    by_contra! h
    have H := sum_pos' (s := univ) (f := D) (fun i _ => h i)
      ⟨y,mem_univ _,lt_of_le_of_ne (h y) hy.symm⟩
    exact H.ne hs.symm
  obtain ⟨a,ha⟩ := pos
  obtain ⟨b,hb⟩ := neg
  exact ⟨a,b,by rintro rfl; linarith,ha,hb⟩

/-- Same assumptions as Basu.ladder_rate, one test for every local annulus. -/
theorem uniform_ladder (hp : Prob p) (hk : ∀ x, Prob (fun b => K b x))
    (hpos : ∀ b, 0 < avg p (K b)) (r : ℕ) (h : ∀ b, ∀ i < r, delta p w (K b) i = 0)
    (b : B) (hb : delta p w (K b) r ≠ 0) :
    UniformUpper (fun a => avg p (K a)) (observed p w K) (2*r) := by
  obtain ⟨a,c,hne,ha,hc⟩ := opposite (sum_delta (w := w) hp hk r) ⟨b,hb⟩
  have hP : Prob (fun a => avg p (K a)) := by
    have he : (fun a => avg p (K a)) = observed p w K 0 := by
      ext a; simp [observed, tilt, raw, hp.2, avg]
    rw [he]
    exact observed_prob hp w hk _
  exact from_two_coordinates hP hpos (observed_prob hp w hk) hne
    (div_pos ha (by positivity)) (div_neg_of_neg_of_pos hc (by positivity))
    (tilt_limit hp r (h a)) (tilt_limit hp r (h c))

#print axioms both_directions
#print axioms from_two_coordinates
#print axioms uniform_ladder

end
end Rocket.Basu.Radius
