import Rocket.UniformRadius
import Rocket.PoolSix

namespace Rocket.Basu.Radius
open Filter Topology
noncomputable section

variable {B : Type} [Fintype B] {P : B → ℝ} {Q : ℝ → B → ℝ} {e : ℕ}

/-- Matching local minimax *order*. The lower bound needs only the right boundary
    point t=ρ. For the upper bound the test is chosen before t and covers both signs. -/
def UniformRate (P : B → ℝ) (Q : ℝ → B → ℝ) (e : ℕ) : Prop :=
  ∃ c C d : ℝ, 0 < c ∧ 0 < C ∧ 0 < d ∧ ∀ ρ : ℝ, 0 < ρ → ρ < d → ∀ N : ℕ,
    (∀ φ : (Fin N → B) → ℝ, valid φ →
      1 - √(N * (C * ρ ^ e)) ≤ risk (sample P N) (sample (Q ρ) N) φ) ∧
    ∃ φ : (Fin N → B) → ℝ, valid φ ∧ ∀ t : ℝ, ρ ≤ |t| → |t| < d →
      risk (sample P N) (sample (Q t) N) φ ≤ 4 / (1 + N * (c * ρ ^ e))

theorem combine (lo : LocalRate P Q e) (hi : UniformUpper P Q e) :
    UniformRate P Q e := by
  obtain ⟨_,C,_,hC,H⟩ := lo
  obtain ⟨c,d,hc,hd,G⟩ := hi
  obtain ⟨s,hs,F⟩ := Metric.mem_nhdsWithin_iff.mp H
  refine ⟨c,C,min s d,hc,hC,lt_min hs hd,?_⟩
  intro ρ hρ hρ' N
  obtain ⟨hρs,hρd⟩ := lt_min_iff.mp hρ'
  have aux : ρ ∈ Metric.ball (0:ℝ) s ∩ ({0} : Set ℝ)ᶜ :=
    ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hρ] using hρs, hρ.ne'⟩
  obtain ⟨φ,hφ,U⟩ := G ρ hρ hρd N
  exact ⟨(F aux N).1,φ,hφ, fun t ht ht' => U t ht (lt_min_iff.mp ht').2⟩

theorem uniform_rate {A : Type} [Fintype A] {p w : A → ℝ} {K : B → A → ℝ}
    (hp : Prob p) (hk : ∀ x, Prob (fun b => K b x))
    (hpos : ∀ b, 0 < avg p (K b)) (r : ℕ) (h : ∀ b, ∀ i < r, delta p w (K b) i = 0)
    (b : B) (hb : delta p w (K b) r ≠ 0) :
    UniformRate (fun a => avg p (K a)) (observed p w K) (2*r) :=
  combine (ladder_rate hp hk hpos r h b hb) (uniform_ladder hp hk hpos r h b hb)

open Ladder BalancedBlind

theorem ordered_six :
    UniformRate (fun b => avg uniform (split f6 b)) (observed uniform w6 (split f6)) 6 :=
  uniform_rate uniform_prob (split_prob f6) (by intro b; rw [mass6]; norm_num) 3
    lower6 ![false,true] (by norm_num [third6])

theorem pooled_six :
    UniformRate (fun j => avg uniform (PoolSix.K j)) (observed uniform w6 PoolSix.K) 8 :=
  uniform_rate uniform_prob PoolSix.channel
    (by intro j; rw [PoolSix.mass]; split_ifs <;> norm_num) 4
    PoolSix.lower 0 (by norm_num [PoolSix.fourth])

theorem ordered_five :
    UniformRate (fun b => avg uniform (split f5 b)) (observed uniform w5 (split f5)) 8 :=
  uniform_rate uniform_prob (split_prob f5) (by intro b; rw [mass5]; split_ifs <;> norm_num) 4
    lower5 ![false,false] (by norm_num [fourth5])

#print axioms uniform_rate
#print axioms ordered_six
#print axioms pooled_six
#print axioms ordered_five

end
end Rocket.Basu.Radius
