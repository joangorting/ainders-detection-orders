import Rocket.BasuCriterion

/- The same six-letter matrix and binary map as Rocket.Basu.Ladder.
   Keep the number of true bits in each pair, merging 01 and 10 only. -/
namespace Rocket.Basu.PoolSix
open Ladder BalancedBlind Finset Real Filter Topology
noncomputable section

def K (j : Fin 3) (x : Pair 6) : ℝ :=
  ![split f6 ![false,false] x,
    split f6 ![false,true] x + split f6 ![true,false] x,
    split f6 ![true,true] x] j

theorem channel (x : Pair 6) : Prob (fun j => K j x) := by
  obtain ⟨hp,hs⟩ := split_prob f6 x
  constructor
  · intro j
    fin_cases j
    · exact hp _
    · exact add_nonneg (hp _) (hp _)
    · exact hp _
  · rw [sum_pairs] at hs
    simp only [Fintype.sum_bool] at hs
    rw [Fin.sum_univ_three]
    change split f6 ![false,false] x +
      (split f6 ![false,true] x + split f6 ![true,false] x) + split f6 ![true,true] x = 1
    linarith

theorem pooled (t : ℝ) :
    let v := observed uniform w6 (split f6) t
    observed uniform w6 K t =
      ![v ![false,false], v ![false,true] + v ![true,false], v ![true,true]] := by
  intro v
  funext j
  fin_cases j
  · rfl
  · change (∑ x, uniform x * (split f6 ![false,true] x + split f6 ![true,false] x)
        * exp (t * w6 x)) / raw uniform w6 1 t = v ![false,true] + v ![true,false]
    simp only [v, observed, tilt, raw, mul_add, add_mul, sum_add_distrib, add_div]
  · rfl

theorem blocks (j : Fin 3) (g : ℝ → ℝ) :
    joint uniform w6 (K j) g =
      (if j = 1 then 8*g 0 + 4*g 1 + 4*g (-1) + g 2 + g (-2)
       else 7*g 0 + g 2 + g (-2)) / 36 := by
  fin_cases j
  · change joint uniform w6 (split f6 ![false,false]) g = _
    rw [blocks6]
    norm_num
  · have eq : joint uniform w6 (K 1) g =
        joint uniform w6 (split f6 ![false,true]) g +
        joint uniform w6 (split f6 ![true,false]) g := by
      unfold joint
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by simp [K, mul_add, add_mul]
    change joint uniform w6 (K 1) g = _
    rw [eq, blocks6, blocks6]
    norm_num
    ring
  · change joint uniform w6 (split f6 ![true,true]) g = _
    rw [blocks6]
    norm_num

theorem mass (j : Fin 3) : avg uniform (K j) = if j = 1 then 1/2 else 1/4 := by
  have h := blocks j (fun _ => 1)
  split_ifs at h ⊢ <;> norm_num [joint, avg] at h ⊢ <;> exact h

theorem lower (j : Fin 3) (i : ℕ) (hi : i < 4) :
    delta uniform w6 (K j) i = 0 := by
  rw [delta, residual_joint, blocks, total6, mass]
  interval_cases i <;> split_ifs <;> norm_num

theorem fourth (j : Fin 3) : delta uniform w6 (K j) 4 =
    if j = 1 then -1/3 else 1/6 := by
  rw [delta, residual_joint, blocks, total6, mass]
  split_ifs <;> norm_num

theorem chi_limit_pool :
    Tendsto (fun t => chi (observed uniform w6 K t)
      (fun j => avg uniform (K j)) / t ^ 8) (𝓝[≠] 0) (𝓝 (1/1296)) := by
  have h := chi_limit uniform_prob 4 lower
  unfold energy at h
  norm_num [Fin.sum_univ_three, mass, fourth, Nat.factorial] at h ⊢
  exact h

theorem eighth_root_pool :
    LocalRate (fun j => avg uniform (K j)) (observed uniform w6 K) 8 :=
  ladder_rate uniform_prob channel (by intro j; rw [mass]; split_ifs <;> norm_num) 4
    lower 0 (by norm_num [fourth])

theorem sign_blind_pool (t : ℝ) :
    observed uniform w6 K (-t) = observed uniform w6 K t := by
  let g (s z : ℝ) := exp (s*z)
  have he (z : ℝ) : g (-t) z = g t (-z) := by simp [g]
  funext j
  change joint uniform w6 (K j) (g (-t)) / joint uniform w6 1 (g (-t)) =
    joint uniform w6 (K j) (g t) / joint uniform w6 1 (g t)
  rw [blocks, blocks, total6, total6]
  simp only [he, neg_zero, neg_neg]
  split_ifs <;> ring

#print axioms channel
#print axioms pooled
#print axioms chi_limit_pool
#print axioms eighth_root_pool
#print axioms sign_blind_pool

end
end Rocket.Basu.PoolSix
