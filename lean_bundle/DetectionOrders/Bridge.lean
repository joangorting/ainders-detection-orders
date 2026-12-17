import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Tactic
import DetectionOrders.LowerBound
import DetectionOrders.SharpLowerBound
import DetectionOrders.AsymptoticUpper

/- Connects the abstract polynomial minimum `AsymptoticUpper.q_s` directly to the
   strict lower bound (`LowerBound.strict_lower_bound`) and quantitative lower bound
   (`SharpLowerBound.sharp_lower_bound_unrestricted_sq`) for all `s >= 3`. -/
open Finset Polynomial
namespace DetectionOrders.Bridge
open DetectionOrders
variable {q s : ℕ} {W : Fin q → Fin q → ℤ}

lemma half_dvd {n : ℕ} {p : ℤ[X]} (h : (X - 1 : ℤ[X])^n ∣ 2 * p) : (X - 1 : ℤ[X])^n ∣ p := by
  have hm : Monic ((X - 1 : ℤ[X])^n) := by rw [← Polynomial.C_1]; exact (monic_X_sub_C _).pow _
  rw [← modByMonic_eq_zero_iff_dvd hm] at h ⊢
  have h2 : (2 * p) %ₘ (X-1)^n = (2:ℤ) • (p %ₘ (X-1)^n) := by
    rw [← smul_modByMonic]; congr 1; rw [two_mul, two_smul]
  rw [h2] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem bridge (hs : 3 ≤ s) (h : AsymptoticUpper.Simultaneous s W) :
    2^(s+1) + 2 ≤ q ∧ (2*s).choose s ^ 2 ≤ 4 * q^2 * SharpLowerBound.Delta q s := by
  obtain ⟨hsk, _, hb, base, hg, hall⟩ := h
  let d : Fin s := ⟨s-1, by omega⟩
  let i : AsymptoticUpper.OddIndex s := ⟨s-2, by omega⟩
  obtain ⟨f, hf, ⟨R, hR, a, b, hn⟩, hsym⟩ := hall (some d) none
  obtain ⟨g, hgb, ⟨R', hR', a', b', hn'⟩, ⟨S, hS, hSn⟩⟩ := hall (some d) (some i)
  have hd : 2*(d.val+1) = 2*s := by simp only [d]; omega
  have hi : AsymptoticUpper.orderO i = 2*s-1 := by simp only [i, AsymptoticUpper.orderO]; omega
  rw [hi] at hS
  simp only [hd] at hR hR'
  have bf : LowerBound.Balanced f := fun a => by simpa using hf a
  have bg : LowerBound.Balanced g := fun a => by simpa using hgb a
  have ha : LowerBound.Admissible W s := by
    refine ⟨by omega, ?_, hsk, hb⟩
    have h := card_filter_add_card_filter_not (s := univ) (fun i => f i = true)
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h
    rw [bf, bf] at h
    exact ⟨q / 2, h.symm⟩
  have hB : LowerBound.H W s = 4 * base := hg
  have hnz : (X - 1 : ℤ[X])^(2*s) ≠ 0 := pow_ne_zero _ (by rw [← Polynomial.C_1]; exact X_sub_C_ne_zero _)
  have he : LowerBound.EvenProfile W s base f := by
    have hs' : LowerBound.C W s f true false = LowerBound.C W s f false true := hsym.symm
    have key : ∀ a b, 2 * (LowerBound.C W s f a b - base) = (X-1)^(2*s) * R a b := by
      intro a b
      have h1 : LowerBound.C W s f a b + LowerBound.C W s f b a - 2*base = _ := hR a b
      rw [← h1]
      cases a <;> cases b <;> (try rw [hs']) <;> ring
    refine ⟨bf, hs', fun a b => half_dvd ⟨_, key a b⟩, a, b, fun h0 => hn ?_⟩
    have := key a b
    rw [h0, sub_self, mul_zero] at this
    rw [(mul_eq_zero.mp this.symm).resolve_left hnz, eval_zero]
  have key : ∀ a, 2 * (LowerBound.C W s g a a - base) = (X-1)^(2*s) * R' a a := by
    intro a
    have h1 : LowerBound.C W s g a a + LowerBound.C W s g a a - 2*base = _ := hR' a a
    rw [← h1]; ring
  have hsum : LowerBound.C W s g false false + LowerBound.C W s g false true +
      LowerBound.C W s g true false + LowerBound.C W s g true true = 4 * base := by
    rw [← hB]
    simp only [LowerBound.C, LowerBound.H, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    cases g i <;> cases g j <;> simp
  have hdiff : LowerBound.C W s g true false - LowerBound.C W s g false true = (X-1)^(2*s-1) * (-S) := by
    have h1 : LowerBound.C W s g false true - LowerBound.C W s g true false = _ := hS
    rw [mul_neg, ← h1]; ring
  have ho : LowerBound.OddProfile W s base g := by
    refine ⟨bg, ?_, fun a => half_dvd ⟨_, key a⟩, ?_⟩
    · intro h0
      rw [h0, sub_self] at hdiff
      have h3 := (mul_eq_zero.mp hdiff.symm).resolve_left
        (pow_ne_zero _ (by rw [← Polynomial.C_1]; exact X_sub_C_ne_zero _))
      exact hSn (by rw [neg_eq_zero.mp h3, eval_zero])
    · by_contra! h0
      apply hn'
      have h1 : LowerBound.C W s g a' b' + LowerBound.C W s g b' a' - 2*base = (X-1)^(2*s) * R' a' b' := hR' a' b'
      have h2 : LowerBound.C W s g a' b' + LowerBound.C W s g b' a' - 2*base = 0 := by
        have t := h0 true
        have u := h0 false
        rw [t, u] at hsum
        cases a' <;> cases b' <;> (try rw [t]) <;> (try rw [u]) <;> first | ring1 | linear_combination hsum
      rw [h2] at h1
      rw [(mul_eq_zero.mp h1.symm).resolve_left hnz, eval_zero]
  exact ⟨LowerBound.strict_lower_bound ha hB he ho,
    SharpLowerBound.sharp_lower_bound_unrestricted_sq ha hB he ho ⟨_, hdiff⟩⟩

lemma transport {A : Type} [Fintype A] {V : A → A → ℤ} (e : Fin q ≃ A)
    (h : AsymptoticUpper.Simultaneous s V) :
    AsymptoticUpper.Simultaneous s (fun i j => V (e i) (e j)) := by
  obtain ⟨h1, h2, h3, base, hg, hall⟩ := h
  refine ⟨fun x y => h1 _ _, fun x => (Equiv.sum_comp e (V (e x))).trans (h2 _),
    fun x y => h3 _ _, base, ?_, fun a b => ?_⟩
  · rw [← hg]
    unfold AsymptoticUpper.globalCounts
    rw [← Equiv.sum_comp e]
    exact sum_congr rfl fun x _ => Equiv.sum_comp e (fun y => AsymptoticUpper.level s (V (e x) y))
  · obtain ⟨f, hf, ho⟩ := hall a b
    refine ⟨f ∘ e, fun c => ?_, ?_⟩
    · rw [Fintype.card_congr e, ← hf c, card_filter, card_filter]
      exact Equiv.sum_comp e (fun x => if f x = c then 1 else 0)
    · have : AsymptoticUpper.counts s (fun i j => V (e i) (e j)) (f ∘ e) =
          AsymptoticUpper.counts s V f := by
        funext c d
        unfold AsymptoticUpper.counts
        rw [← Equiv.sum_comp e]
        exact sum_congr rfl fun x _ => Equiv.sum_comp e
          (fun y => if f (e x) = c ∧ f y = d then AsymptoticUpper.level s (V (e x) y) else 0)
      rw [this]; exact ho

theorem q_s_strict (hs : 3 ≤ s) : 2^(s+1) + 2 ≤ AsymptoticUpper.q_s s ∧
    (2*s).choose s ^ 2 ≤ 4 * (AsymptoticUpper.q_s s)^2 * SharpLowerBound.Delta (AsymptoticUpper.q_s s) s := by
  have hm : AsymptoticUpper.q_s s ∈ AsymptoticUpper.feasible s :=
    Nat.sInf_mem ⟨_, AsymptoticUpper.q_asymp_feasible hs⟩
  obtain ⟨A, inst, V, hc, hV⟩ := hm
  rw [← hc]
  exact bridge hs (transport (Fintype.equivFin A).symm hV)

#print axioms bridge
#print axioms q_s_strict
end DetectionOrders.Bridge
