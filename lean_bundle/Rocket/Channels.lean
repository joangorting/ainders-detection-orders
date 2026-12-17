import Rocket.Product

namespace Rocket
open Finset
noncomputable section
variable {I Q R : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
  [CommRing R]

def contract (w : (I → Q) → R) (f : I → Q → R) :=
  ∑ x, w x * ∏ i, f i (x i)

def moment (w : (I → Q) → R) (p : Q → R) := contract w (fun _ => p)

def push (w : (I → Q) → R) (p : Q → R) (y : I → Bool) :=
  contract w fun i a => if y i then p a else 1 - p a

omit [DecidableEq Q] in
theorem drop_axis {w : (I → Q) → R} (h : Lines w) (i : I) (g : (I → Q) → R)
    (hg : ∀ x a, g (Function.update x i a) = g x) :
    ∑ x, w x * g x = 0 := by
  let e := Equiv.piSplitAt i (fun _ => Q)
  rw [← e.symm.sum_comp (fun x => w x * g x), Fintype.sum_prod_type, sum_comm]
  apply sum_eq_zero
  intro u _
  by_cases hn : Nonempty Q
  · let x := e.symm (Classical.choice hn, u)
    have eq (a : Q) : e.symm (a,u) = Function.update x i a := by
      apply e.injective
      rw [e.apply_symm_apply]
      have hx := e.apply_symm_apply (Classical.choice hn, u)
      change e x = _ at hx
      simp only [e, Equiv.piSplitAt_apply] at hx ⊢
      ext k
      · simp
      · simpa [k.property] using (congrFun (congrArg Prod.snd hx.symm) k)
    simp only [eq, hg, ← sum_mul, h i x, zero_mul]
  · have : IsEmpty Q := not_nonempty_iff.mp hn
    simp

omit [DecidableEq Q] in
theorem replace_row {w : (I → Q) → R} (h : Lines w) (i : I) (f f' : I → Q → R)
    (hi : ∀ a, f i a + f' i a = 1) (he : ∀ j, j ≠ i → f j = f' j) :
    contract w f = -contract w f' := by
  let g := fun x : I → Q => ∏ j ∈ univ.erase i, f' j (x j)
  apply eq_neg_of_add_eq_zero_left
  unfold contract
  rw [← sum_add_distrib, ← drop_axis h i g (by
    intro x a
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])]
  refine sum_congr rfl fun x _ => ?_
  have eq : (∏ j ∈ univ.erase i, f j (x j)) = g x :=
    prod_congr rfl fun j hj => by rw [he j (mem_erase.mp hj).1]
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => f' j (x j)) (mem_univ i),
    eq, ← mul_add, ← add_mul, hi, one_mul]

omit [DecidableEq Q] in
theorem push_iff {w : (I → Q) → R} (hw : Lines w) (p : Q → R) :
    push w p = 0 ↔ moment w p = 0 := by
  constructor
  · intro h
    simpa [push, moment] using congrFun h (fun _ => true)
  · intro h
    have H (s : Finset I) :
        contract w (fun i a => if i ∈ s then 1 - p a else p a) = 0 := by
      induction s using Finset.induction_on with
      | empty => simpa [moment] using h
      | @insert i s hi ih =>
        rw [replace_row hw i _ (fun j a => if j ∈ s then 1 - p a else p a)
          (by simp [hi]) (by intro j hj; simp [hj]), ih, neg_zero]
    funext y
    have e : (fun i a => if y i then p a else 1 - p a) =
        (fun i a => if i ∈ univ.filter (fun j => y j = false) then 1 - p a else p a) := by
      funext i a
      cases h' : y i <;> simp [h']
    unfold push
    rw [e]
    exact H _

def content (x : I → Q) : Q →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun a => #{i | x i = a}

def classes {C : Type} [DecidableEq C] (w : (I → Q) → R) (c : (I → Q) → C) (b : C) :=
  ∑ x, if c x = b then w x else 0

def generating (w : (I → Q) → R) : MvPolynomial Q R :=
  ∑ x, MvPolynomial.monomial (content x) (w x)

theorem eval_generating (w : (I → Q) → R) (p : Q → R) :
    MvPolynomial.eval p (generating w) = moment w p := by
  unfold generating moment contract
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  congr 1
  rw [← prod_fiberwise univ x (fun i => p (x i))]
  apply prod_congr rfl
  intro a _
  change p a ^ #{i | x i = a} = _
  rw [← prod_const]
  exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem coeff_generating (w : (I → Q) → R) (b : Q →₀ ℕ) :
    (generating w).coeff b = classes w content b := by
  simp [generating, MvPolynomial.coeff_monomial, classes]

theorem invisible_iff [IsDomain R] {w : (I → Q) → R} (hw : Lines w)
    (s : Q → Set R) (hs : ∀ a, (s a).Infinite) :
    (∀ p ∈ Set.univ.pi s, push w p = 0) ↔ classes w content = 0 := by
  constructor
  · intro h
    have hp : generating w = 0 := MvPolynomial.funext_set s hs fun p hp => by
      rw [map_zero, eval_generating]
      exact (push_iff hw p).mp (h p hp)
    funext b
    rw [← coeff_generating, hp]
    simp
  · intro h p _
    have hp : generating w = 0 := by
      ext b
      simp [coeff_generating, h]
    rw [push_iff hw, ← eval_generating, hp, map_zero]

theorem stochastic_iff {w : (I → Q) → ℝ} (hw : Lines w) :
    (∀ p : Q → ℝ, (∀ a, p a ∈ Set.Icc (0 : ℝ) 1) → push w p = 0) ↔
      classes w content = 0 := by
  simpa only [Set.mem_pi, Set.mem_univ, forall_const] using invisible_iff hw (fun _ => Set.Icc 0 1)
    (fun _ => Set.Icc_infinite zero_lt_one)

theorem shared_iff [IsDomain R] [Infinite R] {w : (I → Q) → R} (hw : Lines w) :
    (∀ p, push w p = 0) ↔ classes w content = 0 := by
  simpa using invisible_iff hw (fun _ => Set.univ) (fun _ => Set.infinite_univ)

def supp (x : I → Q) := univ.image x

def det (s : Finset Q) (a : Q) : R := if a ∈ s then 1 else 0

theorem det_zeta (w : (I → Q) → R) (s : Finset Q) :
    moment w (det s) = ∑ t ∈ s.powerset, classes w supp t := by
  unfold moment contract classes
  rw [sum_comm (s := s.powerset)]
  refine sum_congr rfl fun x _ => ?_
  simp only [sum_ite_eq, mem_powerset]
  by_cases h : supp x ⊆ s
  · have hx (i : I) : x i ∈ s := h (mem_image_of_mem x (mem_univ i))
    simp [h, det, hx]
  · have ex : ∃ i, x i ∉ s := by
      by_contra! he
      exact h (by intro a ha; obtain ⟨i,_,rfl⟩ := mem_image.mp ha; exact he i)
    obtain ⟨i,hi⟩ := ex
    rw [prod_eq_zero (mem_univ i) (by simp [det,hi]), mul_zero, ite_eq_right h]

theorem deterministic_iff {w : (I → Q) → R} (hw : Lines w) :
    (∀ s : Finset Q, push w (det s) = 0) ↔ classes w supp = 0 := by
  simp only [push_iff hw, det_zeta]
  constructor
  · intro h
    funext s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have he := h s
      rw [sum_eq_single_of_mem s (mem_powerset.mpr (Subset.refl s)) (by
        intro t ht hn
        exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht, hn⟩))] at he
      exact he
  · intro h
    simp [h]

omit [DecidableEq Q] in
theorem antisymmetric [IsDomain R] [CharZero R] {w : (I → Q) → R} (hw : Lines w)
    (σ : Equiv.Perm I) (ha : ∀ x, w (x ∘ σ) = -w x) (p : Q → R) :
    push w p = 0 := by
  rw [push_iff hw]
  let e : Equiv.Perm (I → Q) :=
    ⟨fun x => x ∘ σ, fun x => x ∘ σ.symm, by intro x; ext; simp, by intro x; ext; simp⟩
  have he : moment w p = -moment w p := by
    unfold moment contract
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv e.symm
    intro x
    have g := ha (e.symm x)
    change w (e (e.symm x)) = _ at g
    rw [e.apply_symm_apply] at g
    have ep : (∏ i, p (e.symm x i)) = ∏ i, p (x i) := σ.symm.prod_comp (fun i => p (x i))
    rw [g, ep, neg_mul]
  exact (mul_eq_zero.mp (show (2 : R) * moment w p = 0 by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact he)).resolve_left two_ne_zero
end
end Rocket
