import Rocket.Product
namespace Rocket
open Finset MvPolynomial
noncomputable section
variable {A B I Q : Type} [Fintype B] [Fintype I] [DecidableEq I]

def form (v : B → ℝ) : MvPolynomial B ℝ := ∑ b, C (v b) * X b

/-- Each monomial exponent is an output histogram. Its coefficient is its probability. -/
def law (K : A → B → ℝ) (x : Multiset A) : MvPolynomial B ℝ :=
  (x.map (form ∘ K)).prod

theorem form_inj : Function.Injective (form (B := B)) := by
  classical
  intro u v h
  funext b
  have he := congrArg (eval (fun a => if a = b then (1:ℝ) else 0)) h
  simpa [form] using he

def rootsMap (B : Type) : MvPolynomial B ℝ →+* Polynomial (MvPolynomial B ℝ) :=
  eval₂Hom (Polynomial.C.comp C) (fun b => Polynomial.X - Polynomial.C (X b))

theorem linear_factor (v : B → ℝ) (h : ∑ b, v b = 1) :
    rootsMap B (form v) = Polynomial.X - Polynomial.C (form v) := by
  simp only [form,rootsMap,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',RingHom.comp_apply,
    mul_sub,sum_sub_distrib,← sum_mul]
  rw [← map_sum,← map_sum,h,map_one,map_one,one_mul]

theorem recover (K : A → B → ℝ) (h : ∀ a, ∑ b, K a b = 1) (x : Multiset A) :
    (rootsMap B (law K x)).roots = (x.map K).map form := by
  rw [law,map_multiset_prod]
  conv => rhs; rw [← Polynomial.roots_multiset_prod_X_sub_C ((x.map K).map form)]
  simp only [Multiset.map_map]
  apply congrArg Polynomial.roots
  apply congrArg Multiset.prod
  exact Multiset.map_congr rfl fun a _ => linear_factor _ (h a)

theorem law_eq_iff (K : A → B → ℝ) (h : ∀ a, ∑ b, K a b = 1) (x y : Multiset A) :
    law K x = law K y ↔ x.map K = y.map K := by
  constructor
  · intro he
    apply Multiset.map_injective form_inj
    rw [← recover K h, ← recover K h,he]
  · intro he
    unfold law
    rw [← Multiset.map_map,← Multiset.map_map,he]

theorem law_injective (K : A → B → ℝ) (h : ∀ a, ∑ b, K a b = 1) :
    Function.Injective (law K) ↔ Function.Injective K := by
  constructor
  · intro hi x y he
    have e : ({x} : Multiset A) = {y} := hi ((law_eq_iff K h _ _).mpr (by simp [he]))
    simpa using e
  · exact fun hi _ _ he => Multiset.map_injective hi ((law_eq_iff K h _ _).mp he)

def bern (a : ℝ) (b : Bool) : ℝ := if b then a else 1-a
def channel (p : Q → ℝ) (x : I → Q) (y : I → Bool) := ∏ i, bern (p (x i)) (y i)

theorem normalized (p : Q → ℝ) (x : I → Q) : ∑ y, channel p x y = 1 := by
  unfold channel
  rw [← Fintype.prod_sum (fun i a => bern (p (x i)) a)]
  simp [bern]

theorem marginal (p : Q → ℝ) (x : I → Q) (i : I) :
    (∑ y, channel p x y * (if y i then 1 else 0)) = p (x i) := by
  let f := fun j b => bern (p (x j)) b * (if j = i then if b then 1 else 0 else 1)
  have he (y : I → Bool) :
      channel p x y * (if y i then 1 else 0) = ∏ j, f j (y j) := by
    unfold channel f
    rw [prod_mul_distrib]
    simp
  simp only [he]
  rw [← Fintype.prod_sum f, ← mul_prod_erase _ _ (mem_univ i)]
  have hu : (∏ j ∈ univ.erase i, ∑ b, f j b) = 1 := by
    apply prod_eq_one
    intro j hj
    simp [f,bern,(mem_erase.mp hj).1]
  rw [hu]
  simp [f,bern]

theorem channel_inj {p : Q → ℝ} (h : Function.Injective p) :
    Function.Injective (channel (I := I) p) := by
  intro x y he
  funext i
  apply h
  rw [← marginal p x i, ← marginal p y i, he]

theorem all_tables [Nonempty I] (p : Q → ℝ) :
    Function.Injective (law (channel (I := I) p)) ↔ Function.Injective p := by
  rw [law_injective _ (normalized p)]
  refine ⟨?_,channel_inj⟩
  intro h a b he
  have e : (fun _ : I => a) = fun _ => b := h (by funext; simp [channel,he])
  exact congrFun e (Classical.arbitrary I)

abbrev Trip := Fin 3 → Fin 3
def plus : Multiset Trip :=
  {![0,1,0]} + {![1,2,0]} + {![2,0,0]} + {![1,0,1]} + {![2,1,1]} + {![0,2,1]}
def minus : Multiset Trip :=
  {![1,0,0]} + {![2,1,0]} + {![0,2,0]} + {![0,1,1]} + {![1,2,1]} + {![2,0,1]}

def tri (a b c : ℝ) (y : Fin 3 → Bool) := bern a (y 0) * bern b (y 1) * bern c (y 2)

theorem leak (p : Fin 3 → ℝ) (common : Multiset Trip) :
    law (channel p) (plus + common) ≠ law (channel p) (minus + common) ↔
      Function.Injective p := by
  rw [Ne, law_eq_iff _ (normalized p), Multiset.map_add, Multiset.map_add,
    add_left_inj]
  constructor
  · intro h
    have alt : p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2 := by
      have E (a b c : Fin 3) : channel p ![a,b,c] =
          tri (p a) (p b) (p c) := by
        funext y
        simp [channel, tri, Fin.prod_univ_three]
      refine ⟨fun e => h ?_,fun e => h ?_,fun e => h ?_⟩ <;>
        simp only [plus,minus,Multiset.map_add,Multiset.map_singleton,E,e] <;>
        simp only [add_assoc, add_comm, add_left_comm]
    intro a b he
    obtain ⟨h₁,h₂,h₃⟩ := alt
    fin_cases a <;> fin_cases b <;> simp_all
  · intro hi he
    have e : plus = minus := Multiset.map_injective (channel_inj hi) he
    have hn : ( ![0,1,0] : Trip) ∉ minus := by decide
    exact hn (e ▸ (show ( ![0,1,0] : Trip) ∈ plus by simp [plus]))
end
end Rocket
