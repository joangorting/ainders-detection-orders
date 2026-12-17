import DetectionOrders.Bridge

/-! # Equal-diagonal simultaneous minima `q_s_eq` and `q_s_all_eq`, plus explicit `W20` (`s=3`) and `W40` (`s=4`) witnesses -/
open Finset Polynomial
open DetectionOrders.AsymptoticUpper

namespace DetectionOrders.EqualDiagonal
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-- Equal-diagonal condition on the two designated top-even profiles `(2s, ∞)` and `(2s, 2s-1)`. -/
def SimultaneousTopEqDiag (s : ℕ) (hs : 2 ≤ s) {A : Type} [Fintype A] (W : A → A → ℤ) : Prop :=
  (∀ x y, W x y = -W y x) ∧ (∀ x, ∑ y, W x y = 0) ∧ (∀ x y, |W x y| ≤ s) ∧
  ∃ base : ℤ[X], globalCounts s W = 4 * base ∧
    (∀ (e : EvenOrder s) (o : OddOrder s), ∃ f : A → Bool,
      (∀ a, #{x | f x = a} = Fintype.card A / 2) ∧ HasOrders (counts s W f) base e o ∧
      ((e = some ⟨s - 1, by omega⟩ ∧ (o = none ∨ o = some ⟨s - 2, by omega⟩)) →
        counts s W f false false = counts s W f true true))

/-- Stronger equal-diagonal condition on ALL `(s+1)s` profiles. -/
def SimultaneousAllEqDiag (s : ℕ) {A : Type} [Fintype A] (W : A → A → ℤ) : Prop :=
  (∀ x y, W x y = -W y x) ∧ (∀ x, ∑ y, W x y = 0) ∧ (∀ x y, |W x y| ≤ s) ∧
  ∃ base : ℤ[X], globalCounts s W = 4 * base ∧
    (∀ (e : EvenOrder s) (o : OddOrder s), ∃ f : A → Bool,
      (∀ a, #{x | f x = a} = Fintype.card A / 2) ∧ HasOrders (counts s W f) base e o ∧
      counts s W f false false = counts s W f true true)

def feasibleTopEq (s : ℕ) (hs : 2 ≤ s) : Set ℕ :=
  {q | ∃ (A : Type) (_ : Fintype A) (W : A → A → ℤ),
    Fintype.card A = q ∧ SimultaneousTopEqDiag s hs W}

def feasibleAllEq (s : ℕ) : Set ℕ :=
  {q | ∃ (A : Type) (_ : Fintype A) (W : A → A → ℤ),
    Fintype.card A = q ∧ SimultaneousAllEqDiag s W}

noncomputable def q_s_eq (s : ℕ) (hs : 2 ≤ s) : ℕ := sInf (feasibleTopEq s hs)
noncomputable def q_s_all_eq (s : ℕ) : ℕ := sInf (feasibleAllEq s)

theorem topEq_imp_simultaneous {s : ℕ} (hs : 2 ≤ s) {A : Type} [Fintype A] {W : A → A → ℤ}
    (h : SimultaneousTopEqDiag s hs W) : Simultaneous s W := by
  rcases h with ⟨h1, h2, h3, base, hbase, hall⟩
  exact ⟨h1, h2, h3, base, hbase, fun e o => let ⟨f, hb, ho, _⟩ := hall e o; ⟨f, hb, ho⟩⟩

theorem allEq_imp_topEq {s : ℕ} (hs : 2 ≤ s) {A : Type} [Fintype A] {W : A → A → ℤ}
    (h : SimultaneousAllEqDiag s W) : SimultaneousTopEqDiag s hs W := by
  rcases h with ⟨h1, h2, h3, base, hbase, hall⟩
  exact ⟨h1, h2, h3, base, hbase, fun e o => let ⟨f, hb, ho, heq⟩ := hall e o; ⟨f, hb, ho, fun _ => heq⟩⟩

theorem q_s_le_q_s_eq {s : ℕ} (hs : 2 ≤ s) (hne : (feasibleTopEq s hs).Nonempty) :
    q_s s ≤ q_s_eq s hs := by
  apply csInf_le_csInf (OrderBot.bddBelow _) hne
  rintro q ⟨A, inst, W, hcard, hW⟩
  exact ⟨A, inst, W, hcard, topEq_imp_simultaneous hs hW⟩

theorem q_s_eq_le_q_s_all_eq {s : ℕ} (hs : 2 ≤ s) (hne : (feasibleAllEq s).Nonempty) :
    q_s_eq s hs ≤ q_s_all_eq s := by
  apply csInf_le_csInf (OrderBot.bddBelow _) hne
  rintro q ⟨A, inst, W, hcard, hW⟩
  exact ⟨A, inst, W, hcard, allEq_imp_topEq hs hW⟩

namespace W20
abbrev A := Fin 20

def rows : List (List ℤ) := [
  [0, 1, 1, 0, 1, 0, 0, -3, -1, 0, 2, 1, -2, 1, -1, 0, -1, 1, -1, 1],
  [-1, 0, 2, 1, -2, 1, -1, 0, 0, 1, 1, 0, 1, 0, 0, -3, -1, 1, -1, 1],
  [-1, -2, 0, 1, 2, -1, 1, 0, 0, -1, -1, 0, 1, 2, -2, 1, -1, 1, -1, 1],
  [0, -1, -1, 0, 1, 2, -2, 1, -1, -2, 0, 1, 2, -1, 1, 0, -1, 1, -1, 1],
  [-1, 2, -2, -1, 0, 1, 1, 0, 0, -1, 1, -2, -1, 0, 2, 1, 2, -2, 2, -2],
  [0, -1, 1, -2, -1, 0, 2, 1, -1, 2, -2, -1, 0, 1, 1, 0, 2, -2, 2, -2],
  [0, 1, -1, 2, -1, -2, 0, 1, 3, 0, 0, -1, 0, -1, -1, 0, -3, -3, 3, 3],
  [3, 0, 0, -1, 0, -1, -1, 0, 0, 1, -1, 2, -1, -2, 0, 1, 0, 0, 0, 0],
  [1, 0, 0, 1, 0, 1, -3, 0, 0, -1, 1, 2, 1, -2, 0, -1, -1, 1, -1, 1],
  [0, -1, 1, 2, 1, -2, 0, -1, 1, 0, 0, 1, 0, 1, -3, 0, 1, 1, -1, -1],
  [-2, -1, 1, 0, -1, 2, 0, 1, -1, 0, 0, -1, 2, 1, 1, -2, 1, 1, -1, -1],
  [-1, 0, 0, -1, 2, 1, 1, -2, -2, -1, 1, 0, -1, 2, 0, 1, 1, 1, -1, -1],
  [2, -1, -1, -2, 1, 0, 0, 1, -1, 0, -2, 1, 0, -1, 1, 2, 2, -2, 2, -2],
  [-1, 0, -2, 1, 0, -1, 1, 2, 2, -1, -1, -2, 1, 0, 0, 1, 2, -2, 2, -2],
  [1, 0, 2, -1, -2, -1, 1, 0, 0, 3, -1, 0, -1, 0, 0, -1, -3, 3, -3, 3],
  [0, 3, -1, 0, -1, 0, 0, -1, 1, 0, 2, -1, -2, -1, 1, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, -2, -2, 3, 0, 1, -1, -1, -1, -2, -2, 3, 0, 0, 0, 0, 0],
  [-1, -1, -1, -1, 2, 2, 3, 0, -1, -1, -1, -1, 2, 2, -3, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, -2, -2, -3, 0, 1, 1, 1, 1, -2, -2, 3, 0, 0, 0, 0, 0],
  [-1, -1, -1, -1, 2, 2, -3, 0, -1, 1, 1, 1, 2, 2, -3, 0, 0, 0, 0, 0]
]

def W (i j : A) : ℤ := ((rows[i.val]?).getD [])[j.val]?.getD 0
def label (bits : List ℕ) (i : A) : Bool := bits[i.val]?.getD 0 == 1
theorem ok : (∀ i j, W i j = -W j i) ∧ (∀ i, ∑ j, W i j = 0) ∧
    (∀ i j, |W i j| ≤ (3:ℕ)) := by decide +kernel

def atScore (i j : A) : ℕ := ((3:ℤ) + W i j).toNat
theorem range_ok : ∀ i j, atScore i j < 7 := by decide +kernel

def freq (g : A → A → Bool) (k : ℕ) : ℕ :=
  ∑ i, ∑ j, if g i j = true ∧ k = atScore i j then 1 else 0

def cellMask (f : A → Bool) (a b : Bool) (i j : A) :=
  decide (f i = a ∧ f j = b)

theorem expand (g : A → A → Bool) :
    (∑ i, ∑ j, if g i j then level 3 (W i j) else 0) =
    ∑ k ∈ range 7, (freq g k : ℤ[X]) * X^k := by
  simp only [freq, Nat.cast_sum, Finset.sum_mul, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm (s := range 7)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := range 7)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : g i j = true
  · simp only [h, ite_true, true_and, sum_ite_eq', mem_range, range_ok]
    try rfl
  · simp [h]

noncomputable def B : ℤ[X] := 3 + 10*X + 23*X^2 + 28*X^3 + 23*X^4 + 10*X^5 + 3*X^6

def vec (g : A → A → Bool) : List ℕ :=
  [freq g 0, freq g 1, freq g 2, freq g 3, freq g 4, freq g 5, freq g 6]
noncomputable def pol (c : List ℕ) : ℤ[X] :=
  ((c[0]?.getD 0 : ℕ) : ℤ[X]) + ((c[1]?.getD 0 : ℕ) : ℤ[X])*X + ((c[2]?.getD 0 : ℕ) : ℤ[X])*X^2 +
    ((c[3]?.getD 0 : ℕ) : ℤ[X])*X^3 + ((c[4]?.getD 0 : ℕ) : ℤ[X])*X^4 +
    ((c[5]?.getD 0 : ℕ) : ℤ[X])*X^5 + ((c[6]?.getD 0 : ℕ) : ℤ[X])*X^6

theorem seven (f : ℕ → ℕ) :
    (∑ k ∈ range 7, (f k : ℤ[X]) * X^k) =
     pol [f 0, f 1, f 2, f 3, f 4, f 5, f 6] := by
  simp [sum_range_succ, pol]

theorem poly_eq (g : A → A → Bool) :
    (∑ i, ∑ j, if g i j then level 3 (W i j) else 0) = pol (vec g) :=
  (expand g).trans (seven (freq g))

theorem cellPoly (f : A → Bool) (a b : Bool) :
    counts 3 W f a b = pol (vec (cellMask f a b)) := by
  simpa only [counts, cellMask, decide_eq_true_eq] using poly_eq (cellMask f a b)

theorem glob : globalCounts 3 W = 4 * B := by
  have hh : vec (fun _ _ => true) = [12, 40, 92, 112, 92, 40, 12] := by decide +kernel
  have h := poly_eq (fun _ _ => true)
  simp only [ite_true] at h
  refine h.trans ((congrArg pol hh).trans ?_)
  norm_num [pol, B]
  ring

def f23 := label [1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0]
theorem balanced23 : ∀ a, #{i | f23 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block23_0 : counts 3 W f23 false false = 2 + 8*X + 24*X^2 + 32*X^3 + 24*X^4 + 8*X^5 + 2*X^6 := by
  have h : vec (cellMask f23 false false) = [2, 8, 24, 32, 24, 8, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block23_1 : counts 3 W f23 false true = 5 + 12*X + 19*X^2 + 24*X^3 + 25*X^4 + 12*X^5 + 3*X^6 := by
  have h : vec (cellMask f23 false true) = [5, 12, 19, 24, 25, 12, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block23_2 : counts 3 W f23 true false = 3 + 12*X + 25*X^2 + 24*X^3 + 19*X^4 + 12*X^5 + 5*X^6 := by
  have h : vec (cellMask f23 true false) = [3, 12, 25, 24, 19, 12, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block23_3 : counts 3 W f23 true true = 2 + 8*X + 24*X^2 + 32*X^3 + 24*X^4 + 8*X^5 + 2*X^6 := by
  have h : vec (cellMask f23 true true) = [2, 8, 24, 32, 24, 8, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag23 : counts 3 W f23 false false = counts 3 W f23 true true :=
  block23_0.trans block23_3.symm
theorem profile23 : HasOrders (s := 3) (counts 3 W f23) B (some 0) (some 0) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-2) + (-8)*X + (-12)*X^2 + (-8)*X^3 + (-2)*X^4 else 2 + 8*X + 12*X^2 + 8*X^3 + 2*X^4) else (if b then 2 + 8*X + 12*X^2 + 8*X^3 + 2*X^4 else (-2) + (-8)*X + (-12)*X^2 + (-8)*X^3 + (-2)*X^4)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block23_0, block23_1, block23_2, block23_3, B] <;> ring
    · norm_num
  · refine ⟨(-2) + (-6)*X + (-6)*X^2 + (-2)*X^3, ?_, ?_⟩
    · norm_num [block23_1, block23_2, orderO]; ring
    · norm_num

def f25 := label [1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0]
theorem balanced25 : ∀ a, #{i | f25 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block25_0 : counts 3 W f25 false false = 2 + 8*X + 24*X^2 + 32*X^3 + 24*X^4 + 8*X^5 + 2*X^6 := by
  have h : vec (cellMask f25 false false) = [2, 8, 24, 32, 24, 8, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block25_1 : counts 3 W f25 false true = 5 + 8*X + 27*X^2 + 24*X^3 + 17*X^4 + 16*X^5 + 3*X^6 := by
  have h : vec (cellMask f25 false true) = [5, 8, 27, 24, 17, 16, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block25_2 : counts 3 W f25 true false = 3 + 16*X + 17*X^2 + 24*X^3 + 27*X^4 + 8*X^5 + 5*X^6 := by
  have h : vec (cellMask f25 true false) = [3, 16, 17, 24, 27, 8, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block25_3 : counts 3 W f25 true true = 2 + 8*X + 24*X^2 + 32*X^3 + 24*X^4 + 8*X^5 + 2*X^6 := by
  have h : vec (cellMask f25 true true) = [2, 8, 24, 32, 24, 8, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag25 : counts 3 W f25 false false = counts 3 W f25 true true :=
  block25_0.trans block25_3.symm
theorem profile25 : HasOrders (s := 3) (counts 3 W f25) B (some 0) (some 1) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-2) + (-8)*X + (-12)*X^2 + (-8)*X^3 + (-2)*X^4 else 2 + 8*X + 12*X^2 + 8*X^3 + 2*X^4) else (if b then 2 + 8*X + 12*X^2 + 8*X^3 + 2*X^4 else (-2) + (-8)*X + (-12)*X^2 + (-8)*X^3 + (-2)*X^4)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block25_0, block25_1, block25_2, block25_3, B] <;> ring
    · norm_num
  · refine ⟨(-2) + (-2)*X, ?_, ?_⟩
    · norm_num [block25_1, block25_2, orderO]; ring
    · norm_num

def f20 := label [1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1]
theorem balanced20 : ∀ a, #{i | f20 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block20_0 : counts 3 W f20 false false = 2 + 8*X + 24*X^2 + 32*X^3 + 24*X^4 + 8*X^5 + 2*X^6 := by
  have h : vec (cellMask f20 false false) = [2, 8, 24, 32, 24, 8, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block20_1 : counts 3 W f20 false true = 4 + 12*X + 22*X^2 + 24*X^3 + 22*X^4 + 12*X^5 + 4*X^6 := by
  have h : vec (cellMask f20 false true) = [4, 12, 22, 24, 22, 12, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block20_2 : counts 3 W f20 true false = 4 + 12*X + 22*X^2 + 24*X^3 + 22*X^4 + 12*X^5 + 4*X^6 := by
  have h : vec (cellMask f20 true false) = [4, 12, 22, 24, 22, 12, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block20_3 : counts 3 W f20 true true = 2 + 8*X + 24*X^2 + 32*X^3 + 24*X^4 + 8*X^5 + 2*X^6 := by
  have h : vec (cellMask f20 true true) = [2, 8, 24, 32, 24, 8, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag20 : counts 3 W f20 false false = counts 3 W f20 true true :=
  block20_0.trans block20_3.symm
theorem profile20 : HasOrders (s := 3) (counts 3 W f20) B (some 0) none := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-2) + (-8)*X + (-12)*X^2 + (-8)*X^3 + (-2)*X^4 else 2 + 8*X + 12*X^2 + 8*X^3 + 2*X^4) else (if b then 2 + 8*X + 12*X^2 + 8*X^3 + 2*X^4 else (-2) + (-8)*X + (-12)*X^2 + (-8)*X^3 + (-2)*X^4)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block20_0, block20_1, block20_2, block20_3, B] <;> ring
    · norm_num
  · exact block20_1.trans block20_2.symm

def f43 := label [1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0]
theorem balanced43 : ∀ a, #{i | f43 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block43_0 : counts 3 W f43 false false = 4 + 8*X + 22*X^2 + 32*X^3 + 22*X^4 + 8*X^5 + 4*X^6 := by
  have h : vec (cellMask f43 false false) = [4, 8, 22, 32, 22, 8, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block43_1 : counts 3 W f43 false true = 3 + 12*X + 21*X^2 + 24*X^3 + 27*X^4 + 12*X^5 + 1*X^6 := by
  have h : vec (cellMask f43 false true) = [3, 12, 21, 24, 27, 12, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block43_2 : counts 3 W f43 true false = 1 + 12*X + 27*X^2 + 24*X^3 + 21*X^4 + 12*X^5 + 3*X^6 := by
  have h : vec (cellMask f43 true false) = [1, 12, 27, 24, 21, 12, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block43_3 : counts 3 W f43 true true = 4 + 8*X + 22*X^2 + 32*X^3 + 22*X^4 + 8*X^5 + 4*X^6 := by
  have h : vec (cellMask f43 true true) = [4, 8, 22, 32, 22, 8, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag43 : counts 3 W f43 false false = counts 3 W f43 true true :=
  block43_0.trans block43_3.symm
theorem profile43 : HasOrders (s := 3) (counts 3 W f43) B (some 1) (some 0) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 4*X + 2*X^2 else (-2) + (-4)*X + (-2)*X^2) else (if b then (-2) + (-4)*X + (-2)*X^2 else 2 + 4*X + 2*X^2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block43_0, block43_1, block43_2, block43_3, B] <;> ring
    · norm_num
  · refine ⟨(-2) + (-6)*X + (-6)*X^2 + (-2)*X^3, ?_, ?_⟩
    · norm_num [block43_1, block43_2, orderO]; ring
    · norm_num

def f45 := label [1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0]
theorem balanced45 : ∀ a, #{i | f45 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block45_0 : counts 3 W f45 false false = 4 + 8*X + 22*X^2 + 32*X^3 + 22*X^4 + 8*X^5 + 4*X^6 := by
  have h : vec (cellMask f45 false false) = [4, 8, 22, 32, 22, 8, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block45_1 : counts 3 W f45 false true = 3 + 8*X + 29*X^2 + 24*X^3 + 19*X^4 + 16*X^5 + 1*X^6 := by
  have h : vec (cellMask f45 false true) = [3, 8, 29, 24, 19, 16, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block45_2 : counts 3 W f45 true false = 1 + 16*X + 19*X^2 + 24*X^3 + 29*X^4 + 8*X^5 + 3*X^6 := by
  have h : vec (cellMask f45 true false) = [1, 16, 19, 24, 29, 8, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block45_3 : counts 3 W f45 true true = 4 + 8*X + 22*X^2 + 32*X^3 + 22*X^4 + 8*X^5 + 4*X^6 := by
  have h : vec (cellMask f45 true true) = [4, 8, 22, 32, 22, 8, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag45 : counts 3 W f45 false false = counts 3 W f45 true true :=
  block45_0.trans block45_3.symm
theorem profile45 : HasOrders (s := 3) (counts 3 W f45) B (some 1) (some 1) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 4*X + 2*X^2 else (-2) + (-4)*X + (-2)*X^2) else (if b then (-2) + (-4)*X + (-2)*X^2 else 2 + 4*X + 2*X^2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block45_0, block45_1, block45_2, block45_3, B] <;> ring
    · norm_num
  · refine ⟨(-2) + (-2)*X, ?_, ?_⟩
    · norm_num [block45_1, block45_2, orderO]; ring
    · norm_num

def f40 := label [1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1]
theorem balanced40 : ∀ a, #{i | f40 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block40_0 : counts 3 W f40 false false = 4 + 8*X + 22*X^2 + 32*X^3 + 22*X^4 + 8*X^5 + 4*X^6 := by
  have h : vec (cellMask f40 false false) = [4, 8, 22, 32, 22, 8, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block40_1 : counts 3 W f40 false true = 2 + 12*X + 24*X^2 + 24*X^3 + 24*X^4 + 12*X^5 + 2*X^6 := by
  have h : vec (cellMask f40 false true) = [2, 12, 24, 24, 24, 12, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block40_2 : counts 3 W f40 true false = 2 + 12*X + 24*X^2 + 24*X^3 + 24*X^4 + 12*X^5 + 2*X^6 := by
  have h : vec (cellMask f40 true false) = [2, 12, 24, 24, 24, 12, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block40_3 : counts 3 W f40 true true = 4 + 8*X + 22*X^2 + 32*X^3 + 22*X^4 + 8*X^5 + 4*X^6 := by
  have h : vec (cellMask f40 true true) = [4, 8, 22, 32, 22, 8, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag40 : counts 3 W f40 false false = counts 3 W f40 true true :=
  block40_0.trans block40_3.symm
theorem profile40 : HasOrders (s := 3) (counts 3 W f40) B (some 1) none := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 4*X + 2*X^2 else (-2) + (-4)*X + (-2)*X^2) else (if b then (-2) + (-4)*X + (-2)*X^2 else 2 + 4*X + 2*X^2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block40_0, block40_1, block40_2, block40_3, B] <;> ring
    · norm_num
  · exact block40_1.trans block40_2.symm

def f63 := label [1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0]
theorem balanced63 : ∀ a, #{i | f63 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block63_0 : counts 3 W f63 false false = 2 + 16*X + 8*X^2 + 48*X^3 + 8*X^4 + 16*X^5 + 2*X^6 := by
  have h : vec (cellMask f63 false false) = [2, 16, 8, 48, 8, 16, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block63_1 : counts 3 W f63 false true = 5 + 4*X + 35*X^2 + 8*X^3 + 41*X^4 + 4*X^5 + 3*X^6 := by
  have h : vec (cellMask f63 false true) = [5, 4, 35, 8, 41, 4, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block63_2 : counts 3 W f63 true false = 3 + 4*X + 41*X^2 + 8*X^3 + 35*X^4 + 4*X^5 + 5*X^6 := by
  have h : vec (cellMask f63 true false) = [3, 4, 41, 8, 35, 4, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block63_3 : counts 3 W f63 true true = 2 + 16*X + 8*X^2 + 48*X^3 + 8*X^4 + 16*X^5 + 2*X^6 := by
  have h : vec (cellMask f63 true true) = [2, 16, 8, 48, 8, 16, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag63 : counts 3 W f63 false false = counts 3 W f63 true true :=
  block63_0.trans block63_3.symm
theorem profile63 : HasOrders (s := 3) (counts 3 W f63) B (some 2) (some 0) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-2) else 2) else (if b then 2 else (-2))), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block63_0, block63_1, block63_2, block63_3, B] <;> ring
    · norm_num
  · refine ⟨(-2) + (-6)*X + (-6)*X^2 + (-2)*X^3, ?_, ?_⟩
    · norm_num [block63_1, block63_2, orderO]; ring
    · norm_num

def f65 := label [1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0]
theorem balanced65 : ∀ a, #{i | f65 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block65_0 : counts 3 W f65 false false = 2 + 16*X + 8*X^2 + 48*X^3 + 8*X^4 + 16*X^5 + 2*X^6 := by
  have h : vec (cellMask f65 false false) = [2, 16, 8, 48, 8, 16, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block65_1 : counts 3 W f65 false true = 5 + 43*X^2 + 8*X^3 + 33*X^4 + 8*X^5 + 3*X^6 := by
  have h : vec (cellMask f65 false true) = [5, 0, 43, 8, 33, 8, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block65_2 : counts 3 W f65 true false = 3 + 8*X + 33*X^2 + 8*X^3 + 43*X^4 + 5*X^6 := by
  have h : vec (cellMask f65 true false) = [3, 8, 33, 8, 43, 0, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block65_3 : counts 3 W f65 true true = 2 + 16*X + 8*X^2 + 48*X^3 + 8*X^4 + 16*X^5 + 2*X^6 := by
  have h : vec (cellMask f65 true true) = [2, 16, 8, 48, 8, 16, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag65 : counts 3 W f65 false false = counts 3 W f65 true true :=
  block65_0.trans block65_3.symm
theorem profile65 : HasOrders (s := 3) (counts 3 W f65) B (some 2) (some 1) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-2) else 2) else (if b then 2 else (-2))), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block65_0, block65_1, block65_2, block65_3, B] <;> ring
    · norm_num
  · refine ⟨(-2) + (-2)*X, ?_, ?_⟩
    · norm_num [block65_1, block65_2, orderO]; ring
    · norm_num

def f60 := label [1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1]
theorem balanced60 : ∀ a, #{i | f60 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block60_0 : counts 3 W f60 false false = 2 + 16*X + 8*X^2 + 48*X^3 + 8*X^4 + 16*X^5 + 2*X^6 := by
  have h : vec (cellMask f60 false false) = [2, 16, 8, 48, 8, 16, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block60_1 : counts 3 W f60 false true = 4 + 4*X + 38*X^2 + 8*X^3 + 38*X^4 + 4*X^5 + 4*X^6 := by
  have h : vec (cellMask f60 false true) = [4, 4, 38, 8, 38, 4, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block60_2 : counts 3 W f60 true false = 4 + 4*X + 38*X^2 + 8*X^3 + 38*X^4 + 4*X^5 + 4*X^6 := by
  have h : vec (cellMask f60 true false) = [4, 4, 38, 8, 38, 4, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block60_3 : counts 3 W f60 true true = 2 + 16*X + 8*X^2 + 48*X^3 + 8*X^4 + 16*X^5 + 2*X^6 := by
  have h : vec (cellMask f60 true true) = [2, 16, 8, 48, 8, 16, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag60 : counts 3 W f60 false false = counts 3 W f60 true true :=
  block60_0.trans block60_3.symm
theorem profile60 : HasOrders (s := 3) (counts 3 W f60) B (some 2) none := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-2) else 2) else (if b then 2 else (-2))), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block60_0, block60_1, block60_2, block60_3, B] <;> ring
    · norm_num
  · exact block60_1.trans block60_2.symm

def f03 := label [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0]
theorem balanced03 : ∀ a, #{i | f03 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block03_0 : counts 3 W f03 false false = 3 + 10*X + 23*X^2 + 28*X^3 + 23*X^4 + 10*X^5 + 3*X^6 := by
  have h : vec (cellMask f03 false false) = [3, 10, 23, 28, 23, 10, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block03_1 : counts 3 W f03 false true = 4 + 10*X + 20*X^2 + 28*X^3 + 26*X^4 + 10*X^5 + 2*X^6 := by
  have h : vec (cellMask f03 false true) = [4, 10, 20, 28, 26, 10, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block03_2 : counts 3 W f03 true false = 2 + 10*X + 26*X^2 + 28*X^3 + 20*X^4 + 10*X^5 + 4*X^6 := by
  have h : vec (cellMask f03 true false) = [2, 10, 26, 28, 20, 10, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block03_3 : counts 3 W f03 true true = 3 + 10*X + 23*X^2 + 28*X^3 + 23*X^4 + 10*X^5 + 3*X^6 := by
  have h : vec (cellMask f03 true true) = [3, 10, 23, 28, 23, 10, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag03 : counts 3 W f03 false false = counts 3 W f03 true true :=
  block03_0.trans block03_3.symm
theorem profile03 : HasOrders (s := 3) (counts 3 W f03) B none (some 0) := by
  constructor
  · intro a b; cases a <;> cases b <;> norm_num [block03_0, block03_1, block03_2, block03_3, B] <;> ring
  · refine ⟨(-2) + (-6)*X + (-6)*X^2 + (-2)*X^3, ?_, ?_⟩
    · norm_num [block03_1, block03_2, orderO]; ring
    · norm_num

def f05 := label [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0]
theorem balanced05 : ∀ a, #{i | f05 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block05_0 : counts 3 W f05 false false = 3 + 10*X + 23*X^2 + 28*X^3 + 23*X^4 + 10*X^5 + 3*X^6 := by
  have h : vec (cellMask f05 false false) = [3, 10, 23, 28, 23, 10, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block05_1 : counts 3 W f05 false true = 4 + 6*X + 28*X^2 + 28*X^3 + 18*X^4 + 14*X^5 + 2*X^6 := by
  have h : vec (cellMask f05 false true) = [4, 6, 28, 28, 18, 14, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block05_2 : counts 3 W f05 true false = 2 + 14*X + 18*X^2 + 28*X^3 + 28*X^4 + 6*X^5 + 4*X^6 := by
  have h : vec (cellMask f05 true false) = [2, 14, 18, 28, 28, 6, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block05_3 : counts 3 W f05 true true = 3 + 10*X + 23*X^2 + 28*X^3 + 23*X^4 + 10*X^5 + 3*X^6 := by
  have h : vec (cellMask f05 true true) = [3, 10, 23, 28, 23, 10, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag05 : counts 3 W f05 false false = counts 3 W f05 true true :=
  block05_0.trans block05_3.symm
theorem profile05 : HasOrders (s := 3) (counts 3 W f05) B none (some 1) := by
  constructor
  · intro a b; cases a <;> cases b <;> norm_num [block05_0, block05_1, block05_2, block05_3, B] <;> ring
  · refine ⟨(-2) + (-2)*X, ?_, ?_⟩
    · norm_num [block05_1, block05_2, orderO]; ring
    · norm_num

def f00 := label [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1]
theorem balanced00 : ∀ a, #{i | f00 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block00_0 : counts 3 W f00 false false = 3 + 10*X + 23*X^2 + 28*X^3 + 23*X^4 + 10*X^5 + 3*X^6 := by
  have h : vec (cellMask f00 false false) = [3, 10, 23, 28, 23, 10, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block00_1 : counts 3 W f00 false true = 3 + 10*X + 23*X^2 + 28*X^3 + 23*X^4 + 10*X^5 + 3*X^6 := by
  have h : vec (cellMask f00 false true) = [3, 10, 23, 28, 23, 10, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block00_2 : counts 3 W f00 true false = 3 + 10*X + 23*X^2 + 28*X^3 + 23*X^4 + 10*X^5 + 3*X^6 := by
  have h : vec (cellMask f00 true false) = [3, 10, 23, 28, 23, 10, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block00_3 : counts 3 W f00 true true = 3 + 10*X + 23*X^2 + 28*X^3 + 23*X^4 + 10*X^5 + 3*X^6 := by
  have h : vec (cellMask f00 true true) = [3, 10, 23, 28, 23, 10, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag00 : counts 3 W f00 false false = counts 3 W f00 true true :=
  block00_0.trans block00_3.symm
theorem profile00 : HasOrders (s := 3) (counts 3 W f00) B none none := by
  constructor
  · intro a b; cases a <;> cases b <;> norm_num [block00_0, block00_1, block00_2, block00_3, B] <;> ring
  · exact block00_1.trans block00_2.symm

theorem simultaneous20_all_eq : SimultaneousAllEqDiag 3 W := by
  refine ⟨ok.1, ok.2.1, ok.2.2, B, glob, ?_⟩
  have E : ∀ e : EvenOrder 3, e = some 0 ∨ e = some 1 ∨ e = some 2 ∨ e = none := by decide
  have O : ∀ o : OddOrder 3, o = some 0 ∨ o = some 1 ∨ o = none := by decide
  intro e o
  rcases E e with rfl | rfl | rfl | rfl <;> rcases O o with rfl | rfl | rfl
  · exact ⟨f23, balanced23, profile23, eqDiag23⟩
  · exact ⟨f25, balanced25, profile25, eqDiag25⟩
  · exact ⟨f20, balanced20, profile20, eqDiag20⟩
  · exact ⟨f43, balanced43, profile43, eqDiag43⟩
  · exact ⟨f45, balanced45, profile45, eqDiag45⟩
  · exact ⟨f40, balanced40, profile40, eqDiag40⟩
  · exact ⟨f63, balanced63, profile63, eqDiag63⟩
  · exact ⟨f65, balanced65, profile65, eqDiag65⟩
  · exact ⟨f60, balanced60, profile60, eqDiag60⟩
  · exact ⟨f03, balanced03, profile03, eqDiag03⟩
  · exact ⟨f05, balanced05, profile05, eqDiag05⟩
  · exact ⟨f00, balanced00, profile00, eqDiag00⟩

end W20

theorem q_s_all_eq_three_le_20 : q_s_all_eq 3 ≤ 20 :=
  Nat.sInf_le ⟨W20.A, inferInstance, W20.W, Fintype.card_fin _, W20.simultaneous20_all_eq⟩

theorem q_s_eq_three_le_20 : q_s_eq 3 (by decide) ≤ 20 :=
  (q_s_eq_le_q_s_all_eq (by decide) ⟨20, ⟨W20.A, inferInstance, W20.W, Fintype.card_fin _, W20.simultaneous20_all_eq⟩⟩).trans q_s_all_eq_three_le_20

#print axioms q_s_all_eq_three_le_20
#print axioms q_s_eq_three_le_20
end DetectionOrders.EqualDiagonal
