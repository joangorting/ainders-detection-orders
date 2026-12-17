import DetectionOrders.Bridge

/- Standalone supplement to RC2. The printed bit b becomes the Boolean b.
   Complementing every bit leaves both orders unchanged. -/
open Finset Polynomial
open DetectionOrders.AsymptoticUpper

namespace Eighteen
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
abbrev A := Fin 18

def rows : List (List ℤ) :=  [[0, -1, 1, 1, 1, -1, -1, 1, -2, -1, 2, -1, 0, 0, -2, 3, -3, 3],
  [1, 0, 1, -1, -1, -1, -1, -1, -1, 1, -2, 1, 1, 1, 1, 1, -1, 1],
  [-1, -1, 0, 1, 0, 0, 1, 1, -1, 0, 0, 0, 0, 1, 0, 0, 0, -1],
  [-1, 1, -1, 0, 1, 1, 1, 1, 1, 0, 0, 0, -2, -2, 0, 1, -1, 0],
  [-1, 1, 0, -1, 0, 3, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1],
  [1, 1, 0, -1, -3, 0, 1, -1, 1, 0, 0, 1, 0, 1, 0, 1, -1, -1],
  [1, 1, -1, -1, 1, -1, 0, 1, 0, 2, -1, 0, 0, -2, 0, 1, -1, 0],
  [-1, 1, -1, -1, -1, 1, -1, 0, 0, 0, -1, 1, 1, 1, 1, 1, 0, -1],
  [2, 1, 1, -1, 0, -1, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, 0, -2],
  [1, -1, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
  [-2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0],
  [1, -1, 0, 0, 0, -1, 0, -1, -2, 0, 0, 0, 0, 0, 2, -2, 2, 2],
  [0, -1, 0, 2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -2, -2, 2, 2],
  [0, -1, -1, 2, 0, -1, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, -1, 0, 0, 0, 0, 0, -1, 2, 0, 0, -2, 2, 0, 0, -2, 2, -2],
  [-3, -1, 0, -1, 0, -1, -1, -1, 0, 0, 2, 2, 2, 0, 2, 0, 0, 0],
  [3, 1, 0, 1, 1, 1, 1, 0, 0, -2, 0, -2, -2, 0, -2, 0, 0, 0],
  [-3, -1, 1, 0, 1, 1, 0, 1, 2, 0, 0, -2, -2, 0, 2, 0, 0, 0]]

def W (i j : A) : ℤ := ((rows[i.val]?).getD [])[j.val]?.getD 0
def label (bits : List ℕ) (i : A) : Bool := bits[i.val]?.getD 0 == 1
theorem ok : (∀ i j, W i j = -W j i) ∧ (∀ i, ∑ j, W i j = 0) ∧
    (∀ i j, |W i j| ≤ (3:ℕ)) := by decide +kernel

def atScore (i j : A) : ℕ := ((3:ℤ)+W i j).toNat
theorem range_ok : ∀ i j, atScore i j < 7 := by decide +kernel

def freq (g : A → A → Bool) (k : ℕ) : ℕ :=
  ∑ i, ∑ j, if g i j = true ∧ k = atScore i j then 1 else 0

def cellMask (f : A → Bool) (a b : Bool) (i j : A) :=
  decide (f i = a ∧ f j = b)
def cellFreq (f : A → Bool) (a b : Bool) := freq (cellMask f a b)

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

noncomputable def B : ℤ[X] := 1 + 6*X + 15*X^2 + 37*X^3 + 15*X^4 + 6*X^5 + X^6

def vec (g : A → A → Bool) : List ℕ :=
  [freq g 0, freq g 1, freq g 2, freq g 3, freq g 4, freq g 5, freq g 6]
noncomputable def pol (c : List ℕ) : ℤ[X] :=
  ((c[0]?.getD 0 : ℕ) : ℤ[X]) + ((c[1]?.getD 0 : ℕ) : ℤ[X])*X + ((c[2]?.getD 0 : ℕ) : ℤ[X])*X^2 +
    ((c[3]?.getD 0 : ℕ) : ℤ[X])*X^3 + ((c[4]?.getD 0 : ℕ) : ℤ[X])*X^4 +
    ((c[5]?.getD 0 : ℕ) : ℤ[X])*X^5 + ((c[6]?.getD 0 : ℕ) : ℤ[X])*X^6

theorem seven (f : ℕ → ℕ) :
    (∑ k ∈ range 7, (f k : ℤ[X]) * X^k) =
     pol [f 0,f 1,f 2,f 3,f 4,f 5,f 6] := by
  simp [sum_range_succ,pol]

theorem poly_eq (g : A → A → Bool) :
    (∑ i, ∑ j, if g i j then level 3 (W i j) else 0) = pol (vec g) := by
  exact (expand g).trans (seven (freq g))

theorem cellPoly (f : A → Bool) (a b : Bool) :
    counts 3 W f a b = pol (vec (cellMask f a b)) := by
  simpa only [counts, cellMask, decide_eq_true_eq] using poly_eq (cellMask f a b)

theorem glob : globalCounts 3 W = 4*B := by
  have hh : vec (fun _ _ => true) = [4,24,60,148,60,24,4] := by decide +kernel
  have h := poly_eq (fun _ _ => true)
  simp only [ite_true] at h
  refine h.trans ((congrArg pol hh).trans ?_)
  norm_num [pol,B]
  ring


def f23 := label [1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
theorem balanced23 : ∀ a, #{i | f23 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block23_0 : counts 3 W f23 false false = 12*X^1 + 5*X^2 + 47*X^3 + 5*X^4 + 12*X^5 := by
  have h : vec (cellMask f23 false false) = [0, 12, 5, 47, 5, 12, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block23_1 : counts 3 W f23 false true = 3 + 3*X^1 + 16*X^2 + 37*X^3 + 14*X^4 + 7*X^5 + 1*X^6 := by
  have h : vec (cellMask f23 false true) = [3, 3, 16, 37, 14, 7, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block23_2 : counts 3 W f23 true false = 1 + 7*X^1 + 14*X^2 + 37*X^3 + 16*X^4 + 3*X^5 + 3*X^6 := by
  have h : vec (cellMask f23 true false) = [1, 7, 14, 37, 16, 3, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block23_3 : counts 3 W f23 true true = 2*X^1 + 25*X^2 + 27*X^3 + 25*X^4 + 2*X^5 := by
  have h : vec (cellMask f23 true true) = [0, 2, 25, 27, 25, 2, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile23 : HasOrders (s := 3) (counts 3 W f23) B ((some 0)) ((some 0)) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-2) + (-12)*X^1 + (-2)*X^2 + (-12)*X^3 + (-2)*X^4 else 2 + 2*X^1 + 2*X^2 + 2*X^3 + 2*X^4) else (if b then 2 + 2*X^1 + 2*X^2 + 2*X^3 + 2*X^4 else (-2) + 8*X^1 + (-2)*X^2 + 8*X^3 + (-2)*X^4)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block23_0, block23_1, block23_2, block23_3, B] <;> ring
    · norm_num
  · refine ⟨(-2) + (-2)*X^1 + (-2)*X^2 + (-2)*X^3, ?_, ?_⟩
    · norm_num [block23_1, block23_2, orderO]; ring
    · norm_num

def f25 := label [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem balanced25 : ∀ a, #{i | f25 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block25_0 : counts 3 W f25 false false = 13*X^1 + 55*X^3 + 13*X^5 := by
  have h : vec (cellMask f25 false false) = [0, 13, 0, 55, 0, 13, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block25_1 : counts 3 W f25 false true = 2 + 3*X^1 + 18*X^2 + 37*X^3 + 13*X^4 + 7*X^5 + 1*X^6 := by
  have h : vec (cellMask f25 false true) = [2, 3, 18, 37, 13, 7, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block25_2 : counts 3 W f25 true false = 1 + 7*X^1 + 13*X^2 + 37*X^3 + 18*X^4 + 3*X^5 + 2*X^6 := by
  have h : vec (cellMask f25 true false) = [1, 7, 13, 37, 18, 3, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block25_3 : counts 3 W f25 true true = 1 + 1*X^1 + 29*X^2 + 19*X^3 + 29*X^4 + 1*X^5 + 1*X^6 := by
  have h : vec (cellMask f25 true true) = [1, 1, 29, 19, 29, 1, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile25 : HasOrders (s := 3) (counts 3 W f25) B ((some 0)) ((some 1)) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-10)*X^1 + 8*X^2 + (-10)*X^3 else 1 + 1*X^4) else (if b then 1 + 1*X^4 else (-2) + 10*X^1 + (-8)*X^2 + 10*X^3 + (-2)*X^4)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block25_0, block25_1, block25_2, block25_3, B] <;> ring
    · norm_num
  · refine ⟨(-1) + (-1)*X^1, ?_, ?_⟩
    · norm_num [block25_1, block25_2, orderO]; ring
    · norm_num

def f20 := label [0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0]
theorem balanced20 : ∀ a, #{i | f20 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block20_0 : counts 3 W f20 false false = 3 + 12*X^1 + 3*X^2 + 45*X^3 + 3*X^4 + 12*X^5 + 3*X^6 := by
  have h : vec (cellMask f20 false false) = [3, 12, 3, 45, 3, 12, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block20_1 : counts 3 W f20 false true = 5*X^1 + 19*X^2 + 33*X^3 + 19*X^4 + 5*X^5 := by
  have h : vec (cellMask f20 false true) = [0, 5, 19, 33, 19, 5, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block20_2 : counts 3 W f20 true false = 5*X^1 + 19*X^2 + 33*X^3 + 19*X^4 + 5*X^5 := by
  have h : vec (cellMask f20 true false) = [0, 5, 19, 33, 19, 5, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block20_3 : counts 3 W f20 true true = 1 + 2*X^1 + 19*X^2 + 37*X^3 + 19*X^4 + 2*X^5 + 1*X^6 := by
  have h : vec (cellMask f20 true true) = [1, 2, 19, 37, 19, 2, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile20 : HasOrders (s := 3) (counts 3 W f20) B ((some 0)) (none) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-8)*X^1 + (-8)*X^2 + (-8)*X^3 else (-2) + (-6)*X^1 + (-2)*X^2 + (-6)*X^3 + (-2)*X^4) else (if b then (-2) + (-6)*X^1 + (-2)*X^2 + (-6)*X^3 + (-2)*X^4 else 4 + 20*X^1 + 12*X^2 + 20*X^3 + 4*X^4)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block20_0, block20_1, block20_2, block20_3, B] <;> ring
    · norm_num
  · exact block20_1.trans block20_2.symm

def f43 := label [1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0]
theorem balanced43 : ∀ a, #{i | f43 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block43_0 : counts 3 W f43 false false = 11*X^1 + 4*X^2 + 51*X^3 + 4*X^4 + 11*X^5 := by
  have h : vec (cellMask f43 false false) = [0, 11, 4, 51, 4, 11, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block43_1 : counts 3 W f43 false true = 1 + 4*X^1 + 19*X^2 + 36*X^3 + 14*X^4 + 5*X^5 + 2*X^6 := by
  have h : vec (cellMask f43 false true) = [1, 4, 19, 36, 14, 5, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block43_2 : counts 3 W f43 true false = 2 + 5*X^1 + 14*X^2 + 36*X^3 + 19*X^4 + 4*X^5 + 1*X^6 := by
  have h : vec (cellMask f43 true false) = [2, 5, 14, 36, 19, 4, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block43_3 : counts 3 W f43 true true = 1 + 4*X^1 + 23*X^2 + 25*X^3 + 23*X^4 + 4*X^5 + 1*X^6 := by
  have h : vec (cellMask f43 true true) = [1, 4, 23, 25, 23, 4, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile43 : HasOrders (s := 3) (counts 3 W f43) B ((some 1)) ((some 0)) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-4)*X^1 else 1 + 1*X^1 + 1*X^2) else (if b then 1 + 1*X^1 + 1*X^2 else (-2) + 2*X^1 + (-2)*X^2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block43_0, block43_1, block43_2, block43_3, B] <;> ring
    · norm_num
  · refine ⟨1 + 4*X^1 + 4*X^2 + 1*X^3, ?_, ?_⟩
    · norm_num [block43_1, block43_2, orderO]; ring
    · norm_num

def f45 := label [0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0]
theorem balanced45 : ∀ a, #{i | f45 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block45_0 : counts 3 W f45 false false = 3 + 1*X^1 + 17*X^2 + 39*X^3 + 17*X^4 + 1*X^5 + 3*X^6 := by
  have h : vec (cellMask f45 false false) = [3, 1, 17, 39, 17, 1, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block45_1 : counts 3 W f45 false true = 9*X^1 + 13*X^2 + 35*X^3 + 18*X^4 + 5*X^5 + 1*X^6 := by
  have h : vec (cellMask f45 false true) = [0, 9, 13, 35, 18, 5, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block45_2 : counts 3 W f45 true false = 1 + 5*X^1 + 18*X^2 + 35*X^3 + 13*X^4 + 9*X^5 := by
  have h : vec (cellMask f45 true false) = [1, 5, 18, 35, 13, 9, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block45_3 : counts 3 W f45 true true = 9*X^1 + 12*X^2 + 39*X^3 + 12*X^4 + 9*X^5 := by
  have h : vec (cellMask f45 true true) = [0, 9, 12, 39, 12, 9, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile45 : HasOrders (s := 3) (counts 3 W f45) B ((some 1)) ((some 1)) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-2) + (-2)*X^1 + (-2)*X^2 else (-1) + (-2)*X^1 + (-1)*X^2) else (if b then (-1) + (-2)*X^1 + (-1)*X^2 else 4 + 6*X^1 + 4*X^2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block45_0, block45_1, block45_2, block45_3, B] <;> ring
    · norm_num
  · refine ⟨1 + 1*X^1, ?_, ?_⟩
    · norm_num [block45_1, block45_2, orderO]; ring
    · norm_num

def f40 := label [0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0]
theorem balanced40 : ∀ a, #{i | f40 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block40_0 : counts 3 W f40 false false = 1 + 7*X^1 + 11*X^2 + 43*X^3 + 11*X^4 + 7*X^5 + 1*X^6 := by
  have h : vec (cellMask f40 false false) = [1, 7, 11, 43, 11, 7, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block40_1 : counts 3 W f40 false true = 1 + 5*X^1 + 19*X^2 + 31*X^3 + 19*X^4 + 5*X^5 + 1*X^6 := by
  have h : vec (cellMask f40 false true) = [1, 5, 19, 31, 19, 5, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block40_2 : counts 3 W f40 true false = 1 + 5*X^1 + 19*X^2 + 31*X^3 + 19*X^4 + 5*X^5 + 1*X^6 := by
  have h : vec (cellMask f40 true false) = [1, 5, 19, 31, 19, 5, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block40_3 : counts 3 W f40 true true = 1 + 7*X^1 + 11*X^2 + 43*X^3 + 11*X^4 + 7*X^5 + 1*X^6 := by
  have h : vec (cellMask f40 true true) = [1, 7, 11, 43, 11, 7, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile40 : HasOrders (s := 3) (counts 3 W f40) B ((some 1)) (none) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2*X^1 else (-2)*X^1) else (if b then (-2)*X^1 else 2*X^1)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block40_0, block40_1, block40_2, block40_3, B] <;> ring
    · norm_num
  · exact block40_1.trans block40_2.symm

def f63 := label [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]
theorem balanced63 : ∀ a, #{i | f63 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block63_0 : counts 3 W f63 false false = 2 + 30*X^2 + 17*X^3 + 30*X^4 + 2*X^6 := by
  have h : vec (cellMask f63 false false) = [2, 0, 30, 17, 30, 0, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block63_1 : counts 3 W f63 false true = 1 + 8*X^1 + 11*X^2 + 37*X^3 + 19*X^4 + 4*X^5 + 1*X^6 := by
  have h : vec (cellMask f63 false true) = [1, 8, 11, 37, 19, 4, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block63_2 : counts 3 W f63 true false = 1 + 4*X^1 + 19*X^2 + 37*X^3 + 11*X^4 + 8*X^5 + 1*X^6 := by
  have h : vec (cellMask f63 true false) = [1, 4, 19, 37, 11, 8, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block63_3 : counts 3 W f63 true true = 12*X^1 + 57*X^3 + 12*X^5 := by
  have h : vec (cellMask f63 true true) = [0, 12, 0, 57, 0, 12, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile63 : HasOrders (s := 3) (counts 3 W f63) B ((some 2)) ((some 0)) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-2) else 0) else (if b then 0 else 2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block63_0, block63_1, block63_2, block63_3, B] <;> ring
    · norm_num
  · refine ⟨(-4)*X^1 + (-4)*X^2, ?_, ?_⟩
    · norm_num [block63_1, block63_2, orderO]; ring
    · norm_num

def f65 := label [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
theorem balanced65 : ∀ a, #{i | f65 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block65_0 : counts 3 W f65 false false = 12*X^1 + 57*X^3 + 12*X^5 := by
  have h : vec (cellMask f65 false false) = [0, 12, 0, 57, 0, 12, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block65_1 : counts 3 W f65 false true = 2 + 2*X^1 + 20*X^2 + 37*X^3 + 10*X^4 + 10*X^5 := by
  have h : vec (cellMask f65 false true) = [2, 2, 20, 37, 10, 10, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block65_2 : counts 3 W f65 true false = 10*X^1 + 10*X^2 + 37*X^3 + 20*X^4 + 2*X^5 + 2*X^6 := by
  have h : vec (cellMask f65 true false) = [0, 10, 10, 37, 20, 2, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block65_3 : counts 3 W f65 true true = 2 + 30*X^2 + 17*X^3 + 30*X^4 + 2*X^6 := by
  have h : vec (cellMask f65 true true) = [2, 0, 30, 17, 30, 0, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile65 : HasOrders (s := 3) (counts 3 W f65) B ((some 2)) ((some 1)) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 else 0) else (if b then 0 else (-2))), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block65_0, block65_1, block65_2, block65_3, B] <;> ring
    · norm_num
  · refine ⟨(-2) + (-2)*X^1, ?_, ?_⟩
    · norm_num [block65_1, block65_2, orderO]; ring
    · norm_num

def f60 := label [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
theorem balanced60 : ∀ a, #{i | f60 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block60_0 : counts 3 W f60 false false = 12*X^1 + 57*X^3 + 12*X^5 := by
  have h : vec (cellMask f60 false false) = [0, 12, 0, 57, 0, 12, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block60_1 : counts 3 W f60 false true = 1 + 6*X^1 + 15*X^2 + 37*X^3 + 15*X^4 + 6*X^5 + 1*X^6 := by
  have h : vec (cellMask f60 false true) = [1, 6, 15, 37, 15, 6, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block60_2 : counts 3 W f60 true false = 1 + 6*X^1 + 15*X^2 + 37*X^3 + 15*X^4 + 6*X^5 + 1*X^6 := by
  have h : vec (cellMask f60 true false) = [1, 6, 15, 37, 15, 6, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block60_3 : counts 3 W f60 true true = 2 + 30*X^2 + 17*X^3 + 30*X^4 + 2*X^6 := by
  have h : vec (cellMask f60 true true) = [2, 0, 30, 17, 30, 0, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile60 : HasOrders (s := 3) (counts 3 W f60) B ((some 2)) (none) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 else 0) else (if b then 0 else (-2))), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block60_0, block60_1, block60_2, block60_3, B] <;> ring
    · norm_num
  · exact block60_1.trans block60_2.symm

def f03 := label [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0]
theorem balanced03 : ∀ a, #{i | f03 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block03_0 : counts 3 W f03 false false = 1 + 6*X^1 + 15*X^2 + 37*X^3 + 15*X^4 + 6*X^5 + 1*X^6 := by
  have h : vec (cellMask f03 false false) = [1, 6, 15, 37, 15, 6, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block03_1 : counts 3 W f03 false true = 1 + 8*X^1 + 11*X^2 + 37*X^3 + 19*X^4 + 4*X^5 + 1*X^6 := by
  have h : vec (cellMask f03 false true) = [1, 8, 11, 37, 19, 4, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block03_2 : counts 3 W f03 true false = 1 + 4*X^1 + 19*X^2 + 37*X^3 + 11*X^4 + 8*X^5 + 1*X^6 := by
  have h : vec (cellMask f03 true false) = [1, 4, 19, 37, 11, 8, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block03_3 : counts 3 W f03 true true = 1 + 6*X^1 + 15*X^2 + 37*X^3 + 15*X^4 + 6*X^5 + 1*X^6 := by
  have h : vec (cellMask f03 true true) = [1, 6, 15, 37, 15, 6, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile03 : HasOrders (s := 3) (counts 3 W f03) B (none) ((some 0)) := by
  constructor
  · intro a b; cases a <;> cases b <;> norm_num [block03_0, block03_1, block03_2, block03_3, B] <;> ring
  · refine ⟨(-4)*X^1 + (-4)*X^2, ?_, ?_⟩
    · norm_num [block03_1, block03_2, orderO]; ring
    · norm_num

def f05 := label [1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0]
theorem balanced05 : ∀ a, #{i | f05 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block05_0 : counts 3 W f05 false false = 1 + 6*X^1 + 15*X^2 + 37*X^3 + 15*X^4 + 6*X^5 + 1*X^6 := by
  have h : vec (cellMask f05 false false) = [1, 6, 15, 37, 15, 6, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block05_1 : counts 3 W f05 false true = 2 + 2*X^1 + 20*X^2 + 37*X^3 + 10*X^4 + 10*X^5 := by
  have h : vec (cellMask f05 false true) = [2, 2, 20, 37, 10, 10, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block05_2 : counts 3 W f05 true false = 10*X^1 + 10*X^2 + 37*X^3 + 20*X^4 + 2*X^5 + 2*X^6 := by
  have h : vec (cellMask f05 true false) = [0, 10, 10, 37, 20, 2, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block05_3 : counts 3 W f05 true true = 1 + 6*X^1 + 15*X^2 + 37*X^3 + 15*X^4 + 6*X^5 + 1*X^6 := by
  have h : vec (cellMask f05 true true) = [1, 6, 15, 37, 15, 6, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile05 : HasOrders (s := 3) (counts 3 W f05) B (none) ((some 1)) := by
  constructor
  · intro a b; cases a <;> cases b <;> norm_num [block05_0, block05_1, block05_2, block05_3, B] <;> ring
  · refine ⟨(-2) + (-2)*X^1, ?_, ?_⟩
    · norm_num [block05_1, block05_2, orderO]; ring
    · norm_num

def f00 := label [1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0]
theorem balanced00 : ∀ a, #{i | f00 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block00_0 : counts 3 W f00 false false = 1 + 6*X^1 + 15*X^2 + 37*X^3 + 15*X^4 + 6*X^5 + 1*X^6 := by
  have h : vec (cellMask f00 false false) = [1, 6, 15, 37, 15, 6, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block00_1 : counts 3 W f00 false true = 1 + 6*X^1 + 15*X^2 + 37*X^3 + 15*X^4 + 6*X^5 + 1*X^6 := by
  have h : vec (cellMask f00 false true) = [1, 6, 15, 37, 15, 6, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block00_2 : counts 3 W f00 true false = 1 + 6*X^1 + 15*X^2 + 37*X^3 + 15*X^4 + 6*X^5 + 1*X^6 := by
  have h : vec (cellMask f00 true false) = [1, 6, 15, 37, 15, 6, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block00_3 : counts 3 W f00 true true = 1 + 6*X^1 + 15*X^2 + 37*X^3 + 15*X^4 + 6*X^5 + 1*X^6 := by
  have h : vec (cellMask f00 true true) = [1, 6, 15, 37, 15, 6, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile00 : HasOrders (s := 3) (counts 3 W f00) B (none) (none) := by
  constructor
  · intro a b; cases a <;> cases b <;> norm_num [block00_0, block00_1, block00_2, block00_3, B] <;> ring
  · exact block00_1.trans block00_2.symm

theorem simultaneous18 : Simultaneous 3 W := by
  refine ⟨ok.1, ok.2.1, ok.2.2, B, glob, ?_⟩
  have E : ∀ e : EvenOrder 3, e = some 0 ∨ e = some 1 ∨ e = some 2 ∨ e = none := by decide
  have O : ∀ o : OddOrder 3, o = some 0 ∨ o = some 1 ∨ o = none := by decide
  intro e o
  rcases E e with rfl|rfl|rfl|rfl <;> rcases O o with rfl|rfl|rfl
  · exact ⟨f23, balanced23, profile23⟩
  · exact ⟨f25, balanced25, profile25⟩
  · exact ⟨f20, balanced20, profile20⟩
  · exact ⟨f43, balanced43, profile43⟩
  · exact ⟨f45, balanced45, profile45⟩
  · exact ⟨f40, balanced40, profile40⟩
  · exact ⟨f63, balanced63, profile63⟩
  · exact ⟨f65, balanced65, profile65⟩
  · exact ⟨f60, balanced60, profile60⟩
  · exact ⟨f03, balanced03, profile03⟩
  · exact ⟨f05, balanced05, profile05⟩
  · exact ⟨f00, balanced00, profile00⟩

theorem exact_three : q_s 3 = 18 := by
  have feas : 18 ∈ feasible 3 := ⟨A, inferInstance, W, Fintype.card_fin _, simultaneous18⟩
  exact Nat.le_antisymm (Nat.sInf_le feas)
    (DetectionOrders.Bridge.q_s_strict (s := 3) (by decide)).1

#print axioms exact_three
end Eighteen
