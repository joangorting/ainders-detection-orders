import DetectionOrders.Bridge
import DetectionOrders.EqualDiagonal
import DetectionOrders.EqualDiagonalLower

/-! # Exact `q_4^= = 36` and `q_4 ≤ 36` via explicit 36-letter all-equal-diagonal witness -/
open Finset Polynomial
open DetectionOrders.AsymptoticUpper
open DetectionOrders.EqualDiagonal

namespace DetectionOrders.ThirtySixWitness
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
abbrev A := Fin 36

def rows : List (List ℤ) := [
  [0, -2, 3, -2, 1, -2, 1, -2, 1, 3, 1, 3, 1, 1, 3, 1, 1, 1, 1, 3, 1, -2, -2, 1, -2, -2, -2, 3, -2, -2, 1, 1, -2, -4, -2, -2],
  [2, 0, 4, -3, 2, 2, -1, -1, -1, -1, -1, -3, -3, -1, -1, -1, -1, -1, -3, -3, -1, 2, 2, -1, 2, 2, 2, -3, 2, -1, 2, 2, -1, 2, 2, 2],
  [-3, -4, 0, -1, 3, 1, -1, -1, 1, 3, 1, 1, -1, -2, 1, 3, 3, -2, 1, -1, 1, -2, -2, -2, 1, 2, 2, -2, 3, -2, -2, -2, -2, 1, 2, 2],
  [2, 3, 1, 0, 1, 1, 1, 1, 3, 1, 1, 1, 3, -2, 3, 1, -2, 3, -1, 1, 1, -2, -2, 1, -2, -2, -2, -2, 3, -2, -2, -2, -2, -4, -1, -2],
  [-1, -2, -3, -1, 0, 2, 2, 2, -2, 0, 4, 4, -2, 0, 0, 0, 0, -2, 0, 2, 0, 1, 1, 1, -1, -3, 3, -1, -1, -3, -1, -1, -1, 1, 1, 1],
  [2, -2, -1, -1, -2, 0, -2, 2, 2, -2, 0, -2, -2, 2, -2, 0, 0, 2, 0, 0, -2, 1, -1, -1, -1, 1, 3, 3, 3, -1, -1, -3, -1, 1, 1, 4],
  [-1, 1, 1, -1, -2, 2, 0, -3, -2, 2, -2, -2, 0, 2, 0, -2, 0, 0, 2, 0, 2, 1, -1, 1, -1, 3, 3, 1, -3, -1, -1, -1, -1, 1, 1, 1],
  [2, 1, 1, -1, -2, -2, 3, 0, 0, -2, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0, 0, 1, 1, -1, -1, 2, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1],
  [-1, 1, -1, -3, 2, -2, 2, 0, 0, 4, 2, 0, 0, 2, 0, -4, -2, -2, -2, 0, 2, -1, 1, -1, -1, 1, -3, 2, -1, -1, -1, 2, 2, 1, 1, 1],
  [-3, 1, -3, -1, 0, 2, -2, 2, -4, 0, 0, 3, -2, 0, 4, 0, 2, 0, 2, 0, 0, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -3, -1, 1, 1, 1],
  [-1, 1, -1, -1, -4, 0, 2, 0, -2, 0, 0, -2, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 1, 2, -1, 1, 1, -1, -1, -1, 3, -1, -1, 1, 1, -3],
  [-3, 3, -1, -1, -4, 2, 2, 0, 0, -3, 2, 0, 2, 2, -2, 2, -2, 2, 2, 2, 0, 1, -1, -1, 1, 3, -3, -1, -1, -1, -3, -1, -1, 1, 1, 1],
  [-1, 3, 1, -3, 2, 2, 0, 0, 0, 2, -2, -2, 0, 2, 0, 0, 0, 2, 0, 0, 0, -1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1, -4, 1, 1, 1],
  [-1, 1, 2, 2, 0, -2, -2, 0, -2, 0, 0, -2, -2, 0, 0, 0, 0, 0, -2, 2, 0, 3, 3, 1, 1, 1, -1, 1, 1, 1, 1, -4, 1, -1, -1, -1],
  [-3, 1, -1, -3, 0, 2, 0, 0, 0, -4, -2, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2, -1, -1, -3, 1, -1, -1, 2, 1, 1, 1, 1, 1, -1, -1, -1],
  [-1, 1, -3, -1, 0, 0, 2, 2, 4, 0, 0, -2, 0, 0, -2, 0, 0, 0, -2, 2, -2, -3, 3, -3, 3, -1, -1, 2, 1, 1, 1, 1, 1, -1, -1, -1],
  [-1, 1, -3, 2, 0, 0, 0, 0, 2, -2, 0, 2, 0, 0, -2, 0, 0, -2, 0, -2, -2, 3, -1, 3, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1],
  [-1, 1, 2, -3, 2, -2, 0, 0, 2, 0, 0, -2, -2, 0, -2, 0, 2, 0, -2, -2, -2, -3, -1, 3, 1, 1, 4, 1, 2, 1, 1, 1, 1, -1, -1, -1],
  [-1, 3, -1, 1, 0, 0, -2, -2, 2, -2, 0, -2, 0, 2, -2, 2, 0, 2, 0, -2, 0, -1, -1, 4, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1],
  [-3, 3, 1, -1, -2, 0, 0, 0, 0, 0, 0, -2, 0, -2, 0, -2, 2, 2, 2, 0, 0, -1, 1, -3, 3, -1, 1, 1, 2, -1, 1, 1, 1, -1, -1, -1],
  [-1, 1, -1, -1, 0, 2, -2, 0, -2, 0, -2, 0, 0, 0, -2, 2, 2, 2, 0, 0, 0, -1, -1, 2, 1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1],
  [2, -2, 2, 2, -1, -1, -1, -1, 1, -1, -1, -1, 1, -3, 1, 3, -3, 3, 1, 1, 1, 0, -3, 0, 2, 0, 0, 0, 0, 2, -4, 2, -2, -2, 2, 0],
  [2, -2, 2, 2, -1, 1, 1, -1, -1, -1, -1, 1, -1, -3, 1, -3, 1, 1, 1, -1, 1, 3, 0, 0, 0, 0, 0, -2, 0, 2, -2, 0, 2, 0, -2, 0],
  [-1, 1, 2, -1, -1, 1, -1, 1, 1, 1, -2, 1, 1, -1, 3, 3, -3, -3, -4, 3, -2, 0, 0, 0, -2, 0, 0, -3, -2, 2, 2, 2, 2, 0, 0, 0],
  [2, -2, -1, 2, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -3, -1, -1, -1, -3, -1, -2, 0, 2, 0, 0, 0, 2, -2, 2, 0, 2, 2, 0, 0, 0],
  [2, -2, -2, 2, 3, -1, -3, -2, -1, -1, -1, -3, -1, -1, 1, 1, 1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 1, -1, -2, 2, 2, 2, 2, 0, 0, 0],
  [2, -2, -2, 2, -3, -3, -3, -1, 3, -1, -1, 3, -1, 1, 1, 1, 1, -4, 1, -1, 1, 0, 0, 0, 0, -1, 0, -2, 1, 2, 2, 2, 2, 0, 0, 0],
  [-3, 3, 2, 2, 1, -3, -1, 1, -2, 1, 1, 1, 1, -1, -2, -2, -1, -1, -1, -1, -1, 0, 2, 3, -2, 1, 2, 0, 0, 0, 0, 0, 0, 2, -4, 2],
  [2, -2, -3, -3, 1, -3, 3, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -2, -1, -2, -1, 0, 0, 2, 2, 2, -1, 0, 0, 0, 0, 0, 0, 0, 2, 2],
  [2, 1, 2, 2, 3, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, -1, -2, -2, -2, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, -2, 2, 2, 1, 1, 1, 1, 1, 1, -3, 3, 1, -1, -1, -1, -1, -1, -1, -1, -1, 4, 2, -2, 0, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, -2, 2, 2, 1, 3, 1, 1, -2, 3, 1, 1, 1, 4, -1, -1, -1, -1, 1, -1, -1, -2, 0, -2, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 1, 2, 2, 1, 1, 1, 1, -2, 1, 1, 1, 4, -1, -1, -1, -1, -1, -1, -1, -1, 2, -2, -2, -2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [4, -2, -1, 4, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, -4],
  [2, -2, -2, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -2, 2, 0, 0, 0, 0, 4, -2, 0, 0, 0, 0, 0, 0, 0],
  [2, -2, -2, 2, -1, -4, -1, -1, -1, -1, 3, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 4, 0, 0]
]

def W (i j : A) : ℤ := ((rows[i.val]?).getD [])[j.val]?.getD 0
def label (bits : List ℕ) (i : A) : Bool := bits[i.val]?.getD 0 == 1
theorem ok : (∀ i j, W i j = -W j i) ∧ (∀ i, ∑ j, W i j = 0) ∧
    (∀ i j, |W i j| ≤ (4:ℕ)) := by decide +kernel

def atScore (i j : A) : ℕ := ((4:ℤ) + W i j).toNat
theorem range_ok : ∀ i j, atScore i j < 9 := by decide +kernel

def freq (g : A → A → Bool) (k : ℕ) : ℕ :=
  ∑ i, ∑ j, if g i j = true ∧ k = atScore i j then 1 else 0

def cellMask (f : A → Bool) (a b : Bool) (i j : A) :=
  decide (f i = a ∧ f j = b)

theorem expand (g : A → A → Bool) :
    (∑ i, ∑ j, if g i j then level 4 (W i j) else 0) =
    ∑ k ∈ range 9, (freq g k : ℤ[X]) * X^k := by
  simp only [freq, Nat.cast_sum, Finset.sum_mul, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm (s := range 9)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := range 9)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : g i j = true
  · simp only [h, ite_true, true_and, sum_ite_eq', mem_range, range_ok]
    try rfl
  · simp [h]

noncomputable def B : ℤ[X] := 4 + 14*X + 42*X^2 + 67*X^3 + 70*X^4 + 67*X^5 + 42*X^6 + 14*X^7 + 4*X^8

def vec (g : A → A → Bool) : List ℕ :=
  [freq g 0, freq g 1, freq g 2, freq g 3, freq g 4, freq g 5, freq g 6, freq g 7, freq g 8]
noncomputable def pol (c : List ℕ) : ℤ[X] :=
  ((c[0]?.getD 0 : ℕ) : ℤ[X]) + ((c[1]?.getD 0 : ℕ) : ℤ[X])*X + ((c[2]?.getD 0 : ℕ) : ℤ[X])*X^2 +
    ((c[3]?.getD 0 : ℕ) : ℤ[X])*X^3 + ((c[4]?.getD 0 : ℕ) : ℤ[X])*X^4 +
    ((c[5]?.getD 0 : ℕ) : ℤ[X])*X^5 + ((c[6]?.getD 0 : ℕ) : ℤ[X])*X^6 +
    ((c[7]?.getD 0 : ℕ) : ℤ[X])*X^7 + ((c[8]?.getD 0 : ℕ) : ℤ[X])*X^8

theorem nine (f : ℕ → ℕ) :
    (∑ k ∈ range 9, (f k : ℤ[X]) * X^k) =
     pol [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8] := by
  simp [sum_range_succ, pol]

theorem poly_eq (g : A → A → Bool) :
    (∑ i, ∑ j, if g i j then level 4 (W i j) else 0) = pol (vec g) :=
  (expand g).trans (nine (freq g))

theorem cellPoly (f : A → Bool) (a b : Bool) :
    counts 4 W f a b = pol (vec (cellMask f a b)) := by
  simpa only [counts, cellMask, decide_eq_true_eq] using poly_eq (cellMask f a b)

theorem glob : globalCounts 4 W = 4 * B := by
  have hh : vec (fun _ _ => true) = [16, 56, 168, 268, 280, 268, 168, 56, 16] := by decide +kernel
  have h := poly_eq (fun _ _ => true)
  simp only [ite_true] at h
  refine h.trans ((congrArg pol hh).trans ?_)
  norm_num [pol, B]
  ring

def f23 := label [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0]
theorem balanced23 : ∀ a, #{i | f23 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block23_0 : counts 4 W f23 false false = 5 + 18*X + 46*X^2 + 63*X^3 + 60*X^4 + 63*X^5 + 46*X^6 + 18*X^7 + 5*X^8 := by
  have h : vec (cellMask f23 false false) = [5, 18, 46, 63, 60, 63, 46, 18, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block23_1 : counts 4 W f23 false true = 3 + 10*X + 39*X^2 + 69*X^3 + 80*X^4 + 73*X^5 + 37*X^6 + 10*X^7 + 3*X^8 := by
  have h : vec (cellMask f23 false true) = [3, 10, 39, 69, 80, 73, 37, 10, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block23_2 : counts 4 W f23 true false = 3 + 10*X + 37*X^2 + 73*X^3 + 80*X^4 + 69*X^5 + 39*X^6 + 10*X^7 + 3*X^8 := by
  have h : vec (cellMask f23 true false) = [3, 10, 37, 73, 80, 69, 39, 10, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block23_3 : counts 4 W f23 true true = 5 + 18*X + 46*X^2 + 63*X^3 + 60*X^4 + 63*X^5 + 46*X^6 + 18*X^7 + 5*X^8 := by
  have h : vec (cellMask f23 true true) = [5, 18, 46, 63, 60, 63, 46, 18, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag23 : counts 4 W f23 false false = counts 4 W f23 true true :=
  block23_0.trans block23_3.symm
theorem profile23 : HasOrders (s := 4) (counts 4 W f23) B (some 0) (some 0) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 12*X + 30*X^2 + 40*X^3 + 30*X^4 + 12*X^5 + 2*X^6 else (-2) + (-12)*X + (-30)*X^2 + (-40)*X^3 + (-30)*X^4 + (-12)*X^5 + (-2)*X^6) else (if b then (-2) + (-12)*X + (-30)*X^2 + (-40)*X^3 + (-30)*X^4 + (-12)*X^5 + (-2)*X^6 else 2 + 12*X + 30*X^2 + 40*X^3 + 30*X^4 + 12*X^5 + 2*X^6)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block23_0, block23_1, block23_2, block23_3, B] <;> ring
    · norm_num
  · refine ⟨(-2)*X^2 + (-2)*X^3, ?_, ?_⟩
    · norm_num [block23_1, block23_2, orderO]; ring
    · norm_num

def f25 := label [0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0]
theorem balanced25 : ∀ a, #{i | f25 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block25_0 : counts 4 W f25 false false = 5 + 18*X + 46*X^2 + 63*X^3 + 60*X^4 + 63*X^5 + 46*X^6 + 18*X^7 + 5*X^8 := by
  have h : vec (cellMask f25 false false) = [5, 18, 46, 63, 60, 63, 46, 18, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block25_1 : counts 4 W f25 false true = 3 + 9*X + 42*X^2 + 66*X^3 + 80*X^4 + 76*X^5 + 34*X^6 + 11*X^7 + 3*X^8 := by
  have h : vec (cellMask f25 false true) = [3, 9, 42, 66, 80, 76, 34, 11, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block25_2 : counts 4 W f25 true false = 3 + 11*X + 34*X^2 + 76*X^3 + 80*X^4 + 66*X^5 + 42*X^6 + 9*X^7 + 3*X^8 := by
  have h : vec (cellMask f25 true false) = [3, 11, 34, 76, 80, 66, 42, 9, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block25_3 : counts 4 W f25 true true = 5 + 18*X + 46*X^2 + 63*X^3 + 60*X^4 + 63*X^5 + 46*X^6 + 18*X^7 + 5*X^8 := by
  have h : vec (cellMask f25 true true) = [5, 18, 46, 63, 60, 63, 46, 18, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag25 : counts 4 W f25 false false = counts 4 W f25 true true :=
  block25_0.trans block25_3.symm
theorem profile25 : HasOrders (s := 4) (counts 4 W f25) B (some 0) (some 1) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 12*X + 30*X^2 + 40*X^3 + 30*X^4 + 12*X^5 + 2*X^6 else (-2) + (-12)*X + (-30)*X^2 + (-40)*X^3 + (-30)*X^4 + (-12)*X^5 + (-2)*X^6) else (if b then (-2) + (-12)*X + (-30)*X^2 + (-40)*X^3 + (-30)*X^4 + (-12)*X^5 + (-2)*X^6 else 2 + 12*X + 30*X^2 + 40*X^3 + 30*X^4 + 12*X^5 + 2*X^6)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block25_0, block25_1, block25_2, block25_3, B] <;> ring
    · norm_num
  · refine ⟨2*X + 2*X^2, ?_, ?_⟩
    · norm_num [block25_1, block25_2, orderO]; ring
    · norm_num

def f27 := label [0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0]
theorem balanced27 : ∀ a, #{i | f27 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block27_0 : counts 4 W f27 false false = 5 + 18*X + 46*X^2 + 63*X^3 + 60*X^4 + 63*X^5 + 46*X^6 + 18*X^7 + 5*X^8 := by
  have h : vec (cellMask f27 false false) = [5, 18, 46, 63, 60, 63, 46, 18, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block27_1 : counts 4 W f27 false true = 4 + 4*X + 52*X^2 + 57*X^3 + 80*X^4 + 85*X^5 + 24*X^6 + 16*X^7 + 2*X^8 := by
  have h : vec (cellMask f27 false true) = [4, 4, 52, 57, 80, 85, 24, 16, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block27_2 : counts 4 W f27 true false = 2 + 16*X + 24*X^2 + 85*X^3 + 80*X^4 + 57*X^5 + 52*X^6 + 4*X^7 + 4*X^8 := by
  have h : vec (cellMask f27 true false) = [2, 16, 24, 85, 80, 57, 52, 4, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block27_3 : counts 4 W f27 true true = 5 + 18*X + 46*X^2 + 63*X^3 + 60*X^4 + 63*X^5 + 46*X^6 + 18*X^7 + 5*X^8 := by
  have h : vec (cellMask f27 true true) = [5, 18, 46, 63, 60, 63, 46, 18, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag27 : counts 4 W f27 false false = counts 4 W f27 true true :=
  block27_0.trans block27_3.symm
theorem profile27 : HasOrders (s := 4) (counts 4 W f27) B (some 0) (some 2) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 12*X + 30*X^2 + 40*X^3 + 30*X^4 + 12*X^5 + 2*X^6 else (-2) + (-12)*X + (-30)*X^2 + (-40)*X^3 + (-30)*X^4 + (-12)*X^5 + (-2)*X^6) else (if b then (-2) + (-12)*X + (-30)*X^2 + (-40)*X^3 + (-30)*X^4 + (-12)*X^5 + (-2)*X^6 else 2 + 12*X + 30*X^2 + 40*X^3 + 30*X^4 + 12*X^5 + 2*X^6)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block27_0, block27_1, block27_2, block27_3, B] <;> ring
    · norm_num
  · refine ⟨(-2) + (-2)*X, ?_, ?_⟩
    · norm_num [block27_1, block27_2, orderO]; ring
    · norm_num

def f20 := label [1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0]
theorem balanced20 : ∀ a, #{i | f20 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block20_0 : counts 4 W f20 false false = 5 + 18*X + 46*X^2 + 63*X^3 + 60*X^4 + 63*X^5 + 46*X^6 + 18*X^7 + 5*X^8 := by
  have h : vec (cellMask f20 false false) = [5, 18, 46, 63, 60, 63, 46, 18, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block20_1 : counts 4 W f20 false true = 3 + 10*X + 38*X^2 + 71*X^3 + 80*X^4 + 71*X^5 + 38*X^6 + 10*X^7 + 3*X^8 := by
  have h : vec (cellMask f20 false true) = [3, 10, 38, 71, 80, 71, 38, 10, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block20_2 : counts 4 W f20 true false = 3 + 10*X + 38*X^2 + 71*X^3 + 80*X^4 + 71*X^5 + 38*X^6 + 10*X^7 + 3*X^8 := by
  have h : vec (cellMask f20 true false) = [3, 10, 38, 71, 80, 71, 38, 10, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block20_3 : counts 4 W f20 true true = 5 + 18*X + 46*X^2 + 63*X^3 + 60*X^4 + 63*X^5 + 46*X^6 + 18*X^7 + 5*X^8 := by
  have h : vec (cellMask f20 true true) = [5, 18, 46, 63, 60, 63, 46, 18, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag20 : counts 4 W f20 false false = counts 4 W f20 true true :=
  block20_0.trans block20_3.symm
theorem profile20 : HasOrders (s := 4) (counts 4 W f20) B (some 0) none := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 12*X + 30*X^2 + 40*X^3 + 30*X^4 + 12*X^5 + 2*X^6 else (-2) + (-12)*X + (-30)*X^2 + (-40)*X^3 + (-30)*X^4 + (-12)*X^5 + (-2)*X^6) else (if b then (-2) + (-12)*X + (-30)*X^2 + (-40)*X^3 + (-30)*X^4 + (-12)*X^5 + (-2)*X^6 else 2 + 12*X + 30*X^2 + 40*X^3 + 30*X^4 + 12*X^5 + 2*X^6)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block20_0, block20_1, block20_2, block20_3, B] <;> ring
    · norm_num
  · exact block20_1.trans block20_2.symm

def f43 := label [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0]
theorem balanced43 : ∀ a, #{i | f43 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block43_0 : counts 4 W f43 false false = 5 + 14*X + 38*X^2 + 67*X^3 + 76*X^4 + 67*X^5 + 38*X^6 + 14*X^7 + 5*X^8 := by
  have h : vec (cellMask f43 false false) = [5, 14, 38, 67, 76, 67, 38, 14, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block43_1 : counts 4 W f43 false true = 3 + 14*X + 47*X^2 + 65*X^3 + 64*X^4 + 69*X^5 + 45*X^6 + 14*X^7 + 3*X^8 := by
  have h : vec (cellMask f43 false true) = [3, 14, 47, 65, 64, 69, 45, 14, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block43_2 : counts 4 W f43 true false = 3 + 14*X + 45*X^2 + 69*X^3 + 64*X^4 + 65*X^5 + 47*X^6 + 14*X^7 + 3*X^8 := by
  have h : vec (cellMask f43 true false) = [3, 14, 45, 69, 64, 65, 47, 14, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block43_3 : counts 4 W f43 true true = 5 + 14*X + 38*X^2 + 67*X^3 + 76*X^4 + 67*X^5 + 38*X^6 + 14*X^7 + 5*X^8 := by
  have h : vec (cellMask f43 true true) = [5, 14, 38, 67, 76, 67, 38, 14, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag43 : counts 4 W f43 false false = counts 4 W f43 true true :=
  block43_0.trans block43_3.symm
theorem profile43 : HasOrders (s := 4) (counts 4 W f43) B (some 1) (some 0) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 8*X + 12*X^2 + 8*X^3 + 2*X^4 else (-2) + (-8)*X + (-12)*X^2 + (-8)*X^3 + (-2)*X^4) else (if b then (-2) + (-8)*X + (-12)*X^2 + (-8)*X^3 + (-2)*X^4 else 2 + 8*X + 12*X^2 + 8*X^3 + 2*X^4)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block43_0, block43_1, block43_2, block43_3, B] <;> ring
    · norm_num
  · refine ⟨(-2)*X^2 + (-2)*X^3, ?_, ?_⟩
    · norm_num [block43_1, block43_2, orderO]; ring
    · norm_num

def f45 := label [0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0]
theorem balanced45 : ∀ a, #{i | f45 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block45_0 : counts 4 W f45 false false = 5 + 14*X + 38*X^2 + 67*X^3 + 76*X^4 + 67*X^5 + 38*X^6 + 14*X^7 + 5*X^8 := by
  have h : vec (cellMask f45 false false) = [5, 14, 38, 67, 76, 67, 38, 14, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block45_1 : counts 4 W f45 false true = 3 + 13*X + 50*X^2 + 62*X^3 + 64*X^4 + 72*X^5 + 42*X^6 + 15*X^7 + 3*X^8 := by
  have h : vec (cellMask f45 false true) = [3, 13, 50, 62, 64, 72, 42, 15, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block45_2 : counts 4 W f45 true false = 3 + 15*X + 42*X^2 + 72*X^3 + 64*X^4 + 62*X^5 + 50*X^6 + 13*X^7 + 3*X^8 := by
  have h : vec (cellMask f45 true false) = [3, 15, 42, 72, 64, 62, 50, 13, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block45_3 : counts 4 W f45 true true = 5 + 14*X + 38*X^2 + 67*X^3 + 76*X^4 + 67*X^5 + 38*X^6 + 14*X^7 + 5*X^8 := by
  have h : vec (cellMask f45 true true) = [5, 14, 38, 67, 76, 67, 38, 14, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag45 : counts 4 W f45 false false = counts 4 W f45 true true :=
  block45_0.trans block45_3.symm
theorem profile45 : HasOrders (s := 4) (counts 4 W f45) B (some 1) (some 1) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 8*X + 12*X^2 + 8*X^3 + 2*X^4 else (-2) + (-8)*X + (-12)*X^2 + (-8)*X^3 + (-2)*X^4) else (if b then (-2) + (-8)*X + (-12)*X^2 + (-8)*X^3 + (-2)*X^4 else 2 + 8*X + 12*X^2 + 8*X^3 + 2*X^4)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block45_0, block45_1, block45_2, block45_3, B] <;> ring
    · norm_num
  · refine ⟨2*X + 2*X^2, ?_, ?_⟩
    · norm_num [block45_1, block45_2, orderO]; ring
    · norm_num

def f47 := label [0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0]
theorem balanced47 : ∀ a, #{i | f47 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block47_0 : counts 4 W f47 false false = 5 + 14*X + 38*X^2 + 67*X^3 + 76*X^4 + 67*X^5 + 38*X^6 + 14*X^7 + 5*X^8 := by
  have h : vec (cellMask f47 false false) = [5, 14, 38, 67, 76, 67, 38, 14, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block47_1 : counts 4 W f47 false true = 4 + 8*X + 60*X^2 + 53*X^3 + 64*X^4 + 81*X^5 + 32*X^6 + 20*X^7 + 2*X^8 := by
  have h : vec (cellMask f47 false true) = [4, 8, 60, 53, 64, 81, 32, 20, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block47_2 : counts 4 W f47 true false = 2 + 20*X + 32*X^2 + 81*X^3 + 64*X^4 + 53*X^5 + 60*X^6 + 8*X^7 + 4*X^8 := by
  have h : vec (cellMask f47 true false) = [2, 20, 32, 81, 64, 53, 60, 8, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block47_3 : counts 4 W f47 true true = 5 + 14*X + 38*X^2 + 67*X^3 + 76*X^4 + 67*X^5 + 38*X^6 + 14*X^7 + 5*X^8 := by
  have h : vec (cellMask f47 true true) = [5, 14, 38, 67, 76, 67, 38, 14, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag47 : counts 4 W f47 false false = counts 4 W f47 true true :=
  block47_0.trans block47_3.symm
theorem profile47 : HasOrders (s := 4) (counts 4 W f47) B (some 1) (some 2) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 8*X + 12*X^2 + 8*X^3 + 2*X^4 else (-2) + (-8)*X + (-12)*X^2 + (-8)*X^3 + (-2)*X^4) else (if b then (-2) + (-8)*X + (-12)*X^2 + (-8)*X^3 + (-2)*X^4 else 2 + 8*X + 12*X^2 + 8*X^3 + 2*X^4)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block47_0, block47_1, block47_2, block47_3, B] <;> ring
    · norm_num
  · refine ⟨(-2) + (-2)*X, ?_, ?_⟩
    · norm_num [block47_1, block47_2, orderO]; ring
    · norm_num

def f40 := label [1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0]
theorem balanced40 : ∀ a, #{i | f40 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block40_0 : counts 4 W f40 false false = 5 + 14*X + 38*X^2 + 67*X^3 + 76*X^4 + 67*X^5 + 38*X^6 + 14*X^7 + 5*X^8 := by
  have h : vec (cellMask f40 false false) = [5, 14, 38, 67, 76, 67, 38, 14, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block40_1 : counts 4 W f40 false true = 3 + 14*X + 46*X^2 + 67*X^3 + 64*X^4 + 67*X^5 + 46*X^6 + 14*X^7 + 3*X^8 := by
  have h : vec (cellMask f40 false true) = [3, 14, 46, 67, 64, 67, 46, 14, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block40_2 : counts 4 W f40 true false = 3 + 14*X + 46*X^2 + 67*X^3 + 64*X^4 + 67*X^5 + 46*X^6 + 14*X^7 + 3*X^8 := by
  have h : vec (cellMask f40 true false) = [3, 14, 46, 67, 64, 67, 46, 14, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block40_3 : counts 4 W f40 true true = 5 + 14*X + 38*X^2 + 67*X^3 + 76*X^4 + 67*X^5 + 38*X^6 + 14*X^7 + 5*X^8 := by
  have h : vec (cellMask f40 true true) = [5, 14, 38, 67, 76, 67, 38, 14, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag40 : counts 4 W f40 false false = counts 4 W f40 true true :=
  block40_0.trans block40_3.symm
theorem profile40 : HasOrders (s := 4) (counts 4 W f40) B (some 1) none := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 8*X + 12*X^2 + 8*X^3 + 2*X^4 else (-2) + (-8)*X + (-12)*X^2 + (-8)*X^3 + (-2)*X^4) else (if b then (-2) + (-8)*X + (-12)*X^2 + (-8)*X^3 + (-2)*X^4 else 2 + 8*X + 12*X^2 + 8*X^3 + 2*X^4)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block40_0, block40_1, block40_2, block40_3, B] <;> ring
    · norm_num
  · exact block40_1.trans block40_2.symm

def f63 := label [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0]
theorem balanced63 : ∀ a, #{i | f63 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block63_0 : counts 4 W f63 false false = 5 + 10*X + 46*X^2 + 71*X^3 + 60*X^4 + 71*X^5 + 46*X^6 + 10*X^7 + 5*X^8 := by
  have h : vec (cellMask f63 false false) = [5, 10, 46, 71, 60, 71, 46, 10, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block63_1 : counts 4 W f63 false true = 3 + 18*X + 39*X^2 + 61*X^3 + 80*X^4 + 65*X^5 + 37*X^6 + 18*X^7 + 3*X^8 := by
  have h : vec (cellMask f63 false true) = [3, 18, 39, 61, 80, 65, 37, 18, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block63_2 : counts 4 W f63 true false = 3 + 18*X + 37*X^2 + 65*X^3 + 80*X^4 + 61*X^5 + 39*X^6 + 18*X^7 + 3*X^8 := by
  have h : vec (cellMask f63 true false) = [3, 18, 37, 65, 80, 61, 39, 18, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block63_3 : counts 4 W f63 true true = 5 + 10*X + 46*X^2 + 71*X^3 + 60*X^4 + 71*X^5 + 46*X^6 + 10*X^7 + 5*X^8 := by
  have h : vec (cellMask f63 true true) = [5, 10, 46, 71, 60, 71, 46, 10, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag63 : counts 4 W f63 false false = counts 4 W f63 true true :=
  block63_0.trans block63_3.symm
theorem profile63 : HasOrders (s := 4) (counts 4 W f63) B (some 2) (some 0) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 4*X + 2*X^2 else (-2) + (-4)*X + (-2)*X^2) else (if b then (-2) + (-4)*X + (-2)*X^2 else 2 + 4*X + 2*X^2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block63_0, block63_1, block63_2, block63_3, B] <;> ring
    · norm_num
  · refine ⟨(-2)*X^2 + (-2)*X^3, ?_, ?_⟩
    · norm_num [block63_1, block63_2, orderO]; ring
    · norm_num

def f65 := label [0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0]
theorem balanced65 : ∀ a, #{i | f65 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block65_0 : counts 4 W f65 false false = 5 + 10*X + 46*X^2 + 71*X^3 + 60*X^4 + 71*X^5 + 46*X^6 + 10*X^7 + 5*X^8 := by
  have h : vec (cellMask f65 false false) = [5, 10, 46, 71, 60, 71, 46, 10, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block65_1 : counts 4 W f65 false true = 3 + 17*X + 42*X^2 + 58*X^3 + 80*X^4 + 68*X^5 + 34*X^6 + 19*X^7 + 3*X^8 := by
  have h : vec (cellMask f65 false true) = [3, 17, 42, 58, 80, 68, 34, 19, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block65_2 : counts 4 W f65 true false = 3 + 19*X + 34*X^2 + 68*X^3 + 80*X^4 + 58*X^5 + 42*X^6 + 17*X^7 + 3*X^8 := by
  have h : vec (cellMask f65 true false) = [3, 19, 34, 68, 80, 58, 42, 17, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block65_3 : counts 4 W f65 true true = 5 + 10*X + 46*X^2 + 71*X^3 + 60*X^4 + 71*X^5 + 46*X^6 + 10*X^7 + 5*X^8 := by
  have h : vec (cellMask f65 true true) = [5, 10, 46, 71, 60, 71, 46, 10, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag65 : counts 4 W f65 false false = counts 4 W f65 true true :=
  block65_0.trans block65_3.symm
theorem profile65 : HasOrders (s := 4) (counts 4 W f65) B (some 2) (some 1) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 4*X + 2*X^2 else (-2) + (-4)*X + (-2)*X^2) else (if b then (-2) + (-4)*X + (-2)*X^2 else 2 + 4*X + 2*X^2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block65_0, block65_1, block65_2, block65_3, B] <;> ring
    · norm_num
  · refine ⟨2*X + 2*X^2, ?_, ?_⟩
    · norm_num [block65_1, block65_2, orderO]; ring
    · norm_num

def f67 := label [0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0]
theorem balanced67 : ∀ a, #{i | f67 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block67_0 : counts 4 W f67 false false = 5 + 10*X + 46*X^2 + 71*X^3 + 60*X^4 + 71*X^5 + 46*X^6 + 10*X^7 + 5*X^8 := by
  have h : vec (cellMask f67 false false) = [5, 10, 46, 71, 60, 71, 46, 10, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block67_1 : counts 4 W f67 false true = 4 + 12*X + 52*X^2 + 49*X^3 + 80*X^4 + 77*X^5 + 24*X^6 + 24*X^7 + 2*X^8 := by
  have h : vec (cellMask f67 false true) = [4, 12, 52, 49, 80, 77, 24, 24, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block67_2 : counts 4 W f67 true false = 2 + 24*X + 24*X^2 + 77*X^3 + 80*X^4 + 49*X^5 + 52*X^6 + 12*X^7 + 4*X^8 := by
  have h : vec (cellMask f67 true false) = [2, 24, 24, 77, 80, 49, 52, 12, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block67_3 : counts 4 W f67 true true = 5 + 10*X + 46*X^2 + 71*X^3 + 60*X^4 + 71*X^5 + 46*X^6 + 10*X^7 + 5*X^8 := by
  have h : vec (cellMask f67 true true) = [5, 10, 46, 71, 60, 71, 46, 10, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag67 : counts 4 W f67 false false = counts 4 W f67 true true :=
  block67_0.trans block67_3.symm
theorem profile67 : HasOrders (s := 4) (counts 4 W f67) B (some 2) (some 2) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 4*X + 2*X^2 else (-2) + (-4)*X + (-2)*X^2) else (if b then (-2) + (-4)*X + (-2)*X^2 else 2 + 4*X + 2*X^2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block67_0, block67_1, block67_2, block67_3, B] <;> ring
    · norm_num
  · refine ⟨(-2) + (-2)*X, ?_, ?_⟩
    · norm_num [block67_1, block67_2, orderO]; ring
    · norm_num

def f60 := label [1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0]
theorem balanced60 : ∀ a, #{i | f60 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block60_0 : counts 4 W f60 false false = 5 + 10*X + 46*X^2 + 71*X^3 + 60*X^4 + 71*X^5 + 46*X^6 + 10*X^7 + 5*X^8 := by
  have h : vec (cellMask f60 false false) = [5, 10, 46, 71, 60, 71, 46, 10, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block60_1 : counts 4 W f60 false true = 3 + 18*X + 38*X^2 + 63*X^3 + 80*X^4 + 63*X^5 + 38*X^6 + 18*X^7 + 3*X^8 := by
  have h : vec (cellMask f60 false true) = [3, 18, 38, 63, 80, 63, 38, 18, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block60_2 : counts 4 W f60 true false = 3 + 18*X + 38*X^2 + 63*X^3 + 80*X^4 + 63*X^5 + 38*X^6 + 18*X^7 + 3*X^8 := by
  have h : vec (cellMask f60 true false) = [3, 18, 38, 63, 80, 63, 38, 18, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block60_3 : counts 4 W f60 true true = 5 + 10*X + 46*X^2 + 71*X^3 + 60*X^4 + 71*X^5 + 46*X^6 + 10*X^7 + 5*X^8 := by
  have h : vec (cellMask f60 true true) = [5, 10, 46, 71, 60, 71, 46, 10, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag60 : counts 4 W f60 false false = counts 4 W f60 true true :=
  block60_0.trans block60_3.symm
theorem profile60 : HasOrders (s := 4) (counts 4 W f60) B (some 2) none := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 4*X + 2*X^2 else (-2) + (-4)*X + (-2)*X^2) else (if b then (-2) + (-4)*X + (-2)*X^2 else 2 + 4*X + 2*X^2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block60_0, block60_1, block60_2, block60_3, B] <;> ring
    · norm_num
  · exact block60_1.trans block60_2.symm

def f83 := label [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem balanced83 : ∀ a, #{i | f83 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block83_0 : counts 4 W f83 false false = 5 + 6*X + 70*X^2 + 11*X^3 + 140*X^4 + 11*X^5 + 70*X^6 + 6*X^7 + 5*X^8 := by
  have h : vec (cellMask f83 false false) = [5, 6, 70, 11, 140, 11, 70, 6, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block83_1 : counts 4 W f83 false true = 3 + 22*X + 15*X^2 + 121*X^3 + 125*X^5 + 13*X^6 + 22*X^7 + 3*X^8 := by
  have h : vec (cellMask f83 false true) = [3, 22, 15, 121, 0, 125, 13, 22, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block83_2 : counts 4 W f83 true false = 3 + 22*X + 13*X^2 + 125*X^3 + 121*X^5 + 15*X^6 + 22*X^7 + 3*X^8 := by
  have h : vec (cellMask f83 true false) = [3, 22, 13, 125, 0, 121, 15, 22, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block83_3 : counts 4 W f83 true true = 5 + 6*X + 70*X^2 + 11*X^3 + 140*X^4 + 11*X^5 + 70*X^6 + 6*X^7 + 5*X^8 := by
  have h : vec (cellMask f83 true true) = [5, 6, 70, 11, 140, 11, 70, 6, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag83 : counts 4 W f83 false false = counts 4 W f83 true true :=
  block83_0.trans block83_3.symm
theorem profile83 : HasOrders (s := 4) (counts 4 W f83) B (some 3) (some 0) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 else (-2)) else (if b then (-2) else 2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block83_0, block83_1, block83_2, block83_3, B] <;> ring
    · norm_num
  · refine ⟨(-2)*X^2 + (-2)*X^3, ?_, ?_⟩
    · norm_num [block83_1, block83_2, orderO]; ring
    · norm_num

def f85 := label [0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem balanced85 : ∀ a, #{i | f85 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block85_0 : counts 4 W f85 false false = 5 + 6*X + 70*X^2 + 11*X^3 + 140*X^4 + 11*X^5 + 70*X^6 + 6*X^7 + 5*X^8 := by
  have h : vec (cellMask f85 false false) = [5, 6, 70, 11, 140, 11, 70, 6, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block85_1 : counts 4 W f85 false true = 3 + 21*X + 18*X^2 + 118*X^3 + 128*X^5 + 10*X^6 + 23*X^7 + 3*X^8 := by
  have h : vec (cellMask f85 false true) = [3, 21, 18, 118, 0, 128, 10, 23, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block85_2 : counts 4 W f85 true false = 3 + 23*X + 10*X^2 + 128*X^3 + 118*X^5 + 18*X^6 + 21*X^7 + 3*X^8 := by
  have h : vec (cellMask f85 true false) = [3, 23, 10, 128, 0, 118, 18, 21, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block85_3 : counts 4 W f85 true true = 5 + 6*X + 70*X^2 + 11*X^3 + 140*X^4 + 11*X^5 + 70*X^6 + 6*X^7 + 5*X^8 := by
  have h : vec (cellMask f85 true true) = [5, 6, 70, 11, 140, 11, 70, 6, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag85 : counts 4 W f85 false false = counts 4 W f85 true true :=
  block85_0.trans block85_3.symm
theorem profile85 : HasOrders (s := 4) (counts 4 W f85) B (some 3) (some 1) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 else (-2)) else (if b then (-2) else 2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block85_0, block85_1, block85_2, block85_3, B] <;> ring
    · norm_num
  · refine ⟨2*X + 2*X^2, ?_, ?_⟩
    · norm_num [block85_1, block85_2, orderO]; ring
    · norm_num

def f87 := label [0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem balanced87 : ∀ a, #{i | f87 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block87_0 : counts 4 W f87 false false = 5 + 6*X + 70*X^2 + 11*X^3 + 140*X^4 + 11*X^5 + 70*X^6 + 6*X^7 + 5*X^8 := by
  have h : vec (cellMask f87 false false) = [5, 6, 70, 11, 140, 11, 70, 6, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block87_1 : counts 4 W f87 false true = 4 + 16*X + 28*X^2 + 109*X^3 + 137*X^5 + 28*X^7 + 2*X^8 := by
  have h : vec (cellMask f87 false true) = [4, 16, 28, 109, 0, 137, 0, 28, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block87_2 : counts 4 W f87 true false = 2 + 28*X + 137*X^3 + 109*X^5 + 28*X^6 + 16*X^7 + 4*X^8 := by
  have h : vec (cellMask f87 true false) = [2, 28, 0, 137, 0, 109, 28, 16, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block87_3 : counts 4 W f87 true true = 5 + 6*X + 70*X^2 + 11*X^3 + 140*X^4 + 11*X^5 + 70*X^6 + 6*X^7 + 5*X^8 := by
  have h : vec (cellMask f87 true true) = [5, 6, 70, 11, 140, 11, 70, 6, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag87 : counts 4 W f87 false false = counts 4 W f87 true true :=
  block87_0.trans block87_3.symm
theorem profile87 : HasOrders (s := 4) (counts 4 W f87) B (some 3) (some 2) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 else (-2)) else (if b then (-2) else 2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block87_0, block87_1, block87_2, block87_3, B] <;> ring
    · norm_num
  · refine ⟨(-2) + (-2)*X, ?_, ?_⟩
    · norm_num [block87_1, block87_2, orderO]; ring
    · norm_num

def f80 := label [1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem balanced80 : ∀ a, #{i | f80 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block80_0 : counts 4 W f80 false false = 5 + 6*X + 70*X^2 + 11*X^3 + 140*X^4 + 11*X^5 + 70*X^6 + 6*X^7 + 5*X^8 := by
  have h : vec (cellMask f80 false false) = [5, 6, 70, 11, 140, 11, 70, 6, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block80_1 : counts 4 W f80 false true = 3 + 22*X + 14*X^2 + 123*X^3 + 123*X^5 + 14*X^6 + 22*X^7 + 3*X^8 := by
  have h : vec (cellMask f80 false true) = [3, 22, 14, 123, 0, 123, 14, 22, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block80_2 : counts 4 W f80 true false = 3 + 22*X + 14*X^2 + 123*X^3 + 123*X^5 + 14*X^6 + 22*X^7 + 3*X^8 := by
  have h : vec (cellMask f80 true false) = [3, 22, 14, 123, 0, 123, 14, 22, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block80_3 : counts 4 W f80 true true = 5 + 6*X + 70*X^2 + 11*X^3 + 140*X^4 + 11*X^5 + 70*X^6 + 6*X^7 + 5*X^8 := by
  have h : vec (cellMask f80 true true) = [5, 6, 70, 11, 140, 11, 70, 6, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag80 : counts 4 W f80 false false = counts 4 W f80 true true :=
  block80_0.trans block80_3.symm
theorem profile80 : HasOrders (s := 4) (counts 4 W f80) B (some 3) none := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 else (-2)) else (if b then (-2) else 2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block80_0, block80_1, block80_2, block80_3, B] <;> ring
    · norm_num
  · exact block80_1.trans block80_2.symm

def f03 := label [0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0]
theorem balanced03 : ∀ a, #{i | f03 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block03_0 : counts 4 W f03 false false = 4 + 14*X + 42*X^2 + 67*X^3 + 70*X^4 + 67*X^5 + 42*X^6 + 14*X^7 + 4*X^8 := by
  have h : vec (cellMask f03 false false) = [4, 14, 42, 67, 70, 67, 42, 14, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block03_1 : counts 4 W f03 false true = 4 + 14*X + 43*X^2 + 65*X^3 + 70*X^4 + 69*X^5 + 41*X^6 + 14*X^7 + 4*X^8 := by
  have h : vec (cellMask f03 false true) = [4, 14, 43, 65, 70, 69, 41, 14, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block03_2 : counts 4 W f03 true false = 4 + 14*X + 41*X^2 + 69*X^3 + 70*X^4 + 65*X^5 + 43*X^6 + 14*X^7 + 4*X^8 := by
  have h : vec (cellMask f03 true false) = [4, 14, 41, 69, 70, 65, 43, 14, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block03_3 : counts 4 W f03 true true = 4 + 14*X + 42*X^2 + 67*X^3 + 70*X^4 + 67*X^5 + 42*X^6 + 14*X^7 + 4*X^8 := by
  have h : vec (cellMask f03 true true) = [4, 14, 42, 67, 70, 67, 42, 14, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag03 : counts 4 W f03 false false = counts 4 W f03 true true :=
  block03_0.trans block03_3.symm
theorem profile03 : HasOrders (s := 4) (counts 4 W f03) B none (some 0) := by
  constructor
  · intro a b; cases a <;> cases b <;> norm_num [block03_0, block03_1, block03_2, block03_3, B] <;> ring
  · refine ⟨(-2)*X^2 + (-2)*X^3, ?_, ?_⟩
    · norm_num [block03_1, block03_2, orderO]; ring
    · norm_num

def f05 := label [0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0]
theorem balanced05 : ∀ a, #{i | f05 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block05_0 : counts 4 W f05 false false = 4 + 14*X + 42*X^2 + 67*X^3 + 70*X^4 + 67*X^5 + 42*X^6 + 14*X^7 + 4*X^8 := by
  have h : vec (cellMask f05 false false) = [4, 14, 42, 67, 70, 67, 42, 14, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block05_1 : counts 4 W f05 false true = 4 + 13*X + 46*X^2 + 62*X^3 + 70*X^4 + 72*X^5 + 38*X^6 + 15*X^7 + 4*X^8 := by
  have h : vec (cellMask f05 false true) = [4, 13, 46, 62, 70, 72, 38, 15, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block05_2 : counts 4 W f05 true false = 4 + 15*X + 38*X^2 + 72*X^3 + 70*X^4 + 62*X^5 + 46*X^6 + 13*X^7 + 4*X^8 := by
  have h : vec (cellMask f05 true false) = [4, 15, 38, 72, 70, 62, 46, 13, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block05_3 : counts 4 W f05 true true = 4 + 14*X + 42*X^2 + 67*X^3 + 70*X^4 + 67*X^5 + 42*X^6 + 14*X^7 + 4*X^8 := by
  have h : vec (cellMask f05 true true) = [4, 14, 42, 67, 70, 67, 42, 14, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag05 : counts 4 W f05 false false = counts 4 W f05 true true :=
  block05_0.trans block05_3.symm
theorem profile05 : HasOrders (s := 4) (counts 4 W f05) B none (some 1) := by
  constructor
  · intro a b; cases a <;> cases b <;> norm_num [block05_0, block05_1, block05_2, block05_3, B] <;> ring
  · refine ⟨2*X + 2*X^2, ?_, ?_⟩
    · norm_num [block05_1, block05_2, orderO]; ring
    · norm_num

def f07 := label [0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0]
theorem balanced07 : ∀ a, #{i | f07 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block07_0 : counts 4 W f07 false false = 4 + 14*X + 42*X^2 + 67*X^3 + 70*X^4 + 67*X^5 + 42*X^6 + 14*X^7 + 4*X^8 := by
  have h : vec (cellMask f07 false false) = [4, 14, 42, 67, 70, 67, 42, 14, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block07_1 : counts 4 W f07 false true = 5 + 8*X + 56*X^2 + 53*X^3 + 70*X^4 + 81*X^5 + 28*X^6 + 20*X^7 + 3*X^8 := by
  have h : vec (cellMask f07 false true) = [5, 8, 56, 53, 70, 81, 28, 20, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block07_2 : counts 4 W f07 true false = 3 + 20*X + 28*X^2 + 81*X^3 + 70*X^4 + 53*X^5 + 56*X^6 + 8*X^7 + 5*X^8 := by
  have h : vec (cellMask f07 true false) = [3, 20, 28, 81, 70, 53, 56, 8, 5] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block07_3 : counts 4 W f07 true true = 4 + 14*X + 42*X^2 + 67*X^3 + 70*X^4 + 67*X^5 + 42*X^6 + 14*X^7 + 4*X^8 := by
  have h : vec (cellMask f07 true true) = [4, 14, 42, 67, 70, 67, 42, 14, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag07 : counts 4 W f07 false false = counts 4 W f07 true true :=
  block07_0.trans block07_3.symm
theorem profile07 : HasOrders (s := 4) (counts 4 W f07) B none (some 2) := by
  constructor
  · intro a b; cases a <;> cases b <;> norm_num [block07_0, block07_1, block07_2, block07_3, B] <;> ring
  · refine ⟨(-2) + (-2)*X, ?_, ?_⟩
    · norm_num [block07_1, block07_2, orderO]; ring
    · norm_num

def f00 := label [1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0]
theorem balanced00 : ∀ a, #{i | f00 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block00_0 : counts 4 W f00 false false = 4 + 14*X + 42*X^2 + 67*X^3 + 70*X^4 + 67*X^5 + 42*X^6 + 14*X^7 + 4*X^8 := by
  have h : vec (cellMask f00 false false) = [4, 14, 42, 67, 70, 67, 42, 14, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block00_1 : counts 4 W f00 false true = 4 + 14*X + 42*X^2 + 67*X^3 + 70*X^4 + 67*X^5 + 42*X^6 + 14*X^7 + 4*X^8 := by
  have h : vec (cellMask f00 false true) = [4, 14, 42, 67, 70, 67, 42, 14, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block00_2 : counts 4 W f00 true false = 4 + 14*X + 42*X^2 + 67*X^3 + 70*X^4 + 67*X^5 + 42*X^6 + 14*X^7 + 4*X^8 := by
  have h : vec (cellMask f00 true false) = [4, 14, 42, 67, 70, 67, 42, 14, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block00_3 : counts 4 W f00 true true = 4 + 14*X + 42*X^2 + 67*X^3 + 70*X^4 + 67*X^5 + 42*X^6 + 14*X^7 + 4*X^8 := by
  have h : vec (cellMask f00 true true) = [4, 14, 42, 67, 70, 67, 42, 14, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem eqDiag00 : counts 4 W f00 false false = counts 4 W f00 true true :=
  block00_0.trans block00_3.symm
theorem profile00 : HasOrders (s := 4) (counts 4 W f00) B none none := by
  constructor
  · intro a b; cases a <;> cases b <;> norm_num [block00_0, block00_1, block00_2, block00_3, B] <;> ring
  · exact block00_1.trans block00_2.symm

theorem simultaneous36_all_eq : SimultaneousAllEqDiag 4 W := by
  refine ⟨ok.1, ok.2.1, ok.2.2, B, glob, ?_⟩
  have E : ∀ e : EvenOrder 4, e = some 0 ∨ e = some 1 ∨ e = some 2 ∨ e = some 3 ∨ e = none := by decide
  have O : ∀ o : OddOrder 4, o = some 0 ∨ o = some 1 ∨ o = some 2 ∨ o = none := by decide
  intro e o
  rcases E e with rfl | rfl | rfl | rfl | rfl <;> rcases O o with rfl | rfl | rfl | rfl
  · exact ⟨f23, balanced23, profile23, eqDiag23⟩
  · exact ⟨f25, balanced25, profile25, eqDiag25⟩
  · exact ⟨f27, balanced27, profile27, eqDiag27⟩
  · exact ⟨f20, balanced20, profile20, eqDiag20⟩
  · exact ⟨f43, balanced43, profile43, eqDiag43⟩
  · exact ⟨f45, balanced45, profile45, eqDiag45⟩
  · exact ⟨f47, balanced47, profile47, eqDiag47⟩
  · exact ⟨f40, balanced40, profile40, eqDiag40⟩
  · exact ⟨f63, balanced63, profile63, eqDiag63⟩
  · exact ⟨f65, balanced65, profile65, eqDiag65⟩
  · exact ⟨f67, balanced67, profile67, eqDiag67⟩
  · exact ⟨f60, balanced60, profile60, eqDiag60⟩
  · exact ⟨f83, balanced83, profile83, eqDiag83⟩
  · exact ⟨f85, balanced85, profile85, eqDiag85⟩
  · exact ⟨f87, balanced87, profile87, eqDiag87⟩
  · exact ⟨f80, balanced80, profile80, eqDiag80⟩
  · exact ⟨f03, balanced03, profile03, eqDiag03⟩
  · exact ⟨f05, balanced05, profile05, eqDiag05⟩
  · exact ⟨f07, balanced07, profile07, eqDiag07⟩
  · exact ⟨f00, balanced00, profile00, eqDiag00⟩

theorem q_s_all_eq_four_le_36 : q_s_all_eq 4 ≤ 36 :=
  Nat.sInf_le ⟨A, inferInstance, W, Fintype.card_fin _, simultaneous36_all_eq⟩

theorem q_s_eq_four_le_36 : q_s_eq 4 (by decide) ≤ 36 :=
  (q_s_eq_le_q_s_all_eq (by decide) ⟨36, ⟨A, inferInstance, W, Fintype.card_fin _, simultaneous36_all_eq⟩⟩).trans q_s_all_eq_four_le_36

theorem q_s_four_le_36 : q_s 4 ≤ 36 :=
  (q_s_le_q_s_eq (by decide) ⟨36, ⟨A, inferInstance, W, Fintype.card_fin _, allEq_imp_topEq (by decide) simultaneous36_all_eq⟩⟩).trans q_s_eq_four_le_36

theorem exact_four_eq : q_s_eq 4 (by decide) = 36 :=
  Nat.le_antisymm q_s_eq_four_le_36 (DetectionOrders.EqualDiagonalLower.q_s_eq_ge_two_pow_plus_four (s := 4) (by decide))

theorem exact_four_all_eq : q_s_all_eq 4 = 36 := by
  have hle : q_s_eq 4 (by decide) ≤ q_s_all_eq 4 :=
    q_s_eq_le_q_s_all_eq (by decide) ⟨36, ⟨A, inferInstance, W, Fintype.card_fin _, simultaneous36_all_eq⟩⟩
  rw [exact_four_eq] at hle
  exact Nat.le_antisymm q_s_all_eq_four_le_36 hle

theorem q_s_four_bounds : 34 ≤ q_s 4 ∧ q_s 4 ≤ 36 :=
  ⟨(DetectionOrders.Bridge.q_s_strict (s := 4) (by decide)).1, q_s_four_le_36⟩

#print axioms q_s_four_le_36
#print axioms q_s_four_bounds
#print axioms exact_four_eq
#print axioms exact_four_all_eq
end DetectionOrders.ThirtySixWitness
