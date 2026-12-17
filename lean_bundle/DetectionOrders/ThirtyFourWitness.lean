import DetectionOrders.Bridge
import DetectionOrders.EqualDiagonal
import DetectionOrders.EqualDiagonalLower

/-! # Exact `q_4 = 34` and strict separation `q_4 = 34 < 36 = q_4^=`

Explicit 34-letter opposite-diagonal simultaneous witness for `s = 4`,
proving `DetectionOrders.AsymptoticUpper.q_s 4 = 34` directly against
the main definition! -/
open Finset Polynomial
open DetectionOrders.AsymptoticUpper

namespace DetectionOrders.ThirtyFourWitness
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
abbrev A := Fin 34

def rows : List (List ℤ) := [
  [0, -3, 2, -2, 1, 1, -1, 1, -1, -3, 3, 1, 1, 1, 3, 1, 1, -2, 0, 0, -2, -2, 0, -2, 0, 3, 0, 2, 3, -2, -2, -2, 0, 0],
  [3, 0, -1, 0, 1, 1, 1, 1, -1, -1, 3, 1, 1, 3, 1, 1, 1, 1, 1, 1, -2, -2, 2, 0, -4, -2, -2, -2, 0, -2, 0, 0, -2, -2],
  [-2, 1, 0, -2, -1, -1, -1, 3, -1, 3, -1, -3, -1, -1, -1, -1, 1, 2, 0, 2, 2, 2, 0, 0, 0, -2, 0, 0, 0, 2, 2, -2, 0, 0],
  [2, 0, 2, 0, -1, -1, -1, -1, -1, -1, -1, -1, 3, -1, -1, -1, -1, 2, -1, -3, -1, 0, 0, -2, 0, 0, 0, 2, 0, 2, 0, 2, 2, 2],
  [-1, -1, 1, 1, 0, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 3, 1, -1, 1, 0, 0, -1, 1, 1, 0, -1, 1, -1, 0, 0, -1, -3],
  [-1, -1, 1, 1, 1, 0, 3, -1, 3, -1, -1, -1, -1, -1, -1, 3, 1, 1, 1, -1, 1, 0, 0, -3, -1, 1, -1, 0, -2, -1, 0, -1, 2, 0],
  [1, -1, 1, 1, 1, -3, 0, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, 1, 3, 1, 1, -1, 0, 0, 1, 0, -1, 0, 1, 0, -1, 1, -1, -1],
  [-1, -1, -3, 1, 1, 1, -1, 0, -1, -1, -1, 1, 3, -1, -1, 1, 1, 3, 1, 0, 1, 0, -2, -2, 0, 1, 0, -1, 2, -1, 0, -1, 2, -1],
  [1, 1, 1, 1, -1, -3, 1, 1, 0, -1, -1, 1, -1, 1, -1, 1, -3, -1, 1, -1, 1, 2, -1, -1, 1, 0, 2, -1, 0, 2, -1, 0, -1, 0],
  [3, 1, -3, 1, 1, 1, 1, 1, 1, 0, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1, 0, 0, -1, -2, 0, -3, -1, 1, -2, -2, 0, 0, -2],
  [-3, -3, 1, 1, 1, 1, 1, 1, 1, 1, 0, -1, 1, 1, -1, -1, 1, 1, 1, -3, 1, 0, 0, 2, 0, 0, -2, 0, 0, -1, -2, 3, -1, -1],
  [-1, -1, 3, 1, -1, 1, -1, -1, -1, -1, 1, 0, -1, -1, -1, -1, -3, -1, 1, 2, 1, 2, 0, 0, -1, 1, 2, -1, 1, 0, 0, 0, 0, 1],
  [-1, -1, 1, -3, -1, 1, 1, -3, 1, -1, -1, 1, 0, -1, 1, -1, 1, 1, 1, -1, 1, 0, -1, 2, 0, 3, 0, 0, 1, 1, 0, -1, -1, 0],
  [-1, -3, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 0, -1, -1, -3, 3, 1, -1, 1, 0, -1, -1, 0, 1, -1, -3, 2, 2, 2, -3, 0, 2],
  [-3, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 0, 3, -3, -1, 3, 1, -3, 0, -1, 0, -1, 1, -1, -1, -2, -1, 0, 4, -3, -1],
  [-1, -1, 1, 1, -1, -3, 1, -1, -1, -1, 1, 1, 1, 1, -3, 0, -1, 1, 1, -1, 1, 1, 0, 0, 1, 0, 0, -1, 1, 0, 1, -1, 2, 0],
  [-1, -1, -1, 1, -1, -1, -1, -1, 3, -1, -1, 3, -1, 3, 3, 1, 0, 1, -1, -1, 1, 2, -2, 3, -1, 0, -3, -2, 1, -2, 3, -3, 0, 0],
  [2, -1, -2, -2, -3, -1, -1, -3, 1, -1, -1, 1, -1, -3, 1, -1, -1, 0, 3, 2, -3, 0, 2, 0, 0, 0, 2, 4, 2, 2, 0, 0, 0, 2],
  [0, -1, 0, 1, -1, -1, -3, -1, -1, -1, -1, -1, -1, -1, -3, -1, 1, -3, 0, -3, 1, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 0, 2],
  [0, -1, -2, 3, 1, 1, -1, 0, 1, -1, 3, -2, 1, 1, -1, 1, 1, -2, 3, 0, -2, 0, -2, 0, 0, -2, 2, -2, -2, 0, 0, 0, 0, 2],
  [2, 2, -2, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 3, -1, -1, 3, -1, 2, 0, 2, 0, -2, 0, -2, 2, 0, 0, 2, 0, 0, 0, 0],
  [2, 2, -2, 0, 0, 0, 1, 0, -2, 0, 0, -2, 0, 0, 0, -1, -2, 0, -2, 0, -2, 0, 0, 2, 4, -2, 2, 0, 0, 0, 2, 0, -2, 2],
  [0, -2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 1, 1, 0, 2, -2, -2, 2, 0, 0, 0, -2, 0, 0, 0, 2, 0, -2, -2, 0, 0, 0],
  [2, 0, 0, 2, 1, 3, 0, 2, 1, 1, -2, 0, -2, 1, 0, 0, -3, 0, -2, 0, 2, -2, 2, 0, 0, -2, 0, -2, -2, 0, 0, -2, 2, 0],
  [0, 4, 0, 0, -1, 1, -1, 0, -1, 2, 0, 1, 0, 0, 1, -1, 1, 0, -2, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-3, 2, 2, 0, -1, -1, 0, -1, 0, 0, 0, -1, -3, -1, -1, 0, 0, 0, -2, 2, 2, 2, 0, 2, 0, 0, 0, 0, -2, 0, 0, 2, 0, 2],
  [0, 2, 0, 0, 0, 1, 1, 0, -2, 3, 2, -2, 0, 1, 1, 0, 3, -2, 0, -2, -2, -2, 0, 0, 0, 0, 0, 0, -2, -2, 0, 0, 2, 0],
  [-2, 2, 0, -2, 1, 0, 0, 1, 1, 1, 0, 1, 0, 3, 1, 1, 2, -4, -2, 2, 0, 0, -2, 2, 0, 0, 0, 0, -2, 0, -2, 0, 0, -2],
  [-3, 0, 0, 0, -1, 2, -1, -2, 0, -1, 0, -1, -1, -2, 2, -1, -1, -2, -2, 2, 0, 0, 0, 2, 0, 2, 2, 2, 0, 2, -2, 2, 2, 0],
  [2, 2, -2, -2, 1, 1, 0, 1, -2, 2, 1, 0, -1, -2, 1, 0, 2, -2, -2, 0, -2, 0, 2, 0, 0, 0, 2, 0, -2, 0, 2, 0, 0, -2],
  [2, 0, -2, 0, 0, 0, 1, 0, 1, 2, 2, 0, 0, -2, 0, -1, -3, 0, -2, 0, 0, -2, 2, 0, 0, 0, 0, 2, 2, -2, 0, 0, 0, 0],
  [2, 0, 2, -2, 0, 1, -1, 1, 0, 0, -3, 0, 1, 3, -4, 1, 3, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, -2, 0, 0, 0, -2, 0],
  [0, 2, 0, -2, 1, -2, 1, -2, 1, 0, 1, 0, 1, 0, 3, -2, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0, -2, 0, -2, 0, 0, 2, 0, 0],
  [0, 2, 0, -2, 3, 0, 1, 1, 0, 2, 1, -1, 0, -2, 1, 0, 0, -2, -2, -2, 0, -2, 0, 0, 0, -2, 0, 2, 0, 2, 0, 0, 0, 0]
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

noncomputable def B : ℤ[X] := 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8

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
  have hh : vec (fun _ _ => true) = [4, 44, 124, 228, 356, 228, 124, 44, 4] := by decide +kernel
  have h := poly_eq (fun _ _ => true)
  simp only [ite_true] at h
  refine h.trans ((congrArg pol hh).trans ?_)
  norm_num [pol, B]
  ring

def f23 := label [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem balanced23 : ∀ a, #{i | f23 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block23_0 : counts 4 W f23 false false = 2 + 5*X + 57*X^2 + 6*X^3 + 149*X^4 + 6*X^5 + 57*X^6 + 5*X^7 + 2*X^8 := by
  have h : vec (cellMask f23 false false) = [2, 5, 57, 6, 149, 6, 57, 5, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block23_1 : counts 4 W f23 false true = 1 + 13*X + 30*X^2 + 49*X^3 + 94*X^4 + 62*X^5 + 31*X^6 + 8*X^7 + 1*X^8 := by
  have h : vec (cellMask f23 false true) = [1, 13, 30, 49, 94, 62, 31, 8, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block23_2 : counts 4 W f23 true false = 1 + 8*X + 31*X^2 + 62*X^3 + 94*X^4 + 49*X^5 + 30*X^6 + 13*X^7 + 1*X^8 := by
  have h : vec (cellMask f23 true false) = [1, 8, 31, 62, 94, 49, 30, 13, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block23_3 : counts 4 W f23 true true = 18*X + 6*X^2 + 111*X^3 + 19*X^4 + 111*X^5 + 6*X^6 + 18*X^7 := by
  have h : vec (cellMask f23 true true) = [0, 18, 6, 111, 19, 111, 6, 18, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile23 : HasOrders (s := 4) (counts 4 W f23) B (some 0) (some 0) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-2) + 10*X + (-28)*X^2 + 42*X^3 + (-28)*X^4 + 10*X^5 + (-2)*X^6 else (-1)*X + (-3)*X^2 + (-8)*X^3 + (-3)*X^4 + (-1)*X^5) else (if b then (-1)*X + (-3)*X^2 + (-8)*X^3 + (-3)*X^4 + (-1)*X^5 else 2 + (-8)*X + 34*X^2 + (-26)*X^3 + 34*X^4 + (-8)*X^5 + 2*X^6)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block23_0, block23_1, block23_2, block23_3, B] <;> ring
    · norm_num
  · refine ⟨(-5)*X + (-14)*X^2 + (-14)*X^3 + (-5)*X^4, ?_, ?_⟩
    · norm_num [block23_1, block23_2, orderO]; ring
    · norm_num

def f25 := label [1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem balanced25 : ∀ a, #{i | f25 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block25_0 : counts 4 W f25 false false = 1 + 5*X + 53*X^2 + 13*X^3 + 145*X^4 + 13*X^5 + 53*X^6 + 5*X^7 + 1*X^8 := by
  have h : vec (cellMask f25 false false) = [1, 5, 53, 13, 145, 13, 53, 5, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block25_1 : counts 4 W f25 false true = 2 + 9*X + 30*X^2 + 58*X^3 + 94*X^4 + 52*X^5 + 32*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f25 false true) = [2, 9, 30, 58, 94, 52, 32, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block25_2 : counts 4 W f25 true false = 1 + 11*X + 32*X^2 + 52*X^3 + 94*X^4 + 58*X^5 + 30*X^6 + 9*X^7 + 2*X^8 := by
  have h : vec (cellMask f25 true false) = [1, 11, 32, 52, 94, 58, 30, 9, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block25_3 : counts 4 W f25 true true = 19*X + 9*X^2 + 105*X^3 + 23*X^4 + 105*X^5 + 9*X^6 + 19*X^7 := by
  have h : vec (cellMask f25 true true) = [0, 19, 9, 105, 23, 105, 9, 19, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile25 : HasOrders (s := 4) (counts 4 W f25) B (some 0) (some 1) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-2) + 12*X + (-18)*X^2 + 48*X^3 + (-18)*X^4 + 12*X^5 + (-2)*X^6 else 1 + (-1)*X^2 + (-6)*X^3 + (-1)*X^4 + 1*X^6) else (if b then 1 + (-1)*X^2 + (-6)*X^3 + (-1)*X^4 + 1*X^6 else (-12)*X + 20*X^2 + (-36)*X^3 + 20*X^4 + (-12)*X^5)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block25_0, block25_1, block25_2, block25_3, B] <;> ring
    · norm_num
  · refine ⟨(-1) + (-3)*X + (-3)*X^2 + (-1)*X^3, ?_, ?_⟩
    · norm_num [block25_1, block25_2, orderO]; ring
    · norm_num

def f27 := label [1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem balanced27 : ∀ a, #{i | f27 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block27_0 : counts 4 W f27 false false = 3 + 8*X + 45*X^2 + 26*X^3 + 125*X^4 + 26*X^5 + 45*X^6 + 8*X^7 + 3*X^8 := by
  have h : vec (cellMask f27 false false) = [3, 8, 45, 26, 125, 26, 45, 8, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block27_1 : counts 4 W f27 false true = 1 + 8*X + 38*X^2 + 49*X^3 + 92*X^4 + 63*X^5 + 24*X^6 + 14*X^7 := by
  have h : vec (cellMask f27 false true) = [1, 8, 38, 49, 92, 63, 24, 14, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block27_2 : counts 4 W f27 true false = 14*X + 24*X^2 + 63*X^3 + 92*X^4 + 49*X^5 + 38*X^6 + 8*X^7 + 1*X^8 := by
  have h : vec (cellMask f27 true false) = [0, 14, 24, 63, 92, 49, 38, 8, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block27_3 : counts 4 W f27 true true = 14*X + 17*X^2 + 90*X^3 + 47*X^4 + 90*X^5 + 17*X^6 + 14*X^7 := by
  have h : vec (cellMask f27 true true) = [0, 14, 17, 90, 47, 90, 17, 14, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile27 : HasOrders (s := 4) (counts 4 W f27) B (some 0) (some 2) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-2) + 2*X + (-22)*X^2 + 20*X^3 + (-22)*X^4 + 2*X^5 + (-2)*X^6 else (-1) + (-2)*X + (-3)*X^2 + (-6)*X^3 + (-3)*X^4 + (-2)*X^5 + (-1)*X^6) else (if b then (-1) + (-2)*X + (-3)*X^2 + (-6)*X^3 + (-3)*X^4 + (-2)*X^5 + (-1)*X^6 else 4 + 2*X + 28*X^2 + (-8)*X^3 + 28*X^4 + 2*X^5 + 4*X^6)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block27_0, block27_1, block27_2, block27_3, B] <;> ring
    · norm_num
  · refine ⟨(-1) + (-1)*X, ?_, ?_⟩
    · norm_num [block27_1, block27_2, orderO]; ring
    · norm_num

def f20 := label [1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem balanced20 : ∀ a, #{i | f20 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block20_0 : counts 4 W f20 false false = 2 + 4*X + 51*X^2 + 17*X^3 + 141*X^4 + 17*X^5 + 51*X^6 + 4*X^7 + 2*X^8 := by
  have h : vec (cellMask f20 false false) = [2, 4, 51, 17, 141, 17, 51, 4, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block20_1 : counts 4 W f20 false true = 1 + 12*X + 32*X^2 + 55*X^3 + 89*X^4 + 55*X^5 + 32*X^6 + 12*X^7 + 1*X^8 := by
  have h : vec (cellMask f20 false true) = [1, 12, 32, 55, 89, 55, 32, 12, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block20_2 : counts 4 W f20 true false = 1 + 12*X + 32*X^2 + 55*X^3 + 89*X^4 + 55*X^5 + 32*X^6 + 12*X^7 + 1*X^8 := by
  have h : vec (cellMask f20 true false) = [1, 12, 32, 55, 89, 55, 32, 12, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block20_3 : counts 4 W f20 true true = 16*X + 9*X^2 + 101*X^3 + 37*X^4 + 101*X^5 + 9*X^6 + 16*X^7 := by
  have h : vec (cellMask f20 true true) = [0, 16, 9, 101, 37, 101, 9, 16, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile20 : HasOrders (s := 4) (counts 4 W f20) B (some 0) none := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-2) + 6*X + (-30)*X^2 + 22*X^3 + (-30)*X^4 + 6*X^5 + (-2)*X^6 else 2*X + 6*X^2 + 6*X^3 + 6*X^4 + 2*X^5) else (if b then 2*X + 6*X^2 + 6*X^3 + 6*X^4 + 2*X^5 else 2 + (-10)*X + 18*X^2 + (-34)*X^3 + 18*X^4 + (-10)*X^5 + 2*X^6)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block20_0, block20_1, block20_2, block20_3, B] <;> ring
    · norm_num
  · exact block20_1.trans block20_2.symm

def f43 := label [1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem balanced43 : ∀ a, #{i | f43 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block43_0 : counts 4 W f43 false false = 2 + 5*X + 52*X^2 + 11*X^3 + 149*X^4 + 11*X^5 + 52*X^6 + 5*X^7 + 2*X^8 := by
  have h : vec (cellMask f43 false false) = [2, 5, 52, 11, 149, 11, 52, 5, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block43_1 : counts 4 W f43 false true = 1 + 10*X + 32*X^2 + 60*X^3 + 85*X^4 + 56*X^5 + 34*X^6 + 10*X^7 + 1*X^8 := by
  have h : vec (cellMask f43 false true) = [1, 10, 32, 60, 85, 56, 34, 10, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block43_2 : counts 4 W f43 true false = 1 + 10*X + 34*X^2 + 56*X^3 + 85*X^4 + 60*X^5 + 32*X^6 + 10*X^7 + 1*X^8 := by
  have h : vec (cellMask f43 true false) = [1, 10, 34, 56, 85, 60, 32, 10, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block43_3 : counts 4 W f43 true true = 19*X + 6*X^2 + 101*X^3 + 37*X^4 + 101*X^5 + 6*X^6 + 19*X^7 := by
  have h : vec (cellMask f43 true true) = [0, 19, 6, 101, 37, 101, 6, 19, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile43 : HasOrders (s := 4) (counts 4 W f43) B (some 1) (some 0) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-2) + 8*X + (-6)*X^2 + 8*X^3 + (-2)*X^4 else (-2)*X + (-4)*X^2 + (-2)*X^3) else (if b then (-2)*X + (-4)*X^2 + (-2)*X^3 else 2 + (-4)*X + 14*X^2 + (-4)*X^3 + 2*X^4)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block43_0, block43_1, block43_2, block43_3, B] <;> ring
    · norm_num
  · refine ⟨2*X^2 + 2*X^3, ?_, ?_⟩
    · norm_num [block43_1, block43_2, orderO]; ring
    · norm_num

def f45 := label [1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0]
theorem balanced45 : ∀ a, #{i | f45 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block45_0 : counts 4 W f45 false false = 1 + 10*X + 37*X^2 + 42*X^3 + 109*X^4 + 42*X^5 + 37*X^6 + 10*X^7 + 1*X^8 := by
  have h : vec (cellMask f45 false false) = [1, 10, 37, 42, 109, 42, 37, 10, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block45_1 : counts 4 W f45 false true = 1 + 11*X + 26*X^2 + 72*X^3 + 78*X^4 + 51*X^5 + 40*X^6 + 10*X^7 := by
  have h : vec (cellMask f45 false true) = [1, 11, 26, 72, 78, 51, 40, 10, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block45_2 : counts 4 W f45 true false = 10*X + 40*X^2 + 51*X^3 + 78*X^4 + 72*X^5 + 26*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f45 true false) = [0, 10, 40, 51, 78, 72, 26, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block45_3 : counts 4 W f45 true true = 2 + 13*X + 21*X^2 + 63*X^3 + 91*X^4 + 63*X^5 + 21*X^6 + 13*X^7 + 2*X^8 := by
  have h : vec (cellMask f45 true true) = [2, 13, 21, 63, 91, 63, 21, 13, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile45 : HasOrders (s := 4) (counts 4 W f45) B (some 1) (some 1) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 12*X + 16*X^2 + 12*X^3 + 2*X^4 else (-1) + (-5)*X + (-10)*X^2 + (-5)*X^3 + (-1)*X^4) else (if b then (-1) + (-5)*X + (-10)*X^2 + (-5)*X^3 + (-1)*X^4 else (-2)*X + 4*X^2 + (-2)*X^3)), ?_, false, true, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block45_0, block45_1, block45_2, block45_3, B] <;> ring
    · norm_num
  · refine ⟨(-1) + (-6)*X + (-6)*X^2 + (-1)*X^3, ?_, ?_⟩
    · norm_num [block45_1, block45_2, orderO]; ring
    · norm_num

def f47 := label [1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0]
theorem balanced47 : ∀ a, #{i | f47 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block47_0 : counts 4 W f47 false false = 10*X + 41*X^2 + 42*X^3 + 103*X^4 + 42*X^5 + 41*X^6 + 10*X^7 := by
  have h : vec (cellMask f47 false false) = [0, 10, 41, 42, 103, 42, 41, 10, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block47_1 : counts 4 W f47 false true = 2 + 7*X + 38*X^2 + 51*X^3 + 88*X^4 + 65*X^5 + 24*X^6 + 13*X^7 + 1*X^8 := by
  have h : vec (cellMask f47 false true) = [2, 7, 38, 51, 88, 65, 24, 13, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block47_2 : counts 4 W f47 true false = 1 + 13*X + 24*X^2 + 65*X^3 + 88*X^4 + 51*X^5 + 38*X^6 + 7*X^7 + 2*X^8 := by
  have h : vec (cellMask f47 true false) = [1, 13, 24, 65, 88, 51, 38, 7, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block47_3 : counts 4 W f47 true true = 1 + 14*X + 21*X^2 + 70*X^3 + 77*X^4 + 70*X^5 + 21*X^6 + 14*X^7 + 1*X^8 := by
  have h : vec (cellMask f47 true true) = [1, 14, 21, 70, 77, 70, 21, 14, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile47 : HasOrders (s := 4) (counts 4 W f47) B (some 1) (some 2) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 6*X + 4*X^2 + 6*X^3 else 1 + 2*X + 2*X^2 + 2*X^3 + 1*X^4) else (if b then 1 + 2*X + 2*X^2 + 2*X^3 + 1*X^4 else (-2) + (-10)*X + (-8)*X^2 + (-10)*X^3 + (-2)*X^4)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block47_0, block47_1, block47_2, block47_3, B] <;> ring
    · norm_num
  · refine ⟨(-1) + (-1)*X, ?_, ?_⟩
    · norm_num [block47_1, block47_2, orderO]; ring
    · norm_num

def f40 := label [1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
theorem balanced40 : ∀ a, #{i | f40 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block40_0 : counts 4 W f40 false false = 1 + 8*X + 42*X^2 + 40*X^3 + 107*X^4 + 40*X^5 + 42*X^6 + 8*X^7 + 1*X^8 := by
  have h : vec (cellMask f40 false false) = [1, 8, 42, 40, 107, 40, 42, 8, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block40_1 : counts 4 W f40 false true = 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f40 false true) = [1, 11, 31, 57, 89, 57, 31, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block40_2 : counts 4 W f40 true false = 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f40 true false) = [1, 11, 31, 57, 89, 57, 31, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block40_3 : counts 4 W f40 true true = 1 + 14*X + 20*X^2 + 74*X^3 + 71*X^4 + 74*X^5 + 20*X^6 + 14*X^7 + 1*X^8 := by
  have h : vec (cellMask f40 true true) = [1, 14, 20, 74, 71, 74, 20, 14, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile40 : HasOrders (s := 4) (counts 4 W f40) B (some 1) none := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 6*X + 2*X^2 + 6*X^3 else 0) else (if b then 0 else (-6)*X + (-2)*X^2 + (-6)*X^3)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block40_0, block40_1, block40_2, block40_3, B] <;> ring
    · norm_num
  · exact block40_1.trans block40_2.symm

def f63 := label [1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0]
theorem balanced63 : ∀ a, #{i | f63 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block63_0 : counts 4 W f63 false false = 1 + 9*X + 43*X^2 + 27*X^3 + 129*X^4 + 27*X^5 + 43*X^6 + 9*X^7 + 1*X^8 := by
  have h : vec (cellMask f63 false false) = [1, 9, 43, 27, 129, 27, 43, 9, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block63_1 : counts 4 W f63 false true = 1 + 9*X + 28*X^2 + 71*X^3 + 84*X^4 + 47*X^5 + 38*X^6 + 9*X^7 + 2*X^8 := by
  have h : vec (cellMask f63 false true) = [1, 9, 28, 71, 84, 47, 38, 9, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block63_2 : counts 4 W f63 true false = 2 + 9*X + 38*X^2 + 47*X^3 + 84*X^4 + 71*X^5 + 28*X^6 + 9*X^7 + 1*X^8 := by
  have h : vec (cellMask f63 true false) = [2, 9, 38, 47, 84, 71, 28, 9, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block63_3 : counts 4 W f63 true true = 17*X + 15*X^2 + 83*X^3 + 59*X^4 + 83*X^5 + 15*X^6 + 17*X^7 := by
  have h : vec (cellMask f63 true true) = [0, 17, 15, 83, 59, 83, 15, 17, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile63 : HasOrders (s := 4) (counts 4 W f63) B (some 2) (some 0) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-2) + (-2)*X^2 else 1 + 2*X + 1*X^2) else (if b then 1 + 2*X + 1*X^2 else (-4)*X)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block63_0, block63_1, block63_2, block63_3, B] <;> ring
    · norm_num
  · refine ⟨1 + 3*X + 16*X^2 + 16*X^3 + 3*X^4 + 1*X^5, ?_, ?_⟩
    · norm_num [block63_1, block63_2, orderO]; ring
    · norm_num

def f65 := label [1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0]
theorem balanced65 : ∀ a, #{i | f65 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block65_0 : counts 4 W f65 false false = 1 + 10*X + 37*X^2 + 42*X^3 + 109*X^4 + 42*X^5 + 37*X^6 + 10*X^7 + 1*X^8 := by
  have h : vec (cellMask f65 false false) = [1, 10, 37, 42, 109, 42, 37, 10, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block65_1 : counts 4 W f65 false true = 1 + 10*X + 35*X^2 + 52*X^3 + 89*X^4 + 62*X^5 + 27*X^6 + 12*X^7 + 1*X^8 := by
  have h : vec (cellMask f65 false true) = [1, 10, 35, 52, 89, 62, 27, 12, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block65_2 : counts 4 W f65 true false = 1 + 12*X + 27*X^2 + 62*X^3 + 89*X^4 + 52*X^5 + 35*X^6 + 10*X^7 + 1*X^8 := by
  have h : vec (cellMask f65 true false) = [1, 12, 27, 62, 89, 52, 35, 10, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block65_3 : counts 4 W f65 true true = 1 + 12*X + 25*X^2 + 72*X^3 + 69*X^4 + 72*X^5 + 25*X^6 + 12*X^7 + 1*X^8 := by
  have h : vec (cellMask f65 true true) = [1, 12, 25, 72, 69, 72, 25, 12, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile65 : HasOrders (s := 4) (counts 4 W f65) B (some 2) (some 1) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2*X else 0) else (if b then 0 else (-2)*X)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block65_0, block65_1, block65_2, block65_3, B] <;> ring
    · norm_num
  · refine ⟨2*X + 2*X^2, ?_, ?_⟩
    · norm_num [block65_1, block65_2, orderO]; ring
    · norm_num

def f67 := label [1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0]
theorem balanced67 : ∀ a, #{i | f67 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block67_0 : counts 4 W f67 false false = 1 + 10*X + 37*X^2 + 42*X^3 + 109*X^4 + 42*X^5 + 37*X^6 + 10*X^7 + 1*X^8 := by
  have h : vec (cellMask f67 false false) = [1, 10, 37, 42, 109, 42, 37, 10, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block67_1 : counts 4 W f67 false true = 2 + 5*X + 45*X^2 + 43*X^3 + 89*X^4 + 71*X^5 + 17*X^6 + 17*X^7 := by
  have h : vec (cellMask f67 false true) = [2, 5, 45, 43, 89, 71, 17, 17, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block67_2 : counts 4 W f67 true false = 17*X + 17*X^2 + 71*X^3 + 89*X^4 + 43*X^5 + 45*X^6 + 5*X^7 + 2*X^8 := by
  have h : vec (cellMask f67 true false) = [0, 17, 17, 71, 89, 43, 45, 5, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block67_3 : counts 4 W f67 true true = 1 + 12*X + 25*X^2 + 72*X^3 + 69*X^4 + 72*X^5 + 25*X^6 + 12*X^7 + 1*X^8 := by
  have h : vec (cellMask f67 true true) = [1, 12, 25, 72, 69, 72, 25, 12, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile67 : HasOrders (s := 4) (counts 4 W f67) B (some 2) (some 2) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2*X else 0) else (if b then 0 else (-2)*X)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block67_0, block67_1, block67_2, block67_3, B] <;> ring
    · norm_num
  · refine ⟨(-2) + (-2)*X, ?_, ?_⟩
    · norm_num [block67_1, block67_2, orderO]; ring
    · norm_num

def f60 := label [1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0]
theorem balanced60 : ∀ a, #{i | f60 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block60_0 : counts 4 W f60 false false = 1 + 10*X + 37*X^2 + 42*X^3 + 109*X^4 + 42*X^5 + 37*X^6 + 10*X^7 + 1*X^8 := by
  have h : vec (cellMask f60 false false) = [1, 10, 37, 42, 109, 42, 37, 10, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block60_1 : counts 4 W f60 false true = 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f60 false true) = [1, 11, 31, 57, 89, 57, 31, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block60_2 : counts 4 W f60 true false = 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f60 true false) = [1, 11, 31, 57, 89, 57, 31, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block60_3 : counts 4 W f60 true true = 1 + 12*X + 25*X^2 + 72*X^3 + 69*X^4 + 72*X^5 + 25*X^6 + 12*X^7 + 1*X^8 := by
  have h : vec (cellMask f60 true true) = [1, 12, 25, 72, 69, 72, 25, 12, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile60 : HasOrders (s := 4) (counts 4 W f60) B (some 2) none := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2*X else 0) else (if b then 0 else (-2)*X)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block60_0, block60_1, block60_2, block60_3, B] <;> ring
    · norm_num
  · exact block60_1.trans block60_2.symm

def f83 := label [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
theorem balanced83 : ∀ a, #{i | f83 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block83_0 : counts 4 W f83 false false = 19*X + 3*X^2 + 113*X^3 + 19*X^4 + 113*X^5 + 3*X^6 + 19*X^7 := by
  have h : vec (cellMask f83 false false) = [0, 19, 3, 113, 19, 113, 3, 19, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block83_1 : counts 4 W f83 false true = 15*X + 23*X^2 + 65*X^3 + 89*X^4 + 49*X^5 + 39*X^6 + 7*X^7 + 2*X^8 := by
  have h : vec (cellMask f83 false true) = [0, 15, 23, 65, 89, 49, 39, 7, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block83_2 : counts 4 W f83 true false = 2 + 7*X + 39*X^2 + 49*X^3 + 89*X^4 + 65*X^5 + 23*X^6 + 15*X^7 := by
  have h : vec (cellMask f83 true false) = [2, 7, 39, 49, 89, 65, 23, 15, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block83_3 : counts 4 W f83 true true = 2 + 3*X + 59*X^2 + 1*X^3 + 159*X^4 + 1*X^5 + 59*X^6 + 3*X^7 + 2*X^8 := by
  have h : vec (cellMask f83 true true) = [2, 3, 59, 1, 159, 1, 59, 3, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile83 : HasOrders (s := 4) (counts 4 W f83) B (some 3) (some 0) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 else 0) else (if b then 0 else (-2))), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block83_0, block83_1, block83_2, block83_3, B] <;> ring
    · norm_num
  · refine ⟨2 + (-2)*X + 4*X^2 + 4*X^3 + (-2)*X^4 + 2*X^5, ?_, ?_⟩
    · norm_num [block83_1, block83_2, orderO]; ring
    · norm_num

def f85 := label [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
theorem balanced85 : ∀ a, #{i | f85 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block85_0 : counts 4 W f85 false false = 19*X + 3*X^2 + 113*X^3 + 19*X^4 + 113*X^5 + 3*X^6 + 19*X^7 := by
  have h : vec (cellMask f85 false false) = [0, 19, 3, 113, 19, 113, 3, 19, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block85_1 : counts 4 W f85 false true = 16*X + 21*X^2 + 66*X^3 + 89*X^4 + 48*X^5 + 41*X^6 + 6*X^7 + 2*X^8 := by
  have h : vec (cellMask f85 false true) = [0, 16, 21, 66, 89, 48, 41, 6, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block85_2 : counts 4 W f85 true false = 2 + 6*X + 41*X^2 + 48*X^3 + 89*X^4 + 66*X^5 + 21*X^6 + 16*X^7 := by
  have h : vec (cellMask f85 true false) = [2, 6, 41, 48, 89, 66, 21, 16, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block85_3 : counts 4 W f85 true true = 2 + 3*X + 59*X^2 + 1*X^3 + 159*X^4 + 1*X^5 + 59*X^6 + 3*X^7 + 2*X^8 := by
  have h : vec (cellMask f85 true true) = [2, 3, 59, 1, 159, 1, 59, 3, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile85 : HasOrders (s := 4) (counts 4 W f85) B (some 3) (some 1) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 else 0) else (if b then 0 else (-2))), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block85_0, block85_1, block85_2, block85_3, B] <;> ring
    · norm_num
  · refine ⟨2 + 2*X^3, ?_, ?_⟩
    · norm_num [block85_1, block85_2, orderO]; ring
    · norm_num

def f87 := label [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
theorem balanced87 : ∀ a, #{i | f87 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block87_0 : counts 4 W f87 false false = 19*X + 3*X^2 + 113*X^3 + 19*X^4 + 113*X^5 + 3*X^6 + 19*X^7 := by
  have h : vec (cellMask f87 false false) = [0, 19, 3, 113, 19, 113, 3, 19, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block87_1 : counts 4 W f87 false true = 17*X + 17*X^2 + 71*X^3 + 89*X^4 + 43*X^5 + 45*X^6 + 5*X^7 + 2*X^8 := by
  have h : vec (cellMask f87 false true) = [0, 17, 17, 71, 89, 43, 45, 5, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block87_2 : counts 4 W f87 true false = 2 + 5*X + 45*X^2 + 43*X^3 + 89*X^4 + 71*X^5 + 17*X^6 + 17*X^7 := by
  have h : vec (cellMask f87 true false) = [2, 5, 45, 43, 89, 71, 17, 17, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block87_3 : counts 4 W f87 true true = 2 + 3*X + 59*X^2 + 1*X^3 + 159*X^4 + 1*X^5 + 59*X^6 + 3*X^7 + 2*X^8 := by
  have h : vec (cellMask f87 true true) = [2, 3, 59, 1, 159, 1, 59, 3, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile87 : HasOrders (s := 4) (counts 4 W f87) B (some 3) (some 2) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 else 0) else (if b then 0 else (-2))), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block87_0, block87_1, block87_2, block87_3, B] <;> ring
    · norm_num
  · refine ⟨2 + 2*X, ?_, ?_⟩
    · norm_num [block87_1, block87_2, orderO]; ring
    · norm_num

def f80 := label [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem balanced80 : ∀ a, #{i | f80 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block80_0 : counts 4 W f80 false false = 2 + 3*X + 59*X^2 + 1*X^3 + 159*X^4 + 1*X^5 + 59*X^6 + 3*X^7 + 2*X^8 := by
  have h : vec (cellMask f80 false false) = [2, 3, 59, 1, 159, 1, 59, 3, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block80_1 : counts 4 W f80 false true = 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f80 false true) = [1, 11, 31, 57, 89, 57, 31, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block80_2 : counts 4 W f80 true false = 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f80 true false) = [1, 11, 31, 57, 89, 57, 31, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block80_3 : counts 4 W f80 true true = 19*X + 3*X^2 + 113*X^3 + 19*X^4 + 113*X^5 + 3*X^6 + 19*X^7 := by
  have h : vec (cellMask f80 true true) = [0, 19, 3, 113, 19, 113, 3, 19, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile80 : HasOrders (s := 4) (counts 4 W f80) B (some 3) none := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-2) else 0) else (if b then 0 else 2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block80_0, block80_1, block80_2, block80_3, B] <;> ring
    · norm_num
  · exact block80_1.trans block80_2.symm

def f03 := label [1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
theorem balanced03 : ∀ a, #{i | f03 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block03_0 : counts 4 W f03 false false = 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f03 false false) = [1, 11, 31, 57, 89, 57, 31, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block03_1 : counts 4 W f03 false true = 2 + 10*X + 37*X^2 + 44*X^3 + 89*X^4 + 70*X^5 + 25*X^6 + 12*X^7 := by
  have h : vec (cellMask f03 false true) = [2, 10, 37, 44, 89, 70, 25, 12, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block03_2 : counts 4 W f03 true false = 12*X + 25*X^2 + 70*X^3 + 89*X^4 + 44*X^5 + 37*X^6 + 10*X^7 + 2*X^8 := by
  have h : vec (cellMask f03 true false) = [0, 12, 25, 70, 89, 44, 37, 10, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block03_3 : counts 4 W f03 true true = 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f03 true true) = [1, 11, 31, 57, 89, 57, 31, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile03 : HasOrders (s := 4) (counts 4 W f03) B none (some 0) := by
  constructor
  · intro a b; cases a <;> cases b <;> norm_num [block03_0, block03_1, block03_2, block03_3, B] <;> ring
  · refine ⟨(-2) + (-4)*X + (-18)*X^2 + (-18)*X^3 + (-4)*X^4 + (-2)*X^5, ?_, ?_⟩
    · norm_num [block03_1, block03_2, orderO]; ring
    · norm_num

def f05 := label [1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0]
theorem balanced05 : ∀ a, #{i | f05 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block05_0 : counts 4 W f05 false false = 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f05 false false) = [1, 11, 31, 57, 89, 57, 31, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block05_1 : counts 4 W f05 false true = 1 + 10*X + 35*X^2 + 52*X^3 + 89*X^4 + 62*X^5 + 27*X^6 + 12*X^7 + 1*X^8 := by
  have h : vec (cellMask f05 false true) = [1, 10, 35, 52, 89, 62, 27, 12, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block05_2 : counts 4 W f05 true false = 1 + 12*X + 27*X^2 + 62*X^3 + 89*X^4 + 52*X^5 + 35*X^6 + 10*X^7 + 1*X^8 := by
  have h : vec (cellMask f05 true false) = [1, 12, 27, 62, 89, 52, 35, 10, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block05_3 : counts 4 W f05 true true = 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f05 true true) = [1, 11, 31, 57, 89, 57, 31, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile05 : HasOrders (s := 4) (counts 4 W f05) B none (some 1) := by
  constructor
  · intro a b; cases a <;> cases b <;> norm_num [block05_0, block05_1, block05_2, block05_3, B] <;> ring
  · refine ⟨2*X + 2*X^2, ?_, ?_⟩
    · norm_num [block05_1, block05_2, orderO]; ring
    · norm_num

def f07 := label [1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0]
theorem balanced07 : ∀ a, #{i | f07 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block07_0 : counts 4 W f07 false false = 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f07 false false) = [1, 11, 31, 57, 89, 57, 31, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block07_1 : counts 4 W f07 false true = 2 + 5*X + 45*X^2 + 43*X^3 + 89*X^4 + 71*X^5 + 17*X^6 + 17*X^7 := by
  have h : vec (cellMask f07 false true) = [2, 5, 45, 43, 89, 71, 17, 17, 0] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block07_2 : counts 4 W f07 true false = 17*X + 17*X^2 + 71*X^3 + 89*X^4 + 43*X^5 + 45*X^6 + 5*X^7 + 2*X^8 := by
  have h : vec (cellMask f07 true false) = [0, 17, 17, 71, 89, 43, 45, 5, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block07_3 : counts 4 W f07 true true = 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f07 true true) = [1, 11, 31, 57, 89, 57, 31, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile07 : HasOrders (s := 4) (counts 4 W f07) B none (some 2) := by
  constructor
  · intro a b; cases a <;> cases b <;> norm_num [block07_0, block07_1, block07_2, block07_3, B] <;> ring
  · refine ⟨(-2) + (-2)*X, ?_, ?_⟩
    · norm_num [block07_1, block07_2, orderO]; ring
    · norm_num

def f00 := label [1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0]
theorem balanced00 : ∀ a, #{i | f00 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block00_0 : counts 4 W f00 false false = 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f00 false false) = [1, 11, 31, 57, 89, 57, 31, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block00_1 : counts 4 W f00 false true = 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f00 false true) = [1, 11, 31, 57, 89, 57, 31, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block00_2 : counts 4 W f00 true false = 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f00 true false) = [1, 11, 31, 57, 89, 57, 31, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem block00_3 : counts 4 W f00 true true = 1 + 11*X + 31*X^2 + 57*X^3 + 89*X^4 + 57*X^5 + 31*X^6 + 11*X^7 + 1*X^8 := by
  have h : vec (cellMask f00 true true) = [1, 11, 31, 57, 89, 57, 31, 11, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_)
  norm_num [pol]
theorem profile00 : HasOrders (s := 4) (counts 4 W f00) B none none := by
  constructor
  · intro a b; cases a <;> cases b <;> norm_num [block00_0, block00_1, block00_2, block00_3, B] <;> ring
  · exact block00_1.trans block00_2.symm

theorem simultaneous34 : Simultaneous 4 W := by
  refine ⟨ok.1, ok.2.1, ok.2.2, B, glob, ?_⟩
  have E : ∀ e : EvenOrder 4, e = some 0 ∨ e = some 1 ∨ e = some 2 ∨ e = some 3 ∨ e = none := by decide
  have O : ∀ o : OddOrder 4, o = some 0 ∨ o = some 1 ∨ o = some 2 ∨ o = none := by decide
  intro e o
  rcases E e with rfl | rfl | rfl | rfl | rfl <;> rcases O o with rfl | rfl | rfl | rfl
  · exact ⟨f23, balanced23, profile23⟩
  · exact ⟨f25, balanced25, profile25⟩
  · exact ⟨f27, balanced27, profile27⟩
  · exact ⟨f20, balanced20, profile20⟩
  · exact ⟨f43, balanced43, profile43⟩
  · exact ⟨f45, balanced45, profile45⟩
  · exact ⟨f47, balanced47, profile47⟩
  · exact ⟨f40, balanced40, profile40⟩
  · exact ⟨f63, balanced63, profile63⟩
  · exact ⟨f65, balanced65, profile65⟩
  · exact ⟨f67, balanced67, profile67⟩
  · exact ⟨f60, balanced60, profile60⟩
  · exact ⟨f83, balanced83, profile83⟩
  · exact ⟨f85, balanced85, profile85⟩
  · exact ⟨f87, balanced87, profile87⟩
  · exact ⟨f80, balanced80, profile80⟩
  · exact ⟨f03, balanced03, profile03⟩
  · exact ⟨f05, balanced05, profile05⟩
  · exact ⟨f07, balanced07, profile07⟩
  · exact ⟨f00, balanced00, profile00⟩

theorem exact_four : q_s 4 = 34 := by
  have feas : 34 ∈ feasible 4 := ⟨A, inferInstance, W, Fintype.card_fin _, simultaneous34⟩
  exact Nat.le_antisymm (Nat.sInf_le feas)
    (DetectionOrders.Bridge.q_s_strict (s := 4) (by decide)).1

theorem strict_separation_four : q_s 4 < DetectionOrders.EqualDiagonal.q_s_eq 4 (by decide) := by
  rw [exact_four]
  have h := DetectionOrders.EqualDiagonalLower.q_s_eq_ge_two_pow_plus_four (s := 4) (by decide)
  omega

#print axioms exact_four
#print axioms strict_separation_four
end DetectionOrders.ThirtyFourWitness
