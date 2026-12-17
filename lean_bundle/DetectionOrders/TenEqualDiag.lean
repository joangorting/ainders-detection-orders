import DetectionOrders.Bridge
import DetectionOrders.EqualDiagonal

/-! # Exact `q_2 = q_2^= = q_2^{all=} = 10` (showing `s ≥ 3` in `q_s^= ≥ 2^{s+1} + 4` is sharp) -/
open Finset Polynomial
open DetectionOrders.AsymptoticUpper
open DetectionOrders.EqualDiagonal

namespace DetectionOrders.TenEqualDiag
set_option maxHeartbeats 1000000
abbrev A := Fin 10

def rows : List (List ℤ) := [
  [0, 0, -2, 0, -1, 1, -1, 1, 1, 1],
  [0, 0, 2, 0, 2, 0, -1, -1, -1, -1],
  [2, -2, 0, 2, -1, 1, -1, -1, 1, -1],
  [0, 0, -2, 0, 0, 2, -1, 1, -1, 1],
  [1, -2, 1, 0, 0, 2, 1, -2, 1, -2],
  [-1, 0, -1, -2, -2, 0, 1, 2, 1, 2],
  [1, 1, 1, 1, -1, -1, 0, 0, 0, -2],
  [-1, 1, 1, -1, 2, -2, 0, 0, 0, 0],
  [-1, 1, -1, 1, -1, -1, 0, 0, 0, 2],
  [-1, 1, 1, -1, 2, -2, 2, 0, -2, 0]
]

def W (i j : A) : ℤ := ((rows[i.val]?).getD [])[j.val]?.getD 0
def label (bits : List ℕ) (i : A) : Bool := bits[i.val]?.getD 0 == 1
theorem ok : (∀ i j, W i j = -W j i) ∧ (∀ i, ∑ j, W i j = 0) ∧
    (∀ i j, |W i j| ≤ (2:ℕ)) := by decide +kernel

def atScore (i j : A) : ℕ := ((2:ℤ) + W i j).toNat
theorem range_ok : ∀ i j, atScore i j < 5 := by decide +kernel

def freq (g : A → A → Bool) (k : ℕ) : ℕ :=
  ∑ i, ∑ j, if g i j = true ∧ k = atScore i j then 1 else 0

def cellMask (f : A → Bool) (a b : Bool) (i j : A) :=
  decide (f i = a ∧ f j = b)

theorem expand (g : A → A → Bool) :
    (∑ i, ∑ j, if g i j then level 2 (W i j) else 0) =
    ∑ k ∈ range 5, (freq g k : ℤ[X]) * X^k := by
  simp only [freq, Nat.cast_sum, Finset.sum_mul, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm (s := range 5)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := range 5)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : g i j = true
  · simp only [h, ite_true, true_and, sum_ite_eq', mem_range, range_ok]
    try rfl
  · simp [h]

noncomputable def B : ℤ[X] := 3 + 6*X + 7*X^2 + 6*X^3 + 3*X^4
def vec (g : A → A → Bool) : List ℕ := [freq g 0, freq g 1, freq g 2, freq g 3, freq g 4]
noncomputable def pol (c : List ℕ) : ℤ[X] :=
  ((c[0]?.getD 0 : ℕ) : ℤ[X]) + ((c[1]?.getD 0 : ℕ) : ℤ[X])*X + ((c[2]?.getD 0 : ℕ) : ℤ[X])*X^2 +
    ((c[3]?.getD 0 : ℕ) : ℤ[X])*X^3 + ((c[4]?.getD 0 : ℕ) : ℤ[X])*X^4
theorem five (f : ℕ → ℕ) : (∑ k ∈ range 5, (f k : ℤ[X]) * X^k) = pol [f 0, f 1, f 2, f 3, f 4] := by
  simp [sum_range_succ, pol]
theorem poly_eq (g : A → A → Bool) : (∑ i, ∑ j, if g i j then level 2 (W i j) else 0) = pol (vec g) :=
  (expand g).trans (five (freq g))
theorem cellPoly (f : A → Bool) (a b : Bool) : counts 2 W f a b = pol (vec (cellMask f a b)) := by
  simpa only [counts, cellMask, decide_eq_true_eq] using poly_eq (cellMask f a b)
theorem glob : globalCounts 2 W = 4 * B := by
  have hh : vec (fun _ _ => true) = [12, 24, 28, 24, 12] := by decide +kernel
  have h := poly_eq (fun _ _ => true); simp only [ite_true] at h
  refine h.trans ((congrArg pol hh).trans ?_); norm_num [pol, B]; ring

def f23 := label [1, 1, 1, 1, 0, 0, 0, 0, 0, 1]
theorem balanced23 : ∀ a, #{i | f23 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block23_0 : counts 2 W f23 false false = 3 + 4*X + 11*X^2 + 4*X^3 + 3*X^4 := by
  have h : vec (cellMask f23 false false) = [3, 4, 11, 4, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block23_1 : counts 2 W f23 false true = 4 + 6*X + 3*X^2 + 10*X^3 + 2*X^4 := by
  have h : vec (cellMask f23 false true) = [4, 6, 3, 10, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block23_2 : counts 2 W f23 true false = 2 + 10*X + 3*X^2 + 6*X^3 + 4*X^4 := by
  have h : vec (cellMask f23 true false) = [2, 10, 3, 6, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block23_3 : counts 2 W f23 true true = 3 + 4*X + 11*X^2 + 4*X^3 + 3*X^4 := by
  have h : vec (cellMask f23 true true) = [3, 4, 11, 4, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem eqDiag23 : counts 2 W f23 false false = counts 2 W f23 true true := block23_0.trans block23_3.symm
theorem profile23 : HasOrders (s := 2) (counts 2 W f23) B (some 0) (some 0) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then (-4)*X else 4*X) else (if b then 4*X else (-4)*X)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block23_0, block23_1, block23_2, block23_3, B] <;> ring
    · norm_num
  · refine ⟨(-2) + (-2)*X, ?_, ?_⟩
    · norm_num [block23_1, block23_2, orderO]; ring
    · norm_num

def f20 := label [1, 1, 1, 0, 1, 0, 0, 1, 0, 0]
theorem balanced20 : ∀ a, #{i | f20 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block20_0 : counts 2 W f20 false false = 4 + 5*X + 7*X^2 + 5*X^3 + 4*X^4 := by
  have h : vec (cellMask f20 false false) = [4, 5, 7, 5, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block20_1 : counts 2 W f20 false true = 2 + 7*X + 7*X^2 + 7*X^3 + 2*X^4 := by
  have h : vec (cellMask f20 false true) = [2, 7, 7, 7, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block20_2 : counts 2 W f20 true false = 2 + 7*X + 7*X^2 + 7*X^3 + 2*X^4 := by
  have h : vec (cellMask f20 true false) = [2, 7, 7, 7, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block20_3 : counts 2 W f20 true true = 4 + 5*X + 7*X^2 + 5*X^3 + 4*X^4 := by
  have h : vec (cellMask f20 true true) = [4, 5, 7, 5, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem eqDiag20 : counts 2 W f20 false false = counts 2 W f20 true true := block20_0.trans block20_3.symm
theorem profile20 : HasOrders (s := 2) (counts 2 W f20) B (some 0) none := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 + 2*X + 2*X^2 else (-2) + (-2)*X + (-2)*X^2) else (if b then (-2) + (-2)*X + (-2)*X^2 else 2 + 2*X + 2*X^2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block20_0, block20_1, block20_2, block20_3, B] <;> ring
    · norm_num
  · exact block20_1.trans block20_2.symm

def f43 := label [1, 1, 1, 1, 0, 1, 0, 0, 0, 0]
theorem balanced43 : ∀ a, #{i | f43 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block43_0 : counts 2 W f43 false false = 4 + 2*X + 13*X^2 + 2*X^3 + 4*X^4 := by
  have h : vec (cellMask f43 false false) = [4, 2, 13, 2, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block43_1 : counts 2 W f43 false true = 3 + 8*X + 1*X^2 + 12*X^3 + 1*X^4 := by
  have h : vec (cellMask f43 false true) = [3, 8, 1, 12, 1] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block43_2 : counts 2 W f43 true false = 1 + 12*X + 1*X^2 + 8*X^3 + 3*X^4 := by
  have h : vec (cellMask f43 true false) = [1, 12, 1, 8, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block43_3 : counts 2 W f43 true true = 4 + 2*X + 13*X^2 + 2*X^3 + 4*X^4 := by
  have h : vec (cellMask f43 true true) = [4, 2, 13, 2, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem eqDiag43 : counts 2 W f43 false false = counts 2 W f43 true true := block43_0.trans block43_3.symm
theorem profile43 : HasOrders (s := 2) (counts 2 W f43) B (some 1) (some 0) := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 else (-2)) else (if b then (-2) else 2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block43_0, block43_1, block43_2, block43_3, B] <;> ring
    · norm_num
  · refine ⟨(-2) + (-2)*X, ?_, ?_⟩
    · norm_num [block43_1, block43_2, orderO]; ring
    · norm_num

def f40 := label [1, 1, 1, 1, 1, 0, 0, 0, 0, 0]
theorem balanced40 : ∀ a, #{i | f40 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block40_0 : counts 2 W f40 false false = 4 + 2*X + 13*X^2 + 2*X^3 + 4*X^4 := by
  have h : vec (cellMask f40 false false) = [4, 2, 13, 2, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block40_1 : counts 2 W f40 false true = 2 + 10*X + 1*X^2 + 10*X^3 + 2*X^4 := by
  have h : vec (cellMask f40 false true) = [2, 10, 1, 10, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block40_2 : counts 2 W f40 true false = 2 + 10*X + 1*X^2 + 10*X^3 + 2*X^4 := by
  have h : vec (cellMask f40 true false) = [2, 10, 1, 10, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block40_3 : counts 2 W f40 true true = 4 + 2*X + 13*X^2 + 2*X^3 + 4*X^4 := by
  have h : vec (cellMask f40 true true) = [4, 2, 13, 2, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem eqDiag40 : counts 2 W f40 false false = counts 2 W f40 true true := block40_0.trans block40_3.symm
theorem profile40 : HasOrders (s := 2) (counts 2 W f40) B (some 1) none := by
  constructor
  · refine ⟨(fun a b => if a then (if b then 2 else (-2)) else (if b then (-2) else 2)), ?_, false, false, ?_⟩
    · intro a b; cases a <;> cases b <;> norm_num [block40_0, block40_1, block40_2, block40_3, B] <;> ring
    · norm_num
  · exact block40_1.trans block40_2.symm

def f03 := label [1, 1, 0, 0, 1, 0, 1, 0, 0, 1]
theorem balanced03 : ∀ a, #{i | f03 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block03_0 : counts 2 W f03 false false = 3 + 6*X + 7*X^2 + 6*X^3 + 3*X^4 := by
  have h : vec (cellMask f03 false false) = [3, 6, 7, 6, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block03_1 : counts 2 W f03 false true = 2 + 8*X + 7*X^2 + 4*X^3 + 4*X^4 := by
  have h : vec (cellMask f03 false true) = [2, 8, 7, 4, 4] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block03_2 : counts 2 W f03 true false = 4 + 4*X + 7*X^2 + 8*X^3 + 2*X^4 := by
  have h : vec (cellMask f03 true false) = [4, 4, 7, 8, 2] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block03_3 : counts 2 W f03 true true = 3 + 6*X + 7*X^2 + 6*X^3 + 3*X^4 := by
  have h : vec (cellMask f03 true true) = [3, 6, 7, 6, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem eqDiag03 : counts 2 W f03 false false = counts 2 W f03 true true := block03_0.trans block03_3.symm
theorem profile03 : HasOrders (s := 2) (counts 2 W f03) B none (some 0) := by
  constructor
  · intro a b; cases a <;> cases b <;> norm_num [block03_0, block03_1, block03_2, block03_3, B] <;> ring
  · refine ⟨2 + 2*X, ?_, ?_⟩
    · norm_num [block03_1, block03_2, orderO]; ring
    · norm_num

def f00 := label [1, 1, 0, 0, 1, 0, 0, 0, 1, 1]
theorem balanced00 : ∀ a, #{i | f00 i = a} = Fintype.card A / 2 := by decide +kernel
theorem block00_0 : counts 2 W f00 false false = 3 + 6*X + 7*X^2 + 6*X^3 + 3*X^4 := by
  have h : vec (cellMask f00 false false) = [3, 6, 7, 6, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block00_1 : counts 2 W f00 false true = 3 + 6*X + 7*X^2 + 6*X^3 + 3*X^4 := by
  have h : vec (cellMask f00 false true) = [3, 6, 7, 6, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block00_2 : counts 2 W f00 true false = 3 + 6*X + 7*X^2 + 6*X^3 + 3*X^4 := by
  have h : vec (cellMask f00 true false) = [3, 6, 7, 6, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem block00_3 : counts 2 W f00 true true = 3 + 6*X + 7*X^2 + 6*X^3 + 3*X^4 := by
  have h : vec (cellMask f00 true true) = [3, 6, 7, 6, 3] := by decide +kernel
  refine (cellPoly _ _ _).trans ((congrArg pol h).trans ?_); norm_num [pol]
theorem eqDiag00 : counts 2 W f00 false false = counts 2 W f00 true true := block00_0.trans block00_3.symm
theorem profile00 : HasOrders (s := 2) (counts 2 W f00) B none none := by
  constructor
  · intro a b; cases a <;> cases b <;> norm_num [block00_0, block00_1, block00_2, block00_3, B] <;> ring
  · exact block00_1.trans block00_2.symm

theorem simultaneous10_all_eq : SimultaneousAllEqDiag 2 W := by
  refine ⟨ok.1, ok.2.1, ok.2.2, B, glob, ?_⟩
  have E : ∀ e : EvenOrder 2, e = some 0 ∨ e = some 1 ∨ e = none := by decide
  have O : ∀ o : OddOrder 2, o = some 0 ∨ o = none := by decide
  intro e o
  rcases E e with rfl | rfl | rfl <;> rcases O o with rfl | rfl
  · exact ⟨f23, balanced23, profile23, eqDiag23⟩
  · exact ⟨f20, balanced20, profile20, eqDiag20⟩
  · exact ⟨f43, balanced43, profile43, eqDiag43⟩
  · exact ⟨f40, balanced40, profile40, eqDiag40⟩
  · exact ⟨f03, balanced03, profile03, eqDiag03⟩
  · exact ⟨f00, balanced00, profile00, eqDiag00⟩

theorem q_s_all_eq_two_le_10 : q_s_all_eq 2 ≤ 10 :=
  Nat.sInf_le ⟨A, inferInstance, W, Fintype.card_fin _, simultaneous10_all_eq⟩

theorem q_s_eq_two_le_10 : q_s_eq 2 (by decide) ≤ 10 :=
  (q_s_eq_le_q_s_all_eq (by decide) ⟨10, ⟨A, inferInstance, W, Fintype.card_fin _, simultaneous10_all_eq⟩⟩).trans q_s_all_eq_two_le_10


private theorem ten_le_of_simultaneous {q : ℕ} {V : Fin q → Fin q → ℤ}
    (h : Simultaneous 2 V) : 10 ≤ q := by
  obtain ⟨hsk, _, hb, base, hg, hall⟩ := h
  obtain ⟨f, hf, ⟨R, hR, a, b, hn⟩, hsym⟩ := hall (some ⟨1, by decide⟩) none
  obtain ⟨g, hgb, ⟨R', hR', a', b', hn'⟩, ⟨S, hS, hSn⟩⟩ := hall (some ⟨1, by decide⟩) (some ⟨0, by decide⟩)
  have hd : 2 * ((⟨1, by decide⟩ : Fin 2).val + 1) = 4 := rfl
  have hi : orderO (s := 2) ⟨0, by decide⟩ = 3 := rfl
  rw [hi] at hS; simp only [hd] at hR hR'
  have bf : DetectionOrders.LowerBound.Balanced f := fun a => by simpa using hf a
  have bg : DetectionOrders.LowerBound.Balanced g := fun a => by simpa using hgb a
  have ha : DetectionOrders.LowerBound.Admissible V 2 := by
    refine ⟨by omega, ?_, hsk, hb⟩
    have h := card_filter_add_card_filter_not (s := univ) (fun i => f i = true)
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h
    rw [bf, bf] at h
    exact ⟨q / 2, h.symm⟩
  have hB : DetectionOrders.LowerBound.H V 2 = 4 * base := hg
  have hnz : (X - 1 : ℤ[X]) ^ 4 ≠ 0 := pow_ne_zero _ (by rw [← Polynomial.C_1]; exact X_sub_C_ne_zero _)
  have he : DetectionOrders.LowerBound.EvenProfile V 2 base f := by
    have hs' : DetectionOrders.LowerBound.C V 2 f true false = DetectionOrders.LowerBound.C V 2 f false true := hsym.symm
    have key : ∀ a b, 2 * (DetectionOrders.LowerBound.C V 2 f a b - base) = (X - 1) ^ 4 * R a b := by
      intro a b
      have h1 : DetectionOrders.LowerBound.C V 2 f a b + DetectionOrders.LowerBound.C V 2 f b a - 2 * base = _ := hR a b
      rw [← h1]; cases a <;> cases b <;> (try rw [hs']) <;> ring
    refine ⟨bf, hs', fun a b => DetectionOrders.Bridge.half_dvd ⟨_, key a b⟩, a, b, fun h0 => hn ?_⟩
    have := key a b
    rw [h0, sub_self, mul_zero] at this
    rw [(mul_eq_zero.mp this.symm).resolve_left hnz, eval_zero]
  have key : ∀ a, 2 * (DetectionOrders.LowerBound.C V 2 g a a - base) = (X - 1) ^ 4 * R' a a := by
    intro a
    have h1 : DetectionOrders.LowerBound.C V 2 g a a + DetectionOrders.LowerBound.C V 2 g a a - 2 * base = _ := hR' a a
    rw [← h1]; ring
  have hsum : DetectionOrders.LowerBound.C V 2 g false false + DetectionOrders.LowerBound.C V 2 g false true +
      DetectionOrders.LowerBound.C V 2 g true false + DetectionOrders.LowerBound.C V 2 g true true = 4 * base := by
    rw [← hB]
    simp only [DetectionOrders.LowerBound.C, DetectionOrders.LowerBound.H, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    cases g i <;> cases g j <;> simp
  have hdiff : DetectionOrders.LowerBound.C V 2 g true false - DetectionOrders.LowerBound.C V 2 g false true = (X - 1) ^ 3 * (-S) := by
    have h1 : DetectionOrders.LowerBound.C V 2 g false true - DetectionOrders.LowerBound.C V 2 g true false = _ := hS
    rw [mul_neg, ← h1]; ring
  have ho : DetectionOrders.LowerBound.OddProfile V 2 base g := by
    refine ⟨bg, ?_, fun a => DetectionOrders.Bridge.half_dvd ⟨_, key a⟩, ?_⟩
    · intro h0
      rw [h0, sub_self] at hdiff
      have h3 := (mul_eq_zero.mp hdiff.symm).resolve_left
        (pow_ne_zero _ (by rw [← Polynomial.C_1]; exact X_sub_C_ne_zero _))
      exact hSn (by rw [neg_eq_zero.mp h3, eval_zero])
    · by_contra! h0
      apply hn'
      have h1 : DetectionOrders.LowerBound.C V 2 g a' b' + DetectionOrders.LowerBound.C V 2 g b' a' - 2 * base = (X - 1) ^ 4 * R' a' b' := hR' a' b'
      have h2 : DetectionOrders.LowerBound.C V 2 g a' b' + DetectionOrders.LowerBound.C V 2 g b' a' - 2 * base = 0 := by
        have t := h0 true; have u := h0 false
        rw [t, u] at hsum
        cases a' <;> cases b' <;> (try rw [t]) <;> (try rw [u]) <;> first | ring1 | linear_combination hsum
      rw [h2] at h1
      rw [(mul_eq_zero.mp h1.symm).resolve_left hnz, eval_zero]
  simpa using DetectionOrders.LowerBound.strict_lower_bound ha hB he ho

theorem ten_le_q_s_two : 10 ≤ q_s 2 := by
  have hfeas : 10 ∈ feasible 2 :=
    ⟨A, inferInstance, W, Fintype.card_fin _, topEq_imp_simultaneous (by decide) (allEq_imp_topEq (by decide) simultaneous10_all_eq)⟩
  have hm : q_s 2 ∈ feasible 2 := Nat.sInf_mem ⟨10, hfeas⟩
  obtain ⟨B', inst, V, hc, hV⟩ := hm
  rw [← hc]
  exact ten_le_of_simultaneous (DetectionOrders.Bridge.transport (Fintype.equivFin B').symm hV)

theorem exact_two_poly : q_s 2 = 10 := by
  have hfeas : 10 ∈ feasible 2 := ⟨A, inferInstance, W, Fintype.card_fin _, topEq_imp_simultaneous (by decide) (allEq_imp_topEq (by decide) simultaneous10_all_eq)⟩
  exact Nat.le_antisymm (Nat.sInf_le hfeas) ten_le_q_s_two


theorem exact_two_eq : q_s_eq 2 (by decide) = 10 := by
  have hle : q_s 2 ≤ q_s_eq 2 (by decide) :=
    q_s_le_q_s_eq (by decide) ⟨10, ⟨A, inferInstance, W, Fintype.card_fin _, allEq_imp_topEq (by decide) simultaneous10_all_eq⟩⟩
  rw [exact_two_poly] at hle
  exact Nat.le_antisymm q_s_eq_two_le_10 hle

theorem exact_two_all_eq : q_s_all_eq 2 = 10 := by
  have hle : q_s_eq 2 (by decide) ≤ q_s_all_eq 2 :=
    q_s_eq_le_q_s_all_eq (by decide) ⟨10, ⟨A, inferInstance, W, Fintype.card_fin _, simultaneous10_all_eq⟩⟩
  rw [exact_two_eq] at hle
  exact Nat.le_antisymm q_s_all_eq_two_le_10 hle

#print axioms exact_two_poly
#print axioms exact_two_eq
#print axioms exact_two_all_eq
end DetectionOrders.TenEqualDiag
