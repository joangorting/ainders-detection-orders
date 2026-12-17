import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Simultaneous binary profiles

Sections 1 and 3 of the paper. Bits are exponents of -1, so that false
represents the positive sign. The indices of the rows and columns start at zero.
-/

namespace DetectionOrders.CharacterFamily

open Finset

abbrev G (s : ℕ) := Fin s → Bool
abbrev Alpha (s : ℕ) := Bool × Bool × G s

theorem card_alpha (s : ℕ) : Fintype.card (Alpha s) = 4 * 2 ^ s := by
  simp [Alpha, G, ← mul_assoc]

variable {s : ℕ}

/-- The two option types index all s(s+1) choices of orders, including infinity. -/
theorem card_profiles (hs : 2 ≤ s) :
    Fintype.card (Option (Fin s) × Option (Fin (s - 1))) = s * (s + 1) := by
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
    Fintype.card_fin, Nat.sub_add_cancel (by omega), mul_comm]

def addBits (u v : G s) : G s := fun j => u j ^^ v j

private theorem add_cancel (u v : G s) : addBits (addBits u v) v = u := by
  funext j
  simp [addBits]

private theorem add_comm_bits (u v : G s) : addBits u v = addBits v u := by
  funext j
  exact Bool.xor_comm _ _

private def translate (v : G s) : Equiv.Perm (G s) :=
  Function.Involutive.toPerm (fun u => addBits u v) (fun u => add_cancel u v)

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

def parity (A : Finset (Fin s)) (u : G s) : Bool := A.fold Bool.xor false u

/-- Support of the i-th matrix row. -/
def row (i : Fin s) : Finset (Fin s) :=
  if h : i.val + 1 < s then insert ⟨i.val + 1, h⟩ (Iio i)
  else {⟨0, Nat.zero_lt_of_lt i.isLt⟩}

def M (s : ℕ) (i j : Fin s) : Bool := decide (j ∈ row i)

theorem M_entries (i j : Fin s) : M s i j = true ↔
    if i.val < s - 1 then j.val < i.val ∨ j.val = i.val + 1 else j.val = 0 := by
  unfold M row
  split <;> simp only [decide_eq_true_eq, mem_insert, mem_Iio, mem_singleton, Fin.ext_iff,
    Fin.lt_def] <;> split <;> omega

theorem M_diag (hs : 2 ≤ s) (i : Fin s) : M s i i = false := by
  have h : i ∉ row i := by
    unfold row
    split <;> simp [Fin.ext_iff]
    omega
  simp [M, h]

theorem row_card (i : Fin s) : (row i).card =
    if i.val < s - 1 then i.val + 1 else 1 := by
  unfold row
  split
  · rw [card_insert_of_notMem, Fin.card_Iio, ite_eq_left (by omega)]
    simp [Fin.lt_def]
  · rw [card_singleton, ite_eq_right (by omega)]

theorem M_support (i : Fin s) : (univ.filter fun j => M s i j = true) = row i := by
  ext j
  simp [M]

theorem M_weight (i : Fin s) : #{j | M s i j = true} =
    if i.val < s - 1 then i.val + 1 else 1 := by
  rw [M_support, row_card]

theorem rows_two : row (0 : Fin 2) = {1} ∧ row (1 : Fin 2) = {0} := by decide

theorem rows_three : row (0 : Fin 3) = {1} ∧ row (1 : Fin 3) = {0, 2} ∧
    row (2 : Fin 3) = {0} := by decide

def matVec (w : G s) : G s := fun i => parity (row i) w

theorem matVec_eq_M (w : G s) (i : Fin s) :
    matVec w i = parity {j | M s i j = true} w := by
  rw [M_support]
  rfl

/-- The first coordinate of the change of variables, with arguments in order. -/
def mix (u v : G s) : G s := addBits u (matVec (addBits u v))

def transform (p : G s × G s) : G s × G s := (mix p.1 p.2, mix p.2 p.1)

theorem mix_add (u v : G s) : addBits (mix u v) (mix v u) = addBits u v := by
  unfold mix
  rw [add_comm_bits v u]
  funext j
  change ((u j ^^ matVec (addBits u v) j) ^^ (v j ^^ matVec (addBits u v) j)) = _
  generalize matVec (addBits u v) j = b
  simp only [addBits]
  cases u j <;> cases v j <;> cases b <;> rfl

theorem mix_mix (u v : G s) : mix (mix u v) (mix v u) = u := by
  rw [mix, mix_add]
  exact add_cancel _ _

theorem transform_involutive : Function.Involutive (transform (s := s)) := by
  rintro ⟨u, v⟩
  exact Prod.ext (mix_mix u v) (mix_mix v u)

def weight (u : G s) : ℤ := ∑ j, if u j then (1 : ℤ) else 0

/-- |V| - |U| in the primitive coordinates recovered by the involution. -/
def W0 (s : ℕ) (u v : G s) : ℤ := weight (mix v u) - weight (mix u v)

def h (s : ℕ) : G s := fun j => decide (j.val = 0)

def allOnes (s : ℕ) : G s := fun _ => true

/-- Translation of the first letter. Swap both types and both bits for the second. -/
def shift (s : ℕ) (T S b c : Bool) : G s :=
  if T then (if S && (b || c) then allOnes s else fun _ => false)
  else (if !S && c then h s else fun _ => false)

def W (s : ℕ) (x y : Alpha s) : ℤ :=
  W0 s (addBits x.2.2 (shift s x.1 y.1 x.2.1 y.2.1))
       (addBits y.2.2 (shift s y.1 x.1 y.2.1 x.2.1))

theorem W0_skew (u v : G s) : W0 s u v = -W0 s v u := by
  simp only [W0, neg_sub]

theorem W_skew (x y : Alpha s) : W s x y = -W s y x := W0_skew _ _

private theorem weight_bounds (u : G s) : 0 ≤ weight u ∧ weight u ≤ s := by
  constructor
  · exact sum_nonneg fun j _ => by split <;> simp
  · unfold weight
    have hle := sum_le_card_nsmul univ (fun j => if u j then (1 : ℤ) else 0)
      1 (fun _ _ => by split <;> simp)
    simpa using hle

theorem W0_bound (u v : G s) : |W0 s u v| ≤ s := by
  have := weight_bounds (mix u v)
  have := weight_bounds (mix v u)
  rw [W0, abs_le]
  omega

theorem W_bound (x y : Alpha s) : |W s x y| ≤ s := W0_bound _ _

noncomputable section

def bsign (b : Bool) : ℝ := if b then -1 else 1

private theorem sign_xor (b c : Bool) : bsign (b ^^ c) = bsign b * bsign c := by
  cases b <;> cases c <;> simp [bsign]

def chi (A : Finset (Fin s)) (u : G s) : ℝ := ∏ j ∈ A, bsign (u j)

private theorem sign_parity (A : Finset (Fin s)) (u : G s) :
    bsign (parity A u) = chi A u := by
  unfold parity chi
  induction A using Finset.induction_on with
  | empty => simp [bsign]
  | @insert j A hj ih => rw [fold_insert hj, sign_xor, ih, prod_insert hj]

private theorem chi_add (A : Finset (Fin s)) (u v : G s) :
    chi A (addBits u v) = chi A u * chi A v := by
  simp only [chi, addBits, sign_xor, prod_mul_distrib]

private theorem chi_mul (A : Finset (Fin s)) (u v : G s) :
    chi A (mix u v) * chi A (mix v u) = chi A u * chi A v := by
  rw [← chi_add, mix_add, chi_add]

/-! ## Product weights on the primitive coordinates -/

private def mass (s : ℕ) (t : ℝ) := (1 + Real.exp t) ^ s

private def wt (t : ℝ) (u : G s) := Real.exp (t * weight u)

private theorem tanh_half (t : ℝ) :
    Real.tanh (t / 2) = (Real.exp t - 1) / (Real.exp t + 1) := by
  rw [Real.tanh_eq]
  have h₁ : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
    rw [← Real.exp_add, add_halves]
  have h₂ : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← mul_div_mul_right _ _ (Real.exp_pos (t / 2)).ne', sub_mul, add_mul, h₁, h₂]

private theorem bit_moment (t : ℝ) (p : Prop) [Decidable p] :
    (∑ b : Bool, Real.exp (t * (if b then (1 : ℝ) else 0)) * (if p then bsign b else 1)) =
    (1 + Real.exp t) * (if p then -Real.tanh (t / 2) else 1) := by
  by_cases hp : p
  · simp [hp, bsign, tanh_half]
    field_simp
    ring
  · simp [hp, add_comm]

/-- Factor the sum over bit vectors into one two-point sum per coordinate.
Only coordinates of the character contribute a power of the mean sign. -/
private theorem char_sum (t : ℝ) (A : Finset (Fin s)) :
    (∑ u : G s, wt t u * chi A u) = mass s t * (-Real.tanh (t / 2)) ^ A.card := by
  let f (i : Fin s) (b : Bool) :=
    Real.exp (t * (if b then (1 : ℝ) else 0)) * (if i ∈ A then bsign b else 1)
  calc
    _ = ∑ u : G s, ∏ i, f i (u i) := by
      apply sum_congr rfl
      intro u _
      simp only [f, prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← prod_filter,
        filter_mem_eq_inter, univ_inter, wt, weight, chi, Int.cast_sum, Int.cast_ite,
        Int.cast_one, Int.cast_zero]
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum f).symm
    _ = _ := by
      simp only [f, bit_moment, prod_mul_distrib, ← prod_filter, filter_mem_eq_inter,
        univ_inter, prod_const, card_univ, Fintype.card_fin, mass]

private theorem chi_zero (A : Finset (Fin s)) (ha : A.Nonempty) :
    ∑ u : G s, chi A u = 0 := by
  simpa [wt, zero_pow (card_pos.mpr ha).ne'] using char_sum 0 A

/-- The diagonal condition makes the extra primitive sign disjoint from the row. -/
private theorem mix_sign (hs : 2 ≤ s) (j : Fin s) (u v : G s) :
    bsign (mix u v j) = chi (insert j (row j)) u * chi (row j) v := by
  have hj : j ∉ row j := by simpa [M] using M_diag hs j
  change bsign (u j ^^ parity (row j) (addBits u v)) = _
  rw [sign_xor, sign_parity, chi_add, ← mul_assoc]
  simp only [chi, prod_insert hj]

private theorem twice_weight (u : G s) :
    2 * (weight u : ℝ) = s - ∑ j, bsign (u j) := by
  have hb (b : Bool) : 2 * (if b then (1 : ℝ) else 0) = 1 - bsign b := by
    cases b <;> norm_num [bsign]
  simp only [weight, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sum, hb,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem W0_row_sum (hs : 2 ≤ s) (u : G s) : ∑ v, W0 s u v = 0 := by
  have hn (j : Fin s) : (row j).Nonempty := by
    rw [← card_pos, row_card]
    split <;> omega
  have hzero : 2 * ((∑ v, W0 s u v : ℤ) : ℝ) = 0 := by
    simp only [Int.cast_sum, W0, Int.cast_sub, mul_sum, mul_sub, twice_weight,
      sub_sub_sub_cancel_left, sum_sub_distrib]
    rw [sum_comm, sum_comm (f := fun v j => bsign (mix v u j))]
    simp only [mix_sign hs, ← mul_sum, ← sum_mul, chi_zero _ (hn _),
      chi_zero _ (insert_nonempty _ _), mul_zero, zero_mul, sum_const_zero, sub_zero]
  exact_mod_cast (mul_eq_zero.mp hzero).resolve_left (by norm_num)

theorem W_row_sum (hs : 2 ≤ s) (x : Alpha s) : ∑ y, W s x y = 0 := by
  simp only [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro S _
  apply sum_eq_zero
  intro c _
  let u := addBits x.2.2 (shift s x.1 S x.2.1 c)
  let d := shift s S x.1 c x.2.1
  exact (Equiv.sum_comp (translate d) (W0 s u)).trans (W0_row_sum hs u)

/-! ## Selectors and their bit averages -/

/-- The odd profile uses a non-final row. -/
def coord (i : Fin (s - 1)) : Fin s := ⟨i.val, by omega⟩

private theorem coord_card (i : Fin (s - 1)) :
    (row (coord i)).card = i.val + 1 := by
  simp [row_card, coord, i.isLt]

/-- The extra phase is the parity of i + 1 ones. -/
def phase (i : Fin (s - 1)) : Bool := parity (Iic (coord i)) (allOnes s)

private theorem phase_sign (i : Fin (s - 1)) : bsign (phase i) = (-1 : ℝ) ^ (i.val + 1) := by
  rw [phase, sign_parity]
  simp [chi, allOnes, bsign, Fin.card_Iic, coord]

variable (e : Option (Fin s)) (o : Option (Fin (s - 1)))

def label (T : Bool) (u : G s) : Bool :=
  if T then
    match o with
    | none => false
    | some i => phase i ^^ u (coord i)
  else
    match e with
    | none => false
    | some d => parity (Iic d) u

/-- The copy bit supplies the leading factor (-1)^b on both types.
The even index d selects order 2(d+1), the odd index i selects 2(i+1)+1,
and a missing index selects the copy bit alone (infinite order). -/
def sel (s : ℕ) (e : Option (Fin s)) (o : Option (Fin (s - 1))) (x : Alpha s) : Bool :=
  x.2.1 ^^ label e o x.1 x.2.2

theorem sel_even_sign (d : Fin s) (r : Bool) (u : G s) :
    bsign (sel s (some d) o (false, r, u)) = bsign r * chi (Iic d) u := by
  change bsign (r ^^ parity (Iic d) u) = _
  rw [sign_xor, sign_parity]

theorem sel_odd_sign (i : Fin (s - 1)) (r : Bool) (u : G s) :
    bsign (sel s e (some i) (true, r, u)) =
      bsign r * (-1 : ℝ) ^ (i.val + 1) * bsign (u (coord i)) := by
  change bsign (r ^^ (phase i ^^ u (coord i))) = _
  rw [sign_xor, sign_xor, phase_sign, mul_assoc]

private theorem sel_card (a : Bool) :
    #{x : Alpha s | sel s e o x = a} = 2 * 2 ^ s := by
  have one (v : Bool) : (∑ b : Bool, if (b ^^ v) = a then 1 else 0 : ℕ) = 1 := by
    cases v <;> cases a <;> decide
  have half (T : Bool) :
      (∑ b : Bool, ∑ u : G s, if sel s e o (T,b,u) = a then 1 else 0 : ℕ) = 2 ^ s := by
    rw [sum_comm]
    calc
      _ = ∑ _ : G s, (1 : ℕ) := sum_congr rfl fun u _ => one (label e o T u)
      _ = _ := by simp [G]
  rw [card_filter]
  simp only [Fintype.sum_prod_type, half]
  rw [Fintype.sum_bool, two_mul]

theorem sel_balanced :
    #{x : Alpha s | sel s e o x = true} = 2 * 2 ^ s ∧
    #{x : Alpha s | sel s e o x = false} = 2 * 2 ^ s :=
  ⟨sel_card e o true, sel_card e o false⟩

def evenTerm (a b : Bool) (x : ℝ) : ℝ :=
  match e with
  | none => 0
  | some d => (-1 : ℝ) ^ (d.val + 1) * bsign a * bsign b * x ^ (2 * (d.val + 1))

def oddTerm (a b : Bool) (x : ℝ) : ℝ :=
  match o with
  | none => 0
  | some i => (bsign a - bsign b) * x ^ (2 * (i.val + 1) + 1)

private def evenPair (u v : G s) : ℝ :=
  match e with
  | none => 0
  | some d => chi (Iic d) u * chi (Iic d) v

private def oddLabel (u : G s) : ℝ :=
  match o with
  | none => 0
  | some i => (-1 : ℝ) ^ (i.val + 1) * bsign (u (coord i))

private theorem chi_h (d : Fin s) : chi (Iic d) (h s) = -1 := by
  let k : Fin s := ⟨0, Nat.zero_lt_of_lt d.isLt⟩
  have hk : k ∈ Iic d := mem_Iic.mpr (Nat.zero_le _)
  unfold chi
  rw [prod_eq_single_of_mem k hk]
  · simp [h, k, bsign]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun he => hj (Fin.ext he)
    simp [h, hj0, bsign]

private def cell (a b x y : Bool) : ℝ := if x = a ∧ y = b then 1 else 0

/-- Fourier inversion for the indicator of one ordered cell. -/
private theorem cell_eq (a b x y : Bool) :
    cell a b x y = (1 + bsign a * bsign x) * (1 + bsign b * bsign y) / 4 := by
  cases a <;> cases b <;> cases x <;> cases y <;> norm_num [cell, bsign]

private def block (a b T S : Bool) (u v : G s) : ℝ :=
  ∑ r : Bool, ∑ t : Bool,
    cell a b (sel s e o (T, r, addBits u (shift s T S r t)))
             (sel s e o (S, t, addBits v (shift s S T t r)))

private theorem cross_block (a b T S : Bool) (hne : T ≠ S) (u v : G s) :
    block e o a b T S u v = 1 := by
  have hz (T S : Bool) (hTS : T ≠ S) (r t : Bool) :
      shift s T S r t = fun _ => false := by
    cases T <;> cases S <;> first | contradiction | rfl
  simp only [block, hz T S hne, hz S T (Ne.symm hne), Fintype.sum_bool, cell_eq,
    sel, sign_xor, show bsign true = -1 from rfl, show bsign false = 1 from rfl]
  ring

private theorem even_block (a b : Bool) (u v : G s) :
    block e o a b false false u v = 1 + bsign a * bsign b * evenPair e u v := by
  have hc (A : Finset (Fin s)) : chi A (fun _ => false) = 1 := by simp [chi, bsign]
  cases e <;>
    simp only [block, Fintype.sum_bool, cell_eq, sel, label, shift, evenPair,
      Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, sign_xor, sign_parity,
      chi_add, chi_h, hc, show bsign true = -1 from rfl, show bsign false = 1 from rfl] <;>
    ring

private theorem odd_block (a b : Bool) (u v : G s) :
    block e o a b true true u v =
      1 + (bsign a * oddLabel o u + bsign b * oddLabel o v) / 2 := by
  cases o <;>
    simp only [block, Fintype.sum_bool, cell_eq, sel, label, shift, oddLabel,
      Bool.true_and, Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      addBits, allOnes, sign_xor, phase_sign, show bsign true = -1 from rfl,
      show bsign false = 1 from rfl] <;>
    ring

private theorem blocks (a b : Bool) (u v : G s) :
    (∑ T, ∑ S, block e o a b T S u v) =
    4 + bsign a * bsign b * evenPair e u v +
      (bsign a * oddLabel o u + bsign b * oddLabel o v) / 2 := by
  simp only [Fintype.sum_bool, even_block, odd_block,
    cross_block e o a b true false (by decide), cross_block e o a b false true (by decide)]
  ring

/-! ## Exact tilted moments on the basic square -/

private def basic (s : ℕ) (θ : ℝ) (F : G s → G s → ℝ) :=
  ∑ u, ∑ v, Real.exp (θ * W0 s u v) * F u v

private def Z (s : ℕ) (θ : ℝ) := mass s (-θ) * mass s θ

private theorem basic_add (θ : ℝ) (F H : G s → G s → ℝ) :
    basic s θ (fun u v => F u v + H u v) = basic s θ F + basic s θ H := by
  simp only [basic, mul_add, sum_add_distrib]

private theorem basic_scale (θ c : ℝ) (F : G s → G s → ℝ) :
    basic s θ (fun u v => c * F u v) = c * basic s θ F := by
  simp only [basic, mul_sum, mul_left_comm c]

/-- After applying the involution, the two primitive vectors have product weights
with opposite parameters. Their mean signs are tanh(θ/2) and -tanh(θ/2). -/
private theorem basic_char (θ : ℝ) (F : G s → G s → ℝ) (A B : Finset (Fin s))
    (hf : ∀ u v, F (mix u v) (mix v u) = chi A u * chi B v) :
    basic s θ F =
      Z s θ * Real.tanh (θ / 2) ^ A.card * (-Real.tanh (θ / 2)) ^ B.card := by
  let g (p : G s × G s) := Real.exp (θ * W0 s p.1 p.2) * F p.1 p.2
  let τ := Function.Involutive.toPerm _ (transform_involutive (s := s))
  calc
    _ = ∑ p, g p := (Fintype.sum_prod_type g).symm
    _ = ∑ p, g (τ p) := (Equiv.sum_comp τ g).symm
    _ = (∑ u, wt (-θ) u * chi A u) * ∑ v, wt θ v * chi B v := by
      rw [Fintype.sum_prod_type, sum_mul_sum]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      change Real.exp (θ * W0 s (mix u v) (mix v u)) * F (mix u v) (mix v u) = _
      rw [hf, W0, mix_mix, mix_mix, Int.cast_sub, mul_sub, sub_eq_neg_add,
        ← neg_mul, Real.exp_add]
      unfold wt
      ring
    _ = _ := by
      rw [char_sum, char_sum, neg_div, Real.tanh_neg, neg_neg, Z]
      ring

private theorem basic_const (θ c : ℝ) : basic s θ (fun _ _ => c) = c * Z s θ := by
  have one : basic s θ (fun _ _ => 1) = Z s θ := by
    rw [basic_char θ (fun _ _ : G s => 1) ∅ ∅ (by simp [chi])]
    simp
  rw [← one, ← basic_scale]
  simp only [mul_one]

private theorem basic_even (θ : ℝ) (a b : Bool) :
    bsign a * bsign b * basic s θ (evenPair e) =
      Z s θ * evenTerm e a b (Real.tanh (θ / 2)) := by
  cases e with
  | none => simp [evenPair, evenTerm, basic]
  | some d =>
    have hf (u v : G s) : evenPair (some d) (mix u v) (mix v u) =
        chi (Iic d) u * chi (Iic d) v := chi_mul _ _ _
    rw [basic_char θ _ _ _ hf, Fin.card_Iic, evenTerm,
      neg_eq_neg_one_mul (Real.tanh (θ / 2)), mul_pow, two_mul (d.val + 1),
      pow_add _ (d.val + 1) (d.val + 1)]
    ring

private theorem odd_powers (n : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ n * (-x) ^ n = x ^ n := by
  rw [← mul_pow, neg_one_mul, neg_neg]

private theorem basic_odd (hs : 2 ≤ s) (θ : ℝ) (a b : Bool) :
    bsign a * basic s θ (fun u _ => oddLabel o u) +
    bsign b * basic s θ (fun _ v => oddLabel o v) =
      Z s θ * oddTerm o a b (Real.tanh (θ / 2)) := by
  cases o with
  | none => simp [oddLabel, oddTerm, basic]
  | some i =>
    let j := coord i
    have hj : j ∉ row j := by simpa [M] using M_diag hs j
    have hl := basic_char θ (fun u _ => bsign (u j)) (insert j (row j)) (row j)
      (fun u v => mix_sign hs j u v)
    have hr := basic_char θ (fun _ v => bsign (v j)) (row j) (insert j (row j))
      (fun u v => (mix_sign hs j v u).trans (mul_comm _ _))
    let x := Real.tanh (θ / 2)
    let n := i.val + 1
    have hcard : (row j).card = n := coord_card i
    rw [card_insert_of_notMem hj, hcard, pow_succ _ n] at hl hr
    change bsign a * basic s θ (fun u _ => (-1) ^ n * bsign (u j)) +
      bsign b * basic s θ (fun _ v => (-1) ^ n * bsign (v j)) =
      Z s θ * ((bsign a - bsign b) * x ^ (2 * n + 1))
    rw [basic_scale, basic_scale, hl, hr, pow_succ x (2 * n), two_mul, pow_add]
    calc
      _ = Z s θ * (bsign a - bsign b) * x * x ^ n * ((-1 : ℝ) ^ n * (-x) ^ n) := by
        dsimp only [x]
        ring
      _ = _ := by rw [odd_powers]; ring

/-! ## Reassembling the sixteen blocks -/

/-- Unshift the two group coordinates and put them before the four copy bits. -/
private def groupBlocks (s : ℕ) :
    ((G s × G s) × Bool × Bool × Bool × Bool) ≃ (Alpha s × Alpha s) where
  toFun
    | ((u, v), T, S, r, t) =>
      ((T, r, addBits u (shift s T S r t)), (S, t, addBits v (shift s S T t r)))
  invFun
    | ((T, r, u), (S, t, v)) =>
      ((addBits u (shift s T S r t), addBits v (shift s S T t r)), T, S, r, t)
  left_inv := by
    rintro ⟨⟨u,v⟩,T,S,r,t⟩
    simp only [add_cancel]
  right_inv := by
    rintro ⟨⟨T,r,u⟩,S,t,v⟩
    simp only [add_cancel]

private theorem regroup (θ : ℝ) (F : Alpha s → Alpha s → ℝ) :
    (∑ x, ∑ y, Real.exp (θ * W s x y) * F x y) =
      basic s θ (fun u v => ∑ T, ∑ S, ∑ r, ∑ t,
        F (T, r, addBits u (shift s T S r t)) (S, t, addBits v (shift s S T t r))) := by
  let g (p : Alpha s × Alpha s) := Real.exp (θ * W s p.1 p.2) * F p.1 p.2
  calc
    _ = ∑ p, g p := (Fintype.sum_prod_type g).symm
    _ = ∑ p, g (groupBlocks s p) := (Equiv.sum_comp (groupBlocks s) g).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, g, groupBlocks, Equiv.coe_fn_mk, W, add_cancel,
        basic, mul_sum]

private theorem normalizer (s : ℕ) (θ : ℝ) :
    (∑ x, ∑ y, Real.exp (θ * W s x y)) = 16 * Z s θ := by
  have hr := regroup θ (fun _ _ : Alpha s => (1 : ℝ))
  simp only [mul_one, Fintype.sum_bool] at hr
  rw [hr, basic_const]
  ring

private theorem numerator (hs : 2 ≤ s) (θ : ℝ) (a b : Bool) :
    (∑ x, ∑ y, if sel s e o x = a ∧ sel s e o y = b then Real.exp (θ * W s x y) else 0) =
    Z s θ * (4 + evenTerm e a b (Real.tanh (θ / 2)) +
      oddTerm o a b (Real.tanh (θ / 2)) / 2) := by
  calc
    _ = ∑ x, ∑ y, Real.exp (θ * W s x y) * cell a b (sel s e o x) (sel s e o y) := by
      simp only [cell, mul_ite, mul_one, mul_zero]
    _ = basic s θ (fun u v => ∑ T, ∑ S, block e o a b T S u v) :=
      regroup θ (fun x y => cell a b (sel s e o x) (sel s e o y))
    _ = _ := by
      conv_lhs => simp only [blocks, div_eq_inv_mul]
      rw [basic_add, basic_add, basic_const, basic_scale, basic_even, basic_scale,
        basic_add, basic_scale, basic_scale, basic_odd o hs]
      ring

/-- Law of an ordered pair after applying the same binary selector to each letter. -/
def Q {ι : Type} [Fintype ι] (w : ι → ι → ℤ) (f : ι → Bool) (θ : ℝ) (a b : Bool) : ℝ :=
  (∑ x, ∑ y, if f x = a ∧ f y = b then Real.exp (θ * w x y) else 0) /
    (∑ x, ∑ y, Real.exp (θ * w x y))

/-- The simultaneous law, including either or both orders equal to infinity. -/
theorem tilted_law_exact (hs : 2 ≤ s) (θ : ℝ) (a b : Bool) :
    Q (W s) (sel s e o) θ a b =
    (1 / 4 : ℝ) * (1 + (1 / 4) * evenTerm e a b (Real.tanh (θ / 2)) +
      (1 / 8) * oddTerm o a b (Real.tanh (θ / 2))) := by
  have hz : 0 < Z s θ := by unfold Z mass; positivity
  rw [Q, numerator e o hs, normalizer]
  field_simp
  ring

/-! ## The four-cycle (s = 1) -/

def cycle (i j : Fin 4) : ℤ :=
  if (i.val + 1) % 4 = j.val then 1 else if (j.val + 1) % 4 = i.val then -1 else 0

def consecutive (i : Fin 4) : Bool := decide (2 ≤ i.val)
def alternating (i : Fin 4) : Bool := decide (i.val % 2 = 1)

private theorem cycle_mass (θ : ℝ) :
    (∑ i, ∑ j, Real.exp (θ * cycle i j)) = 4 * (2 + Real.exp θ + Real.exp (-θ)) := by
  norm_num [Fin.sum_univ_four, cycle]
  ring

private theorem consecutive_mass (θ : ℝ) (a b : Bool) :
    (∑ i, ∑ j, if consecutive i = a ∧ consecutive j = b then Real.exp (θ * cycle i j)
      else 0) = 2 + Real.exp θ + Real.exp (-θ) := by
  cases a <;> cases b <;> norm_num [Fin.sum_univ_four, consecutive, cycle] <;> ring

private theorem alternating_mass (θ : ℝ) (a b : Bool) :
    (∑ i, ∑ j, if alternating i = a ∧ alternating j = b then Real.exp (θ * cycle i j)
      else 0) = if a = b then 4 else 2 * (Real.exp θ + Real.exp (-θ)) := by
  cases a <;> cases b <;> norm_num [Fin.sum_univ_four, alternating, cycle] <;> ring

private theorem cycle_blind (θ : ℝ) (a b : Bool) :
    Q cycle consecutive θ a b = 1 / 4 := by
  rw [Q, cycle_mass, consecutive_mass]
  have hp : 0 < 2 + Real.exp θ + Real.exp (-θ) := by positivity
  field_simp

private theorem cycle_order_two (θ : ℝ) (a b : Bool) :
    Q cycle alternating θ a b = (1 - bsign a * bsign b * Real.tanh (θ / 2) ^ 2) / 4 := by
  rw [Q, cycle_mass, alternating_mass, tanh_half, Real.exp_neg]
  have hp := Real.exp_pos θ
  cases a <;> cases b <;> norm_num [bsign] <;> field_simp <;> ring

theorem s1_four_cycle :
    (∀ i j, cycle i j = -cycle j i) ∧
    (∀ i, ∑ j, cycle i j = 0) ∧
    (∀ i j, |cycle i j| ≤ 1) ∧
    (∀ a, #{i | consecutive i = a} = 2 ∧ #{i | alternating i = a} = 2) ∧
    (∀ θ a b, Q cycle consecutive θ a b = 1 / 4) ∧
    (∀ θ a b, Q cycle alternating θ a b =
      (1 - bsign a * bsign b * Real.tanh (θ / 2) ^ 2) / 4) := by
  exact ⟨by decide, by decide, by decide, by decide, cycle_blind, cycle_order_two⟩

/-! ## Shared binary channels -/

variable {q : ℕ}

private def contract (w : Fin q → Fin q → ℝ) (p r : Fin q → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * r j * w i j

private theorem contract_swap (w : Fin q → Fin q → ℝ) (hsk : ∀ i j, w i j = -w j i)
    (p r : Fin q → ℝ) : contract w p r = -contract w r p := by
  unfold contract
  rw [sum_comm]
  simp only [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [hsk i j, mul_neg, mul_comm (p i)]

/-- No bounds on p are needed. In particular this applies to every shared stochastic
binary channel, with complementary probabilities p and 1 - p. -/
theorem shared_channel_zero_score (w : Fin q → Fin q → ℝ) (hsk : ∀ i j, w i j = -w j i)
    (hrow : ∀ i, ∑ j, w i j = 0) (p : Fin q → ℝ) :
    (∑ i, ∑ j, p i * p j * w i j) = 0 ∧
    (∑ i, ∑ j, p i * (1 - p j) * w i j) = 0 ∧
    (∑ i, ∑ j, (1 - p i) * p j * w i j) = 0 ∧
    (∑ i, ∑ j, (1 - p i) * (1 - p j) * w i j) = 0 := by
  let r := fun i => 1 - p i
  have diag (f : Fin q → ℝ) : contract w f f = 0 :=
    neg_eq_self.mp (contract_swap w hsk f f).symm
  have mixZero : contract w p r = 0 := by
    calc
      _ = (∑ i, p i * ∑ j, w i j) - contract w p p := by
        simp only [contract, r, mul_sum, mul_sub, mul_one, sub_mul, sum_sub_distrib]
      _ = 0 := by simp [hrow, diag]
  have revZero : contract w r p = 0 := by rw [contract_swap w hsk, mixZero, neg_zero]
  exact ⟨diag p, mixZero, revZero, diag r⟩

end

#print axioms M_entries
#print axioms M_diag
#print axioms M_support
#print axioms M_weight
#print axioms rows_two
#print axioms rows_three
#print axioms matVec_eq_M
#print axioms transform_involutive
#print axioms card_alpha
#print axioms card_profiles
#print axioms W0_skew
#print axioms W0_bound
#print axioms W_skew
#print axioms W_bound
#print axioms W0_row_sum
#print axioms W_row_sum
#print axioms sel_even_sign
#print axioms sel_odd_sign
#print axioms sel_balanced
#print axioms tilted_law_exact
#print axioms s1_four_cycle
#print axioms shared_channel_zero_score

end DetectionOrders.CharacterFamily

