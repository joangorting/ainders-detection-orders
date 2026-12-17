import Rocket.BalancedBlind

/-! Finite Basu criterion, the first visible moment, and shared-map examples. -/

namespace Rocket.Basu
open Finset Real Filter Topology
noncomputable section
section General
variable {A B : Type} [Fintype A] {p w k : A → ℝ}

/-- The channel row k gives the conditional probability of an output given the input.
This is the joint expectation of its indicator times g(w). -/
def joint (p w k : A → ℝ) (g : ℝ → ℝ) := ∑ x, p x * k x * g (w x)

def conditional (p w k : A → ℝ) (g : ℝ → ℝ) := joint p w k g / avg p k

def point (v z : ℝ) : ℝ := if z = v then 1 else 0

def residual (p k : A → ℝ) (x : A) := k x - avg p k

/-- Output mass times the difference of the conditional and unconditional moments. -/
def delta (p w k : A → ℝ) (r : ℕ) := joint p w (residual p k) (· ^ r)

theorem normalizer_pos (hp : Prob p) (w : A → ℝ) (t : ℝ) : 0 < raw p w 1 t := by
  have h : ∃ x, 0 < p x := by
    by_contra! h
    linarith [hp.2, sum_nonpos (s := univ) (f := p) (fun x _ => h x)]
  obtain ⟨x, hx⟩ := h
  simp only [raw, Pi.one_apply, mul_one]
  exact sum_pos' (fun y _ => mul_nonneg (hp.1 y) (exp_pos _).le)
    ⟨x, mem_univ _, mul_pos hx (exp_pos _)⟩

theorem residual_joint (p w k : A → ℝ) (g : ℝ → ℝ) :
    joint p w (residual p k) g = joint p w k g - avg p k * joint p w 1 g := by
  unfold joint
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by simp only [residual, Pi.one_apply]; ring

theorem conditional_iff (hb : 0 < avg p k) (g : ℝ → ℝ) :
    conditional p w k g = joint p w 1 g ↔ joint p w (residual p k) g = 0 := by
  rw [conditional, div_eq_iff hb.ne', residual_joint, sub_eq_zero, mul_comm (avg p k)]

theorem delta_zero (hp : Prob p) (w k : A → ℝ) : delta p w k 0 = 0 := by
  rw [delta, residual_joint]
  simp [joint, avg, hp.2]

theorem delta_iff (hb : 0 < avg p k) (r : ℕ) :
    delta p w k r = 0 ↔ conditional p w k (· ^ r) = joint p w 1 (· ^ r) :=
  (conditional_iff hb _).symm

/-- Group repeated values before applying Vandermonde inversion. -/
theorem by_value (p w k : A → ℝ) (g : ℝ → ℝ) :
    joint p w k g = ∑ v ∈ univ.image w, joint p w k (point v) * g v := by
  unfold joint point
  rw [← sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem w) (fun x => p x * k x * g (w x))]
  apply sum_congr rfl
  intro v _
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem finite_inversion (p w k : A → ℝ) {f : ℝ → ℝ} (hf : Function.Injective f)
    (h : ∀ i : ℕ, i < (univ.image w).card → joint p w k (fun z => f z ^ i) = 0) :
    ∀ v ∈ Set.range w, joint p w k (point v) = 0 := by
  let s := univ.image w
  let e := s.equivFin.symm
  have he : Function.Injective (fun j => f (e j)) :=
    hf.comp (Subtype.val_injective.comp e.injective)
  have hz : (fun j => joint p w k (point (e j))) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero he
    intro i
    have H := h i i.isLt
    rw [by_value, sum_subtype s (fun _ => Iff.rfl)] at H
    exact (e.sum_comp (fun v => joint p w k (point v) * f v ^ (i : ℕ))).trans H
  rintro _ ⟨x, rfl⟩
  let v : s := ⟨w x, mem_image_of_mem w (mem_univ _)⟩
  simpa [e, v] using congrFun hz (s.equivFin v)

theorem tilt_ratio (hp : Prob p) (hb : 0 < avg p k) (t : ℝ) :
    tilt p w k t / avg p k = conditional p w k (fun z => exp (t*z)) / raw p w 1 t := by
  have hz := (normalizer_pos hp w t).ne'
  change raw p w k t / raw p w 1 t / avg p k = raw p w k t / avg p k / raw p w 1 t
  field_simp

theorem blind_iff_mgf (hp : Prob p) (hb : 0 < avg p k) :
    (∀ t, tilt p w k t = avg p k) ↔
      ∀ t, conditional p w k (fun z => exp (t*z)) = raw p w 1 t := by
  apply forall_congr'
  intro t
  rw [← div_eq_one_iff_eq hb.ne', tilt_ratio hp hb,
    div_eq_one_iff_eq (normalizer_pos hp w t).ne']

/-- Only the integer arguments 0,...,m-1 are needed in the forward direction. -/
theorem mgf_iff_law (hb : 0 < avg p k) :
    (∀ t, conditional p w k (fun z => exp (t*z)) = raw p w 1 t) ↔
      ∀ v ∈ Set.range w, conditional p w k (point v) = joint p w 1 (point v) := by
  change (∀ t, conditional p w k (fun z => exp (t*z)) =
    joint p w 1 (fun z => exp (t*z))) ↔ _
  simp only [conditional_iff hb]
  constructor
  · intro h
    apply finite_inversion _ _ _ exp_injective
    intro i _
    simpa only [exp_nat_mul] using h i
  · intro h t
    rw [by_value]
    apply sum_eq_zero
    intro v hv
    rw [h v (by simpa using hv), zero_mul]

theorem blind_iff_law (hp : Prob p) (hb : 0 < avg p k) :
    (∀ t, tilt p w k t = avg p k) ↔
      ∀ v ∈ Set.range w, conditional p w k (point v) = joint p w 1 (point v) :=
  (blind_iff_mgf hp hb).trans (mgf_iff_law hb)

/-- Independence for the whole channel, including rows of baseline mass zero.
Neither centering nor strict positivity is needed for this equivalence. -/
theorem basu_criterion [Fintype B] (hp : Prob p) (w : A → ℝ)
    {K : B → A → ℝ} (hk : ∀ x, Prob (fun b => K b x)) :
    (∀ t, observed p w K t = fun b => avg p (K b)) ↔
    ∀ b, ∀ v ∈ Set.range w, joint p w (K b) (point v) =
      avg p (K b) * joint p w 1 (point v) := by
  simp only [funext_iff, observed]
  rw [forall_comm]
  apply forall_congr'
  intro b
  conv_rhs => enter [v, hv]; rw [← sub_eq_zero, ← residual_joint]
  by_cases hb : 0 < avg p (K b)
  · rw [blind_iff_law hp hb]
    simp only [conditional_iff hb]
  have hnn : ∀ x ∈ univ, 0 ≤ p x * K b x := fun x _ => mul_nonneg (hp.1 x) ((hk x).1 b)
  have hz : avg p (K b) = 0 := le_antisymm (not_lt.mp hb) (sum_nonneg hnn)
  have hx := (sum_eq_zero_iff_of_nonneg hnn).mp hz
  simp [tilt, raw, joint, residual, hz, fun x => hx x (mem_univ _)]

/-- At most m-1 positive moment orders are needed for a statistic with m values. -/
theorem blind_iff_moments (hp : Prob p) (hb : 0 < avg p k) :
    (∀ t, tilt p w k t = avg p k) ↔
    ∀ r : ℕ, r < (univ.image w).card → delta p w k r = 0 := by
  rw [blind_iff_law hp hb]
  simp only [conditional_iff hb]
  constructor
  · intro h r _
    rw [delta, by_value]
    exact sum_eq_zero fun v hv => by rw [h v (by simpa using hv), zero_mul]
  · exact finite_inversion _ _ _ Function.injective_id

theorem delta_one (p w k : A → ℝ) :
    delta p w k 1 = first p w k - avg p k * first p w 1 := by
  rw [delta, residual_joint]
  simp [joint, first, mul_right_comm]

theorem delta_two (p w k : A → ℝ) : delta p w k 2 = bend p w k := by
  rw [delta, residual_joint]
  simp [joint, bend, second, mul_right_comm]

theorem blind_implies_bend (hp : Prob p) (hc : first p w 1 = 0)
    (h : ∀ t, tilt p w k t = avg p k) : bend p w k = 0 := by
  have hd := (general_bend hp hc k).deriv
  rw [funext h] at hd
  simpa using hd.symm

theorem unit_blind_iff_bend (hp : Prob p) (hu : UnitMove w) (hc : first p w 1 = 0)
    (hk : first p w k = 0) : (∀ t, tilt p w k t = avg p k) ↔ bend p w k = 0 := by
  refine ⟨blind_implies_bend hp hc, fun h t => ?_⟩
  rw [profile hp.1 hp.2 hu hc hk, h, mul_zero, add_zero]

/-- With a vanishing conditional mean, a unit move either bends or is blind forever. -/
theorem three_fates (hp : Prob p) (hu : UnitMove w) (hc : first p w 1 = 0)
    (hb : 0 < avg p k) (hk : first p w k / avg p k = 0) :
    (∀ t, tilt p w k t = avg p k) ↔ second p w k / avg p k = second p w 1 := by
  rw [unit_blind_iff_bend hp hu hc ((div_eq_zero_iff.mp hk).resolve_right hb.ne'),
    bend, sub_eq_zero, div_eq_iff hb.ne', mul_comm (avg p k)]

open BalancedBlind

theorem law_0011 (y : Bits) (g : ℝ → ℝ) :
    let k := response (bit f_0011) y
    joint uniform move k g = avg uniform k * joint uniform move 1 g := by
  intro k
  have e : avg uniform k = 1 / 4 := by
    simp only [avg, uniform, ← mul_sum]
    have h := block_sum y (fun _ => 1)
    simp only [mul_one] at h
    unfold k
    rw [h]
    norm_num [Word, Fintype.card_fun]
  rw [e]
  simp only [joint, k, uniform, Pi.one_apply, mul_one, mul_assoc, ← mul_sum]
  rw [block_sum y g, total_sum g]
  norm_num [Word, Fintype.card_fun]
  ring

theorem unit_0011 : UnitMove move := by
  intro x
  unfold move
  generalize x 0 = i
  generalize x 1 = j
  fin_cases i <;> fin_cases j <;> norm_num [M]

theorem blind_0011 (y : Bits) :
    let k := response (bit f_0011) y
    ∀ t, tilt uniform move k t = avg uniform k := by
  intro k
  apply (unit_blind_iff_bend uniform_prob unit_0011
    (weighted_center (Equiv.swap 0 1) (fun _ => rfl) anti)
    (by rw [uniform_first, additive_blind]; simp)).mpr
  rw [← delta_two, delta, residual_joint, law_0011, sub_self]

theorem singleton_not_blind {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q]
    [DecidableEq Q] {p w : (I → Q) → ℝ} (hp : Prob p) (hpos : ∀ x, 0 < p x)
    (hw : w ≠ 0) (hc : first p w 1 = 0) (a : Q)
    (hk : first p w (response (singletonMap a) (fun _ => true)) = 0) :
    let k := response (singletonMap a) (fun _ : I => true)
    ¬ ∀ t, tilt p w k t = avg p k := by
  intro k h
  obtain ⟨hd, hn⟩ := singleton_bend hp hpos hw hc a hk
  exact hn.ne ((hd.unique (general_bend hp hc k)).trans (blind_implies_bend hp hc h))

/-! Taylor coefficients for arbitrary finite moves. -/

theorem iterated_raw (p w k : A → ℝ) (r : ℕ) :
    iteratedDeriv r (raw p w k) = raw p w (k * w ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih, pow_succ, ← mul_assoc]
    exact funext fun t => (tilted_slope _ _ _ t).deriv

theorem raw_limit (p w k : A → ℝ) (r : ℕ)
    (h : ∀ i < r, joint p w k (· ^ i) = 0) :
    Tendsto (fun t => raw p w k t / t ^ r) (𝓝[≠] 0)
      (𝓝 (joint p w k (· ^ r) / r.factorial)) := by
  have hd : ContDiff ℝ r (raw p w k) := by unfold raw; fun_prop
  have ht := (taylor_isLittleO_univ (x₀ := 0) hd).tendsto_div_nhds_zero
  have he (i : ℕ) : iteratedDerivWithin i (raw p w k) Set.univ 0 = joint p w k (· ^ i) := by
    rw [iteratedDerivWithin_univ, iterated_raw]
    simp [raw, joint, mul_assoc]
  have htay (t : ℝ) : taylorWithinEval (raw p w k) r Set.univ 0 t =
      t ^ r * (joint p w k (· ^ r) / r.factorial) := by
    rw [taylor_within_apply, sum_range_succ, sum_eq_zero]
    · rw [he, smul_eq_mul, sub_zero, zero_add]
      ring
    · intro i hi
      rw [he, h i (mem_range.mp hi), smul_zero]
  have H := (ht.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).add_const
    (joint p w k (· ^ r) / r.factorial)
  rw [zero_add] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht0
  have ht' : t ≠ 0 := ht0
  simp only [htay, sub_zero, sub_div, mul_div_cancel_left₀ _ (pow_ne_zero r ht'), sub_add_cancel]

theorem tilt_limit (hp : Prob p) (r : ℕ) (h : ∀ i < r, delta p w k i = 0) :
    Tendsto (fun t => (tilt p w k t - avg p k) / t ^ r) (𝓝[≠] 0)
      (𝓝 (delta p w k r / r.factorial)) := by
  have hz : Tendsto (raw p w 1) (𝓝[≠] 0) (𝓝 1) := by
    have H := (raw_derivative p w 1).continuousAt.continuousWithinAt (s := {0}ᶜ)
    simpa [ContinuousWithinAt, raw, hp.2] using H
  have H := (raw_limit p w (residual p k) r h).div hz one_ne_zero
  rw [div_one] at H
  refine H.congr (fun t => ?_)
  have he : raw p w (residual p k) t = raw p w k t - avg p k * raw p w 1 t :=
    residual_joint p w k (fun z => exp (t*z))
  rw [Pi.div_apply, he, div_right_comm, sub_div, mul_div_cancel_right₀ _ (normalizer_pos hp w t).ne']
  rfl

section Rates
variable [Fintype B] {K : B → A → ℝ}

/-- The coefficient is the variance of the conditional r-th moment divided by (r!)². -/
theorem chi_limit (hp : Prob p) (r : ℕ) (h : ∀ b, ∀ i < r, delta p w (K b) i = 0) :
    Tendsto (fun t => chi (observed p w K t) (fun b => avg p (K b)) / t ^ (2*r))
      (𝓝[≠] 0) (𝓝 (energy (fun b => avg p (K b)) (fun b => delta p w (K b) r) /
        (r.factorial : ℝ) ^ 2)) := by
  simp only [chi, energy, sum_div]
  apply tendsto_finsetSum
  intro b _
  have H := ((tilt_limit hp r (h b)).pow 2).div_const (avg p (K b))
  simp only [div_pow] at H
  rw [div_right_comm] at H
  refine H.congr fun t => ?_
  rw [div_right_comm, mul_comm 2 r, pow_mul]
  rfl

/-- Two-sided bounds on simple-alternative testing risk at scale N t^e.
The upper test is allowed to depend on the alternative. -/
def LocalRate (P : B → ℝ) (Q : ℝ → B → ℝ) (e : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ N : ℕ,
    (∀ φ : (Fin N → B) → ℝ, valid φ →
      1 - √(N * (C * t ^ e)) ≤ risk (sample P N) (sample (Q t) N) φ) ∧
    risk (sample P N) (sample (Q t) N) (lr (sample P N) (sample (Q t) N)) ≤
      1 / (1 + N * (c * t ^ e))

theorem ladder_rate (hp : Prob p) (hk : ∀ x, Prob (fun b => K b x))
    (hpos : ∀ b, 0 < avg p (K b)) (r : ℕ) (h : ∀ b, ∀ i < r, delta p w (K b) i = 0)
    (b : B) (hb : delta p w (K b) r ≠ 0) :
    LocalRate (fun a => avg p (K a)) (observed p w K) (2*r) := by
  let P := fun a => avg p (K a)
  let Q := observed p w K
  let D := energy P (fun a => delta p w (K a) r) / (r.factorial : ℝ) ^ 2
  let d := (delta p w (K b) r / r.factorial) ^ 2
  have hd : 0 < d := sq_pos_of_ne_zero (div_ne_zero hb (by positivity))
  have hP : Prob P := by
    have he : P = Q 0 := by ext a; simp [P, Q, observed, tilt, raw, hp.2, avg]
    rw [he]
    exact observed_prob hp w hk _
  have hi := (chi_limit hp r h).eventually_lt_const
    (show D < |D| + 1 by linarith [le_abs_self D])
  have lo := ((tilt_limit hp r (h b)).pow 2).eventually_const_lt (show d/2 < d by linarith)
  refine ⟨d/16, |D|+1, by positivity, by positivity, ?_⟩
  filter_upwards [hi, lo, self_mem_nhdsWithin] with t ht hl ht0 N
  have ht' : t ≠ 0 := ht0
  have he : t ^ (2*r) = (t ^ r) ^ 2 := by rw [mul_comm, pow_mul]
  have hpow : 0 < t ^ (2*r) := he.symm ▸ sq_pos_of_ne_zero (pow_ne_zero _ ht')
  have hQ : Prob (Q t) := observed_prob hp w hk t
  have hu : 2 * gap P (Q t) ≤ (|D| + 1) * t ^ (2*r) :=
    (gap_upper hP hQ hpos).trans ((div_lt_iff₀ hpow).mp ht).le
  have hlow : d/16 * t ^ (2*r) ≤ gap P (Q t) := by
    change d/2 < ((Q t b - P b) / t ^ r) ^ 2 at hl
    rw [div_pow, ← he, lt_div_iff₀ hpow] at hl
    linarith [gap_lower hP hQ b]
  constructor
  · intro φ hφ
    refine le_trans ?_ (le_cam hP hQ N hφ)
    apply sub_le_sub_left
    apply sqrt_le_sqrt
    rw [mul_comm 2 (N : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  · refine le_trans (matching_test hP hQ N) ?_
    have ht2 : 0 < d/16 * t ^ (2*r) := by positivity
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left hlow (by positivity)) _)

theorem first_visible (hp : Prob p) (hk : ∀ x, Prob (fun b => K b x))
    (hpos : ∀ b, 0 < avg p (K b))
    (hn : ¬ ∀ t, observed p w K t = fun b => avg p (K b)) :
    ∃ r : ℕ, 0 < r ∧ r < (univ.image w).card ∧
      (∀ b, ∀ i < r, delta p w (K b) i = 0) ∧ (∃ b, delta p w (K b) r ≠ 0) ∧
      LocalRate (fun a => avg p (K a)) (observed p w K) (2*r) := by
  classical
  have hex : ∃ r : ℕ, ∃ b, delta p w (K b) r ≠ 0 := by
    by_contra! h
    exact hn fun t => funext fun b => (blind_iff_moments hp (hpos b)).mpr (fun i _ => h i b) t
  let r := Nat.find hex
  obtain ⟨b, hb⟩ := Nat.find_spec hex
  change delta p w (K b) r ≠ 0 at hb
  have h (a) (i : ℕ) (hi : i < r) : delta p w (K a) i = 0 :=
    by_contra fun he => Nat.find_min hex hi ⟨a, he⟩
  refine ⟨r, Nat.pos_of_ne_zero ?_, ?_, h, ⟨b, hb⟩, ladder_rate hp hk hpos r h b hb⟩
  · intro he
    rw [he, delta_zero hp] at hb
    exact hb rfl
  · by_contra! hle
    exact hn fun t => funext fun a => (blind_iff_moments hp (hpos a)).mpr
      (fun i hi => h a i (hi.trans_le hle)) t

theorem unit_rates (hp : Prob p) (hu : UnitMove w) (hc : first p w 1 = 0)
    (hk : ∀ x, Prob (fun b => K b x)) (hpos : ∀ b, 0 < avg p (K b)) :
    let P := fun b => avg p (K b)
    let Q := observed p w K
    ((∃ b, first p w (K b) ≠ 0) ∧ LocalRate P Q 2) ∨
    ((∀ b, first p w (K b) = 0) ∧ (∃ b, bend p w (K b) ≠ 0) ∧ LocalRate P Q 4) ∨
    (∀ t, Q t = P) := by
  intro P Q
  by_cases hf : ∀ b, first p w (K b) = 0
  · right
    by_cases hd : ∀ b, bend p w (K b) = 0
    · exact Or.inr fun t => funext fun b => (unit_blind_iff_bend hp hu hc (hf b)).mpr (hd b) t
    push Not at hd
    obtain ⟨b, hb⟩ := hd
    refine Or.inl ⟨hf, ⟨b, hb⟩, ladder_rate hp hk hpos 2 ?_ b (by rwa [delta_two])⟩
    intro a i hi
    interval_cases i
    · exact delta_zero hp _ _
    · rw [delta_one, hc, hf, mul_zero, sub_zero]
  push Not at hf
  obtain ⟨b, hb⟩ := hf
  refine Or.inl ⟨⟨b, hb⟩, ladder_rate hp hk hpos 1 ?_ b ?_⟩
  · intro a i hi
    rw [show i = 0 by omega, delta_zero hp]
  · rwa [delta_one, hc, mul_zero, sub_zero]

end Rates
end General

/-! The two higher-order examples. Rows and columns are numbered from zero. -/
namespace Ladder
open BalancedBlind

abbrev Pair (q : ℕ) := Fin 2 → Fin q

def split {q : ℕ} (f : Fin q → Bool) : Bits → Pair q → ℝ :=
  response (fun a => if f a then 1 else 0)

def f6 : Fin 6 → Bool := ![false, false, false, true, true, true]
def f5 : Fin 5 → Bool := ![true, false, false, true, true]

def M6 (i j : Fin 6) : ℝ :=
  ![![0,0,0,0,0,0], ![0,0,2,0,-1,-1], ![0,-2,0,2,1,-1],
    ![0,0,-2,0,0,2], ![0,1,-1,0,0,0], ![0,1,1,-2,0,0]] i j

def M5 (i j : Fin 5) : ℝ :=
  ![![0,2,1,-1,-2], ![-2,0,2,1,-1], ![-1,-2,0,2,1],
    ![1,-1,-2,0,2], ![2,1,-1,-2,0]] i j

def w6 (x : Pair 6) := M6 (x 0) (x 1)
def w5 (x : Pair 5) := M5 (x 0) (x 1)

theorem split_prob {q : ℕ} (f : Fin q → Bool) (x : Pair q) :
    Prob (fun b => split f b x) := by
  refine ⟨fun y => ?_, normalized (fun a => if f a then 1 else 0) x⟩
  unfold split response channel
  apply prod_nonneg
  intro i _
  cases h₀ : f (x i) <;> cases y i <;> simp [bern, h₀]

theorem skew_lines {q : ℕ} (M : Fin q → Fin q → ℝ)
    (hs : ∀ i j, M i j = -M j i) (hr : ∀ i, ∑ j, M i j = 0) :
    Lines (fun x : Pair q => M (x 0) (x 1)) := by
  have hc (j) : ∑ i, M i j = 0 := by simp_rw [hs _ j, sum_neg_distrib, hr, neg_zero]
  intro i x
  fin_cases i
  · simpa using hc (x 1)
  · simpa using hr (x 0)

theorem skew6 (i j : Fin 6) : M6 i j = -M6 j i := by
  fin_cases i <;> fin_cases j <;> norm_num [M6]

theorem skew5 (i j : Fin 5) : M5 i j = -M5 j i := by
  fin_cases i <;> fin_cases j <;> norm_num [M5]

theorem lines6 : Lines w6 :=
  skew_lines M6 skew6 (by intro i; fin_cases i <;> norm_num [M6, Fin.sum_univ_six])

theorem lines5 : Lines w5 :=
  skew_lines M5 skew5 (by intro i; fin_cases i <;> norm_num [M5, Fin.sum_univ_five])

theorem invisible6 (a : Fin 6 → ℝ) : push w6 a = 0 :=
  antisymmetric lines6 (Equiv.swap 0 1) (fun x => skew6 (x 1) (x 0)) a

theorem invisible5 (a : Fin 5 → ℝ) : push w5 a = 0 :=
  antisymmetric lines5 (Equiv.swap 0 1) (fun x => skew5 (x 1) (x 0)) a

theorem score6 (a : Fin 6 → ℝ) (y : Bits) :
    HasDerivAt (tilt uniform w6 (response a y)) 0 0 := by
  have hc : first uniform w6 1 = 0 :=
    weighted_center (Equiv.swap 0 1) (fun _ => rfl) (fun x => skew6 (x 1) (x 0))
  simpa only [hc, uniform_first, invisible6, Pi.zero_apply, mul_zero, sub_zero] using
    tilt_derivative uniform w6 (response a y) uniform_prob.2

theorem score5 (a : Fin 5 → ℝ) (y : Bits) :
    HasDerivAt (tilt uniform w5 (response a y)) 0 0 := by
  have hc : first uniform w5 1 = 0 :=
    weighted_center (Equiv.swap 0 1) (fun _ => rfl) (fun x => skew5 (x 1) (x 0))
  simpa only [hc, uniform_first, invisible5, Pi.zero_apply, mul_zero, sub_zero] using
    tilt_derivative uniform w5 (response a y) uniform_prob.2

theorem sum_pairs {Q : Type} [Fintype Q] (g : (Fin 2 → Q) → ℝ) :
    ∑ x, g x = ∑ i : Q, ∑ j : Q, g ![i,j] := by
  let e : (Q × Q) ≃ (Fin 2 → Q) :=
    ⟨fun p => ![p.1,p.2], fun x => (x 0, x 1), fun _ => rfl,
      by intro x; ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp g, Fintype.sum_prod_type]
  rfl

/- All four joint distributions, tested against an arbitrary function. -/
set_option maxHeartbeats 1000000 in
theorem blocks6 (b : Bits) (g : ℝ → ℝ) :
    joint uniform w6 (split f6 b) g =
      (if b 0 = b 1 then 7*g 0 + g 2 + g (-2)
       else if b 0 then 4*g 0 + 3*g 1 + g (-1) + g (-2)
       else 4*g 0 + g 1 + 3*g (-1) + g 2) / 36 := by
  unfold joint
  rw [sum_pairs]
  cases h₀ : b 0 <;> cases h₁ : b 1 <;>
    simp [Fin.sum_univ_six, uniform, Pair, split, response, channel,
      Fin.prod_univ_two, bern, f6, w6, M6, h₀, h₁] <;> ring

set_option maxHeartbeats 1000000 in
theorem blocks5 (b : Bits) (g : ℝ → ℝ) :
    joint uniform w5 (split f5 b) g =
      (if b 0 = b 1 then
        if b 0 then 3*g 0 + g 1 + g (-1) + 2*g 2 + 2*g (-2)
        else 2*g 0 + g 2 + g (-2)
       else 2*g 1 + 2*g (-1) + g 2 + g (-2)) / 25 := by
  unfold joint
  rw [sum_pairs]
  cases h₀ : b 0 <;> cases h₁ : b 1 <;>
    simp [Fin.sum_univ_five, uniform, Pair, split, response, channel,
      Fin.prod_univ_two, bern, f5, w5, M5, h₀, h₁] <;> ring

theorem total6 (g : ℝ → ℝ) :
    joint uniform w6 1 g =
      (22*g 0 + 4*g 1 + 4*g (-1) + 3*g 2 + 3*g (-2)) / 36 := by
  unfold joint
  rw [sum_pairs]
  simp [Fin.sum_univ_six, uniform, Pair, w6, M6]
  ring

theorem total5 (g : ℝ → ℝ) :
    joint uniform w5 1 g = (g 0 + g 1 + g (-1) + g 2 + g (-2)) / 5 := by
  unfold joint
  rw [sum_pairs]
  simp [Fin.sum_univ_five, uniform, Pair, w5, M5]
  ring

theorem mass6 (b : Bits) : avg uniform (split f6 b) = 1/4 := by
  have h := blocks6 b (fun _ => 1)
  cases h₀ : b 0 <;> cases h₁ : b 1 <;> norm_num [joint, avg, h₀, h₁] at h ⊢ <;> exact h

theorem mass5 (b : Bits) : avg uniform (split f5 b) =
    (if b 0 = b 1 then if b 0 then 9 else 4 else 6) / 25 := by
  have h := blocks5 b (fun _ => 1)
  cases h₀ : b 0 <;> cases h₁ : b 1 <;> norm_num [joint, avg, h₀, h₁] at h ⊢ <;> exact h

theorem moments6 (b : Bits) :
    let E := conditional uniform w6 (split f6 b)
    E (· ^ 1) = 0 ∧ E (· ^ 2) = 8/9 ∧
    E (· ^ 3) = (if b 0 = b 1 then 0 else if b 0 then -2/3 else 2/3) := by
  intro E
  cases h₀ : b 0 <;> cases h₁ : b 1 <;>
    norm_num [E, conditional, blocks6, mass6, h₀, h₁]

theorem moments5 (b : Bits) :
    let E := conditional uniform w5 (split f5 b)
    E (· ^ 1) = 0 ∧ E (· ^ 2) = 2 ∧ E (· ^ 3) = 0 ∧
    E (· ^ 4) = (if b 0 = b 1 then if b 0 then 22/3 else 8 else 6) := by
  intro E
  cases h₀ : b 0 <;> cases h₁ : b 1 <;>
    norm_num [E, conditional, blocks5, mass5, h₀, h₁]

theorem lower6 (b : Bits) (i : ℕ) (hi : i < 3) : delta uniform w6 (split f6 b) i = 0 := by
  by_cases hz : i = 0
  · subst i; exact delta_zero uniform_prob _ _
  have hi' : 1 ≤ i := Nat.pos_of_ne_zero hz
  rw [delta_iff (by rw [mass6]; norm_num)]
  interval_cases i
  · rw [(moments6 b).1, total6]; norm_num
  · rw [(moments6 b).2.1, total6]; norm_num

theorem lower5 (b : Bits) (i : ℕ) (hi : i < 4) : delta uniform w5 (split f5 b) i = 0 := by
  by_cases hz : i = 0
  · subst i; exact delta_zero uniform_prob _ _
  have hi' : 1 ≤ i := Nat.pos_of_ne_zero hz
  rw [delta_iff (by rw [mass5]; split_ifs <;> norm_num)]
  interval_cases i
  · rw [(moments5 b).1, total5]; norm_num
  · rw [(moments5 b).2.1, total5]; norm_num
  · rw [(moments5 b).2.2.1, total5]; norm_num

theorem third6 (b : Bits) : delta uniform w6 (split f6 b) 3 =
    if b 0 = b 1 then 0 else if b 0 then -1/6 else 1/6 := by
  rw [delta, residual_joint, blocks6, total6, mass6]
  split_ifs <;> norm_num

theorem fourth5 (b : Bits) : delta uniform w5 (split f5 b) 4 =
    if b 0 = b 1 then 24/125 else -24/125 := by
  rw [delta, residual_joint, blocks5, total5, mass5]
  split_ifs <;> norm_num

theorem chi6 :
    Tendsto (fun t => chi (observed uniform w6 (split f6) t)
      (fun b => avg uniform (split f6 b)) / t ^ 6) (𝓝[≠] 0) (𝓝 (1/162)) := by
  have H := chi_limit uniform_prob 3 lower6
  unfold energy at H
  rw [sum_pairs] at H
  norm_num [Fintype.sum_bool, mass6, third6, Nat.factorial] at H ⊢
  exact H

theorem chi5 :
    Tendsto (fun t => chi (observed uniform w5 (split f5) t)
      (fun b => avg uniform (split f5 b)) / t ^ 8) (𝓝[≠] 0) (𝓝 (1/900)) := by
  have H := chi_limit uniform_prob 4 lower5
  unfold energy at H
  rw [sum_pairs] at H
  norm_num [Fintype.sum_bool, mass5, fourth5, Nat.factorial] at H ⊢
  exact H

theorem sixth_root :
    LocalRate (fun b => avg uniform (split f6 b)) (observed uniform w6 (split f6)) 6 :=
  ladder_rate uniform_prob (split_prob f6) (by intro b; rw [mass6]; norm_num) 3
    lower6 ![false,true] (by norm_num [third6])

theorem eighth_root :
    LocalRate (fun b => avg uniform (split f5 b)) (observed uniform w5 (split f5)) 8 :=
  ladder_rate uniform_prob (split_prob f5) (by intro b; rw [mass5]; split_ifs <;> norm_num) 4
    lower5 ![false,false] (by norm_num [fourth5])

theorem sign_revealed (t : ℝ) (ht : 0 < t) :
    observed uniform w6 (split f6) (-t) ![false,true] <
    observed uniform w6 (split f6) t ![false,true] := by
  let g (s z : ℝ) := exp (s*z)
  have he (z : ℝ) : g (-t) z = g t (-z) := by simp [g]
  have hz : raw uniform w6 1 (-t) = raw uniform w6 1 t := by
    change joint uniform w6 1 (g (-t)) = joint uniform w6 1 (g t)
    rw [total6, total6]
    simp only [he, neg_zero, neg_neg]
    ring
  unfold observed tilt
  rw [hz]
  apply div_lt_div_of_pos_right _ (normalizer_pos uniform_prob _ _)
  let k := split f6 ![false,true]
  change joint uniform w6 k (g (-t)) < joint uniform w6 k (g t)
  unfold k
  rw [blocks6, blocks6]
  have hs : 0 < sinh t := sinh_pos_iff.mpr ht
  have hc : 0 < cosh t - 1 := by nlinarith [sinh_sq t, one_le_cosh t]
  have h2 : g t 2 - g t (-2) = 4 * sinh t * cosh t := by
    simp only [g, mul_neg, mul_comm t (2 : ℝ), ← cosh_add_sinh, cosh_neg, sinh_neg,
      sinh_two_mul]
    ring
  have h1 : g t 1 - g t (-1) = 2 * sinh t := by
    simp only [g, mul_one, mul_neg_one, ← cosh_add_sinh, cosh_neg, sinh_neg]
    ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte,
    he, neg_zero, neg_neg]
  linarith [mul_pos hs hc]

theorem sign_blind (t : ℝ) :
    observed uniform w5 (split f5) (-t) = observed uniform w5 (split f5) t := by
  let g (s z : ℝ) := exp (s*z)
  have he (z : ℝ) : g (-t) z = g t (-z) := by simp [g]
  funext b
  change joint uniform w5 (split f5 b) (g (-t)) / joint uniform w5 1 (g (-t)) =
    joint uniform w5 (split f5 b) (g t) / joint uniform w5 1 (g t)
  rw [blocks5, blocks5, total5, total5]
  simp only [he, neg_zero, neg_neg]
  split_ifs <;> ring

end Ladder

/-! A deterministic-blind integer product beyond two-letter contrasts. -/
namespace RankOne

def u : Fin 4 → ℤ := ![-1,1,0,0]
def v : Fin 4 → ℤ := ![0,0,1,-1]
def w : Fin 4 → ℤ := ![1,1,-1,-1]
def factors : Matrix (Fin 3) (Fin 4) ℤ := Matrix.of ![u,v,w]
def tensor (x : Fin 3 → Fin 4) := ∏ i, factors i (x i)

theorem zero_sums (i : Fin 3) : ∑ j, factors i j = 0 := by
  fin_cases i <;> norm_num [Fin.sum_univ_four, factors, u, v, w]

theorem zero_lines : Lines tensor := by
  intro i x
  have he (a : Fin 4) : tensor (Function.update x i a) =
      (∏ j ∈ univ.erase i, factors j (x j)) * factors i a := by
    unfold tensor
    rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp only [he, ← mul_sum, zero_sums, mul_zero]

theorem all_maps (f : Fin 4 → Bool) :
    push tensor (fun i => if f i then 1 else 0) = 0 := by
  rw [push_iff zero_lines]
  unfold moment contract tensor
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => factors i a * (if f a then 1 else 0))]
  cases h₀ : f 0 <;> cases h₁ : f 1 <;> cases h₂ : f 2 <;> cases h₃ : f 3 <;>
    norm_num [Fin.prod_univ_three, Fin.sum_univ_four, factors, u, v, w, h₀, h₁, h₂, h₃]

theorem determinant :
    (factors.submatrix id Fin.succ).det = -2 := by
  norm_num [Matrix.det_fin_three, factors, u, v, w, Matrix.submatrix_apply]

end RankOne
end
end Rocket.Basu
