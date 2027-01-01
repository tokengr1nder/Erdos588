/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Stationary.BoxMean
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public noncomputable section

/-!
# Nonnegative half-open strip observations

`StripCounts` is the interval-only entrance to the strip sampler. In
particular `mass` can be an extended nonnegative tsum; it need not be an
integer, a finite configuration, or the evaluation of a bundled kernel.
The geometric laws are a.e. identities/inequalities **before** `toReal`.
`StripKernel` derives all of them for a sheared kernel on offset × mark.
-/

namespace E101.Stationary
open MeasureTheory Set Filter Function ProbabilityTheory TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction
section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction (ℤ × ℤ) Ω]
local notation "tx" => (((1, 0) : ℤ × ℤ) +ᵥ · : Ω → Ω)
local notation "ty" => (((0, 1) : ℤ × ℤ) +ᵥ · : Ω → Ω)

/-- One static nonnegative marking. `mass a b` observes `[a,b)`.
The sandwich is just the membership comparison for a horizontal change of
origin with displacement in `[-1,1]`. No asymptotic axiom. -/
structure StripCounts (μ : Measure Ω) where
  mass : ℝ → ℝ → Ω → ℝ≥0∞
  meas : ∀ a b, AEMeasurable (mass a b) μ
  moment : ∀ a b, (∫⁻ x, mass a b x ∂μ) < ∞
  mono : ∀ {a b c d : ℝ}, Ico a b ⊆ Ico c d → ∀ᵐ x ∂μ, mass a b x ≤ mass c d x
  split : ∀ {a b c : ℝ}, a ≤ b → b ≤ c → ∀ᵐ x ∂μ, mass a c x = mass a b x + mass b c x
  vertical : ∀ (k : ℤ) (a b : ℝ), ∀ᵐ x ∂μ,
    mass a b (((0,k) : ℤ × ℤ) +ᵥ x) = mass (k+a) (k+b) x
  sandwich : ∀ a b, ∀ᵐ x ∂μ, mass (a+1) (b-1) x ≤ mass a b (tx x) ∧
    mass a b (tx x) ≤ mass (a-1) (b+1) x

namespace StripCounts
variable {μ : Measure Ω} (C : StripCounts μ)

/-- The count is finite a.e. on each bounded window, including windows which
will later depend on a deterministic scale. -/
theorem ae_lt_top (a b : ℝ) : ∀ᵐ x ∂μ, C.mass a b x < ∞ := ae_lt_top' (C.meas a b) (C.moment a b).ne

def count (a b : ℝ) (x : Ω) : ℝ := (C.mass a b x).toReal

theorem integrable_count (a b : ℝ) : Integrable (C.count a b) μ :=
  integrable_toReal_of_lintegral_ne_top (C.meas a b) (C.moment a b).ne

def mean : ℝ := ∫ x, C.count 0 1 x ∂μ

theorem mean_eq_lintegral : C.mean = (∫⁻ x, C.mass 0 1 x ∂μ).toReal :=
  integral_toReal (C.meas 0 1) (C.ae_lt_top 0 1)

def scaled (a b R : ℝ) (x : Ω) : ℝ := C.count (a*R) (b*R) x / R

theorem integrable_scaled (a b R : ℝ) : Integrable (C.scaled a b R) μ :=
  (C.integrable_count _ _).div_const _

theorem count_mono {a b c d : ℝ} (hs : Ico a b ⊆ Ico c d) :
    ∀ᵐ x ∂μ, C.count a b x ≤ C.count c d x := by
  filter_upwards [C.mono hs, C.ae_lt_top c d] with x hx hfin using ENNReal.toReal_mono hfin.ne hx

theorem count_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∀ᵐ x ∂μ, C.count a c x = C.count a b x + C.count b c x := by
  filter_upwards [C.split hab hbc, C.ae_lt_top a b, C.ae_lt_top b c] with x hx h₁ h₂
  simp only [count, hx, ENNReal.toReal_add h₁.ne h₂.ne]

theorem count_self (a : ℝ) : ∀ᵐ x ∂μ, C.count a a x = 0 := by
  filter_upwards [C.count_split (a := a) le_rfl le_rfl] with x hx using by linarith

theorem count_vertical (k : ℤ) (a b : ℝ) : ∀ᵐ x ∂μ,
    C.count a b (((0,k) : ℤ × ℤ) +ᵥ x) = C.count (k+a) (k+b) x :=
  (C.vertical k a b).mono fun _ h => congrArg ENNReal.toReal h

theorem count_vertical_iter (n : ℕ) (a b : ℝ) : ∀ᵐ x ∂μ,
    C.count a b (ty^[n] x) = C.count (n+a) (n+b) x := by
  simpa [vadd_iterate_apply] using C.count_vertical (n : ℤ) a b

theorem count_sandwich (a b : ℝ) : ∀ᵐ x ∂μ, C.count (a+1) (b-1) x ≤ C.count a b (tx x) ∧
    C.count a b (tx x) ≤ C.count (a-1) (b+1) x := by
  filter_upwards [C.sandwich a b, C.ae_lt_top (a-1) (b+1)] with x hx hfin
  exact ⟨ENNReal.toReal_mono (hx.2.trans_lt hfin).ne hx.1, ENNReal.toReal_mono hfin.ne hx.2⟩

/-- Exact half-open partition, not a comparison up to atoms at integer heights. -/
theorem sum_vertical (n : ℕ) : ∀ᵐ x ∂μ,
    ∑ k ∈ Finset.range n, C.count 0 1 (ty^[k] x) = C.count 0 n x := by
  induction n with
  | zero => simpa using (C.count_self 0).mono (fun _ hx => hx.symm)
  | succ n ih =>
    filter_upwards [ih, C.count_vertical_iter n 0 1,
      C.count_split (a := 0) (b := (n : ℝ)) (c := n+1) n.cast_nonneg (by linarith)] with x hx hv hs
    simpa only [Finset.sum_range_succ, hx, hv, add_zero, Nat.cast_succ] using hs.symm

theorem verticalMean_eq (n : ℕ) : ∀ᵐ x ∂μ,
    birkhoffAverage ℝ ty (C.count 0 1) n x = C.count 0 n x / n := by
  filter_upwards [C.sum_vertical n] with x hx
  change (n : ℝ)⁻¹ * _ = _
  rw [birkhoffSum, hx, div_eq_inv_mul]

/-- The two endpoint strips each have width two. Their *counts* need not be
bounded. This is the unnormalized estimate, with the charges in the old lab. -/
theorem horizontal_endpoints {n : ℕ} (hn : 2 ≤ n) : ∀ᵐ x ∂μ,
    |C.count 0 n (tx x) - C.count 0 n x| ≤ C.count (-1) 1 (ty^[n] x) + C.count (-1) 1 x := by
  have h : (1 : ℝ) ≤ n - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  have hs := C.count_sandwich 0 (n : ℝ)
  simp only [zero_add, zero_sub] at hs
  filter_upwards [hs, C.count_mono (Set.Ico_subset_Ico (a₁ := 1) (a₂ := 0) (b₁ := (n:ℝ)-1) (b₂ := n)
      (by norm_num) (by linarith)), C.count_mono (Set.Ico_subset_Ico (a₁ := 0) (a₂ := (-1))
      (b₁ := (n:ℝ)) (b₂ := n+1) (by norm_num) (by linarith)),
    C.count_split (a := -1) (b := 1) (c := (n:ℝ)+1) (by norm_num) (by linarith),
    C.count_split h (c := (n:ℝ)+1) (by linarith), C.count_vertical_iter n (-1) 1] with x hx hlo hhi h₁ h₂ hv
  rw [hv, ← sub_eq_add_neg]
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2]

/-- Only **joint** ergodicity is needed to identify the vertical mean.
The horizontal endpoint error after division by `n` is `o(1)` in L¹. -/
theorem tendsto_origin [IsProbabilityMeasure μ] (h : PairErgodic tx ty μ) :
    Tendsto (fun n : ℕ => ∫ x, |C.count 0 n x / n - C.mean| ∂μ) atTop (𝓝 0) := by
  have ho := C.verticalMean_eq
  have hm := h.tendsto_verticalMean_of_endpoints (C.integrable_count 0 1) (C.integrable_count (-1) 1) (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    filter_upwards [ho n, h.time.quasiMeasurePreserving.tendsto_ae (ho n), C.horizontal_endpoints hn] with x hx ht he
    rw [hx, show birkhoffAverage ℝ ty (C.count 0 1) n (tx x) = _ from ht, ← sub_div, abs_div,
      abs_of_nonneg (show (0 : ℝ) ≤ n from n.cast_nonneg)]
    exact div_le_div_of_nonneg_right (he.trans (add_le_add (le_abs_self _) (le_abs_self _))) n.cast_nonneg)
  exact hm.congr fun n => integral_congr_ae ((ho n).mono fun x hx => by rw [hx]; rfl)
end StripCounts
end

/-! ## Offset kernels with static marks -/

section
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

/-- The mark is unrestricted, even if its space is noncompact. -/
def offsetSlab (a b : ℝ) : Set (ℝ × A) := Prod.fst ⁻¹' Ico a b

theorem measurableSet_offsetSlab (a b : ℝ) : MeasurableSet (offsetSlab (A := A) a b) :=
  measurableSet_Ico.preimage measurable_fst

/-- Static-mark lattice shear (old lab to new lab). -/
def offsetShear (v : A → ℝ) (g : ℤ × ℤ) (p : ℝ × A) : ℝ × A := (p.1 + v p.2 * g.1 - g.2, p.2)

@[fun_prop] theorem measurable_offsetShear {v : A → ℝ} (hv : Measurable v) (g : ℤ × ℤ) :
    Measurable (offsetShear v g) := by unfold offsetShear; fun_prop

private theorem measurable_mark {B : Type*} [MeasurableSpace B] {w : A → B} (hw : Measurable w) :
    Measurable (fun p : ℝ × A => w p.2) := hw.comp measurable_snd

/-- An extended count, valid even when the total mass of the strip is infinite. -/
def stripMass (m : Measure (ℝ × A)) (w : A → ℝ≥0∞) (a b : ℝ) : ℝ≥0∞ := ∫⁻ p in offsetSlab a b, w p.2 ∂m

@[fun_prop] theorem measurable_stripMass (ν : Kernel Ω (ℝ × A)) {w : A → ℝ≥0∞}
    (hw : Measurable w) (a b : ℝ) : Measurable fun x => stripMass (ν x) w a b := by
  simp only [stripMass, ← lintegral_indicator (measurableSet_offsetSlab a b)]
  exact (Measure.measurable_lintegral ((measurable_mark hw).indicator (measurableSet_offsetSlab a b))).comp ν.measurable

open scoped Classical in
/-- Conversion for enumerated atoms, e.g. one atom per wire representative.
No summability or globally finite counting measure is required. -/
theorem stripMass_sum_dirac {J : Type*} (p : J → ℝ × A) {w : A → ℝ≥0∞}
    (hw : Measurable w) (a b : ℝ) :
    stripMass (Measure.sum fun j => Measure.dirac (p j)) w a b =
      ∑' j, if (p j).1 ∈ Ico a b then w (p j).2 else 0 := by
  rw [stripMass, ← lintegral_indicator (measurableSet_offsetSlab _ _), lintegral_sum_measure]
  apply tsum_congr; intro j
  rw [lintegral_dirac' _ ((measurable_mark hw).indicator (measurableSet_offsetSlab _ _))]
  by_cases hj : (p j).1 ∈ Ico a b <;> simp [offsetSlab, Set.indicator, hj]

theorem stripMass_mono (m : Measure (ℝ × A)) (w : A → ℝ≥0∞) {a b c d : ℝ}
    (h : Ico a b ⊆ Ico c d) : stripMass m w a b ≤ stripMass m w c d :=
  lintegral_mono_set (preimage_mono h)

theorem stripMass_split (m : Measure (ℝ × A)) (w : A → ℝ≥0∞) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    stripMass m w a c = stripMass m w a b + stripMass m w b c := by
  have hu : offsetSlab (A := A) a c = offsetSlab a b ∪ offsetSlab b c :=
    congrArg (Prod.fst ⁻¹' ·) (Ico_union_Ico_eq_Ico hab hbc).symm
  rw [stripMass, hu]
  exact lintegral_union (measurableSet_offsetSlab b c) (Disjoint.preimage _ Ico_disjoint_Ico_same)

/-- Vertical covariance has the *plus* sign on the original interval ends. -/
theorem stripMass_map_vertical (m : Measure (ℝ × A)) {v : A → ℝ} (hv : Measurable v)
    {w : A → ℝ≥0∞} (hw : Measurable w) (k : ℤ) (a b : ℝ) :
    stripMass (m.map (offsetShear v (0,k))) w a b = stripMass m w (k+a) (k+b) := by
  have he : offsetShear v (0,k) ⁻¹' offsetSlab a b = offsetSlab (k+a) (k+b) := by
    ext p; simp only [offsetSlab, mem_preimage, offsetShear, Int.cast_zero, mul_zero, add_zero, mem_Ico]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  rw [stripMass, setLIntegral_map (measurableSet_offsetSlab _ _) (measurable_mark hw) (measurable_offsetShear hv _), he]; rfl

/-- Uniform inner and outer comparisons from the speed bound. Atoms at
`a`, `b`, and atoms of speed `±1` need no exceptional treatment. -/
theorem stripMass_map_horizontal (m : Measure (ℝ × A)) {v : A → ℝ} (hv : Measurable v)
    (hv₁ : ∀ z, |v z| ≤ 1) {w : A → ℝ≥0∞} (hw : Measurable w) (a b : ℝ) :
    stripMass m w (a+1) (b-1) ≤ stripMass (m.map (offsetShear v (1,0))) w a b ∧
    stripMass (m.map (offsetShear v (1,0))) w a b ≤ stripMass m w (a-1) (b+1) := by
  simp only [stripMass, setLIntegral_map (measurableSet_offsetSlab _ _) (measurable_mark hw) (measurable_offsetShear hv _)]
  constructor <;> apply lintegral_mono_set <;> intro p hp <;>
    simp only [offsetSlab, mem_preimage, offsetShear, Int.cast_one, mul_one, Int.cast_zero, sub_zero, mem_Ico] at * <;>
    constructor <;> linarith [hp.1, hp.2, (abs_le.mp (hv₁ p.2)).1, (abs_le.mp (hv₁ p.2)).2]

/-- Unit-offset first mark marginal: restrict the **mean** measure to the
unit strip before projecting. Projecting the entire offset axis would in
general give an infinite measure. -/
def stripMarkMarginal (μ : Measure Ω) (ν : Kernel Ω (ℝ × A)) : Measure A :=
  ((μ.bind ν).restrict (offsetSlab 0 1)).map Prod.snd

theorem lintegral_stripMarkMarginal (μ : Measure Ω) (ν : Kernel Ω (ℝ × A)) {w : A → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ z, w z ∂stripMarkMarginal μ ν) = ∫⁻ x, stripMass (ν x) w 0 1 ∂μ := by
  rw [stripMarkMarginal, lintegral_map hw measurable_snd, ← lintegral_indicator (measurableSet_offsetSlab 0 1),
    Measure.lintegral_bind ν.measurable.aemeasurable (((measurable_mark hw).indicator (measurableSet_offsetSlab 0 1)).aemeasurable)]
  simp only [lintegral_indicator (measurableSet_offsetSlab 0 1), stripMass]

variable [AddAction (ℤ × ℤ) Ω] {μ : Measure Ω} {ν : Kernel Ω (ℝ × A)} {v : A → ℝ}

/-- Geometric transport and the *unweighted* bounded-strip first moment.
Local finiteness for every bounded height range on a common conull set is
a consequence. Pair ergodicity is supplied separately, only for limits. -/
structure IsStripKernel (μ : Measure Ω) (ν : Kernel Ω (ℝ × A)) (v : A → ℝ) : Prop where
  measurable_speed : Measurable v
  speed_bound : ∀ z, |v z| ≤ 1
  map_shift : ∀ g : ℤ × ℤ, ∀ᵐ x ∂μ, ν (g +ᵥ x) = (ν x).map (offsetShear v g)
  moment : ∀ a b : ℝ, (∫⁻ x, ν x (offsetSlab a b) ∂μ) < ∞

namespace IsStripKernel
variable (K : IsStripKernel μ ν v)
include K

theorem ae_finite (a b : ℝ) : ∀ᵐ x ∂μ, ν x (offsetSlab a b) < ∞ :=
  ae_lt_top (ν.measurable_coe (measurableSet_offsetSlab a b)) (K.moment a b).ne

theorem ae_locallyFinite : ∀ᵐ x ∂μ, ∀ a b : ℝ, ν x (offsetSlab a b) < ∞ := by
  filter_upwards [ae_all_iff.2 (fun n : ℕ => K.ae_finite (-n) n)] with x hx a b
  obtain ⟨n, hn⟩ := exists_nat_gt (max (-a) b)
  exact (measure_mono (preimage_mono (Ico_subset_Ico (by linarith [le_max_left (-a) b])
    (le_trans (le_max_right (-a) b) hn.le)))).trans_lt (hx n)

theorem finite_markMarginal : IsFiniteMeasure (stripMarkMarginal μ ν) := by
  constructor
  simpa only [stripMarkMarginal, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Measure.bind_apply (measurableSet_offsetSlab _ _) ν.measurable.aemeasurable] using K.moment 0 1

/-- Even unbounded nonnegative static weights can be used if their weighted
first moments on all bounded strips are finite. -/
def countsOfMoment {w : A → ℝ≥0∞} (hw : Measurable w)
    (hfin : ∀ a b, (∫⁻ x, stripMass (ν x) w a b ∂μ) < ∞) : StripCounts μ where
  mass a b x := stripMass (ν x) w a b
  meas a b := (measurable_stripMass ν hw a b).aemeasurable
  moment := hfin
  mono h := ae_of_all _ fun x => stripMass_mono (ν x) w h
  split hab hbc := ae_of_all _ fun x => stripMass_split (ν x) w hab hbc
  vertical k a b := (K.map_shift (0,k)).mono fun x hx => by
    rw [hx, stripMass_map_vertical _ K.measurable_speed hw]
  sandwich a b := (K.map_shift (1,0)).mono fun x hx => by
    rw [hx]; exact stripMass_map_horizontal _ K.measurable_speed K.speed_bound hw a b

theorem weighted_moment {w : A → ℝ≥0∞} {B : ℝ≥0∞} (hB : B < ∞) (hb : ∀ z, w z ≤ B) (a b : ℝ) :
    (∫⁻ x, stripMass (ν x) w a b ∂μ) < ∞ := by
  calc
    _ ≤ ∫⁻ x, B * ν x (offsetSlab a b) ∂μ := lintegral_mono fun x =>
      (lintegral_mono (μ := (ν x).restrict (offsetSlab a b)) (fun p => hb p.2)).trans_eq (setLIntegral_const _ _)
    _ = _ := lintegral_const_mul B (ν.measurable_coe (measurableSet_offsetSlab a b))
    _ < ∞ := ENNReal.mul_lt_top hB (K.moment a b)

/-- Bounded nonnegative marking: no additional moment hypothesis. -/
def counts {w : A → ℝ≥0∞} (hw : Measurable w) {B : ℝ≥0∞} (hB : B < ∞) (hb : ∀ z, w z ≤ B) : StripCounts μ :=
  K.countsOfMoment hw (K.weighted_moment hB hb)
end IsStripKernel
end

/-! ## From vertical bins to real macroscopic windows -/

section
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter ι}

/-- Scalar multiplication of observed L¹ limits, allowing the normalization
to depend on the scale. -/
theorem tendsto_integral_abs_mul {F : ι → Ω → ℝ} {f : Ω → ℝ} {r : ι → ℝ} {c : ℝ}
    (hF : ∀ i, Integrable (F i) μ) (hf : Integrable f μ)
    (h : Tendsto (fun i => ∫ x, |F i x - f x| ∂μ) l (𝓝 0)) (hr : Tendsto r l (𝓝 c)) :
    Tendsto (fun i => ∫ x, |r i * F i x - c * f x| ∂μ) l (𝓝 0) := by
  have hL := (tendsto_L1_iff_integral_abs_sub (fun i => (hF i).coeFn_toL1) hf.coeFn_toL1).2 h
  exact (tendsto_L1_iff_integral_abs_sub (fun i => (Lp.coeFn_smul (r i) _).trans ((hF i).coeFn_toL1.const_smul _))
    ((Lp.coeFn_smul c _).trans (hf.coeFn_toL1.const_smul _))).1 (hr.smul hL)

private theorem abs_sub_of_between {lo x hi c : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    |x - c| ≤ |lo - c| + |hi - c| :=
  abs_le.mpr ⟨by linarith [neg_le_abs (lo-c), abs_nonneg (hi-c)],
    by linarith [le_abs_self (hi-c), abs_nonneg (lo-c)]⟩

namespace StripCounts
variable [AddAction (ℤ × ℤ) Ω] [MeasurableConstVAdd (ℤ × ℤ) Ω] [IsProbabilityMeasure μ]
variable (C : StripCounts μ) (h : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
include h

/-- Moving signed integer starts with arbitrary diverging widths and
normalization. The start can move much faster than the scale. -/
theorem tendsto_integer_scaled (k : ι → ℤ) {d : ι → ℕ} (hd : Tendsto d l atTop)
    {R : ι → ℝ} {L : ℝ} (hr : Tendsto (fun i => (d i : ℝ) / R i) l (𝓝 L)) :
    Tendsto (fun i => ∫ x, |C.count (k i) ((k i : ℝ)+d i) x / R i - L*C.mean| ∂μ) l (𝓝 0) := by
  let F i x := C.count (k i) ((k i : ℝ)+d i) x / d i
  have hF i : Integrable (F i) μ := (C.integrable_count _ _).div_const _
  have hav : Tendsto (fun i => ∫ x, |F i x - C.mean| ∂μ) l (𝓝 0) := by
    refine ((C.tendsto_origin h).comp hd).congr fun i => ?_
    let S : Ω → Ω := (((0, k i) : ℤ × ℤ) +ᵥ ·)
    have hm : MeasurePreserving S μ μ := h.preserving _
    change (∫ x, |C.count 0 (d i) x / d i - C.mean| ∂μ) = _
    rw [← integral_observation_comp (f := fun x => |C.count 0 (d i) x / d i - C.mean|) hm
      (((C.integrable_count _ _).div_const _ |>.sub (integrable_const _) |>.abs).aestronglyMeasurable)]
    apply integral_congr_ae
    filter_upwards [C.count_vertical (k i) 0 (d i)] with x hx
    simp only [S, F, hx, add_zero]
  have hh := tendsto_integral_abs_mul hF (integrable_const C.mean) hav hr
  refine hh.congr' ?_
  filter_upwards [hd.eventually_ne_atTop 0] with i hi
  apply integral_congr_ae <| ae_of_all _ fun x => ?_
  dsimp only [F]
  rw [mul_comm (_ / R i), div_mul_div_cancel₀ (show (d i : ℝ) ≠ 0 by exact_mod_cast hi)]

/-- Real translates, real positive macroscopic length. Both rounding strips
have asymptotic length `L` after division by `R`. -/
theorem tendsto_moving (u : ℝ → ℝ) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun R : ℝ => ∫ x, |C.count (u R) (u R + L*R) x / R - L*C.mean| ∂μ) atTop (𝓝 0) := by
  let N (R : ℝ) := ⌊L*R⌋₊
  let k (R : ℝ) := ⌊u R⌋
  have hN : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hL)
  have hfrac : Tendsto (fun R => (N R : ℝ) / R) atTop (𝓝 L) := tendsto_nat_floor_mul_div_atTop hL.le
  have hlo : Tendsto (fun R => ((N R - 1 : ℕ) : ℝ) / R) atTop (𝓝 L) := by
    have hh := hfrac.sub (tendsto_const_nhds.div_atTop (g := id) tendsto_id (a := (1:ℝ)))
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hN.eventually_ge_atTop 1] with R hR
    simp only [id_eq, ← sub_div, Nat.cast_sub hR, Nat.cast_one]
  have hhi : Tendsto (fun R => ((N R + 2 : ℕ) : ℝ) / R) atTop (𝓝 L) := by
    simpa only [add_zero, id_eq, ← add_div, Nat.cast_add, Nat.cast_ofNat] using
      hfrac.add (tendsto_const_nhds.div_atTop (g := id) tendsto_id (a := (2:ℝ)))
  have lo := C.tendsto_integer_scaled h (fun R => k R + 1) ((tendsto_sub_atTop_nat 1).comp hN) hlo
  have hi := C.tendsto_integer_scaled h k ((tendsto_add_atTop_nat 2).comp hN) hhi
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    (by simpa only [add_zero] using lo.add hi)
  filter_upwards [eventually_gt_atTop (0:ℝ), hN.eventually_ge_atTop 1] with R hR hn
  have hk : (k R : ℝ) ≤ u R := Int.floor_le _
  have hk' : u R < (k R : ℝ) + 1 := Int.lt_floor_add_one _
  have hn₁ : (N R : ℝ) ≤ L*R := Nat.floor_le (mul_nonneg hL.le hR.le)
  have hn₂ : L*R < (N R : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsub₁ : Ico ((k R + 1 : ℤ) : ℝ) (((k R + 1 : ℤ) : ℝ) + ((N R - 1 : ℕ) : ℝ)) ⊆ Ico (u R) (u R + L*R) := by
    push_cast [Nat.cast_sub hn]; exact Ico_subset_Ico hk'.le (by linarith)
  have hsub₂ : Ico (u R) (u R + L*R) ⊆ Ico (k R : ℝ) ((k R : ℝ) + ((N R + 2 : ℕ) : ℝ)) := by
    push_cast; exact Ico_subset_Ico hk (by linarith)
  have hint (a b : ℝ) : Integrable (fun x => |C.count a b x / R - L*C.mean|) μ :=
    ((C.integrable_count a b).div_const _ |>.sub (integrable_const _) |>.abs)
  rw [← integral_add (hint _ _) (hint _ _)]
  apply integral_mono_ae (hint _ _) ((hint _ _).add (hint _ _))
  filter_upwards [C.count_mono hsub₁, C.count_mono hsub₂] with x hx₁ hx₂
  have h₁ := div_le_div_of_nonneg_right hx₁ hR.le
  have h₂ := div_le_div_of_nonneg_right hx₂ hR.le
  exact abs_sub_of_between h₁ h₂

/-- The scaled, actually observed mass on `[a*R,b*R)` converges in L¹ to
length times the deterministic unit-strip mean. Negative endpoints allowed. -/
theorem tendsto_scaled {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun R : ℝ => ∫ x, |C.scaled a b R x - (b-a)*C.mean| ∂μ) atTop (𝓝 0) := by
  rcases hab.eq_or_lt with rfl | hab
  · refine tendsto_const_nhds.congr fun R => ?_
    rw [← integral_zero Ω ℝ]; apply integral_congr_ae
    filter_upwards [C.count_self (a*R)] with x hx
    simp [scaled, hx]
  · simpa only [show ∀ R : ℝ, a*R+(b-a)*R = b*R by intro; ring, scaled] using
      C.tendsto_moving h (fun R => a*R) (sub_pos.mpr hab)
end StripCounts
end

/-! ## The sampler for bounded, signed, measurable static mark tests -/

section
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

/-- No topology on marks, no uniform bound over different tests. -/
structure StripWeight (A : Type*) [MeasurableSpace A] where
  val : A → ℝ
  measurable : Measurable val
  bound : ℝ
  abs_le : ∀ z, |val z| ≤ bound

instance : CoeFun (StripWeight A) (fun _ => A → ℝ) := ⟨StripWeight.val⟩

namespace StripWeight
variable (w : StripWeight A)

def pos (z : A) : ℝ≥0∞ := ENNReal.ofReal (w z)
def neg (z : A) : ℝ≥0∞ := ENNReal.ofReal (-w z)

theorem measurable_pos : Measurable w.pos := w.measurable.ennreal_ofReal
theorem measurable_neg : Measurable w.neg := w.measurable.neg.ennreal_ofReal

theorem pos_le (z : A) : w.pos z ≤ ENNReal.ofReal w.bound :=
  ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (w.abs_le z))
theorem neg_le (z : A) : w.neg z ≤ ENNReal.ofReal w.bound :=
  ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (w.abs_le z))

/-- In particular any measurable *set* of marks can be tested; not just a
continuity set for the marginal. -/
def indicator (s : Set A) (hs : MeasurableSet s) : StripWeight A where
  val := s.indicator fun _ => 1
  measurable := measurable_const.indicator hs
  bound := 1
  abs_le z := by by_cases h : z ∈ s <;> simp [h]
end StripWeight

/-- Actual signed integral over a strip in a single sample. -/
def stripIntegral (m : Measure (ℝ × A)) (w : A → ℝ) (a b : ℝ) : ℝ := ∫ p in offsetSlab a b, w p.2 ∂m

theorem stripIntegral_eq_parts (m : Measure (ℝ × A)) (w : StripWeight A) {a b : ℝ}
    (hfin : m (offsetSlab a b) < ∞) : stripIntegral m w a b =
      (stripMass m w.pos a b).toReal - (stripMass m w.neg a b).toReal := by
  apply integral_eq_lintegral_pos_part_sub_lintegral_neg_part
  exact m.integrableOn_of_bounded hfin.ne (w.measurable.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun p => w.abs_le p.2)

variable [AddAction (ℤ × ℤ) Ω] {μ : Measure Ω} {ν : Kernel Ω (ℝ × A)} {v : A → ℝ}

namespace IsStripKernel
variable (K : IsStripKernel μ ν v) (w : StripWeight A)
include K

def posCounts : StripCounts μ := K.counts w.measurable_pos ENNReal.ofReal_lt_top w.pos_le
def negCounts : StripCounts μ := K.counts w.measurable_neg ENNReal.ofReal_lt_top w.neg_le

theorem stripIntegral_ae (a b : ℝ) : ∀ᵐ x ∂μ, stripIntegral (ν x) w a b =
    (K.posCounts w).count a b x - (K.negCounts w).count a b x :=
  (K.ae_finite a b).mono fun x hx => stripIntegral_eq_parts (ν x) w hx

theorem integrable_stripIntegral (a b : ℝ) : Integrable (fun x => stripIntegral (ν x) w a b) μ :=
  (((K.posCounts w).integrable_count a b).sub ((K.negCounts w).integrable_count a b)).congr ((K.stripIntegral_ae w a b).mono fun _ hx => hx.symm)

theorem integral_markMarginal_eq : (∫ z, w z ∂stripMarkMarginal μ ν) = (K.posCounts w).mean - (K.negCounts w).mean := by
  let _ := K.finite_markMarginal
  have hi : Integrable w.val (stripMarkMarginal μ ν) :=
    .of_bound w.measurable.aestronglyMeasurable w.bound (ae_of_all _ w.abs_le)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, StripCounts.mean_eq_lintegral, StripCounts.mean_eq_lintegral]
  exact congrArg₂ (· - ·) (congrArg ENNReal.toReal (lintegral_stripMarkMarginal μ ν w.measurable_pos))
    (congrArg ENNReal.toReal (lintegral_stripMarkMarginal μ ν w.measurable_neg))

variable [MeasurableConstVAdd (ℤ × ℤ) Ω] [IsProbabilityMeasure μ]
variable (h : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
include h

/-- The full real-scale L¹ strip sampler, for a signed static mark weight. -/
theorem tendsto_stripIntegral {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun R : ℝ => ∫ x, |stripIntegral (ν x) w (a*R) (b*R) / R -
      (b-a) * (∫ z, w z ∂stripMarkMarginal μ ν)| ∂μ) atTop (𝓝 0) := by
  let P := K.posCounts w
  let N := K.negCounts w
  have lim (C : StripCounts μ) := (tendsto_L1_iff_integral_abs_sub
    (fun R => (C.integrable_scaled a b R).coeFn_toL1) (integrable_const ((b-a)*C.mean) (μ := μ)).coeFn_toL1).2 (C.tendsto_scaled h hab)
  apply (tendsto_L1_iff_integral_abs_sub _ _).1 ((lim P).sub (lim N))
  · intro R
    refine (Lp.coeFn_sub _ _).trans (((P.integrable_scaled a b R).coeFn_toL1.sub (N.integrable_scaled a b R).coeFn_toL1).trans ?_)
    filter_upwards [K.stripIntegral_ae w (a*R) (b*R)] with x hx
    simp only [Pi.sub_apply, StripCounts.scaled, hx, sub_div, P, N]
  · refine (Lp.coeFn_sub _ _).trans
      (((integrable_const ((b-a)*P.mean) (μ := μ)).coeFn_toL1.sub (integrable_const ((b-a)*N.mean) (μ := μ)).coeFn_toL1).trans ?_)
    exact ae_of_all _ fun _ => by simp only [Pi.sub_apply, K.integral_markMarginal_eq w, mul_sub, P, N]

/-- Simultaneous convergence of the actual signed observations, including
rational intervals and countable families of measurable mark sets. -/
theorem exists_stripIntegral_subseq {J : Type*} [Countable J] (W : J → StripWeight A) {a b : J → ℝ}
    (hab : ∀ j, a j ≤ b j) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ j,
      Tendsto (fun n => stripIntegral (ν x) (W j) (a j * R (k n)) (b j * R (k n)) / R (k n)) atTop
        (𝓝 ((b j-a j) * ∫ z, W j z ∂stripMarkMarginal μ ν)) :=
  exists_subseq_ae_countable_of_integral_abs (fun j n => (K.integrable_stripIntegral (W j) (a j * R n) (b j * R n)).div_const _)
    (fun _ => integrable_const _) (fun j => (K.tendsto_stripIntegral (W j) h (hab j)).comp hR)
end IsStripKernel
end

/-! ## Rescaled empirical offset measures and their local product limit -/

section
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

/-- Change to macroscopic height coordinates, leaving the code untouched. -/
def offsetScale (R : ℝ) (p : ℝ × A) : ℝ × A := (p.1 / R, p.2)

@[fun_prop] theorem measurable_offsetScale (R : ℝ) : Measurable (offsetScale (A := A) R) := by unfold offsetScale; fun_prop

omit [MeasurableSpace A] in
theorem preimage_offsetSlab_scale {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    offsetScale (A := A) R ⁻¹' offsetSlab a b = offsetSlab (a*R) (b*R) := by
  ext p; exact and_congr (le_div_iff₀ hR) (div_lt_iff₀ hR)

/-- `(1/R) (h,z ↦ (h/R,z))_* m`. Only positive `R` enter the limit. -/
def empiricalOffset (m : Measure (ℝ × A)) (R : ℝ) : Measure (ℝ × A) :=
  ENNReal.ofReal R⁻¹ • m.map (offsetScale R)

theorem empiricalOffset_finite {m : Measure (ℝ × A)} (hm : ∀ a b, m (offsetSlab a b) < ∞) (R a b : ℝ) :
    empiricalOffset m R (offsetSlab a b) < ∞ := by
  by_cases hR : 0 < R
  · rw [empiricalOffset, Measure.smul_apply, Measure.map_apply (measurable_offsetScale R) (measurableSet_offsetSlab a b),
      preimage_offsetSlab_scale hR]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hm _ _)
  · simp [empiricalOffset, ENNReal.ofReal_of_nonpos (inv_nonpos.mpr (le_of_not_gt hR))]

theorem stripIntegral_empiricalOffset (m : Measure (ℝ × A)) (w : StripWeight A) {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    stripIntegral (empiricalOffset m R) w a b = stripIntegral m w (a*R) (b*R) / R := by
  have hw : Measurable (fun p : ℝ × A => w p.2) := w.measurable.comp measurable_snd
  rw [stripIntegral, empiricalOffset, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hR.le),
    setIntegral_map (measurableSet_offsetSlab _ _) hw.aestronglyMeasurable (measurable_offsetScale R).aemeasurable,
    preimage_offsetSlab_scale hR, div_eq_inv_mul]; rfl

/-- Deterministic, locally finite in height, generally *not* a probability. -/
def stripLimitMeasure (μ : Measure Ω) (ν : Kernel Ω (ℝ × A)) : Measure (ℝ × A) := volume.prod (stripMarkMarginal μ ν)

theorem stripIntegral_prod (ρ : Measure A) [IsFiniteMeasure ρ] (w : A → ℝ) {a b : ℝ} (hab : a ≤ b) :
    stripIntegral (volume.prod ρ) w a b = (b-a) * ∫ z, w z ∂ρ := by
  rw [stripIntegral, show offsetSlab a b = Ico a b ×ˢ (univ : Set A) from prod_univ.symm,
    ← Measure.prod_restrict, Measure.restrict_univ, integral_fun_snd, measureReal_restrict_apply_univ, Real.volume_real_Ico_of_le hab,
    smul_eq_mul]

theorem stripIntegral_indicator (m : Measure (ℝ × A)) (a b : ℝ) {s : Set A} (hs : MeasurableSet s) :
    stripIntegral m (StripWeight.indicator s hs) a b = m.real (Ico a b ×ˢ s) := by
  have e : (fun p : ℝ × A => StripWeight.indicator s hs p.2) = (Prod.snd ⁻¹' s).indicator (1 : ℝ × A → ℝ) := by
    ext p; by_cases hp : p.2 ∈ s <;> simp [StripWeight.indicator, hp]
  rw [stripIntegral, e, integral_indicator_one (hs.preimage measurable_snd), measureReal_restrict_apply (hs.preimage measurable_snd)]
  congr 1; ext p; exact and_comm

variable [AddAction (ℤ × ℤ) Ω] [MeasurableConstVAdd (ℤ × ℤ) Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Kernel Ω (ℝ × A)} {v : A → ℝ}

namespace IsStripKernel
variable (K : IsStripKernel μ ν v) (h : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
include K h

/-- Pathwise rectangle criterion for countable families, with no conditions
on the boundaries of the mark sets. -/
theorem exists_empiricalOffset_rect_subseq {J : Type*} [Countable J] {a b : J → ℝ} (s : J → Set A)
    (hs : ∀ j, MeasurableSet (s j)) (hab : ∀ j, a j ≤ b j) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ j,
      Tendsto (fun n => (empiricalOffset (ν x) (R (k n))).real (Ico (a j) (b j) ×ˢ s j)) atTop
        (𝓝 ((stripLimitMeasure μ ν).real (Ico (a j) (b j) ×ˢ s j))) := by
  let _ := K.finite_markMarginal
  obtain ⟨k, hk, he⟩ := K.exists_stripIntegral_subseq h (fun j => StripWeight.indicator (s j) (hs j)) hab hR
  refine ⟨k, hk, he.mono fun x hx j => ?_⟩
  rw [← stripIntegral_indicator _ _ _ (hs j), stripLimitMeasure, stripIntegral_prod _ _ (hab j)]
  refine (hx j).congr' ?_
  filter_upwards [(hR.comp hk.tendsto_atTop).eventually_gt_atTop 0] with n hn
  exact (stripIntegral_empiricalOffset _ _ hn _ _).symm.trans (stripIntegral_indicator _ _ _ (hs j))
end IsStripKernel
end

/-! ## Weak local convergence along one deterministic sequence -/

section Criterion
variable {A : Type*} [TopologicalSpace A] [SecondCountableTopology A]

private def markCut (F : Finset (countableBasis A)) : Set A := ⋂ u ∈ F, (u : Set A)

private theorem isOpen_markCut (F : Finset (countableBasis A)) : IsOpen (markCut F) :=
  isOpen_biInter_finset fun u _ => isOpen_of_mem_countableBasis u.property

private theorem pi_markCut : IsPiSystem (range (markCut (A := A))) := by
  classical
  rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ _
  refine ⟨F ∪ G, ?_⟩
  ext z; simp only [markCut, mem_iInter, Finset.mem_union, mem_inter_iff]; grind

variable [MeasurableSpace A] [OpensMeasurableSpace A]

/-- A finite-measure rectangle criterion, including the case of a zero
limit. In the positive case we apply Mathlib's probability π-system
criterion only *after* proving convergence of the total masses. -/
private theorem weak_of_rects {M : ℕ → FiniteMeasure (ℝ × A)} {m : FiniteMeasure (ℝ × A)}
    (hmass : Tendsto (fun n => (M n : Measure (ℝ × A)).real univ) atTop (𝓝 ((m : Measure (ℝ × A)).real univ)))
    (hrect : ∀ (q r : ℚ) (F : Finset (countableBasis A)), Tendsto
      (fun n => (M n : Measure (ℝ × A)).real (Ico (q:ℝ) (r:ℝ) ×ˢ markCut F)) atTop
      (𝓝 ((m : Measure (ℝ × A)).real (Ico (q:ℝ) (r:ℝ) ×ˢ markCut F)))) : Tendsto M atTop (𝓝 m) := by
  have hm : Tendsto (fun n => (M n).mass) atTop (𝓝 m.mass) := NNReal.tendsto_coe.mp hmass
  rcases eq_or_ne m 0 with rfl | hn
  · exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hm
  have hn' := m.mass_nonzero_iff.mpr hn
  have : Nonempty (ℝ × A) := ⟨(nonempty_of_measure_ne_zero ((m.null_iff_toMeasure_null univ).not.mp hn')).choose⟩
  apply (FiniteMeasure.tendsto_normalize_iff_tendsto hn).mp ⟨?_, hm⟩
  apply ((isPiSystem_Ico ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)).prod pi_markCut).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨_, ⟨q,r,_,rfl⟩, _, ⟨F,rfl⟩, rfl⟩
    exact measurableSet_Ico.prod (isOpen_markCut F).measurableSet
  · rintro U hU ⟨x,z⟩ hxz
    obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds hxz)
    obtain ⟨c,d,hx,hcd⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
    obtain ⟨q,hcq,hqx⟩ := exists_rat_btwn hx.1
    obtain ⟨r,hxr,hrd⟩ := exists_rat_btwn hx.2
    obtain ⟨B,hB,hz,hBt⟩ := (isBasis_countableBasis A).mem_nhds_iff.mp ht
    have hcut : markCut ({⟨B,hB⟩} : Finset (countableBasis A)) = B := by simp [markCut]
    refine ⟨Ico (q:ℝ) (r:ℝ) ×ˢ B, ⟨_, ⟨q,r,hqx.trans hxr,rfl⟩, _, ⟨_,hcut⟩, rfl⟩,
      prod_mem_nhds (mem_of_superset (Ioo_mem_nhds hqx hxr) Ioo_subset_Ico_self) ((isOpen_of_mem_countableBasis hB).mem_nhds hz), ?_⟩
    exact (prod_mono (fun y hy => hcd ⟨hcq.trans_le hy.1, hy.2.trans hrd⟩) hBt).trans hst
  · rintro _ ⟨_, ⟨q,r,_,rfl⟩, _, ⟨F,rfl⟩, rfl⟩
    rw [m.normalize_eq_of_nonzero hn]
    have ht := (hm.inv₀ hn').mul (NNReal.tendsto_coe.mp (hrect q r F))
    refine ht.congr' ?_
    filter_upwards [hm.eventually_ne hn'] with n hmn
    exact ((M n).normalize_eq_of_nonzero ((M n).mass_nonzero_iff.mp hmn) _).symm
end Criterion

variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

private theorem real_restrict_rect (m : Measure (ℝ × A)) {s : Set A} (hs : MeasurableSet s) (a b c d : ℝ) :
    (m.restrict (offsetSlab a b)).real (Ico c d ×ˢ s) = m.real (Ico (max c a) (min d b) ×ˢ s) := by
  rw [measureReal_restrict_apply (measurableSet_Ico.prod hs),
    show offsetSlab a b = Ico a b ×ˢ (univ : Set A) from prod_univ.symm, prod_inter_prod, Ico_inter_Ico, inter_univ]

private theorem Ico_max_right (a b : ℝ) : Ico a (max a b) = Ico a b := by grind

variable [AddAction (ℤ × ℤ) Ω] {μ : Measure Ω} {ν : Kernel Ω (ℝ × A)} {v : A → ℝ}

namespace IsStripKernel
variable (K : IsStripKernel μ ν v)
include K

theorem limit_finite (a b : ℝ) : stripLimitMeasure μ ν (offsetSlab a b) < ∞ := by
  let _ := K.finite_markMarginal
  rw [stripLimitMeasure, show offsetSlab a b = Ico a b ×ˢ (univ : Set A) from prod_univ.symm, Measure.prod_prod, Real.volume_Ico]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

variable [MeasurableConstVAdd (ℤ × ℤ) Ω] [IsProbabilityMeasure μ]
  [TopologicalSpace A] [SecondCountableTopology A] [OpensMeasurableSpace A]
  (h : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
include h

/-- Local weak convergence of the *finite restrictions*, expressed by all
bounded continuous tests on the product. One subsequence for all prescribed
windows; no common-null-set issue involving uncountably many functions. -/
theorem exists_localWeak_subseq {J : Type*} [Countable J] (a b : J → ℝ) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ j, ∀ f : (ℝ × A) →ᵇ ℝ,
      Tendsto (fun n => ∫ p in offsetSlab (a j) (b j), f p ∂empiricalOffset (ν x) (R (k n))) atTop
        (𝓝 (∫ p in offsetSlab (a j) (b j), f p ∂stripLimitMeasure μ ν)) := by
  let I := J × ℚ × ℚ × Finset (countableBasis A)
  let lo (i : I) := max (i.2.1 : ℝ) (a i.1)
  let hi (i : I) := min (i.2.2.1 : ℝ) (b i.1)
  let s (i : I) := markCut i.2.2.2
  obtain ⟨k, hk, he⟩ := K.exists_empiricalOffset_rect_subseq h s (fun i => (isOpen_markCut _).measurableSet)
    (a := lo) (b := fun i => max (lo i) (hi i)) (fun _ => le_max_left ..) hR
  simp only [Ico_max_right] at he
  refine ⟨k, hk, ?_⟩
  filter_upwards [he, K.ae_locallyFinite] with x hx hfin j
  let E n := empiricalOffset (ν x) (R (k n))
  let L := stripLimitMeasure μ ν
  let M n : FiniteMeasure (ℝ × A) := ⟨(E n).restrict (offsetSlab (a j) (b j)),
    isFiniteMeasure_restrict.mpr (empiricalOffset_finite hfin _ _ _).ne⟩
  let m : FiniteMeasure (ℝ × A) := ⟨L.restrict (offsetSlab (a j) (b j)), isFiniteMeasure_restrict.mpr (K.limit_finite _ _).ne⟩
  apply (FiniteMeasure.tendsto_iff_forall_integral_tendsto (μs := M) (μ := m)).mp
  apply weak_of_rects
  · obtain ⟨q,hq⟩ := exists_rat_lt (a j)
    obtain ⟨r,hr⟩ := exists_rat_gt (b j)
    have hh := hx (j,q,r,∅)
    simpa only [M, m, FiniteMeasure.toMeasure_mk, measureReal_restrict_apply_univ, lo, hi, s, max_eq_right hq.le,
      min_eq_right hr.le, markCut, Finset.notMem_empty, iInter_false, iInter_univ, prod_univ, offsetSlab, E, L] using hh
  · intro q r F
    simpa only [M, m, FiniteMeasure.toMeasure_mk, real_restrict_rect _ (isOpen_markCut F).measurableSet] using hx (j,q,r,F)
end IsStripKernel
end E101.Stationary
