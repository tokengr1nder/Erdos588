/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Stationary.Stable
public import Mathlib.MeasureTheory.Measure.Support
public import Submission.E101.Process.Encode
public import Submission.E101.Stationary.ErgComponent

@[expose] public section

/-!
# Uniform finite-window orbit laws

Choose an **origin** uniformly in `W` and read `shift g x`. Distinct origins
which give the same state still contribute separately. There is no action on
measures, stationarity, freeness or topology required to define `orbitLaw`.
-/

namespace E101.Process
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal Pointwise symmDiff BoundedContinuousFunction
variable {G X : Type*} [MeasurableSpace X]

/-- The law of a uniform translate of a fixed state. -/
noncomputable def orbitLaw (shift : G → X → X) (W : Finset G) (hW : W.Nonempty) (x : X) :
    ProbabilityMeasure X :=
  ⟨Stationary.finsetLawAverage W (fun g ↦ Measure.dirac (shift g x)), ⟨by
    simp only [Stationary.finsetLawAverage, Measure.smul_apply, Measure.finsetSum_apply, measure_univ,
      Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hW.card_pos.ne') (by finiteness)⟩⟩

section Evaluation
variable [MeasurableSingletonClass X] (shift : G → X → X) (W : Finset G) (hW : W.Nonempty) (x : X)

/-- Every real observation is integrable under the finite empirical law. -/
theorem integrable_orbitLaw (f : X → ℝ) : Integrable f (orbitLaw shift W hW x : Measure X) := by
  apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast hW.card_pos.ne'))
  exact integrable_finsetSum_measure.mpr fun g _ ↦ integrable_dirac (by finiteness)

theorem integral_orbitLaw (f : X → ℝ) :
    ∫ z, f z ∂(orbitLaw shift W hW x : Measure X) = (∑ g ∈ W, f (shift g x)) / W.card := by
  rw [orbitLaw, ProbabilityMeasure.coe_mk, Stationary.integral_finsetLawAverage, div_eq_inv_mul]
  · simp only [integral_dirac]
  · exact fun _ _ ↦ integrable_dirac (by finiteness)

open scoped Classical in
/-- Event probabilities count origins, not distinct states in the event. -/
theorem orbitLaw_apply (A : Set X) : (orbitLaw shift W hW x : Measure X) A =
    ((W.filter (fun g ↦ shift g x ∈ A)).card : ℝ≥0∞) / W.card := by
  simp only [orbitLaw, ProbabilityMeasure.coe_mk, Stationary.finsetLawAverage, Measure.smul_apply,
    Measure.finsetSum_apply, Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, Finset.sum_boole,
    smul_eq_mul, ENNReal.div_eq_inv_mul]

open scoped Classical in
theorem orbitLaw_apply_eq_zero {A : Set X} (hA : ∀ g ∈ W, shift g x ∉ A) :
    (orbitLaw shift W hW x : Measure X) A = 0 := by simp_all [orbitLaw_apply]
end Evaluation

variable [AddGroup G] [DecidableEq G]

/-- Counting-measure Følner hypothesis in the same units as the finite-sum defect. -/
def VanishingBoundary (W : ℕ → Finset G) : Prop :=
  ∀ g : G, Tendsto (fun n ↦ (((g +ᵥ W n) ∆ W n).card : ℝ) / (W n).card) atTop (𝓝 0)

/-- Rerooting an observation costs at most boundary/volume times its sup bound.
Only the composition law of the action is needed. -/
theorem norm_integral_shift_sub_le [MeasurableSingletonClass X] (shift : G → X → X)
    (hadd : ∀ g k z, shift (g + k) z = shift g (shift k z))
    (W : Finset G) (hW : W.Nonempty) (x : X) (g : G) (f : X → ℝ) {M : ℝ} (hf : ∀ z, ‖f z‖ ≤ M) :
    ‖(∫ z, f (shift g z) ∂(orbitLaw shift W hW x : Measure X)) -
      ∫ z, f z ∂(orbitLaw shift W hW x : Measure X)‖ ≤ (((g +ᵥ W) ∆ W).card / (W.card : ℝ)) * M := by
  let w k := f (shift k x)
  have hreindex : ∑ k ∈ W, f (shift g (shift k x)) = ∑ k ∈ g +ᵥ W, w k := by
    simp only [Finset.vadd_finset_def, vadd_eq_add, Finset.sum_image (add_right_injective g).injOn,
      w, hadd]
  rw [integral_orbitLaw, integral_orbitLaw, hreindex, ← sub_div, norm_div,
    Real.norm_natCast, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (Stationary.norm_sub_sum_le_symmDiff (g +ᵥ W) W w
    (fun k ↦ hf (shift k x))) (Nat.cast_nonneg _)

/-! ## The lower semicontinuous moment inequality for weak convergence -/

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [HasOuterApproxClosed X] {p : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}

/-- Real-valued nonnegative lower semicontinuous tests, evaluated with the extended integral. -/
theorem weak_lintegral_ofReal_le_liminf (hp : Tendsto p atTop (𝓝 μ)) {f : X → ℝ}
    (hf : LowerSemicontinuous f) (hn : ∀ z, 0 ≤ f z) :
    ∫⁻ z, ENNReal.ofReal (f z) ∂(μ : Measure X) ≤
      atTop.liminf (fun n ↦ ∫⁻ z, ENNReal.ofReal (f z) ∂(p n : Measure X)) := by
  simp_rw [lintegral_eq_lintegral_meas_lt _ (.of_forall hn) hf.measurable.aemeasurable]
  exact (lintegral_mono (fun t ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp
    (hf.isOpen_preimage t))).trans (lintegral_liminf_le fun n ↦ Antitone.measurable
      (fun s t hst ↦ measure_mono (fun z hz ↦ lt_of_le_of_lt hst hz)))

/-- With a finite uniform real bound on nonnegative expectations, the limiting
real observable is actually integrable (not merely bounded in the convention
assigning integral zero to non-integrable functions). -/
theorem weak_integrable_integral_le (hp : Tendsto p atTop (𝓝 μ)) {f : X → ℝ}
    (hf : LowerSemicontinuous f) (hn : ∀ z, 0 ≤ f z) (hi : ∀ n, Integrable f (p n : Measure X))
    {b : ℝ} (hb : ∀ᶠ n in atTop, ∫ z, f z ∂(p n : Measure X) ≤ b) :
    Integrable f (μ : Measure X) ∧ (∫ z, f z ∂(μ : Measure X)) ≤ b := by
  have hbd : ∀ᶠ n in atTop, (∫⁻ z, ENNReal.ofReal (f z) ∂(p n : Measure X)) ≤ ENNReal.ofReal b := by
    filter_upwards [hb] with n h
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall hn)]
    exact ENNReal.ofReal_le_ofReal h
  have h := (weak_lintegral_ofReal_le_liminf hp hf hn).trans ((liminf_le_liminf hbd).trans_eq (liminf_const _))
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hf.measurable.aestronglyMeasurable (.of_forall hn)).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hn) hf.measurable.aestronglyMeasurable]
  obtain ⟨n, hnb⟩ := hb.exists
  exact ENNReal.toReal_le_of_le_ofReal ((integral_nonneg hn).trans hnb) h

/-! ## Weak limits of finite-window orbit probabilities -/

variable {X G : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- One weakly converging subsequence of the given empirical laws, invariant under *all*
translations. No claim that its limit is ergodic. -/
structure IsOrbitLimit (shift : G → X → X) (W : ℕ → Finset G) (hW : ∀ n, (W n).Nonempty)
    (x : ℕ → X) (s : ℕ → ℕ) (μ : ProbabilityMeasure X) : Prop where
  strictMono : StrictMono s
  weak : Tendsto (fun j ↦ orbitLaw shift (W (s j)) (hW (s j)) (x (s j))) atTop (𝓝 μ)
  invariant : ∀ g, MeasurePreserving (shift g) (μ : Measure X) μ

section Extraction
variable [AddGroup G] [DecidableEq G] [MetrizableSpace X] (shift : G → X → X)
  (hc : ∀ g, Continuous (shift g)) (hadd : ∀ g k z, shift (g + k) z = shift g (shift k z))
  (W : ℕ → Finset G) (hW : ∀ n, (W n).Nonempty) (hboundary : VanishingBoundary W) (x : ℕ → X)

include hc hadd hboundary

/-- Compact metrizable Borel state space, arbitrary nonempty finite Følner windows,
and varying deterministic seeds. No invariant probability is assumed. -/
theorem exists_orbitLimit [CompactSpace X] :
    ∃ s μ, IsOrbitLimit shift W hW x s μ := by
  obtain ⟨μ, s, hs, hw⟩ := CompactSpace.tendsto_subseq (fun n ↦ orbitLaw shift (W n) (hW n) (x n))
  refine ⟨s, μ, hs, hw, fun g ↦ ⟨(hc g).measurable, ?_⟩⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (hc g).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw
  let fg := f.compContinuous ⟨shift g, hc g⟩
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ((ht fg).sub (ht f)) (squeeze_zero_norm'
    (a := fun j ↦ (((g +ᵥ W (s j)) ∆ W (s j)).card / ((W (s j)).card : ℝ)) * ‖f‖) ?_ ?_)
  · exact .of_forall fun j ↦ norm_integral_shift_sub_le shift hadd (W (s j)) (hW (s j))
      (x (s j)) g f f.norm_coe_le_norm
  · simpa only [Function.comp_apply, zero_mul] using ((hboundary g).comp hs.tendsto_atTop).mul_const ‖f‖
end Extraction

/-- Closure of the actually sampled translates, discarding all samples before `N`.
At `N = 0` this is the closed union-of-orbits hull (restricted to the windows). -/
def orbitTailClosure (shift : G → X → X) (W : ℕ → Finset G) (x : ℕ → X) (N : ℕ) : Set X :=
  closure {z | ∃ n ≥ N, ∃ g ∈ W n, shift g (x n) = z}

namespace IsOrbitLimit
variable {shift : G → X → X} {W : ℕ → Finset G} {hW : ∀ n, (W n).Nonempty}
  {x : ℕ → X} {s : ℕ → ℕ} {μ : ProbabilityMeasure X} (h : IsOrbitLimit shift W hW x s μ)

include h

section Support
variable [MetrizableSpace X]

/-- The complement is an open null event for all sufficiently late empirical laws. -/
theorem ae_mem_orbitTailClosure (N : ℕ) : ∀ᵐ z ∂(μ : Measure X), z ∈ orbitTailClosure shift W x N := by
  classical
  apply mem_ae_iff.mpr
  let C := orbitTailClosure shift W x N
  have ho : IsOpen Cᶜ := isClosed_closure.isOpen_compl
  have hzero : ∀ᶠ j in atTop,
      (orbitLaw shift (W (s j)) (hW (s j)) (x (s j)) : Measure X) Cᶜ = 0 := by
    filter_upwards [h.strictMono.tendsto_atTop.eventually_ge_atTop N] with j hj
    exact orbitLaw_apply_eq_zero _ _ _ _ fun g hg hn ↦ hn (subset_closure ⟨s j, hj, g, hg, rfl⟩)
  exact nonpos_iff_eq_zero.mp ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.weak ho).trans_eq
    ((liminf_congr hzero).trans (liminf_const _)))
end Support

/-- Weak convergence reads every fixed continuous score on this one subsequence. -/
theorem tendsto_integral [CompactSpace X] {f : X → ℝ} (hf : Continuous f) :
    Tendsto (fun j ↦ ∫ z, f z ∂(orbitLaw shift (W (s j)) (hW (s j)) (x (s j)) : Measure X))
      atTop (𝓝 (∫ z, f z ∂(μ : Measure X))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.weak (.mkOfCompact ⟨f, hf⟩)

/-- An eventual live-score lower bound passes without any loss. -/
theorem integral_ge [CompactSpace X] {f : X → ℝ} (hf : Continuous f) {b : ℝ}
    (hb : ∀ᶠ n in atTop, b ≤ ∫ z, f z ∂(orbitLaw shift (W n) (hW n) (x n) : Measure X)) :
    b ≤ ∫ z, f z ∂(μ : Measure X) :=
  ge_of_tendsto (h.tendsto_integral hf) (h.strictMono.tendsto_atTop.eventually hb)

/-- Real-valued nonnegative counts with a finite budget remain integrable. -/
theorem integrable_integral_le [MetrizableSpace X] {f : X → ℝ} (hf : LowerSemicontinuous f)
    (hn : ∀ z, 0 ≤ f z) {b : ℝ}
    (hb : ∀ᶠ n in atTop, (∫ z, f z ∂(orbitLaw shift (W n) (hW n) (x n) : Measure X)) ≤ b) :
    Integrable f (μ : Measure X) ∧ (∫ z, f z ∂(μ : Measure X)) ≤ b :=
  weak_integrable_integral_le h.weak hf hn (fun j ↦ integrable_orbitLaw shift (W (s j)) _ _ f)
    (h.strictMono.tendsto_atTop.eventually hb)
end IsOrbitLimit

/-! ## The encoder uses exactly the centered Følner windows of the orbit theorem -/

/-- The existing product measurable space is the Borel space of the product topology. -/
instance Code.instStandardBorelSpace : StandardBorelSpace Code := by
  let := metrizableSpaceMetric Code
  infer_instance

end E101.Process

/-! ## Interface to stationary and ergodic lattice laws -/
namespace E101.Process.IsOrbitLimit
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {shift : (ℤ × ℤ) → X → X} {W : ℕ → Finset (ℤ × ℤ)} {hW : ∀ n, (W n).Nonempty}
  {x : ℕ → X} {s : ℕ → ℕ} {μ : ProbabilityMeasure X} (h : IsOrbitLimit shift W hW x s μ)

include h

/-- Both generator invariances for the *same* law. -/
theorem pairInvariant : Stationary.PairInvariant (shift (1, 0)) (shift (0, 1)) (μ : Measure X) :=
  ⟨h.invariant (1, 0), h.invariant (0, 1)⟩

/-- Optional ergodic selection, **after** weak extraction. One score can be
kept at least as large, and all tail hulls and finiteness of countably many
moments are retained. The component need not itself be a weak limit of the
orbit laws, and need not retain every numerical moment bound. -/
theorem exists_pairErgodic [MetrizableSpace X] [StandardBorelSpace X]
    {ι : Type*} [Countable ι] {count : ι → X → ℝ≥0∞} (hm : ∀ i, Measurable (count i))
    (hfin : ∀ i, ∫⁻ z, count i z ∂(μ : Measure X) < ∞) {score : X → ℝ}
    (hf : Integrable score (μ : Measure X)) :
    ∃ ν : ProbabilityMeasure X, Stationary.PairErgodic (shift (1, 0)) (shift (0, 1)) (ν : Measure X) ∧
      (∫ z, score z ∂(μ : Measure X)) ≤ (∫ z, score z ∂(ν : Measure X)) ∧
      (∀ N, (ν : Measure X).support ⊆ orbitTailClosure shift W x N) ∧
      (∀ i, ∫⁻ z, count i z ∂(ν : Measure X) < ∞) := by
  let H := h.pairInvariant
  have hulls := ae_all_iff.2 (fun N ↦ H.ae_component_of_ae (h.ae_mem_orbitTailClosure N))
  obtain ⟨c, ⟨he, hsrc, hcnt⟩, _, hscore⟩ := H.exists_component_ge_of_ae hf
    (H.ae_component_ergodic.and (hulls.and (H.ae_component_lintegral_lt_top hm hfin)))
  exact ⟨⟨H.componentKernel c, inferInstance⟩, he, hscore,
    fun N ↦ Measure.support_subset_of_isClosed isClosed_closure (hsrc N), hcnt⟩
end E101.Process.IsOrbitLimit

/-! ## Stationary weak limits of uniformly translated finite diagrams -/
namespace E101.Process
open MeasureTheory Topology Filter TopologicalSpace
open scoped ENNReal

variable {gap c B : ℝ}

/-- Specialization of the generic limit, not a new stationarity assumption. -/
abbrev IsRootLawLimit (S : ℕ → Restart.Sample gap c B) (s : ℕ → ℕ) (μ : ProbabilityMeasure Code) :=
  IsOrbitLimit Code.shift (fun n ↦ rootWindow (S n).L) (fun n ↦ rootWindow_nonempty (S n).L)
    (fun n ↦ encode (S n)) s μ

theorem exists_rootLaw_limit (S : ℕ → Restart.Sample gap c B) (hL : Tendsto (fun n ↦ (S n).L) atTop atTop) :
    ∃ s μ, IsRootLawLimit S s μ :=
  exists_orbitLimit Code.shift Code.continuous_shift (fun g k z ↦ Code.shift_add z g k) _ _
    (fun g ↦ (tendsto_rootWindow_boundary g).comp hL) _

namespace IsRootLawLimit
variable {S : ℕ → Restart.Sample gap c B} {s : ℕ → ℕ} {μ : ProbabilityMeasure Code} (h : IsRootLawLimit S s μ)
include h

theorem live_lower : c / 49 ≤ ∫ z, liveAtZero z ∂(μ : Measure Code) :=
  h.integral_ge continuous_liveAtZero (.of_forall fun n ↦ integral_rootLaw_live_lower (S n))

/-- For every strip width and finite test window, not just a preselected list. -/
theorem integrable_distinct_le {M : ℝ} (hM : 0 ≤ M) (F : Finset Flag) :
    Integrable (fun z ↦ (distinct z M F : ℝ)) (μ : Measure Code) ∧
      (∫ z, (distinct z M F : ℝ) ∂(μ : Measure Code)) ≤ B * (M + 1) :=
  h.integrable_integral_le (lowerSemicontinuous_real_distinct M F) (fun _ ↦ Nat.cast_nonneg _)
    (.of_forall fun n ↦ integral_rootLaw_distinct_le (S n) hM F)

/-- Even the supremum over *all* finite flag windows has the same mean budget.
The finite tests form a countable directed family (combine two windows by union). -/
theorem lintegral_iSup_distinct_le {M : ℝ} (hM : 0 ≤ M) :
    (∫⁻ z, ⨆ F : Finset Flag, (distinct z M F : ℝ≥0∞) ∂(μ : Measure Code)) ≤ ENNReal.ofReal (B * (M + 1)) := by
  rw [lintegral_iSup_directed_of_measurable]
  · refine iSup_le fun F ↦ ?_
    obtain ⟨hi, hbd⟩ := h.integrable_distinct_le hM F
    have he := ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun z ↦ Nat.cast_nonneg (distinct z M F))
    simp only [ENNReal.ofReal_natCast] at he
    exact he.symm.trans_le (ENNReal.ofReal_le_ofReal hbd)
  · exact fun F ↦ (continuous_of_discreteTopology : Continuous (Nat.cast : ℕ → ℝ≥0∞)).measurable.comp
      (lowerSemicontinuous_distinct M F).measurable
  · exact fun F H ↦ ⟨F ∪ H, fun _ ↦ Nat.cast_le.mpr (distinct_mono Finset.subset_union_left),
      fun _ ↦ Nat.cast_le.mpr (distinct_mono Finset.subset_union_right)⟩
end IsRootLawLimit
end E101.Process
