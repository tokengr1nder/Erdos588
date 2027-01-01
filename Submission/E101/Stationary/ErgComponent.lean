/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.Tactic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Dynamics.Ergodic.Extreme
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Dynamics.Ergodic.Action.Basic

@[expose] public section

/-!
# Invariant mass probes

For a measurable set `s` we construct a measurable, jointly a.e.-invariant
real observable. On a single conull Borel set it reads the mass of `s` for
**any** finite invariant measure carried there (not necessarily absolutely
continuous with respect to the original law). This last quantifier is what
makes it possible to use the observable after disintegration.

The construction uses Hilbert projection, not a pointwise ergodic theorem.
Start with the indicator and consider bounded measurable tests having the
correct integral for every finite stationary law. They form a convex set
stable under both pullbacks. Its `L²(μ)` closure has a unique minimum-norm
point; isometry of each pullback fixes this point. Bounded tests approach it
along a pointwise a.e. convergent subsequence. Dominated convergence now
reads masses, including for restrictions of component laws.
-/

namespace E101.Stationary
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped Topology ENNReal MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
variable {X : Type*} [MeasurableSpace X]

/-- Invariance is required for both generators, not ergodicity for either one. -/
structure PairInvariant (t y : X → X) (μ : Measure X) : Prop where
  time : MeasurePreserving t μ μ
  space : MeasurePreserving y μ μ

/-- Joint ergodicity, testing measurable sets invariant **modulo null sets**
under both generators. For commuting bimeasurable automorphisms this is the
invariant-event criterion for their `ℤ²` action. -/
structure PairErgodic (t y : X → X) (μ : Measure X) : Prop extends PairInvariant t y μ where
  trivial : ∀ s : Set X, MeasurableSet s → t ⁻¹' s =ᵐ[μ] s → y ⁻¹' s =ᵐ[μ] s →
    μ s = 0 ∨ μ sᶜ = 0

/-- The law of the integral of a probe holds on its conull good set, even
under a different finite stationary law. -/
structure MassProbe (t y : X → X) (μ : Measure X) (s : Set X) where
  value : X → ℝ
  measurable : Measurable value
  time_eq : value ∘ t =ᵐ[μ] value
  space_eq : value ∘ y =ᵐ[μ] value
  good : Set X
  measurable_good : MeasurableSet good
  ae_good : ∀ᵐ x ∂μ, x ∈ good
  read : ∀ (ν : Measure X) [IsFiniteMeasure ν], PairInvariant t y ν →
    (∀ᵐ x ∂ν, x ∈ good) → ∫ x, value x ∂ν = ν.real s

private structure Test (t y : X → X) (s : Set X) (f : X → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, ‖f x‖ ≤ 1
  mass : ∀ (ν : Measure X) [IsFiniteMeasure ν], PairInvariant t y ν → ∫ x, f x ∂ν = ν.real s

variable {t y : X → X} {s : Set X} {f g : X → ℝ} {μ : Measure X}

private theorem Test.integrable (h : Test t y s f) (ν : Measure X) [IsFiniteMeasure ν] :
    Integrable f ν :=
  memLp_one_iff_integrable.mp (MemLp.of_bound h.meas.aestronglyMeasurable 1 (ae_of_all _ h.bound))

private theorem Test.mix (hf : Test t y s f) (hg : Test t y s g) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : Test t y s (a • f + b • g) where
  meas := (measurable_const.mul hf.meas).add (measurable_const.mul hg.meas)
  bound x := calc
    ‖a • f x + b • g x‖ ≤ ‖a • f x‖ + ‖b • g x‖ := norm_add_le _ _
    _ = a * ‖f x‖ + b * ‖g x‖ := by simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr <;> first | exact hf.bound x | exact hg.bound x
    _ = 1 := by simpa using hab
  mass ν _ h := by
    change (∫ x, a * f x + b * g x ∂ν) = _
    rw [integral_add ((hf.integrable ν).const_mul a) ((hg.integrable ν).const_mul b),
      integral_const_mul, integral_const_mul, hf.mass ν h, hg.mass ν h, ← add_mul, hab, one_mul]

private theorem Test.precomp (hf : Test t y s f) {T : X → X} (hm : Measurable T)
    (hT : ∀ (ν : Measure X) [IsFiniteMeasure ν], PairInvariant t y ν → MeasurePreserving T ν ν) :
    Test t y s (f ∘ T) where
  meas := hf.meas.comp hm
  bound x := hf.bound (T x)
  mass ν _ h := calc
    ∫ x, f (T x) ∂ν = ∫ x, f x ∂ν.map T :=
      (integral_map hm.aemeasurable hf.meas.aestronglyMeasurable).symm
    _ = ν.real s := by rw [(hT ν h).map_eq, hf.mass ν h]

/-- Equal-distance minimizers in the real Hilbert projection theorem coincide. -/
private theorem minimizer_unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} (hK : Convex ℝ K) {v w : H} (hv : v ∈ K) (hw : w ∈ K)
    (hvmin : ‖(0 : H) - v‖ = ⨅ z : K, ‖(0 : H) - z‖) (hn : ‖w‖ = ‖v‖) : w = v := by
  have hwmin : ‖(0 : H) - w‖ = ⨅ z : K, ‖(0 : H) - z‖ := by simpa [hn] using hvmin
  have hvw := (norm_eq_iInf_iff_real_inner_le_zero hK hv).mp hvmin w hw
  have hwv := (norm_eq_iInf_iff_real_inner_le_zero hK hw).mp hwmin v hv
  rw [← neg_sub (w : H) v] at hwv
  simp only [zero_sub, inner_neg_left, inner_neg_right, neg_neg] at hvw hwv
  have hle : ‖w - v‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w - v)]))

/-- Existence of a mass probe requires only a finite invariant measure,
not invertibility, commutation, a topology on `X`, or a convergence assumption. -/
theorem exists_massProbe [IsFiniteMeasure μ] (hμ : PairInvariant t y μ) (hs : MeasurableSet s) :
    Nonempty (MassProbe t y μ s) := by
  classical
  let C : Set (Lp ℝ 2 μ) := {u | ∃ f : X → ℝ, Test t y s f ∧ ⇑u =ᵐ[μ] f}
  have hi : Test t y s (s.indicator 1) :=
    ⟨measurable_const.indicator hs, fun x => by by_cases hx : x ∈ s <;> simp [hx],
      fun _ _ _ => integral_indicator_one hs⟩
  have hL : MemLp (s.indicator (1 : X → ℝ)) 2 μ :=
    MemLp.of_bound hi.meas.aestronglyMeasurable 1 (ae_of_all _ hi.bound)
  have hne : C.Nonempty := ⟨hL.toLp _, _, hi, hL.coeFn_toLp⟩
  have hcv : Convex ℝ C := by
    rintro u ⟨f, hf, hu⟩ v ⟨g, hg, hv⟩ a b ha hb hab
    refine ⟨_, hf.mix hg ha hb hab, ?_⟩
    exact (Lp.coeFn_add _ _).trans (((Lp.coeFn_smul a u).trans (hu.const_smul a)).add
      ((Lp.coeFn_smul b v).trans (hv.const_smul b)))
  obtain ⟨v, hv, hvmin⟩ := exists_norm_eq_iInf_of_complete_convex hne.closure
    isClosed_closure.isComplete hcv.closure (0 : Lp ℝ 2 μ)
  have fix {T : X → X} (hT : ∀ (ν : Measure X) [IsFiniteMeasure ν],
      PairInvariant t y ν → MeasurePreserving T ν ν) : ⇑v ∘ T =ᵐ[μ] v := by
    let U := Lp.compMeasurePreserving (E := ℝ) (p := 2) T (hT μ hμ)
    have hUC : MapsTo U C C := by
      rintro u ⟨f, hf, hu⟩
      exact ⟨_, hf.precomp (hT μ hμ).measurable hT, (Lp.coeFn_compMeasurePreserving u _).trans
        ((hT μ hμ).quasiMeasurePreserving.tendsto_ae hu)⟩
    have hc : Continuous U := (Lp.isometry_compMeasurePreserving (hT μ hμ)).continuous
    have he : U v = v := minimizer_unique hcv.closure hv (hUC.closure hc hv) hvmin
      (Lp.norm_compMeasurePreserving v _)
    have hvU : ⇑(U v) =ᵐ[μ] v := by rw [he]
    exact (Lp.coeFn_compMeasurePreserving v (hT μ hμ)).symm.trans hvU
  obtain ⟨u, hu, huv⟩ := mem_closure_iff_seq_limit.mp hv
  choose F hF heq using hu
  obtain ⟨k, -, hk⟩ := (tendstoInMeasure_of_tendsto_Lp huv).exists_seq_tendsto_ae
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun n => F (k n) x) atTop (𝓝 (v x)) := by
    filter_upwards [hk, ae_all_iff.2 heq] with x hx hxe
    simpa only [← hxe] using hx
  obtain ⟨G, hG, hGm, hGl⟩ := hconv.exists_measurable_mem
  refine ⟨⟨v, (Lp.stronglyMeasurable v).measurable, fix (fun _ _ h => h.time),
    fix (fun _ _ h => h.space), G, hGm, hG, ?_⟩⟩
  intro ν _ hν hg
  have htend := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => (1 : ℝ))
    (fun n => (hF (k n)).meas.aestronglyMeasurable) (integrable_const 1)
    (fun n => ae_of_all _ (hF (k n)).bound) (hg.mono hGl)
  symm
  simpa only [fun n => (hF (k n)).mass ν hν, tendsto_const_nhds_iff] using htend

/-! ## A countable invariant code and its typical fibres -/
open MeasurableSpace
variable {X : Type*} [MeasurableSpace X] {t y : X → X} {μ : Measure X}

/-- Restriction to an event invariant modulo null sets preserves stationarity. -/
theorem PairInvariant.restrict (hμ : PairInvariant t y μ) {s : Set X} (hs : MeasurableSet s)
    (ht : t ⁻¹' s =ᵐ[μ] s) (hy : y ⁻¹' s =ᵐ[μ] s) : PairInvariant t y (μ.restrict s) :=
  ⟨Measure.restrict_congr_set ht ▸ hμ.time.restrict_preimage hs,
    Measure.restrict_congr_set hy ▸ hμ.space.restrict_preimage hs⟩

/-- Countable real labels; the empty intersection also encodes total mass. -/
abbrev ComponentLabel := Finset ℕ → ℝ

variable [CountablyGenerated X]

def testSet (X : Type*) [MeasurableSpace X] [CountablyGenerated X] (i : Finset ℕ) : Set X :=
  ⋂ n ∈ i, natGeneratingSequence X n

theorem measurable_testSet (i : Finset ℕ) : MeasurableSet (testSet X i) :=
  i.measurableSet_biInter fun n _ => measurableSet_natGeneratingSequence n

private theorem measure_ext_testSet {ρ ν : Measure X} [IsFiniteMeasure ρ]
    (h : ∀ i, ρ (testSet X i) = ν (testSet X i)) : ρ = ν := by
  have hgen : ‹MeasurableSpace X› = generateFrom (range (testSet X)) := by
    apply le_antisymm
    · apply (generateFrom_natGeneratingSequence X).symm.le.trans
      apply generateFrom_mono
      rintro _ ⟨n, rfl⟩
      exact ⟨{n}, by simp [testSet]⟩
    · exact generateFrom_le fun _ ⟨i, hi⟩ => hi ▸ measurable_testSet i
  have hpi : IsPiSystem (range (testSet X)) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    refine ⟨i ∪ j, ?_⟩
    ext x
    simp [testSet, or_imp, forall_and]
  exact ext_of_generate_finite _ hgen hpi (fun _ ⟨i, hi⟩ => hi ▸ h i) (by simpa [testSet] using h ∅)

namespace PairInvariant
variable [IsFiniteMeasure μ] (hμ : PairInvariant t y μ)

noncomputable def probe (i : Finset ℕ) : MassProbe t y μ (testSet X i) :=
  Classical.choice <| exists_massProbe hμ (measurable_testSet i)

/-- Observable used for disintegration; only countably many probes. -/
noncomputable def componentCode (x : X) : ComponentLabel := fun i => (hμ.probe i).value x

theorem measurable_componentCode : Measurable hμ.componentCode :=
  Measurable.of_eval fun i => (hμ.probe i).measurable

theorem componentCode_time : hμ.componentCode ∘ t =ᵐ[μ] hμ.componentCode := by
  filter_upwards [ae_all_iff.2 fun i => (hμ.probe i).time_eq] with x hx using funext hx

theorem componentCode_space : hμ.componentCode ∘ y =ᵐ[μ] hμ.componentCode := by
  filter_upwards [ae_all_iff.2 fun i => (hμ.probe i).space_eq] with x hx using funext hx

/-- The exceptional set for convergence is removed *before* slicing by code. -/
def commonGood : Set X := ⋂ i, (hμ.probe i).good

theorem measurableSet_commonGood : MeasurableSet hμ.commonGood :=
  MeasurableSet.iInter fun i => (hμ.probe i).measurable_good

theorem ae_commonGood : ∀ᵐ x ∂μ, x ∈ hμ.commonGood := by
  simpa only [commonGood, mem_iInter] using ae_all_iff.2 fun i => (hμ.probe i).ae_good

/-- A Borel fibre on which masses can be read. It need not have positive `μ`-mass. -/
def typicalFiber (c : ComponentLabel) : Set X := hμ.commonGood ∩ hμ.componentCode ⁻¹' {c}

theorem measurableSet_typicalFiber (c : ComponentLabel) : MeasurableSet (hμ.typicalFiber c) :=
  hμ.measurableSet_commonGood.inter (hμ.measurable_componentCode (measurableSet_singleton c))

private theorem read_mass {ρ : Measure X} [IsFiniteMeasure ρ] (hρ : PairInvariant t y ρ)
    {c : ComponentLabel} (hG : ∀ᵐ x ∂ρ, x ∈ hμ.typicalFiber c) (i : Finset ℕ) :
    ρ.real (testSet X i) = ρ.real univ * c i := by
  have h₁ : ∀ᵐ x ∂ρ, x ∈ (hμ.probe i).good := hG.mono fun _ hx => mem_iInter.mp hx.1 i
  have h₂ : (hμ.probe i).value =ᵐ[ρ] fun _ => c i := hG.mono fun _ hx => congrFun hx.2 i
  rw [← (hμ.probe i).read ρ hρ h₁, integral_congr_ae h₂, integral_const, smul_eq_mul]

/-- All finite invariant measures carried by a typical fibre are proportional.
This is a simultaneous statement about measures, not just a zero-one law for
each fixed Borel event on an event-dependent conull set of labels. -/
theorem eq_smul_of_typicalFiber {ρ ν : Measure X} [IsFiniteMeasure ρ] [IsProbabilityMeasure ν]
    (hρ : PairInvariant t y ρ) (hν : PairInvariant t y ν) {c : ComponentLabel}
    (hGρ : ∀ᵐ x ∂ρ, x ∈ hμ.typicalFiber c) (hGν : ∀ᵐ x ∂ν, x ∈ hμ.typicalFiber c) :
    ρ = (ρ univ) • ν := by
  apply measure_ext_testSet
  intro i
  refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) ?_).mp ?_
  · exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  · rw [measureReal_ennreal_smul_apply, hμ.read_mass hρ hGρ, hμ.read_mass hν hGν,
      probReal_univ (μ := ν), one_mul, measureReal_def]

/-- A stationary probability carried by a typical fibre is ergodic. -/
theorem ergodic_of_typicalFiber {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : PairInvariant t y ν) {c : ComponentLabel} (hGν : ∀ᵐ x ∂ν, x ∈ hμ.typicalFiber c) :
    PairErgodic t y ν := by
  refine ⟨hν, fun s hs ht hy => ?_⟩
  have he := hμ.eq_smul_of_typicalFiber (hν.restrict hs ht hy) hν (ae_restrict_of_ae hGν) hGν
  have hz := congrArg (fun ρ : Measure X => ρ sᶜ) he
  have hz' : ν s * ν sᶜ = 0 := by simpa [Measure.restrict_apply hs.compl] using hz.symm
  exact mul_eq_zero.mp hz'
end PairInvariant

/-! ## Standard Borel ergodic decomposition for a pair of maps -/

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}

/-- Conditioning by an a.e.-invariant code preserves stationarity in almost
every fibre. The equality of conditional kernels has a *single* null set. -/
theorem ae_measurePreserving_condDistrib [IsFiniteMeasure μ] [Nonempty X]
    {C : Type*} [MeasurableSpace C] {code : X → C} (hcode : Measurable code)
    {T : X → X} (hT : MeasurePreserving T μ μ) (hinv : code ∘ T =ᵐ[μ] code) :
    ∀ᵐ c ∂μ.map code, MeasurePreserving T (condDistrib id code μ c) (condDistrib id code μ c) := by
  have h₁ := condDistrib_map (ν := μ) (f := T) (X := code) (Y := id)
    hcode.aemeasurable aemeasurable_id hT.aemeasurable
  simp only [hT.map_eq, Measure.map_congr hinv, condDistrib_congr_right hinv] at h₁
  have h₂ := condDistrib_comp (mβ := ‹MeasurableSpace C›) (μ := μ) (Y := id) hcode.aemeasurable aemeasurable_id hT.measurable
  filter_upwards [h₁, h₂] with c hc hc'
  refine ⟨hT.measurable, ?_⟩
  rw [← Kernel.map_apply _ hT.measurable]
  exact hc'.symm.trans hc.symm

namespace PairInvariant
variable [IsProbabilityMeasure μ] {t y : X → X} (hμ : PairInvariant t y μ)

/-- Mixing law on the countable real code. -/
noncomputable def componentMix : Measure ComponentLabel := μ.map hμ.componentCode

instance : IsProbabilityMeasure hμ.componentMix :=
  (MeasureTheory.Measure.isProbabilityMeasure_map_iff hμ.measurable_componentCode.aemeasurable).mpr inferInstance

/-- A measurable family of component laws. Off a conull set of labels only
the Markov property is asserted. -/
noncomputable def componentKernel : Kernel ComponentLabel X :=
  letI := nonempty_of_isProbabilityMeasure μ
  condDistrib id hμ.componentCode μ

instance : IsMarkovKernel hμ.componentKernel := by
  unfold componentKernel
  infer_instance

/-- Mixture identity (equality of measures on the whole Borel σ-algebra). -/
theorem componentKernel_barycenter : hμ.componentKernel ∘ₘ hμ.componentMix = μ := by
  have := nonempty_of_isProbabilityMeasure μ
  exact (condDistrib_comp_map hμ.measurable_componentCode.aemeasurable aemeasurable_id).trans Measure.map_id

/-- Transfer *any* conull predicate. Measurability of the predicate is not required. -/
theorem ae_component_of_ae {P : X → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ c ∂hμ.componentMix, ∀ᵐ x ∂hμ.componentKernel c, P x := by
  apply Measure.ae_ae_of_ae_comp
  rwa [hμ.componentKernel_barycenter]

/-- Disintegration is carried by its label and by the simultaneous good set. -/
theorem ae_component_typical : ∀ᵐ c ∂hμ.componentMix,
    ∀ᵐ x ∂hμ.componentKernel c, x ∈ hμ.typicalFiber c := by
  have := nonempty_of_isProbabilityMeasure μ
  have hΓ : ∀ᵐ p : ComponentLabel × X ∂hμ.componentMix ⊗ₘ hμ.componentKernel,
      hμ.componentCode p.2 = p.1 := by
    rw [componentMix, componentKernel, compProd_map_condDistrib hμ.measurable_componentCode.aemeasurable aemeasurable_id]
    exact (ae_map_iff (hμ.measurable_componentCode.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hμ.measurable_componentCode.comp measurable_snd) measurable_fst)).2
      (ae_of_all _ fun _ => rfl)
  filter_upwards [Measure.ae_ae_of_ae_compProd hΓ, hμ.ae_component_of_ae hμ.ae_commonGood]
    with c hc hg using hg.and hc

/-- The component, not just its barycenter, preserves each generator. -/
theorem ae_component_invariant :
    ∀ᵐ c ∂hμ.componentMix, PairInvariant t y (hμ.componentKernel c) := by
  have := nonempty_of_isProbabilityMeasure μ
  filter_upwards [ae_measurePreserving_condDistrib hμ.measurable_componentCode hμ.time hμ.componentCode_time,
    ae_measurePreserving_condDistrib hμ.measurable_componentCode hμ.space hμ.componentCode_space]
    with c ht hy using ⟨ht, hy⟩

/-- **Ergodic decomposition**. The quantifier over all invariant measurable
sets is inside the almost-everywhere quantifier over components. -/
theorem ae_component_ergodic : ∀ᵐ c ∂hμ.componentMix, PairErgodic t y (hμ.componentKernel c) := by
  filter_upwards [hμ.ae_component_invariant, hμ.ae_component_typical] with c hc hg using
    hμ.ergodic_of_typicalFiber hc hg
end PairInvariant
end E101.Stationary

/-! ## Component selection with local counts -/
namespace E101.Stationary.PairInvariant
open MeasureTheory ProbabilityTheory Filter Set
open scoped MeasureTheory ProbabilityTheory ENNReal
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {t y : X → X} (hμ : PairInvariant t y μ)
  {E : Type*} [NormedAddCommGroup E]

/-- An integrable local count is integrable on almost every component. -/
theorem ae_component_integrable {f : X → E} (hf : Integrable f μ) :
    ∀ᵐ c ∂hμ.componentMix, Integrable f (hμ.componentKernel c) := by
  apply Measure.ae_integrable_of_integrable_comp
  rwa [hμ.componentKernel_barycenter]

/-- Extended nonnegative counts can be used without a cast or truncation. -/
theorem ae_component_lintegral_lt_top {ι : Type*} [Countable ι] {f : ι → X → ℝ≥0∞}
    (hm : ∀ i, Measurable (f i)) (hf : ∀ i, ∫⁻ x, f i x ∂μ < ∞) :
    ∀ᵐ c ∂hμ.componentMix, ∀ i, ∫⁻ x, f i x ∂hμ.componentKernel c < ∞ := by
  apply ae_all_iff.2
  intro i
  apply ae_lt_top (hm i).lintegral_kernel
  rw [← Measure.lintegral_bind hμ.componentKernel.aemeasurable (hm i).aemeasurable,
    hμ.componentKernel_barycenter]
  exact (hf i).ne

/-- The scalar means are integrable in the label and have the original mean. -/
theorem integral_component_mean {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fun c => ∫ x, f x ∂hμ.componentKernel c) hμ.componentMix ∧
      ∫ c, ∫ x, f x ∂hμ.componentKernel c ∂hμ.componentMix = ∫ x, f x ∂μ := by
  have H : Integrable f ((hμ.componentKernel ∘ₖ Kernel.const Unit hμ.componentMix) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply, hμ.componentKernel_barycenter]
  refine ⟨H.integral_comp, (Kernel.integral_comp H).symm.trans ?_⟩
  rw [← Measure.comp_eq_comp_const_apply, hμ.componentKernel_barycenter]

/-- Select at least the original score, avoiding *any* conull exception list.
This version can combine data about samples, kernels, or a factor marginal. -/
theorem exists_component_ge_of_ae {f : X → ℝ} (hf : Integrable f μ)
    {Q : ComponentLabel → Prop} (hQ : ∀ᵐ c ∂hμ.componentMix, Q c) :
    ∃ c, Q c ∧ Integrable f (hμ.componentKernel c) ∧
      (∫ x, f x ∂μ) ≤ ∫ x, f x ∂hμ.componentKernel c := by
  classical
  obtain ⟨hi, hmean⟩ := hμ.integral_component_mean hf
  have h := hQ.and (hμ.ae_component_integrable hf)
  obtain ⟨c, hc, hle⟩ := exists_notMem_null_integral_le hi (ae_iff.mp h)
  exact ⟨c, (not_not.mp hc).1, (not_not.mp hc).2, hmean ▸ hle⟩
end E101.Stationary.PairInvariant

/-! ## Components over an ergodic factor -/
namespace E101.Stationary
open MeasureTheory MeasurableSpace Filter Set Function
variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]
  {μ : Measure X} {β : Measure B} {t y : X → X} {T Y : B → B}

/-- An invariant observable of a jointly ergodic system is a.e. constant. -/
theorem PairErgodic.ae_eq_const (h : PairErgodic t y μ) [CountablySeparated B] [Nonempty B]
    {f : X → B} (hf : Measurable f) (ht : f ∘ t =ᵐ[μ] f) (hy : f ∘ y =ᵐ[μ] f) :
    ∃ c, f =ᵐ[μ] const X c := by
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro U hU
  obtain h₀ | h₁ := h.trivial (f ⁻¹' U) (hf hU) (ht.preimage U) (hy.preimage U)
  · right
    simpa only [ae_iff, not_not] using! h₀
  · exact Or.inl (mem_ae_iff.2 h₁)

/-- A conull Borel set characterizing an ergodic law. No absolute continuity
between the comparison measure and `μ` is assumed. -/
theorem PairErgodic.exists_identifying_set [CountablyGenerated X] [IsProbabilityMeasure μ]
    (h : PairErgodic t y μ) : ∃ G : Set X, MeasurableSet G ∧ (∀ᵐ x ∂μ, x ∈ G) ∧
      ∀ (ρ : Measure X) [IsProbabilityMeasure ρ], PairInvariant t y ρ → (∀ᵐ x ∂ρ, x ∈ G) → ρ = μ := by
  let H := h.toPairInvariant
  obtain ⟨c, hc⟩ := h.ae_eq_const H.measurable_componentCode H.componentCode_time H.componentCode_space
  have hG : ∀ᵐ x ∂μ, x ∈ H.typicalFiber c := H.ae_commonGood.and hc
  refine ⟨_, H.measurableSet_typicalFiber c, hG, fun ρ _ hρ hg => ?_⟩
  simpa using H.eq_smul_of_typicalFiber hρ H hg hG

/-- An a.e. equivariant measurable map pushes a stationary law to a stationary law. -/
theorem PairInvariant.map_of_ae (h : PairInvariant t y μ) {π : X → B} (hπ : Measurable π)
    (hT : Measurable T) (hY : Measurable Y) (ht : π ∘ t =ᵐ[μ] T ∘ π) (hy : π ∘ y =ᵐ[μ] Y ∘ π) :
    PairInvariant T Y (μ.map π) := by
  have H {g : X → X} {G : B → B} (hg : MeasurePreserving g μ μ) (hm : Measurable G)
      (e : π ∘ g =ᵐ[μ] G ∘ π) : MeasurePreserving G (μ.map π) (μ.map π) := by
    refine ⟨hm, ?_⟩
    rw [Measure.map_map hm hπ, ← Measure.map_congr e, ← Measure.map_map hπ hg.measurable, hg.map_eq]
  exact ⟨H h.time hT ht, H h.space hY hy⟩

/-- Almost every component of an extension over an ergodic base has the
original base marginal. Equivariance of the factor map is required only a.e. -/
theorem PairInvariant.ae_component_factor [StandardBorelSpace X] [IsProbabilityMeasure μ]
    [CountablyGenerated B] [IsProbabilityMeasure β] (hμ : PairInvariant t y μ) (hβ : PairErgodic T Y β)
    {π : X → B} (hπ : MeasurePreserving π μ β) (ht : π ∘ t =ᵐ[μ] T ∘ π) (hy : π ∘ y =ᵐ[μ] Y ∘ π) :
    ∀ᵐ c ∂hμ.componentMix, MeasurePreserving π (hμ.componentKernel c) β := by
  obtain ⟨G, hGm, hG, identify⟩ := hβ.exists_identifying_set
  have hX : ∀ᵐ x ∂μ, π x ∈ G := hπ.quasiMeasurePreserving.tendsto_ae hG
  filter_upwards [hμ.ae_component_invariant, hμ.ae_component_of_ae hX,
    hμ.ae_component_of_ae ht, hμ.ae_component_of_ae hy] with c hc hGc htc hyc
  have := (MeasureTheory.Measure.isProbabilityMeasure_map_iff (μ := hμ.componentKernel c) hπ.measurable.aemeasurable).mpr inferInstance
  exact ⟨hπ.measurable, identify _
    (hc.map_of_ae hπ.measurable hβ.time.measurable hβ.space.measurable htc hyc)
    ((ae_map_iff hπ.measurable.aemeasurable hGm).2 hGc)⟩

/-- A positive invariant event fills some ergodic component over the same base. -/
theorem PairInvariant.charged_component [StandardBorelSpace X] [IsProbabilityMeasure μ]
    [CountablyGenerated B] [IsProbabilityMeasure β] (h : PairInvariant t y μ) (e : PairErgodic T Y β)
    {π : X → B} (p : MeasurePreserving π μ β) (ht : π ∘ t =ᵐ[μ] T ∘ π) (hy : π ∘ y =ᵐ[μ] Y ∘ π)
    {s : Set X} (ms : MeasurableSet s) (pos : μ s ≠ 0) (st : t ⁻¹' s =ᵐ[μ] s) (sy : y ⁻¹' s =ᵐ[μ] s) :
    ∃ c, PairErgodic t y (h.componentKernel c) ∧ MeasurePreserving π (h.componentKernel c) β ∧
      ∀ᵐ x ∂h.componentKernel c, x ∈ s := by
  by_contra none
  apply pos
  rw [← h.componentKernel_barycenter,measure_eq_zero_iff_ae_notMem]
  apply Measure.ae_comp_of_ae_ae ms.compl
  filter_upwards [h.ae_component_ergodic,h.ae_component_factor e p ht hy,
    h.ae_component_of_ae st,h.ae_component_of_ae sy] with c hc hp ht' hy'
  exact measure_eq_zero_iff_ae_notMem.mp ((hc.trivial s ms ht' hy').resolve_right
    fun hs => none ⟨c,hc,hp,ae_iff.mpr hs⟩)

/-! ## The two-generator criterion for Mathlib's `ℤ × ℤ` action -/
open MeasureTheory Set Filter
open scoped Pointwise
variable {X : Type*} [MeasurableSpace X] [AddAction (ℤ × ℤ) X] [MeasurableConstVAdd (ℤ × ℤ) X]

private theorem z2_generates (H : AddSubgroup (ℤ × ℤ)) (ht : (1, 0) ∈ H) (hy : (0, 1) ∈ H) : H = ⊤ := by
  apply top_unique
  rintro ⟨a, b⟩ _
  simpa using H.add_mem (H.zsmul_mem ht a) (H.zsmul_mem hy b)

/-- Invariance of the two generators gives every lattice translation. -/
theorem PairInvariant.preserving {μ : Measure X}
    (h : PairInvariant (((1, 0) : ℤ × ℤ) +ᵥ ·) (((0, 1) : ℤ × ℤ) +ᵥ ·) μ) (g : ℤ × ℤ) :
    MeasurePreserving (g +ᵥ ·) μ μ := by
  let H : AddSubgroup (ℤ × ℤ) := {
    carrier := {g | MeasurePreserving (fun x : X => g +ᵥ x) μ μ}
    zero_mem' := by
      change MeasurePreserving (fun x : X => (0 : ℤ × ℤ) +ᵥ x) μ μ
      simp only [zero_vadd]
      exact MeasurePreserving.id μ
    add_mem' := fun {a b} ha hb => by
      change MeasurePreserving (fun x : X => (a + b) +ᵥ x) μ μ
      simpa only [Function.comp_def, add_vadd] using! MeasurePreserving.comp ha hb
    neg_mem' := fun {a} ha => MeasurePreserving.symm (MeasurableEquiv.vadd a) ha }
  have hH : H = ⊤ := z2_generates H h.time h.space
  change g ∈ H
  simp [hH]

/-- Invariance under the unit generators is exactly invariance under the lattice action. -/
theorem pairInvariant_iff_z2 (μ : Measure X) :
    PairInvariant (((1, 0) : ℤ × ℤ) +ᵥ ·) (((0, 1) : ℤ × ℤ) +ᵥ ·) μ ↔ VAddInvariantMeasure (ℤ × ℤ) X μ := by
  exact ⟨fun h => ⟨fun g _ hs => (h.preserving g).measure_preimage hs.nullMeasurableSet⟩,
    fun _ => ⟨measurePreserving_vadd _ μ, measurePreserving_vadd _ μ⟩⟩

/-- The generator-based conclusion of the decomposition is precisely ergodicity
of the full `ℤ²` action in Mathlib's sense. -/
theorem pairErgodic_iff_z2 (μ : Measure X) :
    PairErgodic (((1, 0) : ℤ × ℤ) +ᵥ ·) (((0, 1) : ℤ × ℤ) +ᵥ ·) μ ↔ ErgodicVAdd (ℤ × ℤ) X μ := by
  constructor
  · intro h
    refine (ergodicVAdd_iff _ _ _).2 ⟨(pairInvariant_iff_z2 μ).mp h.toPairInvariant, fun {s} hs ha => ?_⟩
    simpa only [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ] using! h.trivial s hs (ha _) (ha _)
  · intro _
    refine ⟨(pairInvariant_iff_z2 μ).mpr inferInstance, fun s hs ht hy => ?_⟩
    let H := AddAction.aestabilizer (ℤ × ℤ) μ s
    have hinv {g : ℤ × ℤ} (hg : (g +ᵥ ·) ⁻¹' s =ᵐ[μ] s) : g ∈ H := by
      have hneg : -g ∈ H := by simpa only [AddAction.mem_aestabilizer, H, preimage_vadd] using hg
      simpa using H.neg_mem hneg
    have hC := AddAction.aeconst_of_aestabilizer_eq_top (ℤ × ℤ) hs.nullMeasurableSet
      (z2_generates H (hinv ht) (hinv hy))
    simpa only [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ] using! hC
end E101.Stationary
