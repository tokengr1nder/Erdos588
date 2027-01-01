/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Tactic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Dynamics.Ergodic.Extreme
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Group.FoelnerFilter

@[expose] public section

/-!
# Weak compactness at fixed first marginal

Give the base a compatible Polish topology. The family of all joint probabilities with
first marginal `μ` is closed (continuous projection) and tight: the first marginals
form a tight singleton and the second marginals live on a compact space. We use the
weak topology of `ProbabilityMeasure`, not a topology of pointwise kernel convergence.
-/

namespace E101.Stationary

open MeasureTheory Topology TopologicalSpace Set Filter Function

variable {X K : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [PolishSpace X]
  [TopologicalSpace K] [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- The entire fixed-marginal family is compact in the weak topology. -/
theorem isCompact_fixedMarginal (μ : Measure X) [IsProbabilityMeasure μ] :
    IsCompact {p : ProbabilityMeasure (X × K) | (p : Measure (X × K)).fst = μ} := by
  let S := {p : ProbabilityMeasure (X × K) | (p : Measure (X × K)).fst = μ}
  have hclosed : IsClosed S := by
    let m : ProbabilityMeasure X := ⟨μ, inferInstance⟩
    have eqS : S = {p : ProbabilityMeasure (X × K) |
        p.map Prod.fst = m} := by
      ext p
      change ((p.map Prod.fst : ProbabilityMeasure X) : Measure X) =
        (m : Measure X) ↔ _
      exact ProbabilityMeasure.toMeasure_injective.eq_iff
    rw [eqS]
    exact isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const
  change IsCompact S
  rw [← hclosed.closure_eq]
  apply isCompact_closure_of_isTightMeasureSet
  apply IsTightMeasureSet.prodMk _ IsTightMeasureSet.of_compactSpace
  apply (isTightMeasureSet_singleton (μ := μ)).subset
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  exact hp

/-! ## Stable tests for laws over a fixed base -/
open scoped BoundedContinuousFunction

variable {X K ι : Type*} [MeasurableSpace X] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K]

/-- Integral of the evaluation of a fiber test against a joint law. -/
noncomputable def stableIntegral (p : Measure (X × K)) (F : X → C(K, ℝ)) : ℝ := ∫ z, F z.1 z.2 ∂p

/-- Fixed-first-marginal stable convergence. All tests use the **same** filter and limit law. -/
structure StableLimit (μ : Measure X) (p : ι → Measure (X × K)) (l : Filter ι)
    (q : Measure (X × K)) : Prop where
  fst_eq : ∀ i, (p i).fst = μ
  fst_limit : q.fst = μ
  tendsto_integral : ∀ F : X → C(K, ℝ), Integrable F μ →
    Tendsto (fun i ↦ stableIntegral (p i) F) l (𝓝 (stableIntegral q F))

variable [MetrizableSpace K] [BorelSpace K] {μ : Measure X} {p : Measure (X × K)}

/-- In particular the Bochner integral used by `stableIntegral` is not the default
value for a nonintegrable function: integrability of the fiber test suffices. -/
theorem integrable_eval_of_fst {F : X → C(K, ℝ)} (hF : Integrable F μ) (hp : p.fst = μ) :
    Integrable (fun z : X × K ↦ F z.1 z.2) p := by
  have hπ : MeasurePreserving Prod.fst p μ := ⟨measurable_fst, hp⟩
  apply (hπ.integrable_comp_of_integrable hF.norm).mono'
  · exact continuous_eval.comp_aestronglyMeasurable
      ((hF.aestronglyMeasurable.comp_measurePreserving hπ).prodMk
        measurable_snd.aestronglyMeasurable)
  · exact ae_of_all _ fun z ↦ (F z.1).norm_coe_le_norm z.2

/-- The approximation estimate uniform in *all* laws with the given marginal. -/
theorem dist_stableIntegral_le {F G : X → C(K, ℝ)} (hF : Integrable F μ) (hG : Integrable G μ)
    (hp : p.fst = μ) : dist (stableIntegral p F) (stableIntegral p G) ≤ ∫ x, ‖F x - G x‖ ∂μ := by
  have hπ : MeasurePreserving Prod.fst p μ := ⟨measurable_fst, hp⟩
  have hsub := (integrable_eval_of_fst hF hp).sub (integrable_eval_of_fst hG hp)
  rw [dist_eq_norm, stableIntegral, stableIntegral, ← integral_sub (integrable_eval_of_fst hF hp)
    (integrable_eval_of_fst hG hp)]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ z, ‖F z.1 - G z.1‖ ∂p := integral_mono hsub.norm
      (hπ.integrable_comp_of_integrable (hF.sub hG).norm) fun z ↦
        (F z.1 - G z.1).norm_coe_le_norm z.2
    _ = _ := by
      have h := (hF.sub hG).norm.aestronglyMeasurable
      rw [← hπ.map_eq] at h ⊢
      exact (integral_map measurable_fst.aemeasurable h).symm

open scoped ENNReal

/-- One sequence of base errors transfers weak convergence to an integrable
fiber test, for both fixed marginals and varying window averages. -/
theorem exists_goodBaseErrors [TopologicalSpace X] [BorelSpace X] [PolishSpace X] [IsFiniteMeasure μ]
    (l : Filter ι) {F : X → C(K,ℝ)} (hF : Integrable F μ) :
    ∃ D : ℕ → X → ℝ, (∀ m, Integrable (D m) μ) ∧
      ∀ (p : ι → Measure (X × K)) [∀ n, IsFiniteMeasure (p n)] (r : Measure (X × K))
        [IsFiniteMeasure r] (v : ℝ≥0∞), v ≠ ∞ → r.fst = v • μ →
        (∀ f : (X × K) →ᵇ ℝ, Tendsto (fun n => ∫ z, f z ∂p n) l (𝓝 (∫ z, f z ∂r))) →
        (∀ n, Integrable F (p n).fst) →
        (∀ m, Tendsto (fun n => ∫ x, D m x ∂(p n).fst) l (𝓝 (v.toReal * ∫ x, D m x ∂μ))) →
        Tendsto (fun n => stableIntegral (p n) F) l (𝓝 (stableIntegral r F)) := by
  borelize C(K, ℝ)
  let δ (m : ℕ) := 1 / ((m : ℝ) + 1)
  have hδ (m : ℕ) : 0 < δ m := by dsimp [δ]; positivity
  choose G herr hG using fun m => hF.exists_boundedContinuous_integral_sub_le (hδ m)
  let D m x := ‖F x - G m x‖
  refine ⟨D, fun m => (hF.sub (hG m)).norm, ?_⟩
  intro p _ r _ v hv hr hw hp he
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun m => v.toReal * δ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul v.toReal
  obtain ⟨m, hm⟩ := (ht.eventually_lt_const (show 0 < ε / 4 by positivity)).exists
  have hsmall : v.toReal * ∫ x, D m x ∂μ < ε / 4 :=
    (mul_le_mul_of_nonneg_left (herr m) ENNReal.toReal_nonneg).trans_lt hm
  let g : (X × K) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun z => G m z.1 z.2)
    (continuous_eval.comp (((G m).continuous.comp continuous_fst).prodMk continuous_snd))
    ‖G m‖ fun z => ((G m z.1).norm_coe_le_norm z.2).trans ((G m).norm_coe_le_norm z.1)
  have hg := hw g
  change Tendsto (fun n => stableIntegral (p n) (G m)) _ (𝓝 (stableIntegral r (G m))) at hg
  filter_upwards [(he m).eventually_lt_const hsmall, (Metric.tendsto_nhds.mp hg) (ε / 4) (by positivity)] with n hn hn'
  have h₁ := dist_stableIntegral_le (hp n) ((G m).integrable (p n).fst) (p := p n) rfl
  have hiF : Integrable F (v • μ) := hF.smul_measure (ε := C(K, ℝ)) hv
  have hiG : Integrable (G m) (v • μ) := (hG m).smul_measure (ε := C(K, ℝ)) hv
  have h₂ := dist_stableIntegral_le (F := F) (G := G m) hiF hiG hr
  rw [integral_smul_measure, smul_eq_mul] at h₂
  change dist _ _ ≤ v.toReal * ∫ x, D m x ∂μ at h₂
  exact (dist_triangle4_right _ _ (stableIntegral (p n) (G m)) (stableIntegral r (G m))).trans_lt
    (by linarith [h₁.trans_lt hn, h₂.trans_lt hsmall])

/-- Weak convergence on a compatible Polish product upgrades to stable convergence
when the first marginals are fixed. The filter need not be sequential. -/
theorem stableLimit_of_tendsto [TopologicalSpace X] [BorelSpace X] [PolishSpace X]
    [IsFiniteMeasure μ] {l : Filter ι} {r : ι → ProbabilityMeasure (X × K)}
    {q : ProbabilityMeasure (X × K)} (hr : ∀ i, (r i : Measure (X × K)).fst = μ)
    (hq : (q : Measure (X × K)).fst = μ) (hw : Tendsto r l (𝓝 q)) :
    StableLimit μ (fun i ↦ (r i : Measure (X × K))) l (q : Measure (X × K)) := by
  refine ⟨hr,hq,fun F hF => ?_⟩
  obtain ⟨D,_,pass⟩ := exists_goodBaseErrors l hF
  refine pass (fun i => (r i : Measure (X × K))) q 1 ENNReal.one_ne_top (by simpa using hq)
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw) (fun i => by rw [hr]; exact hF) ?_
  intro m; simp_rw [hr,ENNReal.toReal_one,one_mul]; exact tendsto_const_nhds

/-! ## Finite mixtures and the Følner boundary estimate -/
open scoped ENNReal symmDiff Pointwise

variable {G Z W : Type*} [MeasurableSpace Z]

/-- Equal-weight finite mixture of measures. -/
noncomputable def finsetLawAverage (S : Finset G) (r : G → Measure Z) : Measure Z :=
  (S.card : ℝ≥0∞)⁻¹ • ∑ g ∈ S, r g

theorem map_finsetLawAverage [MeasurableSpace W] (S : Finset G) (r : G → Measure Z)
    {f : Z → W} (hf : Measurable f) :
    (finsetLawAverage S r).map f = finsetLawAverage S (fun g ↦ (r g).map f) := by
  simp only [finsetLawAverage, ← Measure.mapₗ_apply_of_measurable hf, map_smul, map_sum]

theorem finsetLawAverage_const (S : Finset G) (hS : S.Nonempty) (r : Measure Z) :
    finsetLawAverage S (fun _ ↦ r) = r := by
  rw [finsetLawAverage, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
    ENNReal.inv_mul_cancel (by exact_mod_cast hS.card_pos.ne') (by finiteness), one_smul]

/-- Integration commutes with a finite mixture when the individual integrals exist. -/
theorem integral_finsetLawAverage (S : Finset G) (r : G → Measure Z) {f : Z → ℝ}
    (hf : ∀ g ∈ S, Integrable f (r g)) :
    ∫ z, f z ∂finsetLawAverage S r = (S.card : ℝ)⁻¹ * ∑ g ∈ S, ∫ z, f z ∂r g := by
  rw [finsetLawAverage, integral_smul_measure, integral_finsetSum_measure hf]
  simp

/-- In a difference of finite sums the common terms cancel. This estimate is
independent of the summand except for its uniform bound. -/
theorem norm_sub_sum_le_symmDiff [DecidableEq G] (S U : Finset G) (w : G → ℝ) {M : ℝ}
    (hw : ∀ g, ‖w g‖ ≤ M) :
    ‖(∑ g ∈ S, w g) - ∑ g ∈ U, w g‖ ≤ ((S ∆ U).card : ℝ) * M := by
  have hc : (S ∆ U).card = (S \ U).card + (U \ S).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hb (V : Finset G) : ‖∑ g ∈ V, w g‖ ≤ (V.card : ℝ) * M := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (s := V) fun g _ ↦ hw g
  have heq : (∑ g ∈ S, w g) - ∑ g ∈ U, w g = (∑ g ∈ S \ U, w g) - ∑ g ∈ U \ S, w g := by
    rw [← Finset.sum_inter_add_sum_sdiff S U w, ← Finset.sum_inter_add_sum_sdiff U S w,
      Finset.inter_comm U S]
    abel
  rw [heq, hc, Nat.cast_add, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))

variable {X K : Type*} [MeasurableSpace X] [TopologicalSpace K] [CompactSpace K]
  [MetrizableSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure X} {F : X → C(K, ℝ)}

/-- Bound for one orbit term which works even for integrable unbounded tests. -/
theorem norm_stableIntegral_le {p : Measure (X × K)} (hp : p.fst = μ) (hF : Integrable F μ) :
    ‖stableIntegral p F‖ ≤ ∫ x, ‖F x‖ ∂μ := by
  simpa [dist_eq_norm, stableIntegral] using dist_stableIntegral_le hF
    (integrable_zero X C(K, ℝ) μ) hp

/-- Bound for translating the averaging window. The error is boundary/volume
multiplied by the *base* `L¹` norm; `F` itself need not be bounded. -/
theorem norm_translateAverage_sub_le [AddGroup G] [DecidableEq G] (S : Finset G) (g : G)
    (r : G → Measure (X × K)) (hr : ∀ k, (r k).fst = μ) (hF : Integrable F μ) :
    ‖stableIntegral (finsetLawAverage S (fun k ↦ r (g + k))) F -
        stableIntegral (finsetLawAverage S r) F‖ ≤
      ((((g +ᵥ S) ∆ S).card : ℝ) / S.card) * ∫ x, ‖F x‖ ∂μ := by
  let w (k : G) := stableIntegral (r k) F
  have ha : stableIntegral (finsetLawAverage S (fun k ↦ r (g + k))) F =
      (S.card : ℝ)⁻¹ * ∑ k ∈ g +ᵥ S, w k := by
    simp only [Finset.vadd_finset_def, vadd_eq_add, Finset.sum_image (add_right_injective g).injOn]
    exact integral_finsetLawAverage _ _ fun k _ ↦ integrable_eval_of_fst hF (hr (g + k))
  have hb : stableIntegral (finsetLawAverage S r) F = (S.card : ℝ)⁻¹ * ∑ k ∈ S, w k :=
    integral_finsetLawAverage _ _ fun k _ ↦ integrable_eval_of_fst hF (hr k)
  rw [ha, hb, ← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sub_sum_le_symmDiff (g +ᵥ S) S w
    (fun k ↦ norm_stableIntegral_le (hr k) hF)) (by positivity : 0 ≤ (S.card : ℝ)⁻¹)).trans_eq ?_
  ring

/-! ## From Carathéodory tests to continuous-function-valued tests -/

variable {X K L ι : Type*} [MeasurableSpace X] [TopologicalSpace K] [CompactSpace K]
  [MetrizableSpace K] [Nonempty K]

/-- A pointwise measurable family of continuous maps on a compact metric domain
is strongly measurable for the compact-open topology. -/
theorem stronglyMeasurable_fiberMap [TopologicalSpace L] [PolishSpace L] [MeasurableSpace L]
    [BorelSpace L] {T : X → C(K, L)} (hT : ∀ k, Measurable fun x ↦ T x k) :
    StronglyMeasurable T := by
  let := upgradeIsCompletelyMetrizable L
  borelize C(K, L)
  let e : C(K, L) → (ℕ → L) := fun f n ↦ f (denseSeq K n)
  have he : MeasurableEmbedding e := by
    apply Measurable.measurableEmbedding
    · exact Measurable.of_eval fun n ↦ (continuous_eval_const (denseSeq K n)).measurable
    · intro f g h
      exact DFunLike.coe_injective ((denseRange_denseSeq K).equalizer f.continuous g.continuous h)
  exact (he.measurable_comp_iff.mp (Measurable.of_eval fun n ↦ hT (denseSeq K n))).stronglyMeasurable

/-! ## Transport of a stable limit -/

variable {X Y K L ι : Type*} [TopologicalSpace K] [TopologicalSpace L]

/-- Reroot `x` by `b` and transport the mark by `T x`. -/
def skewMap (b : X → Y) (T : X → C(K, L)) (z : X × K) : Y × L := (b z.1, T z.1 z.2)

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace K] [MeasurableSpace L]
  [MetrizableSpace K] [CompactSpace K] [BorelSpace K] [MetrizableSpace L] [BorelSpace L]
  {b : X → Y} {T : X → C(K, L)}

/-- Separate base measurability and fiber continuity give a jointly measurable map. -/
theorem measurable_skewMap (hb : Measurable b) (hT : ∀ c, Measurable fun x ↦ T x c) :
    Measurable (skewMap b T) := by
  apply (hb.comp measurable_fst).prodMk
  exact (measurable_uncurry_of_continuous_of_measurable (fun x ↦ (T x).continuous) hT).comp
    measurable_swap

/-- Exact marginal of a transported joint measure. -/
theorem fst_map_skewMap (r : Measure (X × K)) (hb : Measurable b)
    (hT : ∀ c, Measurable fun x ↦ T x c) : (r.map (skewMap b T)).fst = r.fst.map b := by
  rw [Measure.fst, Measure.map_map measurable_fst (measurable_skewMap hb hT), Measure.fst,
    Measure.map_map hb measurable_fst]
  rfl

/-- Push forward the whole converging family and its limit along the same skew map.
The first marginal changes by `Measure.map b`; for a `μ`-preserving base rerooting
this is `μ` again. -/
theorem StableLimit.map [Nonempty K] [CompactSpace L] {μ : Measure X}
    {p : ι → Measure (X × K)} {q : Measure (X × K)} {l : Filter ι}
    (h : StableLimit μ p l q) (hb : Measurable b) (hT : ∀ c, Measurable fun x ↦ T x c) :
    StableLimit (μ.map b) (fun i ↦ (p i).map (skewMap b T)) l (q.map (skewMap b T)) := by
  have hfst (r : Measure (X × K)) (hr : r.fst = μ) : (r.map (skewMap b T)).fst = μ.map b := by
    rw [fst_map_skewMap r hb hT, hr]
  refine ⟨fun i ↦ hfst _ (h.fst_eq i), hfst _ h.fst_limit, fun F hF ↦ ?_⟩
  let G : X → C(K, ℝ) := fun x ↦ (F (b x)).comp (T x)
  have hbase : MeasurePreserving b μ (μ.map b) := ⟨hb, rfl⟩
  have hT' : StronglyMeasurable T := by
    let := metrizableSpaceMetric L
    exact stronglyMeasurable_fiberMap hT
  have hG : Integrable G μ := by
    apply (hbase.integrable_comp_of_integrable hF.norm).mono'
    · exact ContinuousMap.continuous_comp'.comp_aestronglyMeasurable
        (hT'.aestronglyMeasurable.prodMk (hF.aestronglyMeasurable.comp_measurePreserving hbase))
    · exact ae_of_all _ fun x ↦ ((G x).norm_le (norm_nonneg (F (b x)))).mpr
        fun c ↦ (F (b x)).norm_coe_le_norm (T x c)
  have heq (r : Measure (X × K)) (hr : r.fst = μ) :
      stableIntegral (r.map (skewMap b T)) F = stableIntegral r G :=
    integral_map (measurable_skewMap hb hT).aemeasurable
      (integrable_eval_of_fst hF (hfst r hr)).aestronglyMeasurable
  have hei (i : ι) := heq (p i) (h.fst_eq i)
  simpa only [hei, heq q h.fst_limit] using h.tendsto_integral G hG

/-! ## Stable subsequences of joint laws and Markov kernels -/
open ProbabilityTheory
open scoped ProbabilityTheory

variable {X K ι : Type*} [MeasurableSpace X]
  [TopologicalSpace K] [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {μ : Measure X}

/-- The common marginal supplies the normalization for both translated samples
and kernels. No topology on the base is fixed in advance. -/
theorem exists_stableLimit_subseq [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (r : ℕ → Measure (X × K)) (hr : ∀ n, (r n).fst = μ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q : ProbabilityMeasure (X × K),
      StableLimit μ (fun n ↦ r (s n)) atTop (q : Measure (X × K)) := by
  let := upgradeStandardBorel X
  let p (n : ℕ) : ProbabilityMeasure (X × K) := ⟨r n, ⟨by rw [← Measure.fst_univ, hr, measure_univ]⟩⟩
  have hp (n : ℕ) : (p n : Measure (X × K)).fst = μ := hr n
  obtain ⟨q, hq, s, hs, hlim⟩ := (isCompact_fixedMarginal (K := K) μ).tendsto_subseq hp
  exact ⟨s, hs, q, stableLimit_of_tendsto (fun n ↦ hp (s n)) hq hlim⟩

/-- Stable sequential compactness with kernel input and kernel output. -/
theorem exists_stableLimit_kernel_subseq [StandardBorelSpace X] [Nonempty K]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : ℕ → Kernel X K) [∀ n, IsMarkovKernel (κ n)] :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ η : Kernel X K, IsMarkovKernel η ∧
      StableLimit μ (fun n ↦ μ ⊗ₘ κ (s n)) atTop (μ ⊗ₘ η) := by
  obtain ⟨s, hs, q, hlim⟩ := exists_stableLimit_subseq μ _ (fun n ↦ Measure.fst_compProd μ (κ n))
  let := metrizableSpaceMetric K
  let ν := (q : Measure (X × K))
  have eq : μ ⊗ₘ ν.condKernel = ν := by rw [← hlim.fst_limit]; exact ν.disintegrate ν.condKernel
  exact ⟨s, hs, ν.condKernel, inferInstance, by rw [eq]; exact hlim⟩

/-- Fubini interface for a single integrable fiber test. -/
theorem stableIntegral_compProd [SFinite μ] (κ : Kernel X K) [IsMarkovKernel κ]
    {F : X → C(K, ℝ)} (hF : Integrable F μ) :
    stableIntegral (μ ⊗ₘ κ) F = ∫ x, ∫ c, F x c ∂κ x ∂μ :=
  Measure.integral_compProd (integrable_eval_of_fst hF (Measure.fst_compProd μ κ))

/-- The kernel formulation of the tests in `StableLimit`, in iterated-integral notation. -/
theorem StableLimit.tendsto_kernelIntegral [SFinite μ] {κ : ι → Kernel X K} {η : Kernel X K}
    [∀ i, IsMarkovKernel (κ i)] [IsMarkovKernel η] {l : Filter ι}
    (h : StableLimit μ (fun i ↦ μ ⊗ₘ κ i) l (μ ⊗ₘ η)) {F : X → C(K, ℝ)} (hF : Integrable F μ) :
    Tendsto (fun i ↦ ∫ x, ∫ c, F x c ∂κ i x ∂μ) l (𝓝 (∫ x, ∫ c, F x c ∂η x ∂μ)) := by
  simpa only [stableIntegral_compProd _ hF] using h.tendsto_integral F hF

/-! ## Identification and invariance of stable limits -/

variable {X K ι : Type*} [MeasurableSpace X] [StandardBorelSpace X] [TopologicalSpace K]
  [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Bounded strongly measurable fiber tests determine the *joint measure*. -/
theorem eq_of_bounded_stableIntegral_eq {q r : Measure (X × K)} [IsFiniteMeasure q] [IsFiniteMeasure r]
    (heq : ∀ F : X → C(K, ℝ), StronglyMeasurable F → (∃ M : ℝ, ∀ x, ‖F x‖ ≤ M) →
      stableIntegral q F = stableIntegral r F) : q = r := by
  let := upgradeStandardBorel X
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let F := f.toContinuousMap.curry
  exact heq F F.continuous.stronglyMeasurable ⟨‖f‖, fun x ↦
    ((F x).norm_le (norm_nonneg f)).mpr fun c ↦ f.norm_coe_le_norm (x, c)⟩

variable {μ : Measure X} [IsFiniteMeasure μ] {p : ι → Measure (X × K)} {q r : Measure (X × K)}
  {l : Filter ι} [l.NeBot] [IsFiniteMeasure q]

/-- To prove invariance of the limit it suffices to bound the rerooting defect
of the approximants on bounded tests. Apply this theorem separately to each
group element; no further subsequence is taken. -/
theorem StableLimit.measurePreserving_of_tendsto_defect [Nonempty K] (h : StableLimit μ p l q)
    {b : X → X} (hb : MeasurePreserving b μ μ) {T : X → C(K, K)}
    (hT : ∀ c, Measurable fun x ↦ T x c)
    (hdef : ∀ F : X → C(K, ℝ), StronglyMeasurable F → (∃ M : ℝ, ∀ x, ‖F x‖ ≤ M) →
      Tendsto (fun i ↦ stableIntegral ((p i).map (skewMap b T)) F - stableIntegral (p i) F)
        l (𝓝 0)) : MeasurePreserving (skewMap b T) q q := by
  have hm := h.map hb.measurable hT
  rw [hb.map_eq] at hm
  refine ⟨measurable_skewMap hb.measurable hT, eq_of_bounded_stableIntegral_eq ?_⟩
  rintro F hF ⟨M, hM⟩
  have hi := (integrable_const (μ := μ) M).mono' hF.aestronglyMeasurable (ae_of_all _ hM)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hm.tendsto_integral F hi).sub (h.tendsto_integral F hi))
    (hdef F hF ⟨M, hM⟩))

variable {X K G : Type*} [TopologicalSpace K] [MeasurableSpace X] [MeasurableSpace K]

/-- Equal-weight average of all rerootings of one marked law over a finite window. -/
noncomputable def rerootAverage (b : G → X → X) (T : G → X → C(K, K)) (S : Finset G)
    (p : Measure (X × K)) : Measure (X × K) := finsetLawAverage S (fun g ↦ p.map (skewMap (b g) (T g)))

end E101.Stationary
