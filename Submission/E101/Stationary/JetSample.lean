/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Stationary.Cross
public import Submission.E101.Topology.Radial

@[expose] public noncomputable section

/-! # Compact extensions of **varying** weakly convergent marginals

There is no pointwise compactness of the empirical conditional probabilities.
Apply Prokhorov to the joint laws. The countable product below is a product
of *spaces of laws*, not an independence assumption on the data.
-/
namespace E101.Stationary.JetSample
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Function E101.Radial
open scoped ProbabilityTheory ENNReal NNReal BoundedContinuousFunction
section
variable {X K : Type*} [MeasurableSpace X] [MeasurableSpace K]

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
  [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K] [BorelSpace K]

private theorem compact_normalized [Nonempty X] [Nonempty K]
    (P : ℕ → FiniteMeasure (X × K)) {m : FiniteMeasure X} (hm : m ≠ 0)
    (h : Tendsto (fun n => (P n).map Prod.fst) atTop (𝓝 m)) :
    IsCompact (closure (range fun n => (P n).normalize)) := by
  let := upgradeIsCompletelyMetrizable X
  let p n := (P n).normalize
  let b n := (p n).map Prod.fst
  have hb : Tendsto b atTop (𝓝 m.normalize) := by
    refine (FiniteMeasure.tendsto_normalize_of_tendsto h hm).congr' ?_
    filter_upwards [h.mass.eventually_ne (m.mass_nonzero_iff.mpr hm)] with n hn
    exact (map_normalize_of_mass_ne_zero (P n) measurable_fst (by rwa [mass_map _ measurable_fst] at hn)).symm
  have hc := hb.isCompact_insert_range.closure_of_subset (subset_insert m.normalize (range b))
  apply isCompact_closure_of_isTightMeasureSet
  apply IsTightMeasureSet.prodMk _ IsTightMeasureSet.of_compactSpace
  apply (isTightMeasureSet_of_isCompact_closure hc).subset
  rintro _ ⟨_, ⟨_, ⟨n,rfl⟩,rfl⟩,rfl⟩
  exact ⟨b n, mem_range_self n, rfl⟩

/-- Simultaneous weak extraction on countably many finite windows, which can
have different Polish bases. Zero masses need neither normalization nor a
nonemptiness assumption on the code space. -/
theorem exists_joint_finite_subseq {I : Type*} [Countable I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, PolishSpace (E i)]
    [∀ i, BorelSpace (E i)] [Nonempty K]
    (P : ∀ i, ℕ → FiniteMeasure (E i × K)) (m : ∀ i, FiniteMeasure (E i))
    (h : ∀ i, Tendsto (fun n => (P i n).map Prod.fst) atTop (𝓝 (m i))) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, ∃ q : FiniteMeasure (E i × K),
      (q : Measure (E i × K)).fst = m i ∧ Tendsto (P i ∘ s) atTop (𝓝 q) := by
  let Pos := {i // m i ≠ 0}
  have (i : Pos) : Nonempty (E i) := ⟨(nonempty_of_measure_ne_zero
    (((m i).null_iff_toMeasure_null univ).not.mp ((m i).mass_nonzero_iff.mpr i.property))).choose⟩
  let Q n (i : Pos) := (P i.val n).normalize
  have hc := isCompact_pi_infinite (fun i : Pos => compact_normalized (P i.val) i.property (h i.val))
  obtain ⟨q,_,s,hs,hq⟩ := hc.tendsto_subseq (x := Q) (fun n i => subset_closure (mem_range_self n))
  refine ⟨s, hs, fun i => ?_⟩
  have hm : Tendsto (fun n => (P i (s n)).mass) atTop (𝓝 (m i).mass) := by
    simpa only [Function.comp_def, mass_map _ measurable_fst] using (h i).mass.comp hs.tendsto_atTop
  by_cases nz : m i = 0
  · refine ⟨0, by simp [nz, Measure.fst], FiniteMeasure.tendsto_zero_of_tendsto_zero_mass ?_⟩
    simpa only [Function.comp_def, nz, FiniteMeasure.zero_mass] using hm
  let j : Pos := ⟨i,nz⟩
  have : Nonempty (E i) := inferInstanceAs (Nonempty (E j.val))
  have hq' := ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp (hq.apply_nhds j)
  let r := (m i).mass • (q j).toFiniteMeasure
  have hr : Tendsto (P i ∘ s) atTop (𝓝 r) := by
    refine (hm.smul hq').congr fun n => ?_
    exact (P i (s n)).self_eq_mass_smul_normalize.symm
  exact ⟨r, congrArg FiniteMeasure.toMeasure (tendsto_nhds_unique
    (CrossWeakTools.tendsto_map hr continuous_fst measurable_fst) ((h i).comp hs.tendsto_atTop)), hr⟩
end

/-! ## One whole-wire kernel over the entire offset axis -/
section
abbrev Wire (A K : Type*) := (ℝ × A) × K

def slab {A K : Type*} (a b : ℝ) : Set (Wire A K) := Prod.fst ⁻¹' offsetSlab a b

theorem measurableSet_slab {A K : Type*} [MeasurableSpace A] [MeasurableSpace K] (a b : ℝ) :
    MeasurableSet (slab (A := A) (K := K) a b) := measurable_fst (measurableSet_offsetSlab a b)

variable {A K : Type*} [MeasurableSpace A] [MeasurableSpace K]

/-- Restriction on a base event commutes with adjoining marks. -/
theorem restrict_compProd_base {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (L : Kernel X Y) [IsSFiniteKernel L] {S : Set X} (hS : MeasurableSet S) :
    (μ ⊗ₘ L).restrict (Prod.fst ⁻¹' S) = (μ.restrict S) ⊗ₘ L := by
  apply Measure.ext_of_lintegral; intro f hf
  rw [← prod_univ, Measure.setLIntegral_compProd hf hS MeasurableSet.univ, Measure.lintegral_compProd hf]
  simp

def wireLaw (ρ : Measure A) (L : Kernel (ℝ × A) K) : Measure (Wire A K) := (volume.prod ρ) ⊗ₘ L

instance (ρ : Measure A) (L : Kernel (ℝ × A) K) : SFinite (wireLaw ρ L) := by unfold wireLaw; infer_instance

@[simp] theorem fst_wireLaw (ρ : Measure A) [SFinite ρ] (L : Kernel (ℝ × A) K) [IsMarkovKernel L] :
    (wireLaw ρ L).fst = volume.prod ρ := Measure.fst_compProd ..

theorem finite_wireLaw_slab (ρ : Measure A) [IsFiniteMeasure ρ] (L : Kernel (ℝ × A) K) [IsMarkovKernel L]
    (a b : ℝ) : wireLaw ρ L (slab a b) < ∞ := by
  rw [slab, ← Measure.fst_apply (measurableSet_offsetSlab ..), fst_wireLaw]; exact finite_static_slab ..

/-- Data interface for a fixed sequence of extended lists. Only the static
marginals have a prescribed limit. `cell` is precisely a countable family
of finite-restriction tests as in `IsStripKernel.exists_localWeak_subseq`. -/
structure StaticLimit [TopologicalSpace A] (M : ℕ → Measure (Wire A K)) (ρ : Measure A) : Prop where
  finite : ∀ n a b, (M n).fst (offsetSlab a b) < ∞
  cell : ∀ (k : ℤ) (f : (ℝ × A) →ᵇ ℝ),
    Tendsto (fun n => ∫ x in offsetSlab k (k+1), f x ∂(M n).fst) atTop
      (𝓝 (∫ x in offsetSlab k (k+1), f x ∂volume.prod ρ))

theorem StaticLimit.finite_slab [TopologicalSpace A] {M : ℕ → Measure (Wire A K)} {ρ : Measure A}
    (h : StaticLimit M ρ) (n : ℕ) (a b : ℝ) : M n (slab a b) < ∞ := by
  rw [slab, ← Measure.fst_apply (measurableSet_offsetSlab ..)]; exact h.finite ..

theorem sigmaFinite_of_slab (m : Measure (Wire A K)) (hm : ∀ a b, m (slab a b) < ∞) : SigmaFinite m :=
  sigmaFinite_of_windows (fun p : Wire A K => p.1.1) hm

/-- Tests retain the offset, the entire (possibly noncompact) code, and the
compact coefficient. All bounded offset windows share the same kernel. -/
def LocalWeak [TopologicalSpace A] [TopologicalSpace K] (M : ℕ → Measure (Wire A K)) (m : Measure (Wire A K)) :=
  ∀ (a b : ℝ) (f : Wire A K →ᵇ ℝ), Tendsto (fun n => ∫ x in slab a b, f x ∂M n) atTop (𝓝 (∫ x in slab a b, f x ∂m))

def windowMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) (h : μ S < ∞) : FiniteMeasure X :=
  ⟨μ.restrict S, isFiniteMeasure_restrict.mpr h.ne⟩

private def paste (L : ℤ → Kernel (ℝ × A) K) : Kernel (ℝ × A) K where
  toFun x := L ⌊x.1⌋ x
  measurable' := (measurable_from_prod_countable_left (f := fun p : (ℝ × A) × ℤ => L p.2 p.1)
    fun i => (L i).measurable).comp (measurable_id.prodMk (Int.measurable_floor.comp measurable_fst))

private instance (L : ℤ → Kernel (ℝ × A) K) [∀ i, IsMarkovKernel (L i)] : IsMarkovKernel (paste L) :=
  ⟨fun x => inferInstanceAs (IsProbabilityMeasure (L ⌊x.1⌋ x))⟩

private theorem split_window (m : Measure (Wire A K)) (hm : ∀ a b, m (slab a b) < ∞) {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) : windowMeasure m _ (hm a c) = windowMeasure m _ (hm a b) + windowMeasure m _ (hm b c) := by
  apply FiniteMeasure.toMeasure_injective
  change m.restrict (slab a c) = m.restrict (slab a b) + m.restrict (slab b c)
  have hu : slab (A := A) (K := K) a c = slab a b ∪ slab b c :=
    congrArg ((fun p : Wire A K => p.1.1) ⁻¹' ·) (Ico_union_Ico_eq_Ico hab hbc).symm
  rw [hu]; exact Measure.restrict_union (Disjoint.preimage (fun p : Wire A K => p.1.1) Ico_disjoint_Ico_same) (measurableSet_slab ..)

variable [TopologicalSpace A] [PolishSpace A] [BorelSpace A]
  [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K] [BorelSpace K]

private theorem localWeak_of_cells (M : ℕ → Measure (Wire A K)) (ρ : Measure A) [IsFiniteMeasure ρ]
    (L : Kernel (ℝ × A) K) [IsMarkovKernel L] (hm : ∀ n a b, M n (slab a b) < ∞)
    (hc : ∀ k : ℤ, Tendsto (fun n => windowMeasure (M n) _ (hm n k (k+1))) atTop
      (𝓝 (windowMeasure (wireLaw ρ L) _ (finite_wireLaw_slab ρ L k (k+1))))) :
    LocalWeak M (wireLaw ρ L) := by
  let μ := wireLaw ρ L
  have hμ := finite_wireLaw_slab ρ L
  have hall (k : ℤ) (t : ℕ) : Tendsto (fun n => windowMeasure (M n) _ (hm n k (k+t))) atTop
      (𝓝 (windowMeasure μ _ (hμ k (k+t)))) := by
    induction t with
    | zero =>
      have h0 (m : Measure (Wire A K)) (hf : m (slab k (k+(0:ℕ))) < ∞) : windowMeasure m _ hf = (0 : FiniteMeasure (Wire A K)) := by
        apply FiniteMeasure.toMeasure_injective
        change m.restrict (slab k (k+(0:ℕ))) = 0
        simp [slab,offsetSlab]
      simp only [h0, tendsto_const_nhds]
    | succ t ih =>
      have h := ih.add (hc (k+t))
      push_cast at h ⊢
      have e (m : Measure (Wire A K)) (hm') := split_window m hm' (le_add_of_nonneg_right (Nat.cast_nonneg t) : (k:ℝ) ≤ k+t) (by linarith : (k:ℝ)+t ≤ k+t+1)
      simpa only [← add_assoc, e _ (hm _), e _ hμ, μ] using h
  intro a b f
  obtain ⟨k,hk⟩ := exists_int_lt a
  obtain ⟨t,ht⟩ := exists_nat_gt (b-k)
  have sub : slab (A := A) (K := K) a b ⊆ slab k (k+t) :=
    preimage_mono (preimage_mono (Ico_subset_Ico hk.le (by linarith)))
  have hbd : μ (frontier (slab a b)) = 0 := by
    unfold slab
    rw [← prod_univ]
    rw [frontier_prod_univ_eq, prod_univ, ← Measure.fst_apply isClosed_frontier.measurableSet, fst_wireLaw]
    rw [offsetSlab, ← prod_univ]
    rw [frontier_prod_univ_eq, Measure.prod_prod]
    by_cases hab : a < b
    · rw [frontier_Ico hab, (Set.toFinite ({a,b} : Set ℝ)).countable.measure_zero volume, zero_mul]
    · simp [Ico_eq_empty hab]
  have hh := CrossWeakTools.tendsto_cut (hall k t) (measurableSet_slab a b)
    (Measure.restrict_le_self.absolutelyContinuous hbd)
  simpa only [CrossWeakTools.cut, windowMeasure, FiniteMeasure.toMeasure_mk, Measure.restrict_restrict_of_subset sub] using
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hh f

/-- The whole-list extraction. For every role `i` the limiting static
marginal is *exactly* `volume.prod (ρ i)` (`fst_wireLaw`), even for a zero
role. Jets may vary arbitrarily with the list and with its scale. -/
theorem exists_local_kernel_subseq {I : Type*} [Countable I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, PolishSpace (E i)]
    [∀ i, BorelSpace (E i)] [Nonempty K]
    (M : ∀ i, ℕ → Measure (Wire (E i) K)) (ρ : ∀ i, Measure (E i)) [∀ i, IsFiniteMeasure (ρ i)]
    (h : ∀ i, StaticLimit (M i) (ρ i)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ L : ∀ i, Kernel (ℝ × E i) K, (∀ i, IsMarkovKernel (L i)) ∧
      ∀ i, LocalWeak (M i ∘ s) (wireLaw (ρ i) (L i)) := by
  let P (z : I × ℤ) n := windowMeasure (M z.1 n) _ ((h z.1).finite_slab n z.2 (z.2+1))
  let m (z : I × ℤ) := windowMeasure (volume.prod (ρ z.1)) _ (finite_static_slab _ z.2 (z.2+1))
  have hP (z) : Tendsto (fun n => (P z n).map Prod.fst) atTop (𝓝 (m z)) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr; intro f
    change Tendsto (fun n => ∫ x, f x ∂((M z.1 n).restrict (slab z.2 (z.2+1))).map Prod.fst) _ _
    simpa only [m, windowMeasure, FiniteMeasure.toMeasure_mk, Measure.fst,
      Measure.restrict_map measurable_fst (measurableSet_offsetSlab ..), slab] using (h z.1).cell z.2 f
  obtain ⟨s,hs,H⟩ := exists_joint_finite_subseq P m hP
  choose q hq hlim using H
  let := metrizableSpaceMetric K
  let L (i : I) (k : ℤ) := (q (i,k) : Measure (Wire (E i) K)).condKernel
  have (i : I) (k : ℤ) : IsMarkovKernel (L i k) := inferInstanceAs (IsMarkovKernel (Measure.condKernel _))
  refine ⟨s,hs,fun i => paste (L i),fun i => inferInstance, fun i => ?_⟩
  apply localWeak_of_cells _ _ _ (fun n => (h i).finite_slab (s n)); intro k
  change Tendsto (P (i,k) ∘ s) atTop _
  suffices e : windowMeasure (wireLaw (ρ i) (paste (L i))) _ (finite_wireLaw_slab _ _ k (k+1)) = q (i,k) by
    rw [e]; exact hlim _
  apply FiniteMeasure.toMeasure_injective
  change (wireLaw (ρ i) (paste (L i))).restrict (Prod.fst ⁻¹' offsetSlab k (k+1)) = _
  rw [wireLaw, restrict_compProd_base _ _ (measurableSet_offsetSlab ..)]
  refine (Measure.compProd_congr (η := L i k) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume.prod (ρ i)) (measurableSet_offsetSlab k (k+1))] with x hx
    change L i ⌊x.1⌋ x = L i k x
    rw [Int.floor_eq_on_Ico k _ hx]
  · change (m (i,k) : Measure _) ⊗ₘ L i k = _
    rw [← hq]; exact Measure.disintegrate ..
end

/-! ## Change of variables with offset-dependent whole-wire kernels -/
section
variable {A B K T : Type*}

/-- In the time-first chart, the offset at the time origin is `η - v τ`. -/
def offsetAt (v : ℝ) (q : CrossPlane) := q.2 - v*q.1

def uncross (v : A → ℝ) (w : B → ℝ) (x : MarkedCross A B) : WirePairs A B :=
  ((offsetAt (v x.2.1) x.1, x.2.1), (offsetAt (w x.2.2) x.1, x.2.2))

abbrev Observation (A B K T : Type*) := MarkedCross A B × (K × T)

def meet (v : A → ℝ) (w : B → ℝ) (p : Wire A K × Wire B T) : Observation A B K T :=
  (crossMap v w (p.1.1,p.2.1), p.1.2, p.2.2)

variable {v : A → ℝ} {w : B → ℝ}

theorem uncross_crossMap (sep : Transverse v w) (x : WirePairs A B) : uncross v w (crossMap v w x) = x := by
  obtain ⟨h,h'⟩ := crossPoint_solves (sep x.1.2 x.2.2) x.1.1 x.2.1
  exact Prod.ext (Prod.ext (sub_eq_iff_eq_add.mpr h) rfl) (Prod.ext (sub_eq_iff_eq_add.mpr h') rfl)

theorem continuous_meet [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace K] [TopologicalSpace T]
    (hv : Continuous v) (hw : Continuous w) (sep : Transverse v w) : Continuous (meet (K := K) (T := T) v w) :=
  ((continuous_crossMap hv hw sep).comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
    (continuous_fst.snd.prodMk continuous_snd.snd)

variable [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace K] [MeasurableSpace T]

@[fun_prop] theorem measurable_uncross (hv : Measurable v) (hw : Measurable w) : Measurable (uncross v w) := by
  unfold uncross offsetAt; fun_prop

@[fun_prop] theorem measurable_meet (hv : Measurable v) (hw : Measurable w) : Measurable (meet (K := K) (T := T) v w) := by
  unfold meet; fun_prop

/-- Conditioning variables are *only* `(q,(a,b))`. The coefficients are not
re-sampled at a microscopic designated row. -/
def coeffKernel (hv : Measurable v) (hw : Measurable w) (L : Kernel (ℝ × A) K) (N : Kernel (ℝ × B) T) :=
  (L ∥ₖ N).comap (uncross v w) (measurable_uncross hv hw)

instance (hv : Measurable v) (hw : Measurable w) (L : Kernel (ℝ × A) K) (N : Kernel (ℝ × B) T)
    [IsMarkovKernel L] [IsMarkovKernel N] : IsMarkovKernel (coeffKernel hv hw L N) := by
  unfold coeffKernel; infer_instance

theorem coeffKernel_apply (hv : Measurable v) (hw : Measurable w) (L : Kernel (ℝ × A) K) (N : Kernel (ℝ × B) T)
    [IsSFiniteKernel L] [IsSFiniteKernel N] (x : MarkedCross A B) : coeffKernel hv hw L N x =
      (L (offsetAt (v x.2.1) x.1, x.2.1)).prod (N (offsetAt (w x.2.2) x.1, x.2.2)) := Kernel.parallelComp_apply ..

def baseLaw (v : A → ℝ) (w : B → ℝ) (ρ : Measure A) (σ : Measure B) : Measure (MarkedCross A B) :=
  volume.prod (crossIntensity v w ρ σ)

private theorem prod_compProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (L : Kernel X K) (N : Kernel Y T)
    [IsMarkovKernel L] [IsMarkovKernel N] : (μ ⊗ₘ L).prod (ν ⊗ₘ N) =
      ((Kernel.id ×ₖ L) ∥ₖ (Kernel.id ×ₖ N)) ∘ₘ (μ.prod ν) := by
  rw [Measure.compProd_eq_comp_prod, Measure.compProd_eq_comp_prod, Measure.prod_comp_left,
    Measure.prod_comp_right, Measure.comp_assoc, Kernel.parallelComp_comp_parallelComp, Kernel.comp_id, Kernel.id_comp]

/-- Full (locally finite in the bounded-speed case) joint measure identity,
prior to any possibly discontinuous scalar evaluation. -/
theorem map_meet_wireLaw (hv : Measurable v) (hw : Measurable w) (sep : Transverse v w)
    (ρ : Measure A) (σ : Measure B) [SFinite ρ] [SFinite σ]
    (L : Kernel (ℝ × A) K) (N : Kernel (ℝ × B) T) [IsMarkovKernel L] [IsMarkovKernel N] :
    ((wireLaw ρ L).prod (wireLaw σ N)).map (meet v w) = baseLaw v w ρ σ ⊗ₘ coeffKernel hv hw L N := by
  have hsf : SFinite (baseLaw v w ρ σ) := by
    rw [baseLaw, ← crossing_lebesgue hv hw sep, crossing]; infer_instance
  apply Measure.ext_of_lintegral; intro f hf
  have hm := measurable_meet (K := K) (T := T) hv hw
  have hg := hf.lintegral_kernel_prod_right' (κ := coeffKernel hv hw L N)
  rw [lintegral_map hf hm, wireLaw, wireLaw, prod_compProd, Measure.lintegral_bind (Kernel.aemeasurable ((Kernel.id ×ₖ L) ∥ₖ (Kernel.id ×ₖ N))) (show AEMeasurable (fun p => f (meet v w p)) _ from (hf.comp hm).aemeasurable),
    Measure.lintegral_compProd hf, baseLaw, ← crossing_lebesgue hv hw sep, crossing, lintegral_map hg (measurable_crossMap hv hw)]
  apply lintegral_congr; intro z
  rw [coeffKernel, Kernel.comap_apply, uncross_crossMap sep, Kernel.parallelComp_apply, Kernel.parallelComp_apply,
    Kernel.prod_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.id_apply, Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_prod_map _ _ measurable_prodMk_left measurable_prodMk_left,
    lintegral_map (show Measurable (fun p => f (meet v w p)) from hf.comp hm) (measurable_prodMk_left.prodMap measurable_prodMk_left)]
  rfl
end

/-! ## Signed compact readings of a two-coefficient affine jet -/
abbrev Coeff := EuclideanSpace ℝ (Fin 2)
abbrev Jet := Fiber Coeff
abbrev Scalar := Fiber ℝ

def affine (τ : ℝ) : Coeff →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 + τ • EuclideanSpace.projₗ 1

/-- Frozen coefficients of the lab wire `t ↦ k + d*t`, in macroscopic time. -/
def labJet (R k d : ℝ) : Jet := finite (!₂[k, R*d] : Coeff)

def lead (x : ℝ × Jet) : ℝ := affine x.1 x.2.val

@[fun_prop] private theorem continuous_lead : Continuous lead := by
  have h (i : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    (continuous_subtype_val.comp (continuous_snd (X := ℝ) (Y := Jet)))
  exact (h 0).add (continuous_fst.mul (h 1))

/-- The continuous denominator vanishes exactly at a boundary jet annihilated
by evaluation at the supplied time. -/
def denom (x : ℝ × Jet) : ℝ := height x.2 + |lead x|

@[fun_prop] theorem continuous_denom : Continuous denom :=
  (continuous_height.comp continuous_snd).add continuous_lead.abs

def Good (τ : ℝ) (j : Jet) := denom (τ,j) ≠ 0

@[simp] theorem good_boundary_iff (τ : ℝ) (e : Direction Coeff) :
    Good τ (boundary e) ↔ e.val 0 + τ * e.val 1 ≠ 0 := by simp [Good, denom, lead, affine]

theorem bad_time_unique (e : Direction Coeff) {t s : ℝ} (ht : ¬Good t (boundary e)) (hs : ¬Good s (boundary e)) : t = s := by
  simp only [good_boundary_iff, not_ne_iff] at ht hs
  by_contra hne
  have h : (t-s)*e.val 1 = 0 := by linarith only [ht,hs]
  have hd := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  rw [hd,mul_zero,add_zero] at ht
  have hz : e.val = 0 := by apply PiLp.ext; intro i; fin_cases i <;> assumption
  have := norm_eq_of_mem_sphere e; simp [hz] at this

theorem measurableSet_good : MeasurableSet {x : ℝ × Jet | Good x.1 x.2} :=
  (measurableSet_eq_fun continuous_denom.measurable measurable_const).compl

/-- A total Borel readout, jointly continuous off the exceptional locus. -/
def eval (τ : ℝ) (j : Jet) : Scalar :=
  ⟨lead (τ,j) / denom (τ,j), mem_closedBall_zero_iff.mpr <| by
    rw [Real.norm_eq_abs, abs_div]
    have h := height_nonneg j
    by_cases hz : denom (τ,j) = 0
    · simp [hz]
    have hp : 0 < denom (τ,j) := lt_of_le_of_ne (add_nonneg h (abs_nonneg _)) (Ne.symm hz)
    rw [abs_of_pos hp, div_le_one hp]; exact le_add_of_nonneg_left h⟩

@[fun_prop] theorem measurable_eval : Measurable (uncurry eval) :=
  (continuous_lead.measurable.div continuous_denom.measurable).subtype_mk

theorem continuousAt_eval {x : ℝ × Jet} (hx : Good x.1 x.2) : ContinuousAt (uncurry eval) x :=
  tendsto_subtype_rng.mpr (continuous_lead.continuousAt.div continuous_denom.continuousAt hx)

theorem reads_eval (τ : ℝ) (j : Jet) : Reads (affine τ) j (eval τ j) := by
  change denom (τ,j) * (lead (τ,j) / denom (τ,j)) = lead (τ,j)
  by_cases hz : denom (τ,j) = 0
  · have h : |lead (τ,j)| = 0 := (add_eq_zero_iff_of_nonneg (height_nonneg j) (abs_nonneg _)).mp hz |>.2
    simp [abs_eq_zero.mp h]
  field_simp

@[simp] theorem eval_finite (τ : ℝ) (j : Coeff) : eval τ (finite j) = finite (j 0 + τ*j 1) :=
  (reads_finite_iff ..).mp (reads_eval ..)

@[simp] theorem eval_labJet (R k d τ : ℝ) : eval τ (labJet R k d) = finite (k + (R*τ)*d) := by
  unfold labJet; rw [eval_finite]; congr 1; change k + τ*(R*d) = _; ring

/-- At a good time finiteness is equivalent, not merely implied in one direction. -/
theorem finite_eval_iff (τ : ℝ) (j : Jet) (hg : Good τ j) : 0 < height (eval τ j) ↔ 0 < height j :=
  (reads_eval τ j).finite_iff hg

/-- Fix even a *boundary* coefficient first. An affine polynomial on this ray
is nonzero, so at most one time is excluded (none if the slope is zero). -/
theorem ae_good_time (j : Jet) : ∀ᵐ τ : ℝ, Good τ j := by
  rcases finite_or_boundary j with ⟨v,rfl⟩ | ⟨e,rfl⟩
  · exact ae_of_all _ fun τ => (add_pos_of_pos_of_nonneg (height_finite_pos v) (abs_nonneg _)).ne'
  apply ae_iff.mpr
  have h : {τ | ¬Good τ (boundary e)}.Subsingleton := fun _ ht _ hs => bad_time_unique e ht hs
  exact h.countable.measure_zero _

/-- Fubini on each individual offset line, for *any* coefficient law. -/
theorem ae_good_line (P : Measure Jet) [SFinite P] : ∀ᵐ τ : ℝ, ∀ᵐ j ∂P, Good τ j :=
  (Measure.ae_ae_comm measurableSet_good).mpr (ae_of_all _ ae_good_time)

/-! ## Evaluation kernels and the null exceptional time on every offset line -/
section
variable {X A B : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B] {v : A → ℝ} {w : B → ℝ}

/-- A measurable event on a parameter and its draw gives a measurable
test for almost-sure membership under the conditional law. -/
theorem measurableSet_ae_test {Y : Type*} [MeasurableSpace Y] (F : Kernel X Y) [IsSFiniteKernel F]
    {P : X → Y → Prop} (h : MeasurableSet {p : X × Y | P p.1 p.2}) :
    MeasurableSet {x | ∀ᵐ y ∂F x, P x y} := by
  simp only [ae_iff]; exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ := F) h.compl) measurable_const

private theorem measurableSet_goodDraw (F : Kernel X Jet) [IsSFiniteKernel F] {t : X → ℝ} (ht : Measurable t) :
    MeasurableSet {x | ∀ᵐ j ∂F x, Good (t x) j} :=
  measurableSet_ae_test F (((ht.comp measurable_fst).prodMk measurable_snd) measurableSet_good)

def siteOffset (v : A → ℝ) (x : CrossPlane × A) : ℝ × A := (offsetAt (v x.2) x.1,x.2)

@[fun_prop] theorem measurable_siteOffset (hv : Measurable v) : Measurable (siteOffset v) := by
  unfold siteOffset offsetAt; fun_prop

omit [MeasurableSpace A] in
@[simp] theorem siteOffset_on_line (v : A → ℝ) (a : A) (τ H : ℝ) : siteOffset v ((τ,H+v a*τ),a) = (H,a) := by
  simp [siteOffset, offsetAt]

/-- Fixing even the code (not just for a.e. code), bad times have zero
area-weighted kernel probability. The shear has determinant one. -/
theorem ae_good_plane (L : Kernel (ℝ × A) Jet) [IsSFiniteKernel L] (a : A) (c : ℝ) :
    ∀ᵐ q : CrossPlane, ∀ᵐ j ∂L (offsetAt c q,a), Good q.1 j := by
  let F : Kernel CrossPlane Jet := L.comap (fun p : CrossPlane => (p.2,a)) (by fun_prop)
  have hm := measurableSet_goodDraw F measurable_fst
  have h : ∀ᵐ p ∂(volume : Measure ℝ).prod volume, ∀ᵐ j ∂F p, Good p.1 j := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    exact (Measure.ae_ae_comm hm).mpr (ae_of_all _ fun H => ae_good_line (L (H,a)))
  have shear := (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun t y : ℝ => y - c*t)
    (by fun_prop) (ae_of_all _ fun t => (measurePreserving_sub_right volume (c*t)).map_eq)
  exact shear.quasiMeasurePreserving.ae h

theorem ae_good_site (hv : Measurable v) (ρ : Measure A) [SFinite ρ] (L : Kernel (ℝ × A) Jet) [IsSFiniteKernel L] :
    ∀ᵐ q : CrossPlane, ∀ᵐ a ∂ρ, ∀ᵐ j ∂L (siteOffset v (q,a)), Good q.1 j :=
  (Measure.ae_ae_comm (measurableSet_goodDraw (L.comap _ (measurable_siteOffset hv)) measurable_fst.fst)).mpr
    (ae_of_all _ fun a => ae_good_plane L a (v a))

@[fun_prop] theorem measurable_eval_at (τ : ℝ) : Measurable (eval τ) := measurable_eval.comp measurable_prodMk_left

/-- Each evaluation is a kernel on the actual `(q,a)`, not on an independent
clock. Its finite atom budget can be read back on `(H,a)` alone. -/
def scalarAt (hv : Measurable v) (L : Kernel (ℝ × A) Jet) : Kernel (CrossPlane × A) Scalar :=
  (Kernel.id ×ₖ (L.comap _ (measurable_siteOffset hv))).map (fun p => eval p.1.1.1 p.2)

instance (hv : Measurable v) (L : Kernel (ℝ × A) Jet) [IsMarkovKernel L] : IsMarkovKernel (scalarAt hv L) :=
  Kernel.IsMarkovKernel.map _ (measurable_eval.comp (measurable_fst.fst.fst.prodMk measurable_snd))

theorem scalarAt_apply (hv : Measurable v) (L : Kernel (ℝ × A) Jet) [IsMarkovKernel L] (x : CrossPlane × A) :
    scalarAt hv L x = (L (siteOffset v x)).map (eval x.1.1) := by
  ext s hs
  have hm : Measurable (fun p : (CrossPlane × A) × Jet => eval p.1.1.1 p.2) := measurable_eval.comp (measurable_fst.fst.fst.prodMk measurable_snd)
  rw [scalarAt, Kernel.map_apply' _ hm _ hs,
    Kernel.id_prod_apply' _ _ (hm hs),
    Measure.map_apply (measurable_eval_at _) hs]; rfl

def finitePart {V : Type*} [NormedAddCommGroup V] : Set (Fiber V) := {j | 0 < height j}

theorem measurableSet_finitePart {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] :
    MeasurableSet (finitePart (V := V)) := (isOpen_lt continuous_const continuous_height).measurableSet

/-- `p_i(H,a)`, with values in `[0,1]` for a Markov kernel. -/
def finiteMass (L : Kernel (ℝ × A) Jet) (x : ℝ × A) : ℝ≥0∞ := L x finitePart

@[fun_prop] theorem measurable_finiteMass (L : Kernel (ℝ × A) Jet) : Measurable (finiteMass L) :=
  L.measurable_coe measurableSet_finitePart

private theorem scalarAt_finite_of_good (hv : Measurable v) (L : Kernel (ℝ × A) Jet) [IsMarkovKernel L] (x : CrossPlane × A)
    (hg : ∀ᵐ j ∂L (siteOffset v x), Good x.1.1 j) : scalarAt hv L x finitePart = finiteMass L (siteOffset v x) := by
  rw [scalarAt_apply, Measure.map_apply (measurable_eval_at _) measurableSet_finitePart]
  exact measure_congr (hg.mono fun j hj => propext (finite_eval_iff x.1.1 j hj))

/-- The finite probability is constant for a.e. time on **each fixed line**
for the chosen version of `L`; it is not a function of the partner role. -/
theorem ae_scalarAt_finite_on_line (hv : Measurable v) (L : Kernel (ℝ × A) Jet) [IsMarkovKernel L] (H : ℝ) (a : A) :
    ∀ᵐ τ : ℝ, scalarAt hv L ((τ,H + v a*τ),a) finitePart = finiteMass L (H,a) := by
  filter_upwards [ae_good_line (L (H,a))] with τ hτ
  simpa only [siteOffset_on_line] using scalarAt_finite_of_good hv L ((τ,H+v a*τ),a) (by simpa only [siteOffset_on_line] using hτ)

def leftSite (x : MarkedCross A B) := (x.1,x.2.1)
def rightSite (x : MarkedCross A B) := (x.1,x.2.2)

theorem measurable_leftSite : Measurable (leftSite (A := A) (B := B)) := measurable_fst.prodMk measurable_snd.fst
theorem measurable_rightSite : Measurable (rightSite (A := A) (B := B)) := measurable_fst.prodMk measurable_snd.snd

/-- The conditional **product** of the two scalar laws (compare `scalarKernel_apply`). -/
def scalarKernel (hv : Measurable v) (hw : Measurable w) (L : Kernel (ℝ × A) Jet) (N : Kernel (ℝ × B) Jet) : Kernel (MarkedCross A B) (Scalar × Scalar) :=
  ((scalarAt hv L).comap leftSite measurable_leftSite) ×ₖ
    ((scalarAt hw N).comap rightSite measurable_rightSite)

instance (hv : Measurable v) (hw : Measurable w) (L : Kernel (ℝ × A) Jet) (N : Kernel (ℝ × B) Jet)
    [IsMarkovKernel L] [IsMarkovKernel N] : IsMarkovKernel (scalarKernel hv hw L N) := by
  unfold scalarKernel; infer_instance

theorem scalarKernel_apply (hv : Measurable v) (hw : Measurable w) (L : Kernel (ℝ × A) Jet) (N : Kernel (ℝ × B) Jet)
    [IsMarkovKernel L] [IsMarkovKernel N] (x : MarkedCross A B) : scalarKernel hv hw L N x =
      (scalarAt hv L (leftSite x)).prod (scalarAt hw N (rightSite x)) := Kernel.prod_apply ..

def readPair (p : Observation A B Jet Jet) : Observation A B Scalar Scalar :=
  (p.1, eval p.1.1.1 p.2.1, eval p.1.1.1 p.2.2)

private theorem measurable_eval_comp {t : X → ℝ} {c : X → Jet} (ht : Measurable t) (hc : Measurable c) :
    Measurable (fun x => eval (t x) (c x)) := measurable_eval.comp (ht.prodMk hc)

@[fun_prop] theorem measurable_readPair : Measurable (readPair (A := A) (B := B)) := by
  unfold readPair
  apply Measurable.prodMk measurable_fst; apply Measurable.prodMk
  · exact measurable_eval_comp measurable_fst.fst.fst measurable_snd.fst
  · exact measurable_eval_comp measurable_fst.fst.fst measurable_snd.snd

theorem map_readPair (hv : Measurable v) (hw : Measurable w) (L : Kernel (ℝ × A) Jet) (N : Kernel (ℝ × B) Jet)
    [IsMarkovKernel L] [IsMarkovKernel N] (μ : Measure (MarkedCross A B)) [SFinite μ] :
    (μ ⊗ₘ coeffKernel hv hw L N).map readPair = μ ⊗ₘ scalarKernel hv hw L N := by
  apply Measure.ext_of_lintegral; intro f hf
  rw [lintegral_map hf measurable_readPair, Measure.lintegral_compProd (show Measurable (fun p => f (readPair p)) from hf.comp measurable_readPair),
    Measure.lintegral_compProd hf]; apply lintegral_congr; intro x
  rw [scalarKernel_apply, scalarAt_apply, scalarAt_apply, Measure.map_prod_map _ _ (measurable_eval_at _) (measurable_eval_at _),
    lintegral_map (show Measurable (fun b => f (x,b)) from hf.comp measurable_prodMk_left) ((measurable_eval_at _).prodMap (measurable_eval_at _)), coeffKernel_apply]; rfl

/-- Both good-time tests, now under the actual Jacobian-weighted coefficient law. -/
theorem ae_good_pair (hv : Measurable v) (hw : Measurable w) (ρ : Measure A) (σ : Measure B) [SFinite ρ] [SFinite σ]
    (L : Kernel (ℝ × A) Jet) (N : Kernel (ℝ × B) Jet) [IsMarkovKernel L] [IsMarkovKernel N] :
    ∀ᵐ p ∂baseLaw v w ρ σ ⊗ₘ coeffKernel hv hw L N, Good p.1.1.1 p.2.1 ∧ Good p.1.1.1 p.2.2 := by
  have ml := measurableSet_goodDraw (L.comap _ (measurable_siteOffset hv)) measurable_fst.fst
  have mr := measurableSet_goodDraw (N.comap _ (measurable_siteOffset hw)) measurable_fst.fst
  have hA : ∀ᵐ x ∂(volume : Measure CrossPlane).prod (ρ.prod σ),
      (∀ᵐ j ∂L (siteOffset v (leftSite x)), Good x.1.1 j) ∧ (∀ᵐ j ∂N (siteOffset w (rightSite x)), Good x.1.1 j) := by
    apply (Measure.ae_prod_iff_ae_ae (((measurable_fst.prodMk measurable_snd.fst) ml).inter ((measurable_fst.prodMk measurable_snd.snd) mr))).mpr
    filter_upwards [ae_good_site hv ρ L, ae_good_site hw σ N] with q hq hq'
    exact (Measure.quasiMeasurePreserving_fst.ae hq).and (Measure.quasiMeasurePreserving_snd.ae hq')
  have : SFinite (crossIntensity v w ρ σ) := by unfold crossIntensity; infer_instance
  have ac : baseLaw v w ρ σ ≪ (volume : Measure CrossPlane).prod (ρ.prod σ) :=
    Measure.AbsolutelyContinuous.rfl.prod (withDensity_absolutelyContinuous _ _)
  apply Measure.ae_compProd_of_ae_ae (((measurable_fst.fst.fst.prodMk measurable_snd.fst) measurableSet_good).inter
    ((measurable_fst.fst.fst.prodMk measurable_snd.snd) measurableSet_good))
  filter_upwards [ac.ae_le hA] with x hx
  rw [coeffKernel_apply]; exact (Measure.quasiMeasurePreserving_fst.ae hx.1).and (Measure.quasiMeasurePreserving_snd.ae hx.2)
end

/-! ## Passage from the actual two lists on any bounded area continuity window -/
section
variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]

theorem WeakFinite.map [HasOuterApproxClosed X] [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]
    {M : ℕ → Measure X} {m : Measure X} (h : WeakFinite M m) {g : X → Y} (hg : Measurable g)
    (hc : ∀ᵐ x ∂m, ContinuousAt g x) : WeakFinite (fun n => (M n).map g) (m.map g) := by
  apply WeakFinite.of_bundled _ _ (tendsto_map_of_ae_continuousAt h.tendsto hg hc) <;> intros <;> rfl

variable {A B K T : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace K] [MeasurableSpace T]
  {v : A → ℝ} {w : B → ℝ}

def region (U : Set CrossPlane) : Set (Observation A B K T) := fun x => x.1.1 ∈ U

theorem measurableSet_region {U : Set CrossPlane} (hu : MeasurableSet U) :
    MeasurableSet (region (A := A) (B := B) (K := K) (T := T) U) := measurable_fst.fst hu

/-- All ordered pairs, with the masses already supplied by the two lists. -/
def meetLaw (v : A → ℝ) (w : B → ℝ) (M : Measure (Wire A K)) (N : Measure (Wire B T)) :=
  (M.prod N).map (meet v w)

variable [TopologicalSpace A] [TopologicalSpace B] [PolishSpace A] [PolishSpace B] [BorelSpace A] [BorelSpace B]
  [TopologicalSpace K] [TopologicalSpace T] [MetrizableSpace K] [MetrizableSpace T]
  [SecondCountableTopology K] [SecondCountableTopology T] [BorelSpace K] [BorelSpace T]

/-- The coefficient-and-code observation on `U` converges as a finite measure;
`U` is a window in the plane, not a truncation of the mark or its size. -/
theorem weak_meet (hv : Continuous v) (hw : Continuous w) (cv : ∀ a, |v a| ≤ 1) (cw : ∀ b, |w b| ≤ 1)
    (sep : Transverse v w) (ρ : Measure A) (σ : Measure B) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (L : Kernel (ℝ × A) K) (G : Kernel (ℝ × B) T) [IsMarkovKernel L] [IsMarkovKernel G]
    (M : ℕ → Measure (Wire A K)) (N : ℕ → Measure (Wire B T))
    (hm : ∀ n a b, M n (slab a b) < ∞) (hn : ∀ n a b, N n (slab a b) < ∞)
    (hM : LocalWeak M (wireLaw ρ L)) (hN : LocalWeak N (wireLaw σ G)) {U : Set CrossPlane} (hu : CrossWindow U) :
    WeakFinite (fun n => (meetLaw v w (M n) (N n)).restrict (region U))
      ((baseLaw v w ρ σ ⊗ₘ coeffKernel hv.measurable hw.measurable L G).restrict (region U)) := by
  obtain ⟨D,hD⟩ := hu.bounded
  have (n : ℕ) := sigmaFinite_of_slab _ (hm n)
  have (n : ℕ) := sigmaFinite_of_slab _ (hn n)
  refine WeakFinite.pair_on (M := M) (N := N)
    (.window (finite_wireLaw_slab ρ L (-D) D) (fun i => hm i _ _) (hM _ _))
    (.window (finite_wireLaw_slab σ G (-D) D) (fun i => hn i _ _) (hN _ _))
    (continuous_meet hv hw sep) (measurable_meet hv.measurable hw.measurable)
    (map_meet_wireLaw hv.measurable hw.measurable sep ρ σ L G) (measurableSet_region hu.measurableSet)
    (fun p hp => cross_preimage_subset cv cw sep hD (a := (p.1.1,p.2.1)) hp) ?_
  have := finite_crossIntensity cv cw ρ σ
  have : SFinite (baseLaw v w ρ σ) := inferInstanceAs (SFinite (volume.prod (crossIntensity v w ρ σ)))
  have e : region (A := A) (B := B) (K := K) (T := T) U = (U ×ˢ univ) ×ˢ univ := by rw [prod_univ,prod_univ]; rfl
  rw [e, frontier_prod_univ_eq, prod_univ, ← Measure.fst_apply isClosed_frontier.measurableSet,
    Measure.fst_compProd, baseLaw, frontier_prod_univ_eq, Measure.prod_prod, hu.null_frontier, zero_mul]
end

/-! ## The evaluated whole-wire limit -/
section
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {v : A → ℝ} {w : B → ℝ}

/-- Whole ordered pair experiment including position, codes and compact scalar readings. -/
def sample (v : A → ℝ) (w : B → ℝ) (M : Measure (Wire A Jet)) (N : Measure (Wire B Jet)) :
    Measure (Observation A B Scalar Scalar) := (meetLaw v w M N).map readPair

variable [TopologicalSpace A] [TopologicalSpace B]

omit [MeasurableSpace A] [MeasurableSpace B] in
theorem continuousAt_readPair {p : Observation A B Jet Jet} (hl : Good p.1.1.1 p.2.1) (hr : Good p.1.1.1 p.2.2) :
    ContinuousAt readPair p := by
  have h (k : Observation A B Jet Jet → Jet) (hk : Continuous k) (hg : Good p.1.1.1 (k p)) :
      ContinuousAt (fun x => eval x.1.1.1 (k x)) p :=
    ContinuousAt.comp (f := fun x : Observation A B Jet Jet => (x.1.1.1,k x)) (x := p)
      (continuousAt_eval (x := (p.1.1.1,k p)) hg) ((continuous_fst.fst.fst.prodMk hk).continuousAt)
  exact continuousAt_fst.prodMk ((h _ continuous_snd.fst hl).prodMk (h _ continuous_snd.snd hr))

variable [PolishSpace A] [PolishSpace B] [BorelSpace A] [BorelSpace B]

/-- Convergence *after* evaluation, without extracting an additional subsequence
for signs, infinity, the tests, or the observation window. -/
theorem weak_sample (hv : Continuous v) (hw : Continuous w) (cv : ∀ a, |v a| ≤ 1) (cw : ∀ b, |w b| ≤ 1)
    (sep : Transverse v w) (ρ : Measure A) (σ : Measure B) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (L : Kernel (ℝ × A) Jet) (G : Kernel (ℝ × B) Jet) [IsMarkovKernel L] [IsMarkovKernel G]
    (M : ℕ → Measure (Wire A Jet)) (N : ℕ → Measure (Wire B Jet))
    (hm : ∀ n a b, M n (slab a b) < ∞) (hn : ∀ n a b, N n (slab a b) < ∞)
    (hM : LocalWeak M (wireLaw ρ L)) (hN : LocalWeak N (wireLaw σ G)) {U : Set CrossPlane} (hu : CrossWindow U) :
    WeakFinite (fun n => (sample v w (M n) (N n)).restrict (region U))
      ((baseLaw v w ρ σ ⊗ₘ scalarKernel hv.measurable hw.measurable L G).restrict (region U)) := by
  have hj := weak_meet hv hw cv cw sep ρ σ L G M N hm hn hM hN hu
  have h := ae_good_pair hv.measurable hw.measurable ρ σ L G
  have hh := hj.map measurable_readPair (ae_restrict_of_ae (h.mono fun _ hp => continuousAt_readPair hp.1 hp.2))
  have := finite_crossIntensity cv cw ρ σ
  have : SFinite (baseLaw v w ρ σ) := inferInstanceAs (SFinite (volume.prod (crossIntensity v w ρ σ)))
  have e (m : Measure (Observation A B Jet Jet)) : (m.restrict (region U)).map readPair = (m.map readPair).restrict (region U) :=
    (Measure.restrict_map measurable_readPair (measurableSet_region hu.measurableSet)).symm
  simpa only [e, map_readPair, sample] using hh
end

/-! ## The actual crossing sum and the strip interface -/
section
/-- The lab affine coefficients are already frozen (and may have been
rescaled or had a global gauge subtracted). No bounds on any field. -/
structure LabWire (A : Type*) where
  offset : ℝ
  code : A
  intercept : ℝ
  slope : ℝ

variable {A B D E : Type*}

def LabWire.entry (R : ℝ) (u : LabWire A) : Wire A Jet :=
  ((u.offset/R,u.code), labJet R u.intercept u.slope)

variable [MeasurableSpace A] [MeasurableSpace B]

def staticList (u : D → LabWire A) : Measure (ℝ × A) := Measure.sum fun i => Measure.dirac ((u i).offset,(u i).code)

def wholeList (R : ℝ) (u : D → LabWire A) : Measure (Wire A Jet) :=
  ENNReal.ofReal R⁻¹ • Measure.sum fun i => Measure.dirac ((u i).entry R)

/-- Mere attachment of the marks changes nothing in the input to `StripWeak`. -/
theorem wholeList_fst (R : ℝ) (u : D → LabWire A) : (wholeList R u).fst = empiricalOffset (staticList u) R := by
  simp only [wholeList, staticList, Measure.fst, empiricalOffset, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_sum measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst,
    Measure.map_sum (measurable_offsetScale _).aemeasurable, Measure.map_dirac' (measurable_offsetScale _)]
  rfl

/-- Read at the *physical* crossing time; divide only its location by `R`. -/
def labPair (v : A → ℝ) (w : B → ℝ) (R : ℝ) (u : LabWire A) (z : LabWire B) : Observation A B Scalar Scalar :=
  let X := crossPoint (v u.code) (w z.code) u.offset z.offset
  (((X.1/R,X.2/R),u.code,z.code), finite (u.intercept + X.1*u.slope), finite (z.intercept + X.1*z.slope))

omit [MeasurableSpace A] [MeasurableSpace B] in
theorem readPair_entry (v : A → ℝ) (w : B → ℝ) {R : ℝ} (hR : R ≠ 0) (u : LabWire A) (z : LabWire B) :
    readPair (meet v w (u.entry R,z.entry R)) = labPair v w R u z := by
  let X := crossPoint (v u.code) (w z.code) u.offset z.offset
  have eq : crossPoint (v u.code) (w z.code) (u.offset/R) (z.offset/R) = (X.1/R,X.2/R) := by
    apply Prod.ext <;> dsimp [X,crossPoint,div_eq_mul_inv] <;> ring
  have t : R * (X.1 / R) = X.1 := by field_simp
  simp only [meet, LabWire.entry, readPair, crossMap, eq, eval_labJet, t]; rfl

/-- At each positive scale, equality with the actual double list, not just
with its limit. The two wires need not have met a designated row. -/
theorem sample_wholeList [Countable D] [Countable E] {v : A → ℝ} {w : B → ℝ}
    (hv : Measurable v) (hw : Measurable w) {R : ℝ} (hR : 0 < R) (u : D → LabWire A) (z : E → LabWire B) :
    sample v w (wholeList R u) (wholeList R z) = (ENNReal.ofReal R⁻¹)^2 •
      Measure.sum (fun ij : D × E => Measure.dirac (labPair v w R (u ij.1) (z ij.2))) := by
  simp only [sample, meetLaw, wholeList, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_sum, Measure.dirac_prod_dirac, Measure.map_smul _ (measurable_meet hv hw).aemeasurable,
    Measure.map_smul _ measurable_readPair.aemeasurable, Measure.map_sum (measurable_meet hv hw).aemeasurable,
    Measure.map_dirac' (measurable_meet hv hw), Measure.map_sum measurable_readPair.aemeasurable,
    Measure.map_dirac' measurable_readPair, readPair_entry _ _ hR.ne', smul_smul, sq]
end

/-! ## The second (whole-wire) sampler -/

/-- A single extraction, over all roles and the whole offset axis. On this very
subsequence, every transverse pair on every bounded continuity window has the
stated evaluated conditional product law. In particular `I` may be `Fin 4`.
No bound on the size of the finite vectors attached to the lists is required. -/
theorem exists_wholeWire_sampler {I : Type*} [Countable I] {A : I → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, PolishSpace (A i)] [∀ i, BorelSpace (A i)]
    (M : ∀ i, ℕ → Measure (Wire (A i) Jet)) (ρ : ∀ i, Measure (A i)) [∀ i, IsFiniteMeasure (ρ i)]
    (h : ∀ i, StaticLimit (M i) (ρ i)) (v : ∀ i, A i → ℝ) (hv : ∀ i, Continuous (v i)) (cap : ∀ i a, |v i a| ≤ 1) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ L : ∀ i, Kernel (ℝ × A i) Jet, (∀ i, IsMarkovKernel (L i)) ∧
      (∀ i, LocalWeak (M i ∘ s) (wireLaw (ρ i) (L i))) ∧ ∀ i j, Transverse (v i) (v j) →
      ∀ U, CrossWindow U → WeakFinite (fun n => (sample (v i) (v j) (M i (s n)) (M j (s n))).restrict (region U))
        ((baseLaw (v i) (v j) (ρ i) (ρ j) ⊗ₘ scalarKernel (hv i).measurable (hv j).measurable (L i) (L j)).restrict (region U)) := by
  obtain ⟨s,hs,L,hL,hlim⟩ := exists_local_kernel_subseq M ρ h
  exact ⟨s,hs,L,hL,hlim, fun i j sep _ hu => weak_sample (hv i) (hv j) (cap i) (cap j) sep _ _ (L i) (L j)
    (M i ∘ s) (M j ∘ s) (fun n => (h i).finite_slab (s n)) (fun n => (h j).finite_slab (s n)) (hlim i) (hlim j) hu⟩
end E101.Stationary.JetSample
