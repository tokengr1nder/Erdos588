/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Geometry.Intersection
public import Submission.E101.Stationary.Strip
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public noncomputable section

/-! # Ordered crossings of two transverse whole wires

The two factors below are offset measures in the **same** sample. Nothing is
conditioned on a point being designated, or on the number of other wires through it.
The first coordinate of the plane is time, the second height.
-/

namespace E101.Stationary
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
section
abbrev WirePairs (A B : Type*) := (ℝ × A) × (ℝ × B)
abbrev MarkedCross (A B : Type*) := CrossPlane × (A × B)

/-- Pointwise transversality suffices. In particular any two separated ports work. -/
def Transverse {A B : Type*} (v : A → ℝ) (w : B → ℝ) : Prop := ∀ a b, v a ≠ w b

variable {A B : Type*} {v : A → ℝ} {w : B → ℝ}

def crossMap (v : A → ℝ) (w : B → ℝ) (p : WirePairs A B) : MarkedCross A B :=
  (crossPoint (v p.1.2) (w p.2.2) p.1.1 p.2.1, p.1.2, p.2.2)

theorem continuous_crossMap [TopologicalSpace A] [TopologicalSpace B] (hv : Continuous v) (hw : Continuous w)
    (sep : Transverse v w) : Continuous (crossMap v w) := by
  have ht : Continuous (fun p : WirePairs A B => (p.2.1-p.1.1)/(v p.1.2-w p.2.2)) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun p => sub_ne_zero.mpr (sep _ _))
  unfold crossMap crossPoint; fun_prop

variable [MeasurableSpace A] [MeasurableSpace B]

@[fun_prop] theorem measurable_crossMap (hv : Measurable v) (hw : Measurable w) : Measurable (crossMap v w) := by
  unfold crossMap crossPoint; fun_prop

/-- Actual ordered pair measure, with multiplicity. -/
def crossing (v : A → ℝ) (w : B → ℝ) (m : Measure (ℝ × A)) (n : Measure (ℝ × B)) : Measure (MarkedCross A B) :=
  (m.prod n).map (crossMap v w)

def crossScale (R : ℝ) (p : MarkedCross A B) : MarkedCross A B := ((p.1.1/R,p.1.2/R),p.2)

@[fun_prop] theorem measurable_crossScale (R : ℝ) : Measurable (crossScale (A := A) (B := B) R) := by
  unfold crossScale; fun_prop

/-- Only space is rescaled; the mass divisor is the **area**, not the observed count. -/
def empiricalCross (v : A → ℝ) (w : B → ℝ) (m : Measure (ℝ × A)) (n : Measure (ℝ × B)) (R : ℝ) :=
  (ENNReal.ofReal R⁻¹)^2 • (crossing v w m n).map (crossScale R)

theorem crossing_scale (hv : Measurable v) (hw : Measurable w) (m : Measure (ℝ × A)) (n : Measure (ℝ × B))
    [SFinite m] [SFinite n] (R : ℝ) :
    crossing v w (empiricalOffset m R) (empiricalOffset n R) = empiricalCross v w m n R := by
  simp only [empiricalOffset, crossing, empiricalCross, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.map_smul _ (measurable_crossMap hv hw).aemeasurable, smul_smul, sq, Measure.map_prod_map _ _ (measurable_offsetScale _) (measurable_offsetScale _),
    Measure.map_map (measurable_crossMap hv hw) ((measurable_offsetScale _).prodMap (measurable_offsetScale _)),
    Measure.map_map (measurable_crossScale _) (measurable_crossMap hv hw)]
  congr 2; funext p; refine Prod.ext ?_ rfl; apply Prod.ext <;>
    simp [crossMap, crossScale, offsetScale, crossPoint, div_eq_mul_inv] <;> ring

/-- Rerooting subtracts the lattice vector from a crossing point. -/
def crossShift (g : ℤ × ℤ) (p : MarkedCross A B) : MarkedCross A B := ((p.1.1-g.1,p.1.2-g.2),p.2)

@[fun_prop] theorem measurable_crossShift (g : ℤ × ℤ) : Measurable (crossShift (A := A) (B := B) g) := by
  unfold crossShift; fun_prop

theorem crossing_shift (hv : Measurable v) (hw : Measurable w) (sep : Transverse v w)
    (m : Measure (ℝ × A)) (n : Measure (ℝ × B)) [SFinite m] [SFinite n] (g : ℤ × ℤ) :
    crossing v w (m.map (offsetShear v g)) (n.map (offsetShear w g)) = (crossing v w m n).map (crossShift g) := by
  rw [crossing, Measure.map_prod_map _ _ (measurable_offsetShear hv _) (measurable_offsetShear hw _),
    crossing, Measure.map_map (measurable_crossShift _) (measurable_crossMap hv hw),
    Measure.map_map (measurable_crossMap hv hw) ((measurable_offsetShear hv _).prodMap (measurable_offsetShear hw _))]
  congr 1; funext p
  exact Prod.ext (crossPoint_shift (sep p.1.2 p.2.2) p.1.1 p.2.1 g.1 g.2) rfl

theorem sigmaFinite_of_windows {X : Type*} [MeasurableSpace X] {m : Measure X} (f : X → ℝ)
    (hm : ∀ a b, m (f ⁻¹' Ico a b) < ∞) : SigmaFinite m := by
  refine ⟨⟨⟨fun k : ℕ => f ⁻¹' Ico (-k) k, fun _ => trivial, fun k => hm _ _, ?_⟩⟩⟩
  apply eq_univ_of_forall; intro p
  obtain ⟨k,hk⟩ := exists_nat_gt |f p|
  exact mem_iUnion.mpr ⟨k, (abs_lt.mp hk).1.le, (abs_lt.mp hk).2⟩

theorem sigmaFinite_of_offsetSlab {m : Measure (ℝ × A)} (hm : ∀ a b, m (offsetSlab a b) < ∞) : SigmaFinite m :=
  sigmaFinite_of_windows Prod.fst hm

omit [MeasurableSpace A] [MeasurableSpace B] in
/-- Localize before taking products. This uses the speed cap, not any bound
on the number of wires or any compactness of the mark spaces. -/
theorem cross_preimage_subset (hv : ∀ a, |v a| ≤ 1) (hw : ∀ b, |w b| ≤ 1) (sep : Transverse v w)
    {U : Set CrossPlane} {D : ℝ} (hU : ∀ q ∈ U, |q.1| + |q.2| < D) :
    crossMap v w ⁻¹' (Prod.fst ⁻¹' U) ⊆ offsetSlab (-D) D ×ˢ offsetSlab (-D) D := by
  intro p hp
  let q := (crossMap v w p).1
  have hb := hU q hp
  obtain ⟨h,h'⟩ := crossPoint_solves (sep p.1.2 p.2.2) p.1.1 p.2.1
  have aux (H u : ℝ) (he : q.2 = H + u*q.1) (hu : |u| ≤ 1) : H ∈ Ico (-D) D := by
    have : |H| < D := calc
      |H| = |q.2 - u*q.1| := by rw [he]; ring_nf
      _ ≤ |q.2| + |u*q.1| := abs_sub _ _
      _ ≤ |q.2| + 1 * |q.1| := by rw [abs_mul]; gcongr
      _ < D := by linarith
    exact ⟨(abs_lt.mp this).1.le, (abs_lt.mp this).2⟩
  exact ⟨aux _ _ h (hv _), aux _ _ h' (hw _)⟩

end

/-! ## Change of variables from two free offsets to a crossing -/
open Measure

/-- Lebesgue change of variables (including the absolute Jacobian). -/
theorem crossPoint_volume {v w : ℝ} (hne : v ≠ w) :
    MeasurePreserving (fun p : CrossPlane => crossPoint v w p.1 p.2) volume (ENNReal.ofReal |v-w| • volume) := by
  let c := ENNReal.ofReal |v-w|
  have divMp : MeasurePreserving (fun y : ℝ => y / (v-w)) volume (c • volume) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [div_eq_mul_inv, inv_inv, c] using Real.map_volume_mul_right (inv_ne_zero (sub_ne_zero.mpr hne))
  have first := (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun h h' : ℝ => (h'-h)/(v-w))
    (by fun_prop) (ae_of_all _ fun h => (divMp.comp (measurePreserving_sub_right volume h)).map_eq)
  have last := (MeasurePreserving.id (c • (volume : Measure ℝ))).skew_product (g := fun t h : ℝ => h + v*t)
    (by fun_prop) (ae_of_all _ fun t => (measurePreserving_add_right volume (v*t)).map_eq)
  have H := last.comp (measurePreserving_swap.comp first)
  rw [prod_smul_left] at H
  exact H

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {v : A → ℝ} {w : B → ℝ}

def crossJac (v : A → ℝ) (w : B → ℝ) (z : A × B) : ℝ≥0∞ := ENNReal.ofReal |v z.1 - w z.2|

@[fun_prop] theorem measurable_crossJac (hv : Measurable v) (hw : Measurable w) : Measurable (crossJac v w) := by
  unfold crossJac; fun_prop

/-- Mark law with its Jacobian, **not normalized**. -/
def crossIntensity (v : A → ℝ) (w : B → ℝ) (ρ : Measure A) (σ : Measure B) : Measure (A × B) :=
  (ρ.prod σ).withDensity (crossJac v w)

theorem finite_crossIntensity (hv : ∀ a, |v a| ≤ 1) (hw : ∀ b, |w b| ≤ 1)
    (ρ : Measure A) (σ : Measure B) [IsFiniteMeasure ρ] [IsFiniteMeasure σ] : IsFiniteMeasure (crossIntensity v w ρ σ) := by
  constructor
  rw [crossIntensity, withDensity_apply _ MeasurableSet.univ, restrict_univ]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal 2) (fun p => ENNReal.ofReal_le_ofReal ?_)).trans_lt ?_
  · calc |v p.1 - w p.2| ≤ |v p.1| + |w p.2| := abs_sub ..
         _ ≤ 2 := by linarith [hv p.1, hw p.2]
  · rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem split_wires (ρ : Measure A) (σ : Measure B) [SFinite ρ] [SFinite σ]
    {f : WirePairs A B → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂(volume.prod ρ).prod (volume.prod σ)) =
    ∫⁻ a, ∫⁻ b, ∫⁻ p : CrossPlane, f ((p.1,a),(p.2,b)) ∂volume ∂σ ∂ρ := by
  rw [lintegral_prod _ hf.aemeasurable, lintegral_prod_symm _ hf.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr; intro a
  have hi (u : ℝ) := lintegral_prod_symm' (μ := volume) (ν := σ) (fun z : ℝ × B => f ((u,a),z))
    (hf.comp measurable_prodMk_left)
  simp_rw [hi]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr; intro b
    exact (lintegral_prod _ (by fun_prop : AEMeasurable (fun p : CrossPlane => f ((p.1,a),(p.2,b))) _)).symm
  · apply Measurable.aemeasurable
    exact Measurable.lintegral_prod_right' (f := fun p : (ℝ × B) × ℝ => f ((p.1.1,a),(p.2,p.1.2))) (by fun_prop)

/-- Full marked identity for product offset limits, on the entire plane. -/
theorem crossing_lebesgue (hv : Measurable v) (hw : Measurable w) (sep : Transverse v w)
    (ρ : Measure A) (σ : Measure B) [SFinite ρ] [SFinite σ] :
    crossing v w (volume.prod ρ) (volume.prod σ) = volume.prod (crossIntensity v w ρ σ) := by
  apply Measure.ext_of_lintegral; intro f hf
  rw [crossing, lintegral_map hf (measurable_crossMap hv hw), split_wires ρ σ (f := fun p => f (crossMap v w p)) (hf.comp (measurable_crossMap hv hw)),
    crossIntensity, lintegral_prod_symm _ hf.aemeasurable, lintegral_withDensity_eq_lintegral_mul _
      (measurable_crossJac hv hw) hf.lintegral_prod_left', lintegral_prod _ (by fun_prop)]
  apply lintegral_congr; intro a; apply lintegral_congr; intro b
  simpa only [lintegral_smul_measure, smul_eq_mul, Pi.mul_apply, Function.comp_apply, id_eq, crossJac, crossMap] using
    (crossPoint_volume (sep a b)).lintegral_comp (f := fun q => f (q,a,b)) (hf.comp (measurable_id.prodMk (measurable_const (a := (a,b)))))
end E101.Stationary

namespace E101.Stationary.JetSample
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology
variable {X K : Type*} [MeasurableSpace X] [MeasurableSpace K]

theorem mass_map {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (p : FiniteMeasure Y) {f : Y → Z} (hf : Measurable f) : (p.map f).mass = p.mass :=
  (p.map_apply hf MeasurableSet.univ).trans rfl

theorem map_normalize_of_mass_ne_zero {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    [Nonempty Y] [Nonempty Z] (p : FiniteMeasure Y) {f : Y → Z} (hf : Measurable f) (hp : p.mass ≠ 0) :
    p.normalize.map f = (p.map f).normalize := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((p.normalize : Measure Y).map f) = _
  rw [p.toMeasure_normalize_eq_of_nonzero (p.mass_nonzero_iff.mp hp), Measure.map_smul _ hf.aemeasurable,
    (p.map f).toMeasure_normalize_eq_of_nonzero ((p.map f).mass_nonzero_iff.mp (by rwa [mass_map _ hf])), mass_map _ hf]
  rfl

/-- Finite-measure mapping theorem with discontinuities on a *limit*-null
set. The observed measures need not avoid that set. In the portmanteau
argument the closed envelope of a preimage adds no limiting mass. -/
theorem tendsto_map_of_ae_continuousAt [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    [TopologicalSpace K] [OpensMeasurableSpace K] {P : ℕ → FiniteMeasure X} {p : FiniteMeasure X}
    (h : Tendsto P atTop (𝓝 p)) {g : X → K} (hg : Measurable g) (hc : ∀ᵐ x ∂(p : Measure X), ContinuousAt g x) :
    Tendsto (fun n => (P n).map g) atTop (𝓝 (p.map g)) := by
  have hm : Tendsto (fun n => ((P n).map g).mass) atTop (𝓝 (p.map g).mass) := by
    simpa only [mass_map _ hg] using h.mass
  rcases eq_or_ne (p.map g) 0 with hz | nz
  · rw [hz] at hm ⊢; exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hm
  have hp : p.mass ≠ 0 := by simpa only [mass_map _ hg] using (p.map g).mass_nonzero_iff.mpr nz
  have : Nonempty X := ⟨(nonempty_of_measure_ne_zero ((p.null_iff_toMeasure_null univ).not.mp hp)).choose⟩
  have : Nonempty K := Nonempty.map g inferInstance
  have hn : ∀ᵐ x ∂(p.normalize : Measure X), ContinuousAt g x := by
    rw [p.toMeasure_normalize_eq_of_nonzero (p.mass_nonzero_iff.mp hp)]; exact Measure.ae_smul_measure hc _
  apply (FiniteMeasure.tendsto_normalize_iff_tendsto nz).mp ⟨?_, hm⟩
  rw [← map_normalize_of_mass_ne_zero _ hg hp]
  suffices H : Tendsto (fun n => (P n).normalize.map g) atTop (𝓝 (p.normalize.map g)) by
    exact H.congr' ((h.mass.eventually_ne hp).mono fun n hn => map_normalize_of_mass_ne_zero _ hg hn)
  apply tendsto_of_forall_isClosed_limsup_le'; intro F hF
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hg hF.measurableSet]
  have e : closure (g ⁻¹' F) =ᵐ[(p.normalize : Measure X)] g ⁻¹' F := by
    filter_upwards [hn] with x hx
    apply propext; refine ⟨fun hcl => ?_, fun ht => subset_closure ht⟩
    exact hF.closure_subset_iff.mpr (image_preimage_subset g F) (mem_closure_image hx hcl)
  exact (limsup_le_limsup (Eventually.of_forall fun n => measure_mono (μ := ((P n).normalize : Measure X))
    (subset_closure (s := g ⁻¹' F)))).trans ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      (FiniteMeasure.tendsto_normalize_of_tendsto h (p.mass_nonzero_iff.mp hp)) isClosed_closure).trans_eq (measure_congr e))

end E101.Stationary.JetSample

/-! ## Finite-window weak-convergence tools (zero mass allowed) -/
namespace E101.Stationary.CrossWeakTools
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace X] [TopologicalSpace Y]
  [OpensMeasurableSpace X] [OpensMeasurableSpace Y]

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
private theorem inhabited_of_mass {m : FiniteMeasure X} (hm : m ≠ 0) : Nonempty X :=
  ⟨(nonempty_of_measure_ne_zero ((m.null_iff_toMeasure_null univ).not.mp (m.mass_nonzero_iff.mpr hm))).choose⟩

omit [TopologicalSpace X] [TopologicalSpace Y] [OpensMeasurableSpace X] [OpensMeasurableSpace Y] in
private theorem prod_normalized [Nonempty X] [Nonempty Y] (m : FiniteMeasure X) (n : FiniteMeasure Y) :
    m.prod n = (m.mass*n.mass) • (m.normalize.prod n.normalize).toFiniteMeasure := by
  have he (p : FiniteMeasure X) : (p : Measure X) = p.mass • (p.normalize : Measure X) :=
    congrArg FiniteMeasure.toMeasure p.self_eq_mass_smul_normalize
  have he' : (n : Measure Y) = n.mass • (n.normalize : Measure Y) :=
    congrArg FiniteMeasure.toMeasure n.self_eq_mass_smul_normalize
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_prod, he m, he', Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]; rfl

/-- Continuity of products of finite measures, including a vanishing factor. -/
theorem tendsto_prod [SecondCountableTopology X] [SecondCountableTopology Y]
    [PseudoMetrizableSpace X] [PseudoMetrizableSpace Y] {M : ℕ → FiniteMeasure X} {N : ℕ → FiniteMeasure Y}
    {m : FiniteMeasure X} {n : FiniteMeasure Y} (hm : Tendsto M atTop (𝓝 m)) (hn : Tendsto N atTop (𝓝 n)) :
    Tendsto (fun k => (M k).prod (N k)) atTop (𝓝 (m.prod n)) := by
  have hmass := hm.mass.mul hn.mass
  rcases eq_or_ne (m.prod n) 0 with hz | nz
  · rw [hz]; apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
    simpa only [FiniteMeasure.mass_prod, ← FiniteMeasure.mass_prod m n, hz, FiniteMeasure.zero_mass] using hmass
  have mx : m ≠ 0 := fun e => nz (by simp [e])
  have ny : n ≠ 0 := fun e => nz (by simp [e])
  let _ := inhabited_of_mass mx; let _ := inhabited_of_mass ny
  have hp := (ProbabilityMeasure.continuous_prod.tendsto (m.normalize,n.normalize)).comp
    ((FiniteMeasure.tendsto_normalize_of_tendsto hm mx).prodMk_nhds (FiniteMeasure.tendsto_normalize_of_tendsto hn ny))
  have hh := hmass.smul ((ProbabilityMeasure.toFiniteMeasure_continuous.tendsto _).comp hp)
  simpa only [Function.comp_apply, ← prod_normalized] using hh

variable {M : ℕ → FiniteMeasure X} {m : FiniteMeasure X}

def cut (m : FiniteMeasure X) (s : Set X) : FiniteMeasure X := ⟨(m : Measure X).restrict s, inferInstance⟩

theorem tendsto_cut [HasOuterApproxClosed X] (hm : Tendsto M atTop (𝓝 m)) {s : Set X} (hs : MeasurableSet s)
    (hbd : (m : Measure X) (frontier s) = 0) : Tendsto (fun k => cut (M k) s) atTop (𝓝 (cut m s)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr; intro f
  let B := {z : ℝ // ‖z‖ ≤ ‖f‖}
  let g (x : X) : B := ⟨s.indicator f x, (norm_indicator_le_norm_self (s := s) f x).trans (f.norm_coe_le_norm x)⟩
  have hg : Measurable g := (f.continuous.measurable.indicator hs).subtype_mk
  have hc : ∀ᵐ x ∂(m : Measure X), ContinuousAt g x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hbd] with x hx
    exact tendsto_subtype_rng.mpr (f.continuous.continuousOn.continuousAt_indicator hx)
  let out : B →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup Subtype.val continuous_subtype_val ‖f‖ Subtype.property
  have test (p : FiniteMeasure X) : ∫ z, out z ∂(p.map g : Measure B) = ∫ x, f x ∂(cut p s : Measure X) := by
    rw [FiniteMeasure.toMeasure_map,integral_map hg.aemeasurable out.continuous.measurable.aestronglyMeasurable]
    exact integral_indicator hs
  simpa only [test] using FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (JetSample.tendsto_map_of_ae_continuousAt hm hg hc) out

theorem tendsto_map [HasOuterApproxClosed X] (hm : Tendsto M atTop (𝓝 m)) {f : X → Y} (hf : Continuous f) (hfm : Measurable f) :
    Tendsto (fun k => (M k).map f) atTop (𝓝 (m.map f)) :=
  JetSample.tendsto_map_of_ae_continuousAt hm hfm (ae_of_all _ fun _ => hf.continuousAt)
end E101.Stationary.CrossWeakTools

/-! ## Local weak limit on spatial continuity windows -/
namespace E101.Stationary
open MeasureTheory Set Filter TopologicalSpace ProbabilityTheory Topology
open scoped ENNReal Topology BoundedContinuousFunction
section
/-- A bounded Lebesgue continuity window, with its actual endpoint convention. -/
structure CrossWindow (U : Set CrossPlane) : Prop where
  measurableSet : MeasurableSet U
  bounded : ∃ D : ℝ, ∀ q ∈ U, |q.1| + |q.2| < D
  null_frontier : volume (frontier U) = 0

instance instSFiniteEmpiricalOffset {Z : Type*} [MeasurableSpace Z] (m : Measure (ℝ × Z)) [SFinite m] (R : ℝ) :
    SFinite (empiricalOffset m R) := by unfold empiricalOffset; infer_instance

namespace JetSample
theorem finite_static_slab {A : Type*} [MeasurableSpace A] (ρ : Measure A) [IsFiniteMeasure ρ] (a b : ℝ) :
    (volume.prod ρ) (offsetSlab a b) < ∞ := by
  rw [offsetSlab, ← prod_univ, Measure.prod_prod, Real.volume_Ico]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- Weak convergence of finite measures, including the local finiteness facts
needed to use the result with unbundled pushforwards. -/
structure WeakFinite {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (M : ℕ → Measure X) (m : Measure X) : Prop where
  finite (n) : IsFiniteMeasure (M n)
  limitFinite : IsFiniteMeasure m
  tests (f : X →ᵇ ℝ) : Tendsto (fun n => ∫ x, f x ∂M n) atTop (𝓝 (∫ x, f x ∂m))

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]

theorem WeakFinite.of_bundled (P : ℕ → FiniteMeasure X) (p : FiniteMeasure X) (h : Tendsto P atTop (𝓝 p))
    {M : ℕ → Measure X} {m : Measure X} (hP : ∀ n, (P n : Measure X) = M n) (hp : (p : Measure X) = m) : WeakFinite M m := by
  obtain rfl := funext hP; subst m; exact ⟨fun _ => inferInstance, inferInstance,FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h⟩

theorem WeakFinite.tendsto {M : ℕ → Measure X} {m : Measure X} (h : WeakFinite M m) :
    Tendsto (β := FiniteMeasure X) (fun n => ⟨M n,h.finite n⟩) atTop (𝓝 ⟨m,h.limitFinite⟩) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr h.tests

theorem WeakFinite.window {M : ℕ → Measure X} {m : Measure X} {S : Set X}
    (hm : m S < ∞) (hM : ∀ n, M n S < ∞)
    (tests : ∀ f : X →ᵇ ℝ, Tendsto (fun n => ∫ x in S, f x ∂M n) atTop (𝓝 (∫ x in S, f x ∂m))) :
    WeakFinite (fun n => (M n).restrict S) (m.restrict S) :=
  ⟨fun n => isFiniteMeasure_restrict.mpr (hM n).ne,isFiniteMeasure_restrict.mpr hm.ne,tests⟩

/-- A product observation only needs marginal convergence on two finite windows
containing the preimage of its test region. The full limit controls the boundary. -/
theorem WeakFinite.pair_on [SecondCountableTopology X] [PseudoMetrizableSpace X]
    [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y] [PseudoMetrizableSpace Y]
    {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z] [OpensMeasurableSpace Z] [HasOuterApproxClosed Z]
    {M : ℕ → Measure X} {N : ℕ → Measure Y} {m : Measure X} {n : Measure Y}
    [∀ i, SFinite (M i)] [∀ i, SFinite (N i)] [SFinite m] [SFinite n] {S : Set X} {T : Set Y}
    (hM : WeakFinite (fun i => (M i).restrict S) (m.restrict S))
    (hN : WeakFinite (fun i => (N i).restrict T) (n.restrict T))
    {f : X × Y → Z} (hc : Continuous f) (hf : Measurable f) {ν : Measure Z} (hj : (m.prod n).map f = ν)
    {U : Set Z} (hu : MeasurableSet U) (sub : f ⁻¹' U ⊆ S ×ˢ T) (bd : ν (frontier U) = 0) :
    WeakFinite (fun i => (((M i).prod (N i)).map f).restrict U) (ν.restrict U) := by
  have loc (p : Measure X) (q : Measure Y) [SFinite p] [SFinite q] :
      (((p.restrict S).prod (q.restrict T)).map f).restrict U = ((p.prod q).map f).restrict U := by
    simp only [Measure.restrict_map hf hu,Measure.prod_restrict,Measure.restrict_restrict_of_subset sub]
  have le : ((m.restrict S).prod (n.restrict T)).map f ≤ ν := by
    rw [← hj, Measure.prod_restrict]; exact Measure.map_mono Measure.restrict_le_self hf
  have obs := CrossWeakTools.tendsto_map (CrossWeakTools.tendsto_prod hM.tendsto hN.tendsto) hc hf
  have cut := CrossWeakTools.tendsto_cut obs hu (le.absolutelyContinuous bd)
  exact .of_bundled _ _ cut (fun i => loc (M i) (N i)) ((loc m n).trans (by rw [hj]))
end JetSample

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [tA : TopologicalSpace A] [tB : TopologicalSpace B] [SecondCountableTopology A] [SecondCountableTopology B]
  [PseudoMetrizableSpace A] [PseudoMetrizableSpace B] [OpensMeasurableSpace A] [OpensMeasurableSpace B]
  {v : A → ℝ} {w : B → ℝ}

/-- Deterministic pushforward theorem: weak convergence of the two finite
height restrictions suffices; no joint probabilistic hypothesis. -/
theorem tendsto_crossing_window (hv : Continuous v) (hw : Continuous w) (hvm : Measurable v) (hwm : Measurable w)
    (cv : ∀ a, |v a| ≤ 1) (cw : ∀ b, |w b| ≤ 1) (sep : Transverse v w)
    (ρ : Measure A) (σ : Measure B) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (M : ℕ → Measure (ℝ × A)) (N : ℕ → Measure (ℝ × B)) [∀ i, SFinite (M i)] [∀ i, SFinite (N i)]
    {U : Set CrossPlane} (hU : CrossWindow U) {D : ℝ} (hD : ∀ q ∈ U, |q.1| + |q.2| < D)
    (hM : ∀ i, M i (offsetSlab (-D) D) < ∞) (hN : ∀ i, N i (offsetSlab (-D) D) < ∞)
    (hA : ∀ f : (ℝ × A) →ᵇ ℝ, Tendsto (fun i => ∫ p in offsetSlab (-D) D, f p ∂M i) atTop
      (𝓝 (∫ p in offsetSlab (-D) D, f p ∂volume.prod ρ)))
    (hB : ∀ f : (ℝ × B) →ᵇ ℝ, Tendsto (fun i => ∫ p in offsetSlab (-D) D, f p ∂N i) atTop
      (𝓝 (∫ p in offsetSlab (-D) D, f p ∂volume.prod σ))) (f : MarkedCross A B →ᵇ ℝ) :
    Tendsto (fun i => ∫ p in Prod.fst ⁻¹' U, f p ∂crossing v w (M i) (N i)) atTop
      (𝓝 (∫ p in Prod.fst ⁻¹' U, f p ∂volume.prod (crossIntensity v w ρ σ))) := by
  have := finite_crossIntensity cv cw ρ σ
  have bd : volume.prod (crossIntensity v w ρ σ) (frontier (Prod.fst ⁻¹' U)) = 0 := by
    rw [← prod_univ,frontier_prod_univ_eq,Measure.prod_prod,hU.null_frontier,zero_mul]
  exact (JetSample.WeakFinite.pair_on (M := M) (N := N)
    (.window (JetSample.finite_static_slab ρ (-D) D) hM hA) (.window (JetSample.finite_static_slab σ (-D) D) hN hB)
    (continuous_crossMap hv hw sep) (measurable_crossMap hvm hwm) (crossing_lebesgue hvm hwm sep ρ σ)
    (hU.measurableSet.preimage measurable_fst) (cross_preimage_subset cv cw sep hD) bd).tests f

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction (ℤ × ℤ) Ω] [MeasurableConstVAdd (ℤ × ℤ) Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Kernel Ω (ℝ × A)} {κ : Kernel Ω (ℝ × B)}

/-- From any diverging real scales, extract one deterministic subsequence.
A.e. in the same sample, the crossing measure converges on **every** bounded
Lebesgue continuity window against **all** bounded continuous tests in
position and both marks (no compactness or probability normalization). -/
theorem IsStripKernel.exists_crossWeak_subseq_of_pseudoMetrizable (K : IsStripKernel μ ν v) (L : IsStripKernel μ κ w)
    (erg : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
    (hv : Continuous v) (hw : Continuous w) (sep : Transverse v w) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ U, CrossWindow U → ∀ f : MarkedCross A B →ᵇ ℝ,
      Tendsto (fun n => ∫ p in Prod.fst ⁻¹' U, f p ∂empiricalCross v w (ν x) (κ x) (R (k n))) atTop
        (𝓝 (∫ p in Prod.fst ⁻¹' U, f p ∂volume.prod (crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)))) := by
  let _ := K.finite_markMarginal; let _ := L.finite_markMarginal
  obtain ⟨a,ha,hA⟩ := K.exists_localWeak_subseq erg (fun j : ℕ => -(j:ℝ)) (fun j : ℕ => (j:ℝ)) hR
  obtain ⟨b,hb,hB⟩ := L.exists_localWeak_subseq erg (fun j : ℕ => -(j:ℝ)) (fun j : ℕ => (j:ℝ)) (hR.comp ha.tendsto_atTop)
  refine ⟨a ∘ b, ha.comp hb, ?_⟩
  filter_upwards [hA,hB,K.ae_locallyFinite,L.ae_locallyFinite] with x h₁ h₂ hx hy U hU f
  let _ := sigmaFinite_of_offsetSlab hx; let _ := sigmaFinite_of_offsetSlab hy
  obtain ⟨D,hD⟩ := hU.bounded
  obtain ⟨j,hj⟩ := exists_nat_gt D
  simp only [← crossing_scale K.measurable_speed L.measurable_speed]
  apply tendsto_crossing_window hv hw K.measurable_speed L.measurable_speed K.speed_bound L.speed_bound sep
    _ _ _ _ hU (fun q hq => (hD q hq).trans hj) (fun _ => empiricalOffset_finite hx ..) (fun _ => empiricalOffset_finite hy ..)
    (fun g => (h₁ j g).comp hb.tendsto_atTop) (h₂ j)
end

/-! ## Joint measurability of the actual sample product -/

section
variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  {v : A → ℝ} {w : B → ℝ}

/-- A pointwise finite restriction with *no* bound uniform in the sample. -/
private def localSlab (ν : Kernel Ω (ℝ × A)) (D : ℝ) : Kernel Ω (ℝ × A) := by
  classical
  exact { toFun := fun x => if ν x (offsetSlab (-D) D) < ∞ then (ν x).restrict (offsetSlab (-D) D) else 0
          measurable' := Measurable.ite (measurableSet_lt (ν.measurable_coe (measurableSet_offsetSlab _ _)) measurable_const)
            (ν.restrict (measurableSet_offsetSlab (-D) D)).measurable measurable_const }

private theorem localSlab_finite (ν : Kernel Ω (ℝ × A)) (D : ℝ) (x : Ω) : IsFiniteMeasure (localSlab ν D x) := by
  classical
  change IsFiniteMeasure (if _ then _ else _)
  split_ifs with h
  · exact isFiniteMeasure_restrict.mpr h.ne
  · infer_instance

private theorem measurable_sample_product {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Kernel Ω X) (Q : Kernel Ω Y) [∀ x, IsFiniteMeasure (P x)] [∀ x, IsFiniteMeasure (Q x)] :
    Measurable fun x => (P x).prod (Q x) := by
  apply Measure.measurable_of_measurable_coe; intro s hs
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    obtain ⟨s, hs, t, ht, rfl⟩ := hs
    simp only [Measure.prod_prod]; exact (P.measurable_coe hs).mul (Q.measurable_coe ht)
  | compl s hs ih =>
    simp_rw [measure_compl hs (measure_ne_top _ _), ← univ_prod_univ, Measure.prod_prod]
    exact ((P.measurable_coe .univ).mul (Q.measurable_coe .univ)).sub ih
  | iUnion f hd hf ih => simp_rw [measure_iUnion hd hf]; exact Measurable.tsum ih

variable [AddAction (ℤ × ℤ) Ω] {μ : Measure Ω} {ν : Kernel Ω (ℝ × A)} {κ : Kernel Ω (ℝ × B)}
  (K : IsStripKernel μ ν v) (L : IsStripKernel μ κ w) (sep : Transverse v w)
section
include K L

theorem IsStripKernel.aemeasurable_wirePairs : AEMeasurable (fun x => (ν x).prod (κ x)) μ := by
  classical
  let S (i : ℕ) : Set (WirePairs A B) := offsetSlab (-i) i ×ˢ offsetSlab (-i) i
  have hm (i : ℕ) : MeasurableSet (S i) := (measurableSet_offsetSlab _ _).prod (measurableSet_offsetSlab _ _)
  let P (i : ℕ) := localSlab ν i; let Q (i : ℕ) := localSlab κ i
  let M (i : ℕ) : Kernel Ω (WirePairs A B) := by
    let _ : ∀ x, IsFiniteMeasure (P i x) := localSlab_finite _ _
    let _ : ∀ x, IsFiniteMeasure (Q i x) := localSlab_finite _ _
    exact ⟨fun x => (P i x).prod (Q i x), measurable_sample_product _ _⟩
  let J := Kernel.sum fun i => (M i).restrict (MeasurableSet.disjointed hm i)
  refine J.measurable.aemeasurable.congr ?_
  filter_upwards [K.ae_locallyFinite,L.ae_locallyFinite] with x hx hy
  let _ := sigmaFinite_of_offsetSlab hx; let _ := sigmaFinite_of_offsetSlab hy
  have he (i : ℕ) : M i x = ((ν x).prod (κ x)).restrict (S i) := by
    simp only [M, P, Q, localSlab, Kernel.coe_mk, hx, hy, ite_true, Measure.prod_restrict, S]
  have hU : ⋃ i, S i = univ := by
    apply eq_univ_of_forall; intro p
    obtain ⟨i,hi⟩ := exists_nat_gt (max |p.1.1| |p.2.1|)
    obtain ⟨ha,hb⟩ := abs_lt.mp ((le_max_left ..).trans_lt hi)
    obtain ⟨hc,hd⟩ := abs_lt.mp ((le_max_right ..).trans_lt hi)
    exact mem_iUnion.mpr ⟨i,⟨ha.le,hb⟩,hc.le,hd⟩
  simp only [J, Kernel.sum_apply, Kernel.restrict_apply, he, Measure.restrict_restrict_of_subset (disjointed_subset S _),
    ← Measure.restrict_iUnion (disjoint_disjointed S) (MeasurableSet.disjointed hm), iUnion_disjointed, hU, Measure.restrict_univ]

theorem IsStripKernel.aemeasurable_crossing : AEMeasurable (fun x => crossing v w (ν x) (κ x)) μ :=
  (Measure.measurable_map _ (measurable_crossMap K.measurable_speed L.measurable_speed)).comp_aemeasurable (K.aemeasurable_wirePairs L)

theorem IsStripKernel.ae_crossShift (sep : Transverse v w) (g : ℤ × ℤ) : ∀ᵐ x ∂μ,
    crossing v w (ν (g +ᵥ x)) (κ (g +ᵥ x)) = (crossing v w (ν x) (κ x)).map (crossShift g) := by
  filter_upwards [K.map_shift g, L.map_shift g, K.ae_locallyFinite, L.ae_locallyFinite] with x h₁ h₂ hx hy
  let _ := sigmaFinite_of_offsetSlab hx; let _ := sigmaFinite_of_offsetSlab hy
  rw [h₁,h₂,crossing_shift K.measurable_speed L.measurable_speed sep]
end

/-! ## Actual mark measures on half-open squares -/

def crossSquare (r : ℝ) : Set CrossPlane := Ico 0 r ×ˢ Ico 0 r

theorem measurableSet_crossSquare (r : ℝ) : MeasurableSet (crossSquare r) := measurableSet_Ico.prod measurableSet_Ico

theorem crossSquare_bounded (r : ℝ) : ∃ D : ℝ, ∀ q ∈ crossSquare r, |q.1|+|q.2| < D := by
  refine ⟨r+r, ?_⟩; rintro q ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  rw [abs_of_nonneg h₁, abs_of_nonneg h₃]; linarith

theorem crossWindow_unit : CrossWindow (crossSquare 1) := by
  refine ⟨measurableSet_crossSquare _, crossSquare_bounded _, ?_⟩
  rw [crossSquare, frontier_prod_eq, Measure.volume_eq_prod]
  have hh : (volume : Measure ℝ) {0, 1} = 0 := ((Set.finite_singleton 1).insert 0).measure_zero _
  apply measure_union_null <;> simp [hh, frontier_Ico (zero_lt_one : (0:ℝ) < 1)]

@[simp] theorem volume_crossSquare_one : volume (crossSquare 1) = 1 := by
  simp [crossSquare, Measure.volume_eq_prod ℝ ℝ, Real.volume_Ico]

/-- Project onto the marks only after restricting to the indicated half-open square. -/
def squareMarks (r : ℝ) (c : Measure (MarkedCross A B)) : Measure (A × B) :=
  (c.restrict (Prod.fst ⁻¹' crossSquare r)).map Prod.snd

theorem squareMarks_apply (r : ℝ) (c : Measure (MarkedCross A B)) {T : Set (A × B)} (hT : MeasurableSet T) :
    squareMarks r c T = c (crossSquare r ×ˢ T) := by
  rw [squareMarks, Measure.map_apply measurable_snd hT, Measure.restrict_apply (hT.preimage measurable_snd)]
  congr 1; ext p; exact and_comm

theorem empiricalCross_unit (m : Measure (ℝ × A)) (n : Measure (ℝ × B)) {R : ℝ} (hR : 0 < R)
    {T : Set (A × B)} (hT : MeasurableSet T) :
    (empiricalCross v w m n R).real (crossSquare 1 ×ˢ T) =
    (R*R)⁻¹ * (crossing v w m n).real (crossSquare R ×ˢ T) := by
  have he : crossScale R ⁻¹' (crossSquare 1 ×ˢ T) = crossSquare R ×ˢ T := by
    ext p
    simp only [mem_preimage, crossScale, crossSquare, mem_prod, mem_Ico, le_div_iff₀ hR, div_lt_iff₀ hR, zero_mul, one_mul]
  rw [measureReal_def, empiricalCross, Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_crossScale _) ((measurableSet_crossSquare _).prod hT),
    he, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.mpr hR.le), measureReal_def, mul_inv_rev, sq]

section
include K L

/-- The actual mark-valued square measure is a.e. measurable even though the input kernels
need not be finite kernels or globally s-finite kernels. -/
theorem IsStripKernel.aemeasurable_squareMarks (r : ℝ) :
    AEMeasurable (fun x => squareMarks r (crossing v w (ν x) (κ x))) μ := by
  have hm : Measurable (squareMarks (A := A) (B := B) r) := by
    apply Measure.measurable_of_measurable_coe; intro T hT
    simp only [squareMarks_apply _ _ hT]; exact Measure.measurable_coe ((measurableSet_crossSquare _).prod hT)
  exact hm.comp_aemeasurable (K.aemeasurable_crossing L)

include sep in
theorem IsStripKernel.ae_square_finite : ∀ᵐ x ∂μ, ∀ r : ℝ, ∀ T : Set (A × B),
    crossing v w (ν x) (κ x) (crossSquare r ×ˢ T) < ∞ := by
  filter_upwards [K.ae_locallyFinite,L.ae_locallyFinite] with x hx hy r T
  let _ := sigmaFinite_of_offsetSlab hy
  obtain ⟨D,hD⟩ := crossSquare_bounded r
  refine (measure_mono (prod_mono (Subset.refl (crossSquare r)) (subset_univ T))).trans_lt ?_
  rw [crossing, prod_univ, Measure.map_apply (measurable_crossMap K.measurable_speed L.measurable_speed) ((measurableSet_crossSquare _).preimage measurable_fst)]
  exact (measure_mono (cross_preimage_subset K.speed_bound L.speed_bound sep hD)).trans_lt
    ((Measure.prod_prod _ _).trans_lt (ENNReal.mul_lt_top (hx _ _) (hy _ _)))
end

/-! ## Lattice covariance and an exact square sum, including boundary atoms -/
open Finset
section
private theorem split_axis {X : Type*} [MeasurableSpace X] (m : Measure X) {g : X → ℝ} (hg : Measurable g)
    {S : Set X} (hS : MeasurableSet S) (n : ℕ) :
    m ((g ⁻¹' Ico 0 (n:ℝ)) ∩ S) = ∑ i ∈ range n, m ((g ⁻¹' Ico (i:ℝ) (i+1)) ∩ S) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← Ico_union_Ico_eq_Ico n.cast_nonneg (show (n:ℝ) ≤ n+1 by linarith), preimage_union,
      union_inter_distrib_right, measure_union, ih, sum_range_succ]
    · exact Disjoint.mono inter_subset_left inter_subset_left (Disjoint.preimage _ Ico_disjoint_Ico_same)
    · exact (measurableSet_Ico.preimage hg).inter hS

private def tile (i j : ℕ) : Set CrossPlane := Ico (i:ℝ) (i+1) ×ˢ Ico (j:ℝ) (j+1)

/-- Exact partition, with no error even when crossings lie on grid lines. -/
private theorem square_tiling (m : Measure (MarkedCross A B)) {T : Set (A × B)} (hT : MeasurableSet T) (n : ℕ) :
    m (crossSquare n ×ˢ T) = ∑ i ∈ range n, ∑ j ∈ range n, m (tile i j ×ˢ T) := by
  let t (p : MarkedCross A B) := p.1.1
  let y (p : MarkedCross A B) := p.1.2
  let z (p : MarkedCross A B) := p.2
  have rect (I J : Set ℝ) : ((I ×ˢ J) ×ˢ T) = (t ⁻¹' I) ∩ ((y ⁻¹' J) ∩ (z ⁻¹' T)) := by ext p; exact and_assoc
  have swap (I J : Set ℝ) : ((t ⁻¹' I) ∩ ((y ⁻¹' J) ∩ (z ⁻¹' T))) = (y ⁻¹' J) ∩ ((t ⁻¹' I) ∩ (z ⁻¹' T)) := by
    ext p; exact and_left_comm
  rw [crossSquare, rect, split_axis m (g := t) (by dsimp [t]; fun_prop) (((measurableSet_Ico.preimage
    (show Measurable y by dsimp [y]; fun_prop))).inter (hT.preimage measurable_snd))]
  apply sum_congr rfl; intro i _
  rw [swap, split_axis m (g := y) (by dsimp [y]; fun_prop) ((measurableSet_Ico.preimage
    (show Measurable t by dsimp [t]; fun_prop)).inter (hT.preimage measurable_snd))]
  simp only [tile, rect, swap (Ico (i:ℝ) (i+1)), z]

omit [MeasurableSpace A] [MeasurableSpace B] in
private theorem shift_preimage_unit (i j : ℕ) (T : Set (A × B)) :
    crossShift ((i:ℤ),(j:ℤ)) ⁻¹' (crossSquare 1 ×ˢ T) = tile i j ×ˢ T := by
  ext p
  simp only [Set.mem_preimage, crossShift, crossSquare, tile, Set.mem_prod, Set.mem_Ico, Int.cast_natCast]
  constructor <;> rintro ⟨⟨⟨ha,hb⟩,hc,hd⟩,ht⟩ <;> exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,ht⟩

include K L sep

/-- The box mean of unit counts is *exactly* the normalized unscaled count in
`[0,n)²`. It is a finite sum in a single sample, even before first moments of
crossing counts have been proved. -/
theorem IsStripKernel.ae_crossBoxMean {T : Set (A × B)} (hT : MeasurableSet T) : ∀ᵐ x ∂μ, ∀ n : ℕ,
    latticeBoxMean (fun z => (crossing v w (ν z) (κ z)).real (crossSquare 1 ×ˢ T)) 0 n n x =
    ((n:ℝ)*n)⁻¹ * (crossing v w (ν x) (κ x)).real (crossSquare n ×ˢ T) := by
  filter_upwards [ae_all_iff.2 K.map_shift, ae_all_iff.2 L.map_shift, K.ae_locallyFinite, L.ae_locallyFinite,
    K.ae_square_finite L sep] with x hx hy h₁ h₂ hfin n
  let _ := sigmaFinite_of_offsetSlab h₁; let _ := sigmaFinite_of_offsetSlab h₂
  let m := crossing v w (ν x) (κ x)
  have shift (i j : ℕ) : crossing v w (ν (((i:ℤ),(j:ℤ)) +ᵥ x)) (κ (((i:ℤ),(j:ℤ)) +ᵥ x)) (crossSquare 1 ×ˢ T) =
      m (tile i j ×ˢ T) := by
    rw [hx,hy,crossing_shift K.measurable_speed L.measurable_speed sep, Measure.map_apply (measurable_crossShift _) ((measurableSet_crossSquare _).prod hT), shift_preimage_unit]
  have hf := (hfin n T).ne
  change m (crossSquare n ×ˢ T) ≠ ∞ at hf
  rw [square_tiling m hT] at hf
  simp only [latticeBoxMean_eq_sum, zero_add, measureReal_def, shift]
  change _ = _ * (m (crossSquare n ×ˢ T)).toReal
  rw [square_tiling m hT, ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hf)]
  congr 1; apply sum_congr rfl; intro i hi
  exact (ENNReal.toReal_sum (ENNReal.sum_ne_top.mp (ENNReal.sum_ne_top.mp hf i hi))).symm
end

/-! ## Measurable rectangular mark tests -/

section
private theorem exists_test_topology {A : Type*} [MeasurableSpace A] {v : A → ℝ} (hv : Measurable v)
    {s : Set A} (hs : MeasurableSet s) : ∃ _ : TopologicalSpace A,
    SecondCountableTopology A ∧ PseudoMetrizableSpace A ∧ OpensMeasurableSpace A ∧ Continuous v ∧ IsClopen s := by
  classical
  let e (a : A) : ℝ × Bool := (v a, if a ∈ s then true else false)
  let _ : TopologicalSpace A := induced e inferInstance
  have hi : IsInducing e := IsInducing.induced _
  have hm : Measurable e := hv.prodMk (Measurable.ite hs measurable_const measurable_const)
  refine ⟨‹TopologicalSpace A›, hi.secondCountableTopology, hi.pseudoMetrizableSpace, ?_, hi.continuous.fst, ?_⟩
  · apply opensMeasurableSpace_iff_forall_measurableSet.mpr; intro u hu
    obtain ⟨t,ht,rfl⟩ := hi.isOpen_iff.mp hu; exact hm ht.measurableSet
  · have he : (fun a => (e a).2) ⁻¹' {true} = s := by ext a; simp [e]
    rw [← he]; exact (isClopen_discrete _).preimage hi.continuous.snd

variable [MeasurableConstVAdd (ℤ × ℤ) Ω] [IsProbabilityMeasure μ]

/-- One prescribed mark rectangle, including positive-boundary-mass sets.
The scalar observation is the **unscaled** `[0,R)²` count divided by `R²`.
In particular it can be matched exactly to the lattice sum at integer `R`. -/
theorem IsStripKernel.exists_crossRect_subseq (K : IsStripKernel μ ν v) (L : IsStripKernel μ κ w)
    (erg : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ) (sep : Transverse v w)
    {s : Set A} {t : Set B} (hs : MeasurableSet s) (ht : MeasurableSet t) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, Tendsto (fun i => (R (k i) * R (k i))⁻¹ *
      (crossing v w (ν x) (κ x)).real (crossSquare (R (k i)) ×ˢ (s ×ˢ t))) atTop
      (𝓝 ((crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)).real (s ×ˢ t))) := by
  obtain ⟨tA,scA,pmA,omA,hv,hsc⟩ := exists_test_topology K.measurable_speed hs
  obtain ⟨tB,scB,pmB,omB,hw,htc⟩ := exists_test_topology L.measurable_speed ht
  let _ := K.finite_markMarginal; let _ := L.finite_markMarginal
  let d := crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)
  let _ : IsFiniteMeasure d := finite_crossIntensity K.speed_bound L.speed_bound _ _
  let U := crossSquare 1
  let T := s ×ˢ t
  let F := BoundedContinuousFunction.indicator (Prod.snd ⁻¹' T : Set (MarkedCross A B)) ((hsc.prod htc).preimage continuous_snd)
  have test (m : Measure (MarkedCross A B)) : (∫ p in Prod.fst ⁻¹' U, F p ∂m) = m.real (U ×ˢ T) := by
    have hm : MeasurableSet (Prod.snd ⁻¹' T : Set (MarkedCross A B)) := (hs.prod ht).preimage measurable_snd
    change (∫ p in Prod.fst ⁻¹' U, (Prod.snd ⁻¹' T).indicator 1 p ∂m) = _
    rw [integral_indicator_one hm, measureReal_restrict_apply hm]
    congr 1; ext p; exact and_comm
  obtain ⟨k,hk,he⟩ := K.exists_crossWeak_subseq_of_pseudoMetrizable L erg hv hw sep hR
  refine ⟨k,hk,he.mono fun x hx => ?_⟩
  have H := hx U crossWindow_unit F
  change Tendsto _ _ (𝓝 (∫ p in Prod.fst ⁻¹' U, F p ∂volume.prod d)) at H
  simp only [test, measureReal_prod_prod, measureReal_def (μ := volume), U, volume_crossSquare_one, ENNReal.toReal_one, one_mul] at H
  refine H.congr' ?_
  filter_upwards [(hR.comp hk.tendsto_atTop).eventually_gt_atTop 0] with i hi
  exact empiricalCross_unit _ _ hi (hs.prod ht)
end

/-! ## Recover a first moment from a finite pathwise box density -/

section
variable [MeasurableConstVAdd (ℤ × ℤ) Ω] [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] [MeasurableConstVAdd (ℤ × ℤ) Ω] in
private theorem mono_square_mean {f g : Ω → ℝ} (hle : ∀ x, f x ≤ g x) (n : ℕ) (x : Ω) :
    latticeBoxMean f 0 n n x ≤ latticeBoxMean g 0 n n x := by
  simp only [latticeBoxMean_eq_sum]; gcongr with i _ j _; exact hle _

/-- No second moment, no integrability hypothesis on `C`. A finite a.e.
count and a deterministic macroscopic box density suffice. -/
theorem PairErgodic.lintegral_eq_of_crossBoxLimit
    (erg : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
    {C : Ω → ℝ≥0∞} (hm : AEMeasurable C μ) (hf : ∀ᵐ x ∂μ, C x < ∞) {d : ℝ≥0∞} (hd : d < ∞)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (hbox : ∀ᵐ x ∂μ, Tendsto
      (fun i => latticeBoxMean (fun z => (C z).toReal) 0 (k i) (k i) x) atTop (𝓝 d.toReal)) :
    (∫⁻ x, C x ∂μ) = d := by
  have sub (f : Ω → ℝ) (hI : Integrable f μ) : ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ x ∂μ,
      Tendsto (fun i => latticeBoxMean f 0 (k (l i)) (k (l i)) x) atTop (𝓝 (∫ z, f z ∂μ)) := by
    obtain ⟨l,hl,he⟩ := erg.exists_latticeBoxMean_subseq (fun _ : Unit => hI) (fun _ _ => 0) (fun _ => hk) (fun _ => hk)
    exact ⟨l,hl,he.mono fun x hx => hx ()⟩
  let f (n : ℕ) (x : Ω) := min (C x).toReal (n:ℝ)
  have hnn n x : 0 ≤ f n x := le_min ENNReal.toReal_nonneg n.cast_nonneg
  have hme n : AEMeasurable (f n) μ := hm.ennreal_toReal.min aemeasurable_const
  have hI n : Integrable (f n) μ := (integrable_const (n:ℝ)).mono' (hme n).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hnn _ _)]; exact min_le_right ..)
  have bound (n : ℕ) : (∫ z, f n z ∂μ) ≤ d.toReal := by
    obtain ⟨l,hl,he⟩ := sub _ (hI n)
    obtain ⟨x,hx,hfull⟩ := (he.and hbox).exists
    exact le_of_tendsto_of_tendsto' hx (hfull.comp hl.tendsto_atTop)
      fun _ => mono_square_mean (fun z => min_le_left ..) _ x
  have hbound : (∫⁻ x, C x ∂μ) ≤ d := calc
    _ = ∫⁻ x, ⨆ n, ENNReal.ofReal (f n x) ∂μ := by
      apply lintegral_congr_ae; filter_upwards [hf] with x hx
      apply le_antisymm
      · obtain ⟨n,hn⟩ := exists_nat_ge (C x).toReal
        exact le_iSup_of_le n (by simp [f, min_eq_left hn, ENNReal.ofReal_toReal hx.ne])
      · exact iSup_le fun n => (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ENNReal.ofReal_toReal_le
    _ = ⨆ n, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ := lintegral_iSup' (fun n => (hme n).ennreal_ofReal)
      (ae_of_all _ fun x _ _ h => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr h)))
    _ ≤ d := iSup_le fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hI n) (ae_of_all _ (hnn n)), ← ENNReal.ofReal_toReal hd.ne]
      exact ENNReal.ofReal_le_ofReal (bound n)
  have hfinite := hbound.trans_lt hd
  obtain ⟨l,hl,he⟩ := sub _ (integrable_toReal_of_lintegral_ne_top hm hfinite.ne)
  obtain ⟨x,hx,hfull⟩ := (he.and hbox).exists
  apply (ENNReal.toReal_eq_toReal_iff' hfinite.ne hd.ne).mp
  rw [← integral_toReal hm hf]
  exact tendsto_nhds_unique hx (hfull.comp hl.tendsto_atTop)
end

/-! ## The whole-wire crossing intensity in the unit half-open lattice square -/

/-- Expected crossing mark measure in `[0,1) × [0,1)`. -/
def crossMarkMean (μ : Measure Ω) (ν : Kernel Ω (ℝ × A)) (κ : Kernel Ω (ℝ × B)) (v : A → ℝ) (w : B → ℝ) :=
  μ.bind fun x => squareMarks 1 (crossing v w (ν x) (κ x))

include K L

theorem IsStripKernel.aemeasurable_crossCount (r : ℝ) {T : Set (A × B)} (hT : MeasurableSet T) :
    AEMeasurable (fun x => crossing v w (ν x) (κ x) (crossSquare r ×ˢ T)) μ := by
  simpa only [Function.comp_def, squareMarks_apply _ _ hT] using
    (Measure.measurable_coe hT).comp_aemeasurable (K.aemeasurable_squareMarks L r)

theorem IsStripKernel.crossMarkMean_apply {T : Set (A × B)} (hT : MeasurableSet T) :
    crossMarkMean μ ν κ v w T = ∫⁻ x, crossing v w (ν x) (κ x) (crossSquare 1 ×ˢ T) ∂μ := by
  rw [crossMarkMean, Measure.bind_apply hT (K.aemeasurable_squareMarks L 1)]; simp only [squareMarks_apply _ _ hT]

variable [MeasurableConstVAdd (ℤ × ℤ) Ω] [IsProbabilityMeasure μ]
  (erg : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
include erg sep

/-- Expected mark law of **all ordered crossings** in the actual unit square,
not a product joining of environments. Works on arbitrary measurable mark
spaces, including speed atoms, zero factors and null-boundary failures at
microscopic positions. The only moment inputs are the two strip first moments. -/
theorem IsStripKernel.crossMarkMean_eq : crossMarkMean μ ν κ v w =
    crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ) := by
  let _ := K.finite_markMarginal; let _ := L.finite_markMarginal
  let d := crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)
  let _ : IsFiniteMeasure d := finite_crossIntensity K.speed_bound L.speed_bound _ _
  change _ = d; symm; apply Measure.ext_prod; intro s t hs ht
  rw [K.crossMarkMean_apply L (hs.prod ht)]; symm
  obtain ⟨k,hk,he⟩ := K.exists_crossRect_subseq L erg sep hs ht (R := fun n => (n:ℝ)) tendsto_natCast_atTop_atTop
  apply erg.lintegral_eq_of_crossBoxLimit (K.aemeasurable_crossCount L 1 (hs.prod ht))
    ((K.ae_square_finite L sep).mono fun x hx => hx _ _) (measure_lt_top d _) hk.tendsto_atTop
  filter_upwards [K.ae_crossBoxMean L sep (hs.prod ht), he] with x hx he'
  exact he'.congr fun i => (hx (k i)).symm

/-- In particular even the total (untruncated) unit count is integrable. -/
theorem IsStripKernel.crossCount_moment {T : Set (A × B)} (hT : MeasurableSet T) :
    (∫⁻ x, crossing v w (ν x) (κ x) (crossSquare 1 ×ˢ T) ∂μ) < ∞ := by
  let _ := K.finite_markMarginal; let _ := L.finite_markMarginal
  let _ := finite_crossIntensity K.speed_bound L.speed_bound (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)
  rw [← K.crossMarkMean_apply L hT, K.crossMarkMean_eq L sep erg]; exact measure_lt_top _ _

/-- After the moment bootstrap, full-sequence L¹ convergence (integer scales)
for **any measurable joint mark set**, not just rectangles or continuity sets. -/
theorem IsStripKernel.tendsto_crossCount {T : Set (A × B)} (hT : MeasurableSet T) :
    Tendsto (fun n : ℕ => ∫ x, |((n:ℝ)*n)⁻¹ * (crossing v w (ν x) (κ x)).real (crossSquare n ×ˢ T) -
      (crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)).real T| ∂μ) atTop (𝓝 0) := by
  have H := erg.tendsto_latticeBoxMean_count (K.aemeasurable_crossCount L 1 hT) (K.crossCount_moment L sep erg hT)
    (fun _ : ℕ => 0) (tendsto_id (α := ℕ) (x := atTop)) tendsto_id
  simp only [← K.crossMarkMean_apply L hT, K.crossMarkMean_eq L sep erg] at H
  refine H.congr fun n => integral_congr_ae ?_
  filter_upwards [K.ae_crossBoxMean L sep hT] with x hx using congrArg (fun r => |r - _|) (hx n)
/-! ## Local first moments from whole lattice cells -/

theorem IsStripKernel.lintegral_lattice_cell (g : ℤ × ℤ) {T : Set (A × B)} (hT : MeasurableSet T) :
    (∫⁻ x, crossing v w (ν x) (κ x) (crossShift g ⁻¹' (crossSquare 1 ×ˢ T)) ∂μ) =
    crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ) T := by
  rw [← K.crossMarkMean_eq L sep erg, K.crossMarkMean_apply L hT,
    ← (erg.preserving g).lintegral_comp_emb (MeasurableEquiv.vadd g).measurableEmbedding
      (fun x => crossing v w (ν x) (κ x) (crossSquare 1 ×ˢ T))]
  apply lintegral_congr_ae
  filter_upwards [K.ae_crossShift L sep g] with x hx
  rw [hx, Measure.map_apply (measurable_crossShift _) ((measurableSet_crossSquare _).prod hT)]

/-- Finite first moment on *every* bounded spatial window (all marks allowed). -/
theorem IsStripKernel.cross_local_moment {S : Set (MarkedCross A B)} {D : ℝ} (hS : ∀ p ∈ S, |p.1.1| + |p.1.2| ≤ D) :
    (∫⁻ x, crossing v w (ν x) (κ x) S ∂μ) < ∞ := by
  let _ := K.finite_markMarginal; let _ := L.finite_markMarginal
  let _ := finite_crossIntensity K.speed_bound L.speed_bound (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)
  obtain ⟨N,hN⟩ := exists_nat_gt D
  let I := Finset.Icc (-(N:ℤ)) (N:ℤ)
  let F := I ×ˢ I
  let cell (g : ℤ × ℤ) : Set (MarkedCross A B) := crossShift g ⁻¹' (crossSquare 1 ×ˢ univ)
  have hm g : MeasurableSet (cell g) := ((measurableSet_crossSquare _).prod MeasurableSet.univ).preimage (measurable_crossShift _)
  have hu : S ⊆ ⋃ g ∈ F, cell g := by
    intro p hp
    have hq := (hS p hp).trans_lt hN
    have axis (r : ℝ) (hr : |r| < N) : ⌊r⌋ ∈ I := by
      have hlo : (-(N:ℤ) : ℤ) ≤ ⌊r⌋ := Int.le_floor.mpr (by push_cast; exact (abs_lt.mp hr).1.le)
      have hhi : ⌊r⌋ < (N:ℤ) := Int.floor_lt.mpr (by exact_mod_cast (abs_lt.mp hr).2)
      exact Finset.mem_Icc.mpr ⟨hlo,hhi.le⟩
    have hF : (⌊p.1.1⌋, ⌊p.1.2⌋) ∈ F := Finset.mem_product.mpr ⟨axis _ (by linarith [abs_nonneg p.1.2]),
      axis _ (by linarith [abs_nonneg p.1.1])⟩
    refine mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hF, ?_⟩⟩
    have h (r : ℝ) : r - ⌊r⌋ ∈ Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one r]⟩
    exact ⟨⟨h _,h _⟩,mem_univ _⟩
  calc _ ≤ ∫⁻ x, ∑ g ∈ F, crossing v w (ν x) (κ x) (cell g) ∂μ :=
          lintegral_mono fun _ => (measure_mono hu).trans (measure_biUnion_finset_le F cell)
       _ = ∑ g ∈ F, ∫⁻ x, crossing v w (ν x) (κ x) (cell g) ∂μ := lintegral_finsetSum' _ fun g _ =>
          (Measure.measurable_coe (hm g)).comp_aemeasurable (K.aemeasurable_crossing L)
       _ < ∞ := ENNReal.sum_lt_top.mpr fun g _ => (K.lintegral_lattice_cell L sep erg g MeasurableSet.univ).trans_lt (measure_lt_top _ _)

theorem IsStripKernel.integrable_local_crossings {S : Set (MarkedCross A B)} (hm : MeasurableSet S) {D : ℝ}
    (hS : ∀ p ∈ S, |p.1.1| + |p.1.2| ≤ D) : Integrable (fun x => (crossing v w (ν x) (κ x)).real S) μ :=
  integrable_toReal_of_lintegral_ne_top ((Measure.measurable_coe hm).comp_aemeasurable (K.aemeasurable_crossing L))
    (K.cross_local_moment L sep erg hS).ne
end

/-! ## Transverse whole-wire sampler -/

/-- For enumerated whole wires this is the actual counting measure, with one
atom per ordered pair of names, even when many pairs meet at the same point. -/
theorem crossing_sum_dirac {A B I J : Type*} [MeasurableSpace A] [MeasurableSpace B] [Countable J]
    {v : A → ℝ} {w : B → ℝ} (hv : Measurable v) (hw : Measurable w) (p : I → ℝ × A) (q : J → ℝ × B) :
    crossing v w (Measure.sum fun i => Measure.dirac (p i)) (Measure.sum fun j => Measure.dirac (q j)) =
      Measure.sum fun ij : I × J => Measure.dirac (crossMap v w (p ij.1,q ij.2)) := by
  simp only [crossing, Measure.prod_sum, Measure.dirac_prod_dirac, Measure.map_sum (measurable_crossMap hv hw).aemeasurable,
    Measure.map_dirac' (measurable_crossMap hv hw)]
end E101.Stationary
