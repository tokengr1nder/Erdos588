/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Model.SceneSample

@[expose] public noncomputable section

/-! # Counting tagged pairs in a constant chart

The counting measure puts one Dirac mass at each index pair, including
multiplicities. Pull back only the coefficient along the constant chart.
The tags remain attached to the observed crossings.
-/
namespace E101.Model
open Process Stationary MeasureTheory ProbabilityTheory E101.Bundle Radial Set
open scoped ProbabilityTheory ENNReal
section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {X : Ω → Code}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] {r b : ℕ} {M : StaticMarks μ X A}
  {φ : ∀ i, A i → Coeff b} {F : ProfileFrame Ω r} (C : ConstantChart M φ F)

abbrev localPair (u : Ω × Probed r) := (u.1,u.2.1)

/-- Forget the tags and undo the local chart. -/
def ConstantChart.takePair (u : Ω × Probed r) := (u.1,C.take u.1 u.2.1)

@[fun_prop] theorem ConstantChart.measurable_takePair : Measurable C.takePair :=
  measurable_fst.prodMk (C.mTake.comp (measurable_fst.prodMk measurable_snd.fst))

@[fun_prop] theorem ConstantChart.measurable_put : Measurable (fun t : Ω × Fiber (Coeff b) => C.put t.1 t.2) :=
  (measurable_uncurry_of_continuous_of_measurable (fun z => (C.put z).continuous) C.meas).comp measurable_swap

/-- The single-site equality in `HasConstantMarginal`; no hypothesis on tags. -/
abbrev ConstantMarginalAt (P : Measure (Ω × Probed r)) (k : Measure (Fiber (Coeff b))) : Prop :=
  P.map localPair = (μ.prod k).map (fun t => (t.1,C.put t.1 t.2))

variable {P : Measure (Ω × Probed r)} {k : Measure (Fiber (Coeff b))} [SFinite k]

/-- Independence only of the constant-chart coefficient and the microscopic base. -/
theorem ConstantMarginalAt.takePair (h : ConstantMarginalAt C P k) :
    P.map C.takePair = μ.prod k := by
  let take' (t : Ω × Fiber (Coeff r)) := (t.1,C.take t.1 t.2)
  have mt : Measurable take' := measurable_fst.prodMk C.mTake
  change P.map (take' ∘ localPair) = _
  rw [← Measure.map_map mt (measurable_fst.prodMk measurable_snd.fst),h,
    Measure.map_map mt (measurable_fst.prodMk C.measurable_put)]
  refine Eq.trans (b := (μ.prod k).map id) (Measure.map_congr ?_) Measure.map_id
  filter_upwards [Measure.quasiMeasurePreserving_fst (ν := k) |>.ae C.leftInv] with t ht
  exact Prod.ext rfl (ht t.2)

/-- The other inverse identity holds on the *observed* local state, not on
all of the ambient local ball. It follows from the image marginal. -/
theorem ConstantMarginalAt.put_take (h : ConstantMarginalAt C P k) :
    ∀ᵐ u ∂P, C.put u.1 (C.take u.1 u.2.1) = u.2.1 := by
  let ok (t : Ω × Fiber (Coeff r)) := C.put t.1 (C.take t.1 t.2) = t.2
  have mok : MeasurableSet {t | ok t} := measurableSet_eq_fun
    (C.measurable_put.comp (measurable_fst.prodMk C.mTake)) measurable_snd
  apply ae_of_ae_map (p := ok) (measurable_fst.prodMk measurable_snd.fst).aemeasurable
  change ∀ᵐ t ∂P.map localPair, ok t
  rw [h,ae_map_iff (measurable_fst.prodMk C.measurable_put).aemeasurable mok]
  exact (Measure.quasiMeasurePreserving_fst.ae C.leftInv).mono fun t ht => congrArg (C.put t.1) (ht t.2)

/-- A joint observation at the two actual flags. No new scalar readout is
computed from `take`; doing so would make an arbitrary choice at blind points. -/
def crossArrayEntry (i j : Role) (p : Cell × Cell) (u : Ω × Probed r) :
    (A i × A j) × PairState (Coeff b) :=
  ((M.mark u.1 p.1 i,M.mark u.1 p.2 j),C.take u.1 u.2.1,u.2.2 ((p.1,i),(p.2,j)))

@[fun_prop] theorem measurable_crossArrayEntry (i j : Role) (p : Cell × Cell) : Measurable (crossArrayEntry C i j p) :=
  (((M.measurable_mark _ _).comp measurable_fst).prodMk ((M.measurable_mark _ _).comp measurable_fst)).prodMk
    ((C.mTake.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk ((measurable_pi_apply _).comp measurable_snd.snd))

/-- With merely measurable features, the two radial constraints still form a
joint measurable event, including their unrestricted blind fibers. -/
theorem measurableSet_staticPairReads {B : Type*} [MeasurableSpace B] {v w : B → Coeff b}
    (hv : Measurable v) (hw : Measurable w) : MeasurableSet {t : B × PairState (Coeff b) |
      PairReads (linearRead (v t.1)) (linearRead (w t.1)) t.2} := by
  have md (f : B → Coeff b) (hf : Measurable f) : Measurable (fun t : B × PairState (Coeff b) =>
      (linearRead (f t.1)) t.2.1.val) := by
    change Measurable fun t : B × PairState (Coeff b) => dotProduct (f t.1) t.2.1.val
    exact Finset.measurable_sum _ fun i _ => (((measurable_pi_apply i).comp hf).comp measurable_fst).mul
      ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd.fst))
  have mh : Measurable (fun t : B × PairState (Coeff b) => height t.2.1) :=
    continuous_height.measurable.comp measurable_snd.fst
  exact (measurableSet_eq_fun ((mh.add (md v hv).abs).mul (measurable_subtype_coe.comp measurable_snd.snd.fst))
    (md v hv)).inter (measurableSet_eq_fun ((mh.add (md w hw).abs).mul (measurable_subtype_coe.comp measurable_snd.snd.snd)) (md w hw))
end

/-! ## The unit-cell joint law and its two projections -/
section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {X : Ω → Code} {gap : ℝ}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] {r b : ℕ} {M : StaticMarks μ X A}
  {φ : ∀ i, A i → Coeff b} {F : ProfileFrame Ω r} (D : IsDrawing μ gap X) (C : ConstantChart M φ F)

/-- One conditional counting kernel, retaining both the constant coefficient
and the two *actual* tags. Finiteness is not required at every scenery point. -/
abbrev unitArrayKernel (i j : Role) :=
  unitTaggedKernel D i j (crossArrayEntry C i j) (measurable_crossArrayEntry C i j)

/-- The tags projection is the unaltered `SceneSample` counting kernel. -/
theorem unitArrayKernel_map_tags (i j : Role) :
    (unitArrayKernel D C i j).map (Prod.map id Prod.snd) = unitCrossKernel D M i j :=
  unitTaggedKernel_map D i j _ _ _ (measurable_id.prodMap measurable_snd)

/-- Projecting the rich law commutes with taking its scenery mean. In
particular *any* proved identification of the whole mixed mark+tag measure
can be used here. -/
theorem unitArray_tags (i j : Role) (P : Measure (Ω × Probed r)) :
    (unitArrayKernel D C i j ∘ₘ P).map (Prod.map id Prod.snd) = unitCrossKernel D M i j ∘ₘ P := by
  rw [Measure.map_comp _ _ (measurable_id.prodMap measurable_snd),unitArrayKernel_map_tags]

/-- Scenery-free kernel of static pairs in the receiving cell. The auxiliary
zero-dimensional probe is immaterial: `unitStaticKernel_apply` has no fiber. -/
def unitStaticKernel (M : StaticMarks μ X A) (i j : Role) : Kernel Ω (A i × A j) :=
  (unitCrossKernel (r := 0) D M i j).fst.comap (fun z => (z,(finite 0,fun _ => (finite 0,finite 0))))
    (measurable_id.prodMk measurable_const)

instance (M : StaticMarks μ X A) (i j : Role) : IsSFiniteKernel (unitStaticKernel D M i j) := by
  unfold unitStaticKernel; infer_instance

theorem unitStaticKernel_apply (i j : Role) (z : Ω) : unitStaticKernel D M i j z =
    Measure.sum fun p : unitHits (X z) i j => Measure.dirac (M.mark z p.1.1 i,M.mark z p.1.2 j) := by
  rw [unitStaticKernel,Kernel.comap_apply,Kernel.fst_apply,unitTaggedKernel_apply,Measure.map_sum measurable_fst.aemeasurable]
  simp only [Measure.map_dirac' measurable_fst,pairOutput]

/-- This step uses the ergodic *crossing mean*, not independence of the two
role populations in the drawing. -/
theorem unitStaticKernel_mean [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] (i j : Role) (ne : i ≠ j) :
    unitStaticKernel D M i j ∘ₘ μ = roleProduct D M i j := by
  calc _ = crossMarkMean μ (M.kernel D i) (M.kernel D j) (M.speed i) (M.speed j) :=
         Measure.bind_congr_right <| (ae_unitCrossKernel_fst (r := 0) D M i j).mono fun _ h => h _
       _ = _ := (M.isStripKernel D i).crossMarkMean_eq (M.isStripKernel D j) (M.transverse_of_ne i j ne) D.erg

/-- Base-only counting with the coefficient carried through unchanged. -/
theorem unitArrayKernel_map_coeff (i j : Role) : (unitArrayKernel D C i j).map (Prod.map id Prod.fst) =
    (unitStaticKernel D M i j ∥ₖ Kernel.id).comap C.takePair C.measurable_takePair := by
  apply DFunLike.ext; intro u
  rw [Kernel.map_apply _ (measurable_id.prodMap measurable_fst),unitTaggedKernel_apply,
    Kernel.comap_apply,Kernel.parallelComp_apply,Kernel.id_apply,Measure.prod_dirac,unitStaticKernel_apply]
  simp only [Measure.map_sum (measurable_id.prodMap measurable_fst).aemeasurable,
    Measure.map_sum measurable_prodMk_right.aemeasurable,Measure.map_dirac' (measurable_id.prodMap measurable_fst),
    Measure.map_dirac' measurable_prodMk_right]
  rfl

/-- The mixed static+coefficient marginal. The right side is the *weighted*
product of static marks times `k`; no normalization by the sample count. -/
theorem unitArray_coeff [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] (i j : Role) (ne : i ≠ j)
    {P : Measure (Ω × Probed r)} {k : Measure (Fiber (Coeff b))} [SFinite k] (h : ConstantMarginalAt C P k) :
    (unitArrayKernel D C i j ∘ₘ P).map (Prod.map id Prod.fst) = (roleProduct D M i j).prod k := by
  rw [Measure.map_comp _ _ (measurable_id.prodMap measurable_fst),unitArrayKernel_map_coeff,
    ← Kernel.comp_deterministic_eq_comap,← Measure.comp_assoc,Measure.deterministic_comp_eq_map,
    h.takePair C,← Measure.prod_comp_left,unitStaticKernel_mean D i j ne]

/-- Only the two readings at an index actually counted by `unitHits` are
needed. Chart compatibility at all times may thus be used at its physical
crossing time, without intersecting uncountably many conull sets. -/
theorem unitArray_reads (mφ : ∀ i, Measurable (φ i)) (i j : Role)
    {P : Measure (Ω × Probed r)} {k : Measure (Fiber (Coeff b))} [SFinite k] (base : P.fst = μ)
    (h : ConstantMarginalAt C P k)
    (localReads : ∀ᵐ u ∂P, ∀ p ∈ unitHits (X u.1) i j, FlagReads F X u.1 u.2 (p.1,i) (p.2,j)) :
    ∀ᵐ t ∂unitArrayKernel D C i j ∘ₘ P,
      PairReads (linearRead (φ i t.1.1)) (linearRead (φ j t.1.2)) t.2 := by
  have m := measurableSet_staticPairReads ((mφ i).comp measurable_fst) ((mφ j).comp measurable_snd)
  apply Measure.ae_comp_of_ae_ae m
  have hb : MeasurePreserving Prod.fst P μ := ⟨measurable_fst,base⟩
  filter_upwards [hb.quasiMeasurePreserving.ae C.reads,h.put_take C,localReads] with u hc hu hr
  rw [unitTaggedKernel_apply,Measure.ae_sum_iff]
  intro p
  apply (ae_dirac_iff m).mpr
  let f : Flag := (p.1.1,i)
  let g : Flag := (p.1.2,j)
  let t := (flagPoint (X u.1) f g).1
  have read := hr p p.2
  constructor
  · apply (hc f p.2.1.1 t _ _).mp
    simp only [crossArrayEntry,hu]; exact read.1
  · apply (hc g p.2.2.1.1 t _ _).mp
    simp only [crossArrayEntry,hu]; exact read.2
end

/-! ## Disintegrating two projections of the same finite measure -/
section
variable {B U V : Type*} [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace V]
  [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]

variable {Q Y T : Type*} [MeasurableSpace Q] [MeasurableSpace Y] [MeasurableSpace T]

/-- Keep the macro site together with the static marks as the conditioning
variable, instead of reattaching it after disintegration. -/
def spatialJoint (π : Measure Q) (J : Kernel Q (B × Y)) : Measure ((Q × B) × Y) :=
  (π ⊗ₘ J).map MeasurableEquiv.prodAssoc.symm

theorem spatialJoint_map (π : Measure Q) [SFinite π] (d : Measure B) [SFinite d]
    (J : Kernel Q (B × Y)) [IsSFiniteKernel J] (f : Y → T) (mf : Measurable f)
    (G : Kernel (Q × B) T) [IsSFiniteKernel G]
    (h : ∀ᵐ q ∂π, (J q).map (Prod.map id f) = d ⊗ₘ G.sectR q) :
    (spatialJoint π J).map (Prod.map id f) = (π.prod d) ⊗ₘ G := by
  have mf' : Measurable (Prod.map (id : B → B) f) := measurable_id.prodMap mf
  have hG : J.map (Prod.map id f) =ᵐ[π] Kernel.const Q d ⊗ₖ G := by
    filter_upwards [h] with q hq
    rw [Kernel.map_apply _ mf',hq,Kernel.compProd_apply_eq_compProd_sectR,Kernel.const_apply]
  calc _ = (π ⊗ₘ J.map (Prod.map id f)).map MeasurableEquiv.prodAssoc.symm := by
         rw [spatialJoint,Measure.compProd_map mf',Measure.map_map (measurable_id.prodMap mf) MeasurableEquiv.prodAssoc.symm.measurable,
           Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_id.prodMap mf')]; rfl
       _ = _ := by rw [Measure.compProd_congr hG,Measure.compProd_assoc,Measure.compProd_const]

/-- Disintegrate once on the site and static marks. Both observed marginals
use the same change of base and uniqueness of disintegration. -/
theorem exists_spatial_pairKernel (π : Measure Q) [SFinite π] (d : Measure B) [IsFiniteMeasure d]
    (J : Kernel Q (B × U × V)) [IsSFiniteKernel J] (K : Kernel (Q × B) U) [IsMarkovKernel K]
    (S : Kernel (Q × B) V) [IsFiniteKernel S]
    (hc : ∀ᵐ q ∂π, (J q).map (Prod.map id Prod.fst) = d ⊗ₘ K.sectR q)
    (ht : ∀ᵐ q ∂π, (J q).map (Prod.map id Prod.snd) = d ⊗ₘ S.sectR q)
    {ok : (Q × B) × (U × V) → Prop} (mok : MeasurableSet {t | ok t})
    (hs : ∀ᵐ q ∂π, ∀ᵐ t ∂J q, ok ((q,t.1),t.2)) :
    ∃ ξ : Kernel (Q × B) (U × V), IsMarkovKernel ξ ∧ ∀ᵐ x ∂π.prod d,
      (ξ x).fst = K x ∧ (ξ x).snd = S x ∧ ∀ᵐ t ∂ξ x, ok (x,t) := by
  have hπ := (toFinite_absolutelyContinuous π).ae_le
  have read : ∀ᵐ t ∂spatialJoint π.toFinite J, ok t := by
    rw [spatialJoint,ae_map_iff MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable mok]
    exact Measure.ae_compProd_of_ae_ae (MeasurableEquiv.prodAssoc.symm.measurable mok) (hπ hs)
  let R := spatialJoint π.toFinite J
  let m := π.toFinite.prod d
  have left : R.map (Prod.map id Prod.fst) = m ⊗ₘ K := spatialJoint_map _ d J _ measurable_fst K (hπ hc)
  have hf : R.fst = m := calc
    _ = (R.map (Prod.map id Prod.fst)).fst := (Measure.fst_map_prodMk measurable_fst measurable_snd.fst).symm
    _ = m := by rw [left,Measure.fst_compProd]
  have : IsFiniteMeasure R := ⟨by rw [← Measure.fst_univ,hf]; exact measure_lt_top _ _⟩
  have he : m ⊗ₘ R.condKernel = R := hf ▸ R.disintegrate R.condKernel
  have hk : R.condKernel.fst =ᵐ[m] K := Kernel.ae_eq_of_compProd_eq <| by
    rw [Kernel.fst_eq,Measure.compProd_map measurable_fst,he,left]
  have ht' : R.condKernel.snd =ᵐ[m] S := Kernel.ae_eq_of_compProd_eq <| by
    rw [Kernel.snd_eq,Measure.compProd_map measurable_snd,he]
    exact spatialJoint_map _ d J _ measurable_snd S (hπ ht)
  refine ⟨R.condKernel,inferInstance,((absolutelyContinuous_toFinite π).prod Measure.AbsolutelyContinuous.rfl).ae_le ?_⟩
  have okR : ∀ᵐ t ∂m ⊗ₘ R.condKernel, ok t := by rw [he]; exact read
  filter_upwards [hk,ht',Measure.ae_ae_of_ae_compProd okR] with x hx hy hz using ⟨hx,hy,hz⟩
end

/-! ## Comparing the scenery and whole-list samplers -/
open Scenery
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω]
  {μ : Measure Ω} {X : Ω → Code} {gap : ℝ} {r b : ℕ}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] {M : StaticMarks μ X A} {F : ProfileFrame Ω r}
  {φ : ∀ i, A i → Coeff b} (D : IsDrawing μ gap X) (C : ConstantChart M φ F)

/-- Remove the strictly positive Jacobian; no uniform lower bound on the
speed gap is needed. This is the direction needed for support transfer. -/
theorem product_ac_roleProduct (i j : Role) (ne : i ≠ j) :
    (M.rho D i).prod (M.rho D j) ≪ roleProduct D M i j :=
  withDensity_absolutelyContinuous' (measurable_crossJac (M.measurable_speed i) (M.measurable_speed j)).aemeasurable
    (ae_of_all _ fun ab => (ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (M.transverse_of_ne i j ne ab.1 ab.2)))).ne')

variable [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]
  {κ : Kernel Plane (Ω × Probed r)} {K : Kernel Plane (Fiber (Coeff b))} [IsMarkovKernel κ] [IsMarkovKernel K]
  {L : ∀ i, Kernel (ℝ × A i) JetSample.Jet}

/-- Each role pair uses the same disintegration. The scenery and the constant
coefficient projection already come with their probability laws. -/
theorem pairCouplings_of_stationary [∀ i, IsMarkovKernel (L i)] (mφ : ∀ i, Measurable (φ i))
    (span : FitLaw.EssentiallySpans (M.rho D) φ) (aff : M.AffineOnRows φ)
    (stationary : StationaryOver κ μ (probedCocycle F)) (reads : ActualReads F X κ)
    (mixed : SameCrossings D M κ L) (constantMarginal : HasConstantMarginal C κ K) :
    PairCouplings (M.rowLaw D φ mφ span aff) M.measurable_speed K L := by
  have base := stationary.mono fun _ h => h.1
  intro i j hij
  let G := roleScalars M L i j
  let J := unitArrayKernel D C i j ∘ₖ κ
  let H := K.prodMkRight (A i × A j)
  have hc : ∀ᵐ q ∂volume, (J q).map (Prod.map id Prod.fst) = roleProduct D M i j ⊗ₘ H.sectR q := by
    filter_upwards [constantMarginal] with q hm
    rw [show J q = _ from Kernel.comp_apply ..,unitArray_coeff D C i j hij.ne hm,← Measure.compProd_const]
    exact Measure.compProd_congr (ae_of_all _ fun _ => rfl)
  have ht : ∀ᵐ q ∂volume, (J q).map (Prod.map id Prod.snd) = roleProduct D M i j ⊗ₘ G.sectR q := by
    filter_upwards [mixed] with q hm
    rw [show J q = _ from Kernel.comp_apply ..,unitArray_tags,hm i j hij.ne]
    exact wholeCrossKernel_apply D M L i j q
  let ok (t : (Plane × (A i × A j)) × PairState (Coeff b)) :=
    PairReads (linearRead (φ i t.1.2.1)) (linearRead (φ j t.1.2.2)) t.2
  have mok : MeasurableSet {t | ok t} := measurableSet_staticPairReads ((mφ i).comp measurable_snd.fst) ((mφ j).comp measurable_snd.snd)
  have hs : ∀ᵐ q ∂volume, ∀ᵐ t ∂J q, ok ((q,t.1),t.2) := by
    filter_upwards [base,constantMarginal,reads.unitHits M base] with q hb hm hr
    rw [show J q = _ from Kernel.comp_apply ..]
    exact unitArray_reads D C mφ i j hb hm (hr.mono fun _ hu => hu i j hij.ne)
  obtain ⟨ξ,hξ,h⟩ := exists_spatial_pairKernel volume (roleProduct D M i j) J H G hc ht mok hs
  have ac := Measure.AbsolutelyContinuous.rfl (μ := (volume : Measure Plane)) |>.prod (product_ac_roleProduct (M := M) D i j hij.ne)
  filter_upwards [ac.ae_le h] with x hx using ⟨ξ x,hx.1,hx.2.1.trans (JetSample.scalarKernel_apply ..),hx.2.2⟩
end E101.Model
