/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Model.Probe

@[expose] public noncomputable section

/-! # Reading a single frozen frame vector at actual crossings -/
namespace E101.Model
open Process Stationary Scenery MeasureTheory ProbabilityTheory E101.Bundle Filter TopologicalSpace Radial Set
open Topology
open scoped Topology ProbabilityTheory BoundedContinuousFunction ENNReal Classical
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω}
  {X : Ω → Code} {gap : ℝ} {r : ℕ}

/-- Physical (lab) crossing, not the cell at which either flag is designated. -/
def flagPoint (x : Code) (i j : Flag) : Plane := crossPoint (x.vel i) (x.vel j) (x.off i) (x.off j)

@[fun_prop] theorem measurable_flagPoint (i j : Flag) : Measurable (fun x => flagPoint x i j) := by
  unfold flagPoint crossPoint; fun_prop

theorem flagPoint_shift (x : Code) (g : Cell) (i j : Flag)
    (ne : x.vel (Code.moveFlag g i) ≠ x.vel (Code.moveFlag g j)) :
    flagPoint (Code.shift g x) i j = flagPoint x (Code.moveFlag g i) (Code.moveFlag g j) - ((g.1:ℝ),(g.2:ℝ)) := by
  simp only [flagPoint, Code.shift_off, Code.shift_vel]
  exact crossPoint_shift ne _ _ _ _

def actualSeed (F : ProfileFrame Ω r) (X : Ω → Code) (z : Ω) (c : Coeff r) : Probed r :=
  (finite c, fun ij => let t := (flagPoint (X z) ij.1 ij.2).1
                       (finite (F.atTime z c ij.1 t),finite (F.atTime z c ij.2 t)))

theorem transport_actualSeed_fst (F : ProfileFrame Ω r) (g : Cell) (z : Ω) (c : Coeff r) :
    ((probedCocycle F).transport g z (actualSeed F X z c)).1 = finite (F.T g z c) := transport_finite ..

/-- For any transverse flags, the reindexed entries are their two readings
in the rerooted lab at the rerooted *physical* time. Equal speeds are unused. -/
theorem transport_actualSeed_tag (F : ProfileFrame Ω r) (g : Cell) (z : Ω) (hx : X (g +ᵥ z) = Code.shift g (X z))
    (c : Coeff r) (i j : Flag) (ne : (X (g +ᵥ z)).vel i ≠ (X (g +ᵥ z)).vel j) :
    ((probedCocycle F).transport g z (actualSeed F X z c)).2 (i,j) = (actualSeed F X (g +ᵥ z) (F.T g z c)).2 (i,j) := by
  have e := flagPoint_shift (X z) g i j (by simpa only [hx,Code.shift_vel] using ne)
  simp only [actualSeed,probedCocycle,ContinuousMap.coe_mk,tagShift,hx,e,Prod.fst_sub,F.atTime_shift,add_sub_cancel]

def FlagReads (F : ProfileFrame Ω r) (X : Ω → Code) (z : Ω) (a : Probed r) (i j : Flag) : Prop :=
  let t := (flagPoint (X z) i j).1
  PairReads (atTimeRead F z i t) (atTimeRead F z j t) (a.1,a.2 (i,j))

theorem ae_frozen_reads (D : IsDrawing μ gap X) (F : ProfileFrame Ω r) : ∀ᵐ z ∂μ,
    ∀ g c i j, (X (g +ᵥ z)).vel i ≠ (X (g +ᵥ z)).vel j →
      FlagReads F X (g +ᵥ z) ((probedCocycle F).transport g z (actualSeed F X z c)) i j := by
  filter_upwards [ae_all_iff.mpr D.equivariant] with z hz g c i j ne
  unfold FlagReads; rw [transport_actualSeed_fst, transport_actualSeed_tag F g z (hz g) c i j ne]
  exact pairReads_finite ..

variable {A : Role → Type*} [∀ i, MeasurableSpace (A i)]

/-- One entry per used wire name in the lab (no row sampling). -/
def labWire (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (z : Ω) (c : Coeff r) (i : Role)
    (p : RoleRep (X z) i) : JetSample.LabWire (A i) :=
  ⟨(X z).off (p,i),M.mark z p i,F.synth z c ((p,i),0),F.synth z c ((p,i),1)⟩

abbrev labList (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (z : Ω) (c : Coeff r) (R : ℝ) (i : Role) :=
  JetSample.wholeList R (labWire M F z c i)

theorem labList_fst (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (z : Ω) (c : Coeff r) (R : ℝ) (i : Role) :
    (labList M F z c R i).fst = empiricalOffset (M.kernel D i z) R := JetSample.wholeList_fst ..

/-! ## The counting kernel in the physical receiving cell -/
abbrev PairOutput (A B : Type*) := (A × B) × (JetSample.Scalar × JetSample.Scalar)

def unitHits (x : Code) (i j : Role) : Set (Cell × Cell) := {p | isRep x (p.1,i) ∧ isRep x (p.2,j) ∧
  flagPoint x (p.1,i) (p.2,j) ∈ crossSquare 1}

theorem measurableSet_unitHit (D : IsDrawing μ gap X) (i j : Role) (p : Cell × Cell) :
    MeasurableSet {z | p ∈ unitHits (X z) i j} :=
  ((measurableSet_isRep _).preimage D.measurable).inter (((measurableSet_isRep _).preimage D.measurable).inter
    ((measurableSet_crossSquare _).preimage ((measurable_flagPoint ..).comp D.measurable)))

def pairOutput (M : StaticMarks μ X A) (i j : Role) (p : Cell × Cell) (u : Ω × Probed r) : PairOutput (A i) (A j) :=
  ((M.mark u.1 p.1 i,M.mark u.1 p.2 j),u.2.2 ((p.1,i),(p.2,j)))

@[fun_prop] theorem measurable_pairOutput (M : StaticMarks μ X A) (i j : Role) (p : Cell × Cell) :
    Measurable (pairOutput (r := r) M i j p) :=
  (((M.measurable_mark _ _).comp measurable_fst).prodMk ((M.measurable_mark _ _).comp measurable_fst)).prodMk
    ((measurable_pi_apply _).comp measurable_snd.snd)

variable {Y : Type*} [MeasurableSpace Y]

def unitTaggedKernel (D : IsDrawing μ gap X) (i j : Role) (o : (Cell × Cell) → Ω × Probed r → Y)
    (ho : ∀ p, Measurable (o p)) : Kernel (Ω × Probed r) Y :=
  Kernel.sum fun p => Kernel.piecewise ((measurableSet_unitHit D i j p).preimage measurable_fst)
    (Kernel.deterministic (o p) (ho p)) 0

instance (D : IsDrawing μ gap X) (i j : Role) (o : (Cell × Cell) → Ω × Probed r → Y) (ho : ∀ p, Measurable (o p)) :
    IsSFiniteKernel (unitTaggedKernel D i j o ho) := by unfold unitTaggedKernel; infer_instance

theorem unitTaggedKernel_apply (D : IsDrawing μ gap X) (i j : Role) (o : (Cell × Cell) → Ω × Probed r → Y)
    (ho : ∀ p, Measurable (o p)) (u : Ω × Probed r) :
    unitTaggedKernel D i j o ho u = Measure.sum fun p : unitHits (X u.1) i j => Measure.dirac (o p u) := by
  ext s hs
  rw [unitTaggedKernel,Kernel.sum_apply' _ _ hs,Measure.sum_apply _ hs,tsum_subtype (unitHits (X u.1) i j) (fun p => Measure.dirac (o p u) s)]
  apply tsum_congr; intro p; rw [Kernel.piecewise_apply]; by_cases h : p ∈ unitHits (X u.1) i j
  · simp only [mem_preimage,mem_ofPred_eq,ite_eq_left h,Kernel.deterministic_apply,indicator_of_mem h]
  · simp only [mem_preimage,mem_ofPred_eq,ite_eq_right h,indicator_of_notMem h,zero_apply,Measure.coe_zero,Pi.zero_apply]

abbrev unitCrossKernel (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (i j : Role) : Kernel (Ω × Probed r) (PairOutput (A i) (A j)) :=
  unitTaggedKernel D i j (pairOutput M i j) (measurable_pairOutput M i j)

/-- Restatement indexed by the product of the two *whole* role lists. -/
theorem unitTaggedKernel_apply_reps (D : IsDrawing μ gap X) (i j : Role) (o : (Cell × Cell) → Ω × Probed r → Y)
    (ho : ∀ p, Measurable (o p)) (u : Ω × Probed r) : unitTaggedKernel D i j o ho u =
    Measure.sum fun p : RoleRep (X u.1) i × RoleRep (X u.1) j =>
      if flagPoint (X u.1) (p.1,i) (p.2,j) ∈ crossSquare 1 then Measure.dirac (o (p.1,p.2) u) else 0 := by
  ext s hs
  rw [unitTaggedKernel_apply,Measure.sum_apply _ hs,Measure.sum_apply _ hs]
  let Rp := RoleRep (X u.1) i × RoleRep (X u.1) j
  let S : Set Rp := {p | flagPoint (X u.1) (p.1,i) (p.2,j) ∈ crossSquare 1}
  let e : unitHits (X u.1) i j ≃ S := {
    toFun := fun p => ⟨(⟨p.1.1,p.2.1⟩,⟨p.1.2,p.2.2.1⟩),p.2.2.2⟩
    invFun := fun p => ⟨(p.1.1,p.1.2),p.1.1.2,p.1.2.2,p.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← e.symm.tsum_eq]
  change (∑' p : S, Measure.dirac (o (p.1.1,p.1.2) u) s) = _
  rw [tsum_subtype S (fun p => Measure.dirac (o (p.1,p.2) u) s)]
  apply tsum_congr; intro p; by_cases hp : p ∈ S
  · rw [indicator_of_mem hp,ite_eq_left (show flagPoint _ _ _ ∈ crossSquare 1 from hp)]
  · rw [indicator_of_notMem hp,ite_eq_right (show ¬flagPoint _ _ _ ∈ crossSquare 1 from hp)]; rfl

def unitCount (x : Code) (i j : Role) : ℝ≥0∞ := Measure.count (unitHits x i j)

theorem unitTaggedKernel_mass (D : IsDrawing μ gap X) (i j : Role) (o : (Cell × Cell) → Ω × Probed r → Y)
    (ho : ∀ p, Measurable (o p)) (u : Ω × Probed r) : unitTaggedKernel D i j o ho u univ = unitCount (X u.1) i j := by
  rw [unitTaggedKernel_apply,Measure.sum_apply _ MeasurableSet.univ,unitCount,Measure.count_apply (Set.to_countable _).measurableSet]
  simp only [measure_univ,ENNReal.tsum_one,encard]

theorem measurable_unitCount (D : IsDrawing μ gap X) (i j : Role) : Measurable (fun z => unitCount (X z) i j) := by
  let a : Probed 0 := (finite 0,fun _ => (finite 0,finite 0))
  let o (_ : Cell × Cell) (_ : Ω × Probed 0) := ()
  simp_rw [← unitTaggedKernel_mass D i j o (fun _ => measurable_const) (_,a)]
  exact (((unitTaggedKernel D i j o (fun _ => measurable_const)).measurable_coe MeasurableSet.univ).comp
    (measurable_id.prodMk (measurable_const (a := a))))

/-- Dropping the probes recovers the concrete unnormalized square count of
`Stationary.Cross`, independently of the radial point and tag array. -/
theorem ae_unitCrossKernel_fst (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (i j : Role) : ∀ᵐ z ∂μ,
    ∀ a : Probed r, (unitCrossKernel D M i j (z,a)).fst = squareMarks 1 (crossing (M.speed i) (M.speed j) (M.kernel D i z) (M.kernel D j z)) := by
  classical
  filter_upwards [M.speed_eq] with z hz a
  ext T hT
  rw [Measure.fst_apply hT,squareMarks_apply _ _ hT,M.kernel_apply,M.kernel_apply,crossing_sum_dirac (M.measurable_speed i) (M.measurable_speed j),
    unitTaggedKernel_apply_reps,Measure.sum_apply _ (hT.preimage measurable_fst),Measure.sum_apply _ ((measurableSet_crossSquare _).prod hT)]
  apply tsum_congr; intro p
  simp only [Measure.dirac_apply' _ ((measurableSet_crossSquare _).prod hT),crossMap,hz _ _ p.1.2.1,hz _ _ p.2.2.1,flagPoint,Set.indicator,pairOutput,mem_prod,Pi.one_apply]
  split_ifs <;> simp_all [Measure.dirac_apply' _ (hT.preimage measurable_fst),Set.indicator]

theorem ae_unitCount (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (i j : Role) : ∀ᵐ z ∂μ,
    unitCount (X z) i j = crossing (M.speed i) (M.speed j) (M.kernel D i z) (M.kernel D j z) (crossSquare 1 ×ˢ univ) := by
  let a : Probed 0 := (finite 0,fun _ => (finite 0,finite 0))
  filter_upwards [ae_unitCrossKernel_fst (r := 0) D M i j] with z hz
  have h := congrArg (fun m : Measure (A i × A j) => m univ) (hz a)
  rw [Measure.fst_apply MeasurableSet.univ,preimage_univ,unitTaggedKernel_mass,
    squareMarks_apply _ _ MeasurableSet.univ] at h
  exact h

theorem unitCount_moment [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] (D : IsDrawing μ gap X)
    (M : StaticMarks μ X A) (i j : Role) (hij : i ≠ j) : (∫⁻ z, unitCount (X z) i j ∂μ) < ∞ := by
  rw [lintegral_congr_ae (ae_unitCount D M i j)]
  exact (M.isStripKernel D i).cross_local_moment (M.isStripKernel D j) (M.transverse_of_ne i j hij) D.erg
    (fun p hp => ((crossSquare_bounded 1).choose_spec p.1 hp.1).le)

/-! ## Reselecting the old representative in a frozen sampler -/
private def roleRepEquiv (x : Code) (i : Role) : RoleRep x i ≃ {p : Rep x // p.1.2 = i} where
  toFun p := ⟨⟨(p,i),p.2⟩,rfl⟩
  invFun p := ⟨p.1.1.1, by obtain ⟨⟨⟨q,k⟩,h⟩,rfl⟩ := p; exact h⟩
  left_inv _ := rfl
  right_inv p := by obtain ⟨⟨⟨q,k⟩,h⟩,rfl⟩ := p; rfl

private theorem reselect (x : Code) (H : NameLaw x) (role : ∀ i j, x.same i j = true → i.2 = j.2)
    (g : Cell) (i : Role) : ∃ e : RoleRep (Code.shift g x) i ≃ RoleRep x i,
      ∀ p : RoleRep (Code.shift g x) i, x.same (Code.moveFlag g (p,i)) (e p,i) = true := by
  let t := H.shiftRepEquiv g
  have he (p : Rep (Code.shift g x)) : p.1.2 = (t p).1.2 := role (Code.moveFlag g p) _ (H.shiftRepEquiv_same g p)
  let t' := t.subtypeEquiv (p := fun p => p.1.2 = i) (q := fun p => p.1.2 = i) (fun p => by rw [he])
  let e := ((roleRepEquiv _ i).trans t').trans (roleRepEquiv _ i).symm
  refine ⟨e,fun p => ?_⟩
  let a : Rep (Code.shift g x) := ⟨(p,i),p.2⟩
  have h : ((e p:Cell),i) = (t a).val := Prod.ext rfl (he a)
  rw [h]; exact H.shiftRepEquiv_same g a

abbrev RepPair (x : Code) (i j : Role) := RoleRep x i × RoleRep x j

def repPoint {x : Code} {i j : Role} (p : RepPair x i j) := flagPoint x (p.1,i) (p.2,j)

def repOutput (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (z : Ω) (c : Coeff r) (i j : Role)
    (p : RepPair (X z) i j) := pairOutput M i j (p.1,p.2) (z,actualSeed F X z c)

def frozenAt (F : ProfileFrame Ω r) (X : Ω → Code) (z : Ω) (c : Coeff r) (g : Cell) : Ω × Probed r :=
  (g +ᵥ z,(probedCocycle F).transport g z (actualSeed F X z c))

/-- The equivalence can change *both* indices. The location is translated,
whereas the scalar and static data of reidentified names agree exactly. -/
theorem ae_reindex_pairs (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (phys : F.Physical μ X) :
    ∀ᵐ z ∂μ, ∀ g i j, i ≠ j → ∃ e : RepPair (X (g +ᵥ z)) i j ≃ RepPair (X z) i j, ∀ p,
      repPoint p = repPoint (e p) - ((g.1:ℝ),(g.2:ℝ)) ∧ ∀ c,
      pairOutput M i j (p.1,p.2) (frozenAt F X z c g) = repOutput M F z c i j (e p) := by
  filter_upwards [D.valid,ae_all_iff.mpr D.equivariant,M.ae_role_of_same D,phys.named,M.speed_eq,M.named,ae_all_iff.mpr M.covariant]
    with z v hx hr hn hs hm hc g i j hij
  have get (k : Role) : ∃ e : RoleRep (X (g +ᵥ z)) k ≃ RoleRep (X z) k,
      ∀ p : RoleRep (X (g +ᵥ z)) k, (X z).same (Code.moveFlag g (p,k)) (e p,k) = true := by
    rw [hx]; exact reselect (X z) v.nameLaw hr g k
  obtain ⟨a,ha⟩ := get i; obtain ⟨b,hb⟩ := get j
  refine ⟨a.prodCongr b,fun p => ?_⟩
  let u := (Code.moveFlag g (p.1,i)); let w := (Code.moveFlag g (p.2,j))
  have hu := v.same_data (ha p.1); have hw := v.same_data (hb p.2)
  have ne : (X z).vel u ≠ (X z).vel w := by
    rw [hu.2.2.1,hw.2.2.1,← hs _ _ hu.2.1,← hs _ _ hw.2.1]; exact M.transverse_of_ne i j hij _ _
  have pt : flagPoint (X z) u w = flagPoint (X z) (a p.1,i) (b p.2,j) := by
    unfold flagPoint; rw [hu.2.2.1,hw.2.2.1,hu.2.2.2,hw.2.2.2]
  constructor
  · change flagPoint (X (g +ᵥ z)) _ _ = flagPoint (X z) (a p.1,i) (b p.2,j) - _
    exact (congrArg (fun x => flagPoint x (p.1,i) (p.2,j)) (hx g)).trans ((flagPoint_shift _ _ _ _ ne).trans (congrArg (· - ((g.1:ℝ),(g.2:ℝ))) pt))
  · intro c
    have read (s t : Flag) (he : (X z).same s t = true) (T : ℝ) : F.atTime z c s T = F.atTime z c t T := by
      unfold ProfileFrame.atTime; rw [hn c s t he 0,hn c s t he 1]
    change ((M.mark (g +ᵥ z) p.1 i,M.mark (g +ᵥ z) p.2 j),finite (F.atTime z c u (flagPoint (X z) u w).1),finite (F.atTime z c w (flagPoint (X z) u w).1)) = _
    rw [hc g _ _ hu.1,hc g _ _ hw.1,hm _ _ _ (ha p.1),hm _ _ _ (hb p.2),read _ _ (ha p.1),read _ _ (hb p.2),pt]; rfl

/-! ## Fiber-continuous, Borel-in-base tests for both crossing constraints -/
section
/-- A specified observation with an L¹ envelope, allowed to depend on its index. -/
structure SceneProbe (μ : Measure Ω) (r : ℕ) where
  obs : Ω → Probed r → ℝ
  borel : ∀ a, Measurable (fun z => obs z a)
  cont : ∀ z, Continuous (obs z)
  env : Ω → ℝ
  intEnv : Integrable env μ
  bound : ∀ᵐ z ∂μ, ∀ a, ‖obs z a‖ ≤ env z

omit [AddAction Cell Ω] in
theorem SceneProbe.measurable (P : SceneProbe μ r) : Measurable (Function.uncurry P.obs) :=
  (measurable_uncurry_of_continuous_of_measurable P.cont P.borel).comp measurable_swap

def residual (L : Coeff r →ₗ[ℝ] ℝ) (a : Fiber (Coeff r)) (y : JetSample.Scalar) :=
  (height a + |L a.val|)*y.val - L a.val

def readPenalty (F : ProfileFrame Ω r) (X : Ω → Code) (i j : Flag) (z : Ω) (a : Probed r) : ℝ :=
  if (X z).vel i = (X z).vel j then 0 else
    let t := (flagPoint (X z) i j).1
    min 1 (|residual (atTimeRead F z i t) a.1 (a.2 (i,j)).1| + |residual (atTimeRead F z j t) a.1 (a.2 (i,j)).2|)

theorem readPenalty_mem (F : ProfileFrame Ω r) (X : Ω → Code) (i j : Flag) (z : Ω) (a : Probed r) :
    readPenalty F X i j z a ∈ Icc 0 1 := by
  unfold readPenalty; split_ifs
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨le_min zero_le_one (add_nonneg (abs_nonneg _) (abs_nonneg _)), min_le_left ..⟩

theorem readPenalty_zero (F : ProfileFrame Ω r) (X : Ω → Code) (i j : Flag) (z : Ω) (a : Probed r) :
    readPenalty F X i j z a = 0 ↔ ((X z).vel i ≠ (X z).vel j → FlagReads F X z a i j) := by
  by_cases he : (X z).vel i = (X z).vel j
  · simp [readPenalty,he]
  · have aux (x y : ℝ) : min 1 (|x|+|y|) = 0 ↔ x = 0 ∧ y = 0 := by grind
    simp [readPenalty,he,aux,residual,FlagReads,PairReads,Reads,sub_eq_zero]

def penaltyProbe [IsFiniteMeasure μ] (D : IsDrawing μ gap X) (F : ProfileFrame Ω r) (i j : Flag) : SceneProbe μ r where
  obs := readPenalty F X i j
  cont z := by
    unfold readPenalty; split_ifs
    · exact continuous_const
    · dsimp only [residual]; fun_prop (disch := exact LinearMap.continuous_of_finiteDimensional _)
  borel a := by
    apply Measurable.ite (measurableSet_eq_fun ((Code.measurable_vel _).comp D.measurable) ((Code.measurable_vel _).comp D.measurable)) measurable_const
    have t := ((measurable_flagPoint i j).comp D.measurable).fst
    have h (k : Flag) : Measurable fun z => atTimeRead F z k (flagPoint (X z) i j).1 a.1.val :=
      (F.measurable_read _ _).add (t.mul (F.measurable_read _ _))
    exact measurable_const.min (((((measurable_const.add (h i).abs).mul measurable_const).sub (h i)).abs).add
      ((((measurable_const.add (h j).abs).mul measurable_const).sub (h j)).abs))
  env := fun _ => 1
  intEnv := integrable_const _
  bound := ae_of_all _ fun z a => by rw [Real.norm_of_nonneg (readPenalty_mem ..).1]; exact (readPenalty_mem ..).2

variable [∀ i, TopologicalSpace (A i)] [∀ i, PolishSpace (A i)] [∀ i, BorelSpace (A i)]
  [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

/-- Only on the null set of infinite physical counts is the observation
replaced by zero, so it is continuous in the fiber at *every* base. -/
def crossingProbe (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (i j : Role) (ne : i ≠ j)
    (f : PairOutput (A i) (A j) →ᵇ ℝ) : SceneProbe μ r where
  obs z a := if unitCount (X z) i j < ∞ then ∫ y, f y ∂unitCrossKernel D M i j (z,a) else 0
  borel a := Measurable.ite (measurableSet_lt (measurable_unitCount D i j) measurable_const)
    (f.continuous.measurable.stronglyMeasurable.integral_kernel.measurable.comp (measurable_id.prodMk measurable_const)) measurable_const
  cont z := by
    by_cases h : unitCount (X z) i j < ∞
    · have hF : (unitHits (X z) i j).Finite := Measure.count_apply_lt_top.mp h
      let := hF.fintype
      simp only [ite_eq_left h,unitCrossKernel,unitTaggedKernel_apply,Measure.sum_fintype,integral_finsetSum_measure (fun _ _ => f.integrable _),integral_dirac]
      apply continuous_finsetSum; intro p _
      apply f.continuous.comp; unfold pairOutput; fun_prop
    · simp only [ite_eq_right h]; exact continuous_const
  env z := ‖f‖ * (unitCount (X z) i j).toReal
  intEnv := (integrable_toReal_of_lintegral_ne_top (measurable_unitCount D i j).aemeasurable (unitCount_moment D M i j ne).ne).const_mul _
  bound := ae_of_all _ fun z a => by
    split_ifs with h
    · have : IsFiniteMeasure (unitCrossKernel D M i j (z,a)) := ⟨(unitTaggedKernel_mass ..).trans_lt h⟩
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ f.norm_coe_le_norm)).trans_eq (by rw [measureReal_def,unitCrossKernel,unitTaggedKernel_mass])
    · rw [norm_zero]; positivity
end

/-! ## Exact rational windows for physically floored crossings -/
def factorialScale (n : ℕ) : ℝ := n.factorial

theorem factorialScale_pos (n : ℕ) : 0 < factorialScale n := by unfold factorialScale; exact_mod_cast n.factorial_pos

theorem tendsto_factorialScale : Tendsto factorialScale atTop atTop :=
  tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop

private theorem eventually_integer_edge (a : ℚ) : ∀ᶠ n in atTop, ∃ k : ℤ, (a:ℝ)*factorialScale n = k := by
  filter_upwards [eventually_ge_atTop a.den] with n hn
  obtain ⟨m,hm⟩ := Nat.dvd_factorial a.den_pos hn
  refine ⟨a.num * (m:ℤ), ?_⟩
  rw [factorialScale,hm,Rat.cast_def]; push_cast; field_simp

def floorSite (P : Plane) : Cell := (⌊P.1⌋,⌊P.2⌋)

theorem sub_mem_unit_iff (P : Plane) (g : Cell) : P - ((g.1:ℝ),(g.2:ℝ)) ∈ crossSquare 1 ↔ floorSite P = g := by
  have axis (t : ℝ) (k : ℤ) : t - k ∈ Ico 0 1 ↔ ⌊t⌋ = k := by rw [Int.floor_eq_iff]; exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,fun h => ⟨by linarith [h.1],by linarith [h.2]⟩⟩
  exact (and_congr (axis ..) (axis ..)).trans (Prod.ext_iff (x := floorSite P) (y := g)).symm

/-- Flooring changes neither membership bit when the four physical edges are integers. -/
def FloorWindow (W : Window) (R : ℝ) : Prop := ∀ P : Plane,
  (P.1/R,P.2/R) ∈ W.region ↔ location R (floorSite P) ∈ W.region

theorem eventually_floorWindow (W : Window) : ∀ᶠ n in atTop, FloorWindow W (factorialScale n) := by
  filter_upwards [eventually_integer_edge W.1.1.1,eventually_integer_edge W.1.1.2,eventually_integer_edge W.2.1.1,eventually_integer_edge W.2.1.2]
    with n h₁ h₂ h₃ h₄ P
  let R := factorialScale n
  have axis (a b t : ℝ) (ha : ∃ k : ℤ, a*R = k) (hb : ∃ k : ℤ, b*R = k) : t/R ∈ Ico a b ↔ (⌊t⌋:ℝ)/R ∈ Ico a b := by
    obtain ⟨k,hk⟩ := ha; obtain ⟨l,hl⟩ := hb
    have hr : 0 < R := factorialScale_pos n
    simp only [mem_Ico,le_div_iff₀ hr,div_lt_iff₀ hr,hk,hl,Int.cast_le,Int.cast_lt,Int.le_floor,Int.floor_lt]
  exact and_congr (axis _ _ _ h₁ h₂) (axis _ _ _ h₃ h₄)

theorem site_sum_eq {Y : Type*} [AddCommMonoid Y] (W : Window) (R : ℝ) (hR : 0 < R) (P : Plane) (h : FloorWindow W R) (y : Y) :
    (∑ k ∈ Finset.range (W.width R), ∑ l ∈ Finset.range (W.height R), if floorSite P = W.site R k l then y else 0) =
      if (P.1/R,P.2/R) ∈ W.region then y else 0 := by
  rw [← Finset.sum_product']
  by_cases hp : (P.1/R,P.2/R) ∈ W.region
  · obtain ⟨k,hk,l,hl,he⟩ := (location_mem_region_iff W hR _).mp ((h P).mp hp)
    rw [ite_eq_left hp,Finset.sum_eq_single_of_mem (k,l) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk,Finset.mem_range.mpr hl⟩)]
    · exact ite_eq_left he.symm
    · intro b _ hb; exact ite_eq_right fun eb => hb ((W.site_injective R) (eb.symm.trans he.symm))
  · rw [ite_eq_right hp]; apply Finset.sum_eq_zero; rintro ⟨k,l⟩ hkl; apply ite_eq_right; intro e
    exact hp ((h P).mpr ((location_mem_region_iff W hR _).mpr ⟨k,Finset.mem_range.mp (Finset.mem_product.mp hkl).1,l,
      Finset.mem_range.mp (Finset.mem_product.mp hkl).2,e.symm⟩))

theorem crossWindow_region (W : Window) : CrossWindow W.region := by
  obtain ⟨⟨⟨a,b⟩,hab⟩,⟨⟨c,d⟩,hcd⟩⟩ := W
  have hab' : (a:ℝ) < b := by exact_mod_cast hab
  have hcd' : (c:ℝ) < d := by exact_mod_cast hcd
  refine ⟨measurableSet_rect ..,⟨|((a:ℝ))|+|((b:ℝ))|+|((c:ℝ))|+|((d:ℝ))|+1,?_⟩,?_⟩
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    have bound (x l h : ℝ) (hx : x ∈ Ico l h) : |x| ≤ |l|+|h| := abs_le.mpr ⟨by linarith [hx.1,neg_abs_le l,abs_nonneg h],by linarith [hx.2,le_abs_self h,abs_nonneg l]⟩
    linarith [bound _ _ _ hx,bound _ _ _ hy]
  · change volume (frontier (Ico (a:ℝ) b ×ˢ Ico (c:ℝ) d)) = 0
    have h (x y : ℝ) : volume {x,y} = 0 := ((Set.finite_singleton y).insert x).measure_zero _
    rw [frontier_prod_eq,Measure.volume_eq_prod]; apply measure_union_null <;> simp [frontier_Ico hab',frontier_Ico hcd',h]

/-! ## Two uniqueness tools for the crossing experiment -/
/-- Nonnegative, locally integrable tests can be identified on the entire
plane; it suffices to compare their integrals on the rational windows. -/
theorem ae_eq_of_window_tests {f g : Plane → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ q, 0 ≤ f q) (hg' : ∀ q, 0 ≤ g q) (hi : ∀ W : Window, IntegrableOn f W.region)
    (hj : ∀ W : Window, IntegrableOn g W.region) (h : ∀ W : Window, ∫ q in W.region, f q = ∫ q in W.region, g q) : f =ᵐ[volume] g := by
  have eq : (fun q => ENNReal.ofReal (f q)) =ᵐ[volume] fun q => ENNReal.ofReal (g q) := by
    apply ae_eq_of_window_lintegrals hf.ennreal_ofReal hg.ennreal_ofReal
    · intro W; rw [← ofReal_integral_eq_lintegral_ofReal (hi W) (ae_of_all _ hf')]; exact ENNReal.ofReal_lt_top
    · intro W; rw [← ofReal_integral_eq_lintegral_ofReal (hi W) (ae_of_all _ hf'),
        ← ofReal_integral_eq_lintegral_ofReal (hj W) (ae_of_all _ hg'),h]
  filter_upwards [eq] with q hq
  simpa only [ENNReal.toReal_ofReal (hf' q),ENNReal.toReal_ofReal (hg' q)] using congrArg ENNReal.toReal hq

/-- A countable nonnegative bounded continuous determining list for finite
measures, including zero. The space itself need not be compact. -/
theorem exists_crossing_tests (Y : Type*) [MeasurableSpace Y] [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] :
    ∃ d : Option ℕ → Y →ᵇ ℝ, (∀ k y, 0 ≤ d k y) ∧ ∀ (m n : Measure Y) [IsFiniteMeasure m] [IsFiniteMeasure n],
      (∀ k, ∫ y, d k y ∂m = ∫ y, d k y ∂n) → m = n := by
  classical
  let := metrizableSpaceMetric Y
  let B := ℕ → unitInterval
  obtain ⟨e,he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := Y)
  let a (j : ℕ) := (BoundedContinuousFunction.mkOfCompact (denseSeq C(B,ℝ) j)).compContinuous (⟨e,he.continuous⟩ : C(Y,B))
  let d : Option ℕ → Y →ᵇ ℝ := fun k => k.elim (BoundedContinuousFunction.const Y 1) (fun j => a j + BoundedContinuousFunction.const Y ‖a j‖)
  refine ⟨d,?_,?_⟩
  · rintro (_ | j) y
    · exact zero_le_one
    · change 0 ≤ a j y + ‖a j‖; linarith [neg_abs_le (a j y),(a j).norm_coe_le_norm y, Real.norm_eq_abs (a j y)]
  · intro m n _ _ H
    have mass : m.real univ = n.real univ := by simpa [d,integral_const,smul_eq_mul] using H none
    apply (he.continuous.measurable.measurableEmbedding he.injective).map_injective
    apply ext_dense_tests; intro j
    rw [integral_map he.continuous.measurable.aemeasurable (denseSeq C(B,ℝ) j).measurable.aestronglyMeasurable,
      integral_map he.continuous.measurable.aemeasurable (denseSeq C(B,ℝ) j).measurable.aestronglyMeasurable]
    have h := H (some j)
    change (∫ y, a j y + ‖a j‖ ∂m) = ∫ y, a j y + ‖a j‖ ∂n at h
    rw [integral_add ((a j).integrable _) (integrable_const _),integral_add ((a j).integrable _) (integrable_const _),integral_const,integral_const,mass] at h
    exact add_right_cancel h

/-! ## Stable extraction with the actual crossing tags -/
section
variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]
  {J B : Type*} [Countable J] [TopologicalSpace B] [MetrizableSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]

def cornerSum (W : Window) (R : ℝ) (u : Cell → ℝ) := (mass R : ℝ) *
  ∑ l ∈ Finset.range (W.width R), ∑ m ∈ Finset.range (W.height R), u (W.site R l m)

/-- Site-sum form for micro tests, together with compact macro-tagged tests
in the full `Scenery.Passes` form. -/
theorem exists_pass_scenery {I : Type*} [Countable I] (D : IsDrawing μ gap X) (F : ProfileFrame Ω r)
    (P : I → SceneProbe μ r) (tag : C(Plane,B)) (E : J → Ω → C(B × Probed r,ℝ)) (hE : ∀ j, Integrable (E j) μ)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) : ∀ᵐ z ∂μ, ∀ c : ℕ → Coeff r, ∃ s : ℕ → ℕ, StrictMono s ∧
      ∃ κ : Kernel Plane (Ω × Probed r), IsMarkovKernel κ ∧ StationaryOver κ μ (probedCocycle F) ∧
      Passes R (fun n => frozenAt F X z (c n)) s κ tag E ∧ ∀ W k,
      Tendsto (fun n => cornerSum W (R (s n)) (fun g => Function.uncurry (P k).obs (frozenAt F X z (c (s n)) g))) atTop
        (𝓝 (∫ q in W.region, ∫ u, (P k).obs u.1 u.2 ∂κ q)) := by
  let := (pairErgodic_iff_z2 μ).mp D.erg
  have : Nonempty (Probed r) := ⟨(finite 0,fun _ => (finite 0,finite 0))⟩
  have : Nonempty B := ⟨tag 0⟩
  let Q k (z : Ω) : C(B × Probed r,ℝ) := ⟨fun a => (P k).obs z a.2,((P k).cont z).comp continuous_snd⟩
  have hi k : Integrable (Q k) μ := integrable_test_of_envelope _ (fun a => (P k).borel a.2)
    (P k).intEnv ((P k).bound.mono fun _ h a => h a.2)
  let G := Sum.elim E Q
  have hG k : Integrable (G k) μ := by cases k with | inl j => exact hE j | inr k => exact hi k
  filter_upwards [exists_frozen_scenery μ (probedCocycle F) tag G hG hR] with z hz c
  obtain ⟨s,hs,κ,hκ,hinv,H⟩ := hz (fun n => actualSeed F X z (c n))
  refine ⟨s,hs,κ,hκ,hinv,fun W j => H W (.inl j),fun W k => ?_⟩
  have hi' := integrable_local_reading κ μ (hinv.mono fun _ h => h.1) W (f := fun v : Plane × (Ω × Probed r) => (P k).obs v.2.1 v.2.2) ((P k).measurable.comp measurable_snd)
    (P k).intEnv ((P k).bound.mono fun _ h _ a => h a)
  have h := H W (.inr k)
  change Tendsto _ atTop (𝓝 (∫ v, (P k).obs v.2.1 v.2.2 ∂localLaw κ W)) at h
  change Tendsto (fun n => ∫ v, (P k).obs v.2.1 v.2.2 ∂jointLaw W (R (s n)) 0 (frozenAt F X z (c (s n)))) atTop _ at h
  simp only [jointLaw,zero_add,localLaw] at h
  rw [Measure.integral_compProd hi'] at h
  have : MeasurableSingletonClass (Ω × Probed r) := inferInstance
  have : MeasurableSingletonClass Plane := inferInstance
  exact h.congr fun n => integral_areaLaw W _ _ (fun v : Plane × (Ω × Probed r) => (P k).obs v.2.1 v.2.2)

/-- Support relation requested of the enlarged law. It holds at all
transverse flags, even without first testing which ones are representatives. -/
def ActualReads (F : ProfileFrame Ω r) (X : Ω → Code) (κ : Kernel Plane (Ω × Probed r)) : Prop :=
  ∀ᵐ q ∂volume, ∀ᵐ u ∂κ q, ∀ i j, (X u.1).vel i ≠ (X u.1).vel j → FlagReads F X u.1 u.2 i j

omit [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] in
private theorem actualReads_of_penalties (D : IsDrawing μ gap X) (F : ProfileFrame Ω r)
    (κ : Kernel Plane (Ω × Probed r)) [IsMarkovKernel κ]
    (h : ∀ W : Window, ∀ i j, (∫ q in W.region, ∫ u, readPenalty F X i j u.1 u.2 ∂κ q) = 0) : ActualReads F X κ := by
  have hc (i j : Flag) : ∀ᵐ q ∂volume, ∀ᵐ u ∂κ q, (X u.1).vel i ≠ (X u.1).vel j → FlagReads F X u.1 u.2 i j := by
    let f (u : Ω × Probed r) := readPenalty F X i j u.1 u.2
    have mf : Measurable f := (penaltyProbe D F i j).measurable
    have b u : ‖f u‖ ≤ 1 := by rw [Real.norm_of_nonneg (readPenalty_mem ..).1]; exact (readPenalty_mem ..).2
    have mf' := mf.stronglyMeasurable.integral_kernel (κ := κ)
    have b' q : ‖∫ u, f u ∂κ q‖ ≤ 1 := by simpa using norm_integral_le_of_norm_le_const (μ := κ q) (ae_of_all _ b)
    have e := ae_eq_of_window_tests (f := fun q => ∫ u, f u ∂κ q) (g := fun _ => 0) mf'.measurable measurable_const
      (fun _ => integral_nonneg fun _ => (readPenalty_mem ..).1) (fun _ => le_rfl)
      (fun W => (integrable_const (1:ℝ)).mono' mf'.aestronglyMeasurable (ae_of_all _ b'))
      (fun _ => integrable_zero ..) (fun W => by simpa only [integral_zero] using h W i j)
    filter_upwards [e] with q hq
    have hz := (integral_eq_zero_iff_of_nonneg (fun _ => (readPenalty_mem ..).1)
      ((integrable_const (μ := κ q) (1:ℝ)).mono' mf.aestronglyMeasurable (ae_of_all _ b))).mp hq
    exact hz.mono fun u hu => (readPenalty_zero ..).mp hu
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hc i))] with q hq
  exact ae_all_iff.mpr (fun i => ae_all_iff.mpr (hq i))

variable [∀ i, TopologicalSpace (A i)]
  [∀ i, PolishSpace (A i)] [∀ i, BorelSpace (A i)]

def unitReading (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (i j : Role) (f : PairOutput (A i) (A j) →ᵇ ℝ)
    (u : Ω × Probed r) := ∫ y, f y ∂unitCrossKernel D M i j u

/-- `i,j` can be interchanged; the ordered pairs and their tags are not symmetrized. -/
theorem exists_probed_scenery (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r)
    (d : ∀ i j, Option ℕ → PairOutput (A i) (A j) →ᵇ ℝ) (tag : C(Plane,B))
    (E : J → Ω → C(B × Probed r,ℝ)) (hE : ∀ j, Integrable (E j) μ) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∀ᵐ z ∂μ, ∀ c : ℕ → Coeff r, ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ κ : Kernel Plane (Ω × Probed r),
      IsMarkovKernel κ ∧ StationaryOver κ μ (probedCocycle F) ∧ ActualReads F X κ ∧
      Passes R (fun n => frozenAt F X z (c n)) s κ tag E ∧ ∀ i j, i ≠ j → ∀ W k,
      Tendsto (fun n => cornerSum W (R (s n)) (unitReading D M i j (d i j k) ∘ frozenAt F X z (c (s n)))) atTop
        (𝓝 (∫ q in W.region, ∫ u, unitReading D M i j (d i j k) u ∂κ q)) := by
  let I := {ij : Role × Role // ij.1 ≠ ij.2}
  let p (ij : Flag × Flag) := penaltyProbe D F ij.1 ij.2
  let t (k : I × Option ℕ) := crossingProbe (r := r) D M k.1.1.1 k.1.1.2 k.1.2 (d k.1.1.1 k.1.1.2 k.2)
  have H := exists_pass_scenery D F (Sum.elim p t) tag E hE hR
  have fin (i j : Role) (ne : i ≠ j) : ∀ᵐ z ∂μ, unitCount (X z) i j < ∞ := ae_lt_top (measurable_unitCount D i j) (unitCount_moment D M i j ne).ne
  have allfin (g : Cell) (ij : I) := (D.erg.preserving g).quasiMeasurePreserving.ae (fin _ _ ij.2)
  filter_upwards [H, ae_frozen_reads D F,ae_all_iff.mpr (fun g => ae_all_iff.mpr (allfin g))] with z hz hr hf c
  obtain ⟨s,hs,κ,hκ,hinv,extra,pass⟩ := hz c
  refine ⟨s,hs,κ,hκ,hinv,actualReads_of_penalties D F κ (fun W i j => ?_),extra,fun i j ne W k => ?_⟩
  · have h := pass W (.inl (i,j))
    have e (v : Coeff r) (g : Cell) : (p (i,j)).obs (g +ᵥ z) (frozenAt F X z v g).2 = 0 := (readPenalty_zero ..).mpr (hr g v i j)
    apply tendsto_nhds_unique h
    apply (tendsto_const_nhds (x := (0:ℝ))).congr; intro n; symm; unfold cornerSum
    have he (g : Cell) : Function.uncurry ((Sum.elim p t (.inl (i,j))).obs) (frozenAt F X z (c (s n)) g) = 0 := e _ _
    simp only [he,Finset.sum_const_zero,mul_zero]
  · let ij : I := ⟨(i,j),ne⟩
    have h := pass W (.inr (ij,k))
    have eq (u : Ω × Probed r) (hu : unitCount (X u.1) i j < ∞) : (t (ij,k)).obs u.1 u.2 = unitReading D M i j (d i j k) u := ite_eq_left hu
    have ee (q : Plane) (hq : (κ q).fst = μ) : ∫ u, (t (ij,k)).obs u.1 u.2 ∂κ q = ∫ u, unitReading D M i j (d i j k) u ∂κ q := by
      apply integral_congr_ae
      exact ((show MeasurePreserving Prod.fst (κ q) μ from ⟨measurable_fst,hq⟩).quasiMeasurePreserving.ae (fin i j ne)).mono eq
    have e' := integral_congr_ae (μ := volume.restrict W.region) (ae_restrict_of_ae (hinv.mono fun q hq => ee q hq.1))
    rw [← e']; apply h.congr; intro n
    unfold cornerSum; congr 1; apply Finset.sum_congr rfl; intro l _; apply Finset.sum_congr rfl; intro m _
    exact eq _ (hf _ ij)
end

/-! ## Exact finite comparison with the evaluated macro list -/
def forgetSite {Y Z : Type*} (u : JetSample.Observation Y Z JetSample.Scalar JetSample.Scalar) : PairOutput Y Z := (u.1.2,u.2)

@[fun_prop] theorem measurable_forgetSite {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] :
    Measurable (@forgetSite Y Z) := measurable_fst.snd.prodMk measurable_snd

@[fun_prop] theorem continuous_forgetSite {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] :
    Continuous (@forgetSite Y Z) := continuous_fst.snd.prodMk continuous_snd

abbrev labSample (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (z : Ω) (c : Coeff r) (R : ℝ) (i j : Role) :=
  JetSample.sample (M.speed i) (M.speed j) (labList M F z c R i) (labList M F z c R j)

theorem ae_unit_from_lab (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (phys : F.Physical μ X) :
    ∀ᵐ z ∂μ, ∀ c g i j, i ≠ j → unitCrossKernel D M i j (frozenAt F X z c g) =
      Measure.sum fun p : RepPair (X z) i j => if floorSite (repPoint p) = g then Measure.dirac (repOutput M F z c i j p) else 0 := by
  filter_upwards [ae_reindex_pairs D M F phys] with z hz c g i j ne
  obtain ⟨e,he⟩ := hz g i j ne
  rw [unitTaggedKernel_apply_reps,← Measure.sum_comp_equiv e]
  congr 1; funext p
  change RepPair (X (g +ᵥ z)) i j at p
  change (if repPoint p ∈ crossSquare 1 then Measure.dirac _ else 0) = if floorSite (repPoint (e p)) = g then _ else _
  rw [(he p).1,sub_mem_unit_iff,(he p).2]
  split_ifs <;> rfl

private theorem sum_tiles {T Y : Type*} [MeasurableSpace Y] (P : T → Plane) (o : T → Y) (R : ℝ) (hR : 0 < R) (W : Window) (h : FloorWindow W R) :
    (∑ k ∈ Finset.range (W.width R), ∑ l ∈ Finset.range (W.height R), Measure.sum fun p =>
        if floorSite (P p) = W.site R k l then Measure.dirac (o p) else 0) =
      Measure.sum fun p => if ((P p).1/R,(P p).2/R) ∈ W.region then Measure.dirac (o p) else 0 := by
  ext s hs
  simp only [Measure.finsetSum_apply,Measure.sum_apply _ hs,apply_ite (fun m : Measure Y => m s),Measure.coe_zero,Pi.zero_apply]
  simp_rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply tsum_congr; intro p; exact site_sum_eq W R hR (P p) h _

/-- Scenery corner measure of all actual unit-cell tags is the macro observed
measure, exactly, including boundary crossings, with mass `1/R²` per pair. -/
theorem ae_tile_wholeList (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (phys : F.Physical μ X) :
    ∀ᵐ z ∂μ, ∀ c i j, i ≠ j → ∀ R, 0 < R → ∀ W, FloorWindow W R →
    ((labSample M F z c R i j).restrict (JetSample.region W.region)).map forgetSite =
      (mass R : ℝ≥0∞) • ∑ k ∈ Finset.range (W.width R), ∑ l ∈ Finset.range (W.height R),
        unitCrossKernel D M i j (frozenAt F X z c (W.site R k l)) := by
  filter_upwards [M.speed_eq,ae_unit_from_lab D M F phys] with z hz hmic c i j ne R hR W hW
  have hWr : MeasurableSet W.region := measurableSet_rect ..
  simp_rw [hmic c _ i j ne]
  rw [sum_tiles _ _ R hR W hW,labSample,JetSample.sample_wholeList (M.measurable_speed i) (M.measurable_speed j) hR,
    Measure.restrict_smul,Measure.map_smul _ measurable_forgetSite.aemeasurable,Measure.restrict_sum _ (JetSample.measurableSet_region hWr),
    Measure.map_sum measurable_forgetSite.aemeasurable]
  have mass' : (mass R : ℝ≥0∞) = (ENNReal.ofReal R⁻¹)^2 := by
    rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_pow (inv_nonneg.mpr hR.le)]; rfl
  rw [mass']; congr 1; congr 1; funext p
  let b := JetSample.labPair (M.speed i) (M.speed j) R (labWire M F z c i p.1) (labWire M F z c j p.2)
  have pt : b.1.1 = ((repPoint p).1/R,(repPoint p).2/R) := by
    dsimp [b,JetSample.labPair,labWire,repPoint,flagPoint]; rw [hz _ _ p.1.2.1,hz _ _ p.2.2.1]
  have ob : forgetSite b = repOutput M F z c i j p := by
    dsimp [b,JetSample.labPair,labWire,forgetSite,repOutput,pairOutput,actualSeed,flagPoint,ProfileFrame.atTime]
    rw [hz _ _ p.1.2.1,hz _ _ p.2.2.1]
  change ((Measure.dirac b).restrict (JetSample.region W.region)).map forgetSite = _
  rw [restrict_dirac' (JetSample.measurableSet_region hWr)]
  have e : b ∈ JetSample.region W.region ↔ ((repPoint p).1/R,(repPoint p).2/R) ∈ W.region := by change b.1.1 ∈ W.region ↔ _; rw [pt]
  split_ifs with h hh hh
  · rw [Measure.map_dirac' measurable_forgetSite,ob]
  · exact (hh (e.mp h)).elim
  · exact (h (e.mpr hh)).elim
  · exact Measure.map_zero _

/-! ## Identification of the entire local crossing measure -/
section
abbrev roleProduct (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (i j : Role) :=
  crossIntensity (M.speed i) (M.speed j) (M.rho D i) (M.rho D j)

instance (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (i j : Role) : IsFiniteMeasure (roleProduct D M i j) :=
  finite_crossIntensity (M.speed_bound i) (M.speed_bound j) _ _

abbrev roleScalars (M : StaticMarks μ X A) (L : ∀ i, Kernel (ℝ × A i) JetSample.Jet) (i j : Role) :=
  JetSample.scalarKernel (M.measurable_speed i) (M.measurable_speed j) (L i) (L j)

def wholeCrossKernel (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (L : ∀ i, Kernel (ℝ × A i) JetSample.Jet) (i j : Role) :
    Kernel Plane (PairOutput (A i) (A j)) := Kernel.const Plane (roleProduct D M i j) ⊗ₖ roleScalars M L i j

instance (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (L : ∀ i, Kernel (ℝ × A i) JetSample.Jet) [∀ i, IsMarkovKernel (L i)]
    (i j : Role) : IsFiniteKernel (wholeCrossKernel D M L i j) := by unfold wholeCrossKernel; infer_instance

theorem wholeCrossKernel_apply (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (L : ∀ i, Kernel (ℝ × A i) JetSample.Jet)
    [∀ i, IsMarkovKernel (L i)] (i j : Role) (q : Plane) : wholeCrossKernel D M L i j q =
    roleProduct D M i j ⊗ₘ (roleScalars M L i j).comap (Prod.mk q) measurable_prodMk_left :=
  Kernel.compProd_apply_eq_compProd_sectR ..

theorem macro_window_mixture (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (L : ∀ i, Kernel (ℝ × A i) JetSample.Jet)
    [∀ i, IsMarkovKernel (L i)] (i j : Role) (W : Window) :
    (((JetSample.baseLaw (M.speed i) (M.speed j) (M.rho D i) (M.rho D j) ⊗ₘ roleScalars M L i j).restrict
      (JetSample.region W.region)).map forgetSite) = mixture (wholeCrossKernel D M L i j) W := by
  let m := roleProduct D M i j
  have : IsFiniteMeasure m := inferInstanceAs (IsFiniteMeasure (roleProduct D M i j))
  have hw : MeasurableSet W.region := measurableSet_rect ..
  change (((volume.prod m ⊗ₘ roleScalars M L i j).restrict (Prod.fst ⁻¹' (Prod.fst ⁻¹' W.region))).map forgetSite) = _
  rw [JetSample.restrict_compProd_base _ _ (measurable_fst hw),← prod_univ,← Measure.restrict_prod_eq_prod_univ,
    ← Measure.compProd_const,← Measure.compProd_assoc,Measure.map_map measurable_forgetSite MeasurableEquiv.prodAssoc.symm.measurable]
  exact Measure.snd_compProd _ _

/-- Equality of measures, hence one spatial exceptional set for **all**
measurable mark/scalar events. Even the two static mark spaces may differ. -/
def SameCrossings (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (κ : Kernel Plane (Ω × Probed r))
    (L : ∀ i, Kernel (ℝ × A i) JetSample.Jet) : Prop :=
  ∀ᵐ q ∂volume, ∀ i j, i ≠ j → unitCrossKernel D M i j ∘ₘ κ q = wholeCrossKernel D M L i j q

theorem unitCrossKernel_comp_mass (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (i j : Role)
    (P : Measure (Ω × Probed r)) (hP : P.fst = μ) : (unitCrossKernel D M i j ∘ₘ P) univ = ∫⁻ z, unitCount (X z) i j ∂μ := by
  rw [Measure.bind_apply MeasurableSet.univ (unitCrossKernel D M i j).aemeasurable]
  calc _ = ∫⁻ u, unitCount (X u.1) i j ∂P := lintegral_congr fun u => unitTaggedKernel_mass ..
       _ = _ := by rw [← hP,Measure.fst,lintegral_map (measurable_unitCount D i j) measurable_fst]

variable [∀ i, TopologicalSpace (A i)] [∀ i, PolishSpace (A i)] [∀ i, BorelSpace (A i)]
  [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

theorem ae_tile_integral (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r) (phys : F.Physical μ X) :
    ∀ᵐ z ∂μ, ∀ c i j, i ≠ j → ∀ R, 0 < R → ∀ W, FloorWindow W R → ∀ f : PairOutput (A i) (A j) →ᵇ ℝ,
      cornerSum W R (unitReading D M i j f ∘ frozenAt F X z c) =
        ∫ y, f y ∂((labSample M F z c R i j).restrict (JetSample.region W.region)).map forgetSite := by
  have H (g : Cell) (ij : {ij : Role × Role // ij.1 ≠ ij.2}) := (D.erg.preserving g).quasiMeasurePreserving.ae
    (ae_lt_top (measurable_unitCount D ij.1.1 ij.1.2) (unitCount_moment D M _ _ ij.2).ne)
  filter_upwards [ae_tile_wholeList D M F phys,ae_all_iff.mpr (fun g => ae_all_iff.mpr (H g))] with z he hf c i j ne R hR W hW f
  have fin (g : Cell) : IsFiniteMeasure (unitCrossKernel D M i j (frozenAt F X z c g)) :=
    ⟨(unitTaggedKernel_mass ..).trans_lt (hf g ⟨(i,j),ne⟩)⟩
  rw [he c i j ne R hR W hW,integral_smul_measure,integral_finsetSum_measure (fun _ _ => f.integrable _)]
  simp only [integral_finsetSum_measure (fun _ _ => f.integrable _),cornerSum,ENNReal.coe_toReal,smul_eq_mul,unitReading,Function.comp_apply]

/-- Identify the conditional local measure from all window tests. The
scenery-weighted kernel need only be finite a.e.; no uniform pathwise
crossing bound is used. -/
theorem eq_crossKernel_of_tests (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (κ : Kernel Plane (Ω × Probed r))
    (hκ : ∀ᵐ q ∂volume, (κ q).fst = μ) (i j : Role) (ne : i ≠ j)
    (η : Kernel Plane (PairOutput (A i) (A j))) [IsFiniteKernel η]
    (d : Option ℕ → PairOutput (A i) (A j) →ᵇ ℝ) (hn : ∀ k y, 0 ≤ d k y)
    (det : ∀ (m n : Measure (PairOutput (A i) (A j))) [IsFiniteMeasure m] [IsFiniteMeasure n], (∀ k, ∫ y, d k y ∂m = ∫ y, d k y ∂n) → m = n)
    (h : ∀ W : Window, ∀ k, ∫ q in W.region, ∫ u, unitReading D M i j (d k) u ∂κ q = ∫ q in W.region, ∫ y, d k y ∂η q) :
    ∀ᵐ q ∂volume, unitCrossKernel D M i j ∘ₘ κ q = η q := by
  let m q := unitCrossKernel D M i j ∘ₘ κ q
  let C := ∫⁻ z, unitCount (X z) i j ∂μ
  have hC : C < ∞ := unitCount_moment D M i j ne
  have mass (q : Plane) (hq : (κ q).fst = μ) : m q univ = C := unitCrossKernel_comp_mass D M i j _ hq
  have eq k q (hq : (κ q).fst = μ) : ∫ u, unitReading D M i j (d k) u ∂κ q = ∫ y, d k y ∂m q := by
    have : IsFiniteMeasure (m q) := ⟨(mass q hq).trans_lt hC⟩
    exact (integral_after (unitCrossKernel D M i j) (κ q) ((d k).integrable (m q))).symm
  have eqTest k : ∀ᵐ q ∂volume, ∫ u, unitReading D M i j (d k) u ∂κ q = ∫ y, d k y ∂η q := by
    have mf := ((d k).continuous.measurable.stronglyMeasurable.integral_kernel (κ := unitCrossKernel (r := r) D M i j)).integral_kernel (κ := κ)
    have mg := (d k).continuous.measurable.stronglyMeasurable.integral_kernel (κ := η)
    apply ae_eq_of_window_tests mf.measurable mg.measurable (fun _ => integral_nonneg fun _ => integral_nonneg (hn k)) (fun _ => integral_nonneg (hn k)) _ _ (fun W => h W k)
    · intro W; apply (integrable_const (‖d k‖*C.toReal)).mono' mf.aestronglyMeasurable
      filter_upwards [ae_restrict_of_ae hκ] with q hq
      change ‖∫ u, unitReading D M i j (d k) u ∂κ q‖ ≤ _
      rw [eq _ _ hq]; have : IsFiniteMeasure (m q) := ⟨(mass q hq).trans_lt hC⟩
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ (d k).norm_coe_le_norm)).trans_eq (by rw [measureReal_def,mass q hq])
    · intro W; apply (integrable_const (‖d k‖ * η.bound.toReal)).mono' mg.aestronglyMeasurable
      exact ae_of_all _ fun q => (norm_integral_le_of_norm_le_const (ae_of_all _ (d k).norm_coe_le_norm)).trans
        (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono η.bound_lt_top.ne (η.measure_le_bound q univ)) (norm_nonneg _))
  filter_upwards [hκ,ae_all_iff.mpr eqTest] with q hq he
  have : IsFiniteMeasure (m q) := ⟨(mass q hq).trans_lt hC⟩
  exact det (m q) (η q) (fun k => (eq _ _ hq).symm.trans (he k))

/-! ## A single preliminary extraction for all four static offset lists -/
def StaticCells (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (R : ℕ → ℝ) (z : Ω) (i : Role) : Prop :=
  ∀ (k : ℤ) (f : (ℝ × A i) →ᵇ ℝ), Tendsto (fun n => ∫ p in offsetSlab k (k+1), f p ∂empiricalOffset (M.kernel D i z) (R n))
    atTop (𝓝 (∫ p in offsetSlab k (k+1), f p ∂volume.prod (M.rho D i)))

/-- Actual lists on the preliminary extraction: finite on slabs, with all
real bounded slab limits already fixed before attaching any coefficients. -/
structure StaticOffsets (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (R : ℕ → ℝ) (z : Ω) (i : Role) : Prop where
  finite : ∀ a b, M.kernel D i z (offsetSlab a b) < ∞
  tests : ∀ (a b : ℝ) (f : (ℝ × A i) →ᵇ ℝ), Tendsto (fun n => ∫ p in offsetSlab a b, f p ∂empiricalOffset (M.kernel D i z) (R n))
    atTop (𝓝 (∫ p in offsetSlab a b, f p ∂volume.prod (M.rho D i)))

/-- Test just the integer cells used by the conditional jet sampler. -/
theorem exists_static_preliminary (D : IsDrawing μ gap X) (M : StaticMarks μ X A) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ z ∂μ, ∀ i, StaticCells D M (R ∘ t) z i := by
  classical
  suffices H : ∀ S : Finset Role, ∀ {R : ℕ → ℝ}, Tendsto R atTop atTop →
      ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ z ∂μ, ∀ i ∈ S, StaticCells D M (R ∘ t) z i by
    obtain ⟨t,ht,h⟩ := H Finset.univ hR; exact ⟨t,ht,h.mono fun z hz i => hz i (Finset.mem_univ _)⟩
  intro S; induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨id,strictMono_id,ae_of_all _ fun _ i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i S _ ih =>
    intro R hR
    obtain ⟨t,ht,H⟩ := (M.isStripKernel D i).exists_localWeak_subseq D.erg (fun k : ℤ => (k:ℝ)) (fun k => (k:ℝ)+1) hR
    obtain ⟨u,hu,H'⟩ := ih (hR.comp ht.tendsto_atTop)
    refine ⟨t ∘ u,ht.comp hu,?_⟩
    filter_upwards [H,H'] with z hz hz' j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact fun k f => (hz k f).comp hu.tendsto_atTop
    · exact hz' j h

/-! ## Joint pathwise limit of both actual samplers -/
variable {J B : Type*} [TopologicalSpace B]

/-- All conclusions use the same extraction `s` of the same one-coefficient-per-scale experiment. -/
structure SceneSampleLimit (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r)
    (R : ℕ → ℝ) (z : Ω) (c : ℕ → Coeff r) (s : ℕ → ℕ) (κ : Kernel Plane (Ω × Probed r))
    (L : ∀ i, Kernel (ℝ × A i) JetSample.Jet) (tag : C(Plane,B)) (E : J → Ω → C(B × Probed r,ℝ)) : Prop where
  spatial : IsMarkovKernel κ
  jets : ∀ i, IsMarkovKernel (L i)
  stationary : StationaryOver κ μ (probedCocycle F)
  reads : ActualReads F X κ
  extra : Passes R (fun n => frozenAt F X z (c n)) s κ tag E
  lists : ∀ i, JetSample.LocalWeak (fun n => labList M F z (c (s n)) (R (s n)) i) (JetSample.wireLaw (M.rho D i) (L i))
  pairs : ∀ i j, i ≠ j → ∀ U, CrossWindow U → JetSample.WeakFinite
    (fun n => (labSample M F z (c (s n)) (R (s n)) i j).restrict (JetSample.region U))
    ((JetSample.baseLaw (M.speed i) (M.speed j) (M.rho D i) (M.rho D j) ⊗ₘ roleScalars M L i j).restrict (JetSample.region U))
  same : SameCrossings D M κ L

variable [StandardBorelSpace Ω]
  [Countable J] [MetrizableSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]

/-- Continuous speed-coordinate version. `t` is deterministic and common to
all four strip limits. Neither `s` nor the kernels are required to be chosen
measurably as functions of the sample and its frozen coefficients. -/
theorem exists_sceneSample (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (F : ProfileFrame Ω r)
    (phys : F.Physical μ X) (hv : ∀ i, Continuous (M.speed i))
    (tag : C(Plane,B)) (E : J → Ω → C(B × Probed r,ℝ)) (hE : ∀ k, Integrable (E k) μ) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ z ∂μ,
      ∀ c : ℕ → Coeff r, ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ κ L,
        SceneSampleLimit D M F (factorialScale ∘ t) z c s κ L tag E := by
  obtain ⟨t,ht,Ht⟩ := exists_static_preliminary D M tendsto_factorialScale
  let R := factorialScale ∘ t
  have hR : Tendsto R atTop atTop := tendsto_factorialScale.comp ht.tendsto_atTop
  choose d dn det using fun i j => exists_crossing_tests (PairOutput (A i) (A j))
  have H := exists_probed_scenery D M F d tag E hE hR
  refine ⟨t,ht,?_⟩
  filter_upwards [Ht,H,ae_tile_integral D M F phys,ae_all_iff.mpr (fun i => (M.isStripKernel D i).ae_locallyFinite)]
    with z hcell hscene htile hfin c
  obtain ⟨s,hs,κ,hκ,hstation,hread,hextra,hpass⟩ := hscene c
  let N (i : Role) (n : ℕ) := labList M F z (c (s n)) (R (s n)) i
  have base (i) : JetSample.StaticLimit (N i) (M.rho D i) := {
    finite n a b := by rw [show (N i n).fst = _ from labList_fst D M F z _ _ i]; exact empiricalOffset_finite (hfin i) ..
    cell k f := by
      simp only [N,labList_fst D]
      exact (hcell i k f).comp hs.tendsto_atTop }
  obtain ⟨u,hu,L,hL,hlist,hweak⟩ := JetSample.exists_wholeWire_sampler N (M.rho D) base M.speed hv M.speed_bound
  let v := s ∘ u
  have weak i j (ne : i ≠ j) (U) (hU : CrossWindow U) : JetSample.WeakFinite
      (fun n => (labSample M F z (c (v n)) (R (v n)) i j).restrict (JetSample.region U))
      ((JetSample.baseLaw (M.speed i) (M.speed j) (M.rho D i) (M.rho D j) ⊗ₘ roleScalars M L i j).restrict (JetSample.region U)) :=
    hweak i j (M.transverse_of_ne i j ne) U hU
  refine ⟨v,hs.comp hu,κ,L,hκ,hL,hstation,hread,fun W j => (hextra W j).comp hu.tendsto_atTop,hlist,weak,?_⟩
  have heq i j (ne : i ≠ j) : ∀ᵐ q ∂volume, unitCrossKernel D M i j ∘ₘ κ q = wholeCrossKernel D M L i j q := by
    apply eq_crossKernel_of_tests D M κ (hstation.mono fun _ h => h.1) i j ne _ (d i j) (dn i j) (det i j)
    intro W k
    have h₁ := (hpass i j ne W k).comp hu.tendsto_atTop
    have w := weak i j ne W.region (crossWindow_region W)
    have h₂ := (w.map measurable_forgetSite (ae_of_all _ fun _ => continuous_forgetSite.continuousAt)).tests (d i j k)
    rw [macro_window_mixture D M L,mixture,integral_after _ _ ((d i j k).integrable _)] at h₂
    apply tendsto_nhds_unique h₁
    apply h₂.congr'
    filter_upwards [((ht.comp (hs.comp hu)).tendsto_atTop.eventually (eventually_floorWindow W))] with n hn
    exact (htile (c (v n)) i j ne _ (factorialScale_pos _) W hn (d i j k)).symm
  filter_upwards [ae_all_iff.mpr (fun ij : {ij : Role × Role // ij.1 ≠ ij.2} => heq _ _ ij.2)] with q hq i j ne
  exact hq ⟨(i,j),ne⟩
end

/-! ## Local kernel API for further disintegration -/
/-- Forget fields from any richer observation of these very same indices. -/
theorem unitTaggedKernel_map {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] (D : IsDrawing μ gap X)
    (i j : Role) (o : (Cell × Cell) → Ω × Probed r → Y) (ho : ∀ p, Measurable (o p)) (f : Y → Z) (hf : Measurable f) :
    (unitTaggedKernel D i j o ho).map f = unitTaggedKernel D i j (fun p => f ∘ o p) (fun p => hf.comp (ho p)) := by
  apply DFunLike.ext; intro u
  simp only [Kernel.map_apply _ hf,unitTaggedKernel_apply,Measure.map_sum hf.aemeasurable,Measure.map_dirac' hf,Function.comp_apply]

/-- The actual local clock relation, simultaneously at every pair emitted by
any of the six unordered (or twelve ordered) two-role samplers. -/
theorem ActualReads.unitHits {F : ProfileFrame Ω r} {κ : Kernel Plane (Ω × Probed r)} (h : ActualReads F X κ)
    (M : StaticMarks μ X A) (base : ∀ᵐ q ∂volume, (κ q).fst = μ) : ∀ᵐ q ∂volume, ∀ᵐ u ∂κ q,
    ∀ i j, i ≠ j → ∀ p ∈ unitHits (X u.1) i j, FlagReads F X u.1 u.2 (p.1,i) (p.2,j) := by
  filter_upwards [h,base] with q hq hb
  filter_upwards [hq,(show MeasurePreserving Prod.fst (κ q) μ from ⟨measurable_fst,hb⟩).quasiMeasurePreserving.ae M.speed_eq] with u hu hs i j ne p hp
  apply hu; rw [← hs _ i hp.1.1,← hs _ j hp.2.1.1]; exact M.transverse_of_ne i j ne _ _

private def onFiner {Y : Type*} {t t' : TopologicalSpace Y} (h : t' ≤ t) (f : @BoundedContinuousFunction Y ℝ t _) :
    @BoundedContinuousFunction Y ℝ t' _ := @BoundedContinuousFunction.compContinuous Y ℝ t _ Y t' f (@ContinuousMap.mk Y Y t' t id (@continuous_id_of_le Y t' t h))
end E101.Model
