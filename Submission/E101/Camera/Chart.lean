/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Field.Periods
public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import Mathlib.LinearAlgebra.Projectivization.Action

@[expose] public noncomputable section

/-! # Countable basis charts of the public name span

`Display` uses homogeneous vector representatives and a *single* real camera.
`Presents` says that its restriction to public coordinates is a chart of the
actual span. It does not require injectivity after scalar extension to `ℝ`.
Both basis and coefficient choices below are made by countable Borel tests.
-/
namespace E101.Camera
open Process Periods MeasureTheory Submodule Module Function Matrix Periods.CodeGraph Periods.Crop Stationary
section
abbrev V (k : Subfield ℝ) (m : ℕ) := Fin m → k

structure Display (k : Subfield ℝ) (m : ℕ) : Type where
  q : Flag → V k m
  col : Fin m → Col

namespace Display
variable {k : Subfield ℝ} {m : ℕ} (F : Display k m)

/-- Camera over the reals and its restriction to public coordinate vectors. -/
def camera : (Fin m → ℝ) →ₗ[ℝ] Col := Fintype.linearCombination ℝ F.col
def synth : V k m →ₗ[k] Col := Fintype.linearCombination k F.col

theorem camera_public (v : V k m) : F.camera (fun j => (v j : ℝ)) = F.synth v := rfl

structure Presents (x : Flag → Col) : Prop where
  faithful : Injective F.synth
  range_eq : LinearMap.range F.synth = NameSpan k x
  read (i : Flag) : F.synth (F.q i) = x i
end Display

variable {k : Subfield ℝ} {m : ℕ}

variable {Ω : Type} [MeasurableSpace Ω] [Countable k] {X : Ω → Flag → Col}

/-- Total measurable presentations on the exact-rank stratum (with harmless
fallbacks outside it). The tuple can change completely on rerooting. -/
theorem exists_display (m : ℕ) (hX : ∀ i, Measurable fun z => X z i) :
    ∃ F : Ω → Display k m, (∀ i, Measurable fun z => (F z).q i) ∧
      ∀ z, (∃ b : Fin m → Flag, BasisTest k (X z) b) → (F z).Presents (X z) := by
  classical
  obtain ⟨b,mb,hb⟩ := Bundle.countable_choice _ (fun b : Fin m → Flag => measurable_basisTest (k := k) hX b)
  let B z := X z ∘ b z
  have mx : Measurable (fun p : Ω × Flag => X p.1 p.2) := measurable_from_prod_countable_left hX
  have mB j : Measurable fun z => B z j := mx.comp (measurable_id.prodMk ((measurable_pi_apply j).comp mb))
  choose q mq hq using fun i => Bundle.countable_choice (fun z (c : V k m) => Fintype.linearCombination k (B z) c = X z i)
    (fun c => (measurable_combination mB c).eq (hX i))
  refine ⟨fun z => ⟨fun i => q i z,B z⟩,mq,fun z hz => ?_⟩
  have h := hb z hz
  exact ⟨linearIndependent_iff_injective_fintypeLinearCombination.mp h.1, by
    rw [Display.synth,Fintype.range_linearCombination]
    change span k (Set.range (X z ∘ b z)) = span k (Set.range (X z))
    apply le_antisymm (span_mono (Set.range_comp_subset_range ..))
    exact span_le.mpr (Set.range_subset_iff.mpr fun i => (mem_span_range_iff_exists_fun k).mpr (h.2 i)),
    fun i => hq i z (h.2 i)⟩
end

/-! ## Transport the padded retained table in the *parent* path gauge -/
abbrev output (z : Base) := z.1.mask z.2

def raw (z : Base) (i : Flag) : Col := if (output z).live i.1 then read z.1 i else 0

theorem measurable_raw (i : Flag) : Measurable fun z => raw z i := by
  unfold raw; apply Measurable.ite _ ((measurable_read i).comp measurable_fst) measurable_const
  exact (((Code.continuous_live _).measurable.comp Code.measurable_mask).eq_const true).setOf

theorem raw_live {z : Base} {i : Flag} (hi : (output z).live i.1 = true) : raw z i = read z.1 i := ite_eq_left hi

def usedAt {z : Base} (i : Flag) (hi : (output z).live i.1 = true) : Used z :=
  ⟨_,⟨i.1,(Code.mask_live_iff.mp hi).2,(Code.mask_live_iff.mp hi).1⟩,i.2,rfl⟩

theorem raw_span (k : Subfield ℝ) (z : Base) : NameSpan k (raw z) = NameSpan k (usedCol z) := by
  apply le_antisymm <;> apply span_le.mpr
  · rintro _ ⟨i,rfl⟩; by_cases hi : (output z).live i.1 = true
    · exact raw_live hi ▸ subset_span ⟨usedAt i hi,rfl⟩
    · simp only [raw,ite_eq_right hi]; exact zero_mem _
  · rintro _ ⟨⟨i,p,a,rfl⟩,rfl⟩
    exact subset_span ⟨(p.val,a), raw_live (Code.mask_live_iff.mpr ⟨p.property.2,p.property.1⟩)⟩

/-- The ambient map used for one step is the shear times *one* real factor.
Every remaining rescaling belongs to the public field. The anchor is an
occurrence in the new lab; in an empty table any fallback works. -/
theorem parent_step {k : Subfield ℝ} {gap : ℝ} {z : Base} {r : ℕ}
    (V : Valid gap z.1) (hg : 0 < gap) (hc : ClosedIn k (edges (parent z.1)) z.1.vel)
    (g : Cell) (hr : Ranked k r (reroot g z)) :
    ∃ a : Flag,
      let p := parent z.1; let j := repOf (Code.shift g z.1) a
      ∀ i, ∃ c : kˣ, raw (reroot g z) i = (c : k) • transport (K := k) V hg g (z := p) j (raw z (Code.moveFlag g i)) := by
  classical
  let y := reroot g z
  let a := Classical.epsilon (fun i : Flag => (output y).live i.1 = true)
  refine ⟨a,fun i => ?_⟩
  by_cases hi : (output y).live i.1 = true
  · have ha : (output y).live a.1 = true := Classical.epsilon_spec (show ∃ j : Flag, (output y).live j.1 = true from ⟨i,hi⟩)
    have e := transport_column (z := parent z.1) V hg hc g (hr.component (usedAt a ha) (usedAt i hi))
    obtain ⟨c,he⟩ := e
    have li := (Code.mask_live_iff.mp hi).2
    have idx := old_label V.nameLaw g i.1 i.2 li
    change read y.1 i = (c : k) • transport (K := k) (z := parent z.1) V hg g (repOf y.1 a)
      (C (parent z.1) (old g z.1 (label (Code.shift g z.1) i.1 i.2))) at he
    rw [idx] at he
    exact ⟨c,by rw [raw_live hi,raw_live (z := z) (i := Code.moveFlag g i) hi]; exact he⟩
  · exact ⟨1,by simp [raw,show ¬ (output (reroot g z)).live i.1 = true from hi,
                     show ¬ (output z).live (Code.moveFlag g i).1 = true from hi]⟩

/-- Move all the public generators, including padding. The permutation of
occurrences is surjective although the two labs' least representatives differ. -/
theorem step_span {k : Subfield ℝ} {x y : Flag → Col} {g : Cell} {T : Col ≃ₗ[k] Col}
    (step : ∀ i, ∃ c : kˣ, y i = (c : k) • T (x (Code.moveFlag g i))) :
    (NameSpan k x).map T.toLinearMap = NameSpan k y := by
  choose c hc using step
  have onto : Surjective (Code.moveFlag g) := fun i => ⟨Code.moveFlag (-g) i,by simp [← Code.moveFlag_add]⟩
  rw [NameSpan, Submodule.map_span, ← Set.range_comp]
  change span k (Set.range (T ∘ x)) = span k (Set.range y)
  rw [show y = _ from funext hc,span_rescale]
  exact congrArg (span k) (onto.range_comp (T ∘ x)).symm

/-! ## What the chart reads on an active named drawing -/
section
variable {k : Subfield ℝ} {m : ℕ}

/-- Geometric data on the live flags used by the weld and the projection. -/
structure Geometry (x : Code) (F : Display k m) : Prop where
  sees (i : Flag) : x.live i.1 = true → ∃ t : ℝ, 0 < t ∧ F.camera (fun j => (F.q i j : ℝ)) = t • labCol x.vel x.off i
  named {i j : Flag} : x.same i j = true → F.q i = F.q j
  distinct {i j : Flag} : x.live i.1 = true → x.live j.1 = true → ∀ c : k, F.q i = c • F.q j → x.same i j = true
  pencil (p : Cell) : x.live p = true → ∀ a b d : Role, a ≠ b → a ≠ d → b ≠ d → ∃ l r : kˣ,
    F.q (p,a) = (l : k) • F.q (p,b) + (r : k) • F.q (p,d)

namespace Geometry
variable {x : Code} {F : Display k m} (H : Geometry x F)
include H

theorem nonzero {i : Flag} (hi : x.live i.1 = true) : F.q i ≠ 0 := by
  obtain ⟨t,ht,he⟩ := H.sees i hi; rw [F.camera_public] at he
  intro e; rw [e,map_zero] at he
  exact ht.ne (by simpa [labCol] using congrFun he 0)

theorem pair_independent {gap : ℝ} (valid : Valid gap x) {p : Cell} (hp : x.live p = true) {b d : Role} (ne : b ≠ d) :
    LinearIndependent k ![F.q (p,b),F.q (p,d)] :=
  (LinearIndependent.pair_iff' (H.nonzero (i := (p,b)) hp)).mpr fun c e =>
    ne (((valid.same_at_live p hp d b).mp (H.distinct hp hp c e.symm)).symm)

theorem span_pair {p : Cell} (hp : x.live p = true) (b d : Role) (ne : b ≠ d) :
    span k (Set.range fun a => F.q (p,a)) = span k (Set.range ![F.q (p,b),F.q (p,d)]) := by
  let S := span k (Set.range ![F.q (p,b),F.q (p,d)])
  have hb : F.q (p,b) ∈ S := subset_span ⟨0,rfl⟩
  have hd : F.q (p,d) ∈ S := subset_span ⟨1,rfl⟩
  apply le_antisymm (span_le.mpr (Set.range_subset_iff.mpr fun a => ?_))
    (span_mono (Set.range_subset_iff.mpr fun i => by fin_cases i <;> first | exact ⟨b,rfl⟩ | exact ⟨d,rfl⟩))
  change F.q (p,a) ∈ S
  by_cases eb : a = b; · rw [eb]; exact hb
  by_cases ed : a = d; · rw [ed]; exact hd
  obtain ⟨l,r,h⟩ := H.pencil p hp a b d eb ed ne
  rw [h]; exact S.add_mem (S.smul_mem _ hb) (S.smul_mem _ hd)
end Geometry

/-- Geometry from a presentation in the inherited gauge. In particular two
occurrences agree if and only if the parent names agree on these kept rows. -/
theorem geometry_of_parent {F : Display k m} {z : Base} {gap : ℝ} (V : Valid gap z.1) (hg : 0 < gap)
    (hc : ClosedIn k (edges (parent z.1)) z.1.vel) (H : F.Presents (raw z)) : Geometry (output z) F := by
  let N := retainedScale (z := z) V hg hc
  refine ⟨fun i hi => ?_,fun {i j} he => ?_,fun {i j} hi hj c he => ?_,fun p hp a b d ab ad bd => ?_⟩
  · let l := usedAt i hi
    have e := V.same_data (V.nameLaw.same_repOf (i := i) (Code.mask_live_iff.mp hi).2)
    refine ⟨N.u l,N.pos l,?_⟩
    rw [F.camera_public,H.read,raw_live hi]
    change _ • labCol z.1.vel z.1.off (repOf z.1 i) = _ • labCol z.1.vel z.1.off i
    simp only [labCol,e.2.2.1,e.2.2.2]; rfl
  · obtain ⟨hi,hj,_⟩ := (V.mask z.2).same_data he
    apply H.faithful; rw [H.read,H.read,raw_live hi,raw_live hj]
    rw [Code.mask_same_of_keep (Code.mask_live_iff.mp hi).1 (Code.mask_live_iff.mp hj).1] at he
    exact congrArg (C (parent z.1)) (V.nameLaw.repOf_eq_of_same he)
  · have eqn := congrArg F.synth he
    rw [map_smul,H.read,H.read,raw_live hi,raw_live hj] at eqn
    have e := used_eq_of_proportional V hg (usedAt i hi) (usedAt j hj) (c := (c : ℝ)) eqn
    rw [Code.mask_same_of_keep (Code.mask_live_iff.mp hi).1 (Code.mask_live_iff.mp hj).1]
    exact (V.nameLaw.same_iff_repOf_eq (Code.mask_live_iff.mp hi).2 (Code.mask_live_iff.mp hj).2).mpr (congrArg Subtype.val e)
  · let s : Site z := ⟨p,(Code.mask_live_iff.mp hp).2,(Code.mask_live_iff.mp hp).1⟩
    refine ⟨N.coeffUnit (Scale.rowEdge s ab ad bd),N.coeffUnit (Scale.rowEdge s ad ab bd.symm),H.faithful ?_⟩
    rw [map_add,map_smul,map_smul,H.read,H.read,H.read,raw_live (i := (p,a)) hp,raw_live (i := (p,b)) hp,raw_live (i := (p,d)) hp]
    exact N.row s a b d ab ad bd
end

section
open scoped MatrixGroups
variable {k : Subfield ℝ} {m : ℕ}

abbrev GLab (k : Subfield ℝ) (m : ℕ) := GL (Fin m) k

/-- Both public matrix and ordinary linear-equivalence interfaces. -/
def glEquiv : GLab k m ≃* (V k m ≃ₗ[k] V k m) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

theorem gl_apply (A : GLab k m) (v : V k m) : glEquiv A v = A • v := rfl

/-- Homogeneous equality, also convenient at padded zero slots. -/
def RayEq (v w : V k m) := ∃ c : kˣ, v = (c : k) • w

/-- A linear equivalence carrying the range of one chart onto the next
induces a single change of coordinates for all the rays. The ambient space
can be either the real columns viewed over k or a larger coordinate space. -/
theorem lift_rays {E : Type} [AddCommGroup E] [Module k E]
    {f h : V k m →ₗ[k] E} (hf : Injective f) (hh : Injective h) (T : E ≃ₗ[k] E)
    (ranges : f.range.map T.toLinearMap = h.range) {x y : Flag → V k m}
    (step : ∀ i, ∃ c : kˣ, h (y i) = (c : k) • T (f (x i))) :
    ∃ A : GLab k m, ∀ i, RayEq (y i) (A • x i) := by
  let l := LinearEquiv.ofInjective f hf
  let r := LinearEquiv.ofInjective h hh
  let mid := T.ofSubmodules _ _ ranges
  let A := glEquiv.symm (l.trans (mid.trans r.symm))
  have tr (v : V k m) : h (A • v) = T (f v) := by
    rw [← gl_apply,show glEquiv A = _ from glEquiv.apply_symm_apply _,LinearEquiv.trans_apply,LinearEquiv.trans_apply]
    exact LinearEquiv.ofInjective_symm_apply h _
  refine ⟨A,fun i => ?_⟩
  obtain ⟨c,he⟩ := step i
  exact ⟨c,hh (by rw [map_smul,tr,he])⟩

/-- The ray observations are measurable. Only pointwise existence of the
common matrix on almost every sample is needed in the two welds. -/
structure Law (k : Subfield ℝ) [Countable k] {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (gap : ℝ) (X : Ω → Code) (m : ℕ) : Type where
  view : Ω → Display k m
  measurable_q (i : Flag) : Measurable fun z => (view z).q i
  lift : Cell → Ω → GLab k m
  drawing : IsDrawing μ gap X
  geometry : ∀ᵐ z ∂μ, Geometry (X z) (view z)
  motion (g : Cell) : ∀ᵐ z ∂μ, ∀ i, RayEq ((view (g +ᵥ z)).q i) (lift g z • (view z).q (Code.moveFlag g i))

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω]

namespace Law
variable [Countable k] {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}

/-- Choose the change of coordinates once per shift and sample,
simultaneously for all flags. -/
theorem of_rays (F : Ω → Display k m) (D : IsDrawing μ gap X)
    (mq : ∀ i, Measurable fun z => (F z).q i) (geo : ∀ᵐ z ∂μ, Geometry (X z) (F z))
    (move : ∀ g : Cell, ∀ᵐ z ∂μ, ∃ A : GLab k m, ∀ i,
      RayEq ((F (g +ᵥ z)).q i) (A • (F z).q (Code.moveFlag g i))) :
    ∃ K : Law k μ gap X m, K.view = F := by
  let U (g : Cell) (z : Ω) (A : GLab k m) := ∀ i, RayEq ((F (g +ᵥ z)).q i) (A • (F z).q (Code.moveFlag g i))
  exact ⟨⟨F,mq,fun g z => Classical.epsilon (U g z),D,geo,
    fun g => (move g).mono fun _ h => Classical.epsilon_spec h⟩,rfl⟩
end Law
end

/-! ## One deterministic rank on the existing ergodic extension -/
section
variable {k : Subfield ℝ} [Countable k] {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {Z : Ω → Base} {r : ℕ}

structure ParentGood (k : Subfield ℝ) (r : ℕ) (gap : ℝ) (z : Base) : Prop where
  valid : Valid gap z.1
  closed : ClosedIn k (edges (parent z.1)) z.1.vel
  ranked : Ranked k r z

/-- This hypothesis is on the full `Code × Bits` factor. Equivariance of
only the masked code would not compare the path gauges of its parents. -/
def ParentFactor (Z : Ω → Base) (μ : Measure Ω) : Prop :=
  ∀ g : Cell, ∀ᵐ z ∂μ, Z (g +ᵥ z) = reroot g (Z z)

omit [IsProbabilityMeasure μ] in
theorem exists_basis_rank (erg : Bundle.ErgodicLaw μ) (hg : 0 < gap) (mZ : Measurable Z) (equiv : ParentFactor Z μ)
    (good : ∀ᵐ z ∂μ, ParentGood k r gap (Z z)) : ∃ m, ∀ᵐ z ∂μ, ∃ b : Fin m → Flag, BasisTest k (raw (Z z)) b := by
  let P (z : Ω) (d : ℕ) := ∃ b : Fin d → Flag, BasisTest k (raw (Z z)) b
  have mp d : Measurable fun z => P z d := .exists fun b => measurable_basisTest (fun i => (measurable_raw i).comp mZ) b
  obtain ⟨n,mn,hn⟩ := Bundle.countable_choice P mp
  have test (z : Ω) (h : ParentGood k r gap (Z z)) : P z (n z) := by
    apply hn; refine ⟨finrank k (NameSpan k (usedCol (Z z))), (basisTest_iff ..).mpr ?_⟩
    rw [raw_span]; exact ⟨h.ranked.finite,rfl⟩
  have inv (g : Cell) : n ∘ (g +ᵥ ·) =ᵐ[μ] n := by
    filter_upwards [good,(erg.preserving g).quasiMeasurePreserving.tendsto_ae good,equiv g] with z hx hy he
    change ParentGood k r gap (Z (g +ᵥ z)) at hy
    have rx := ((basisTest_iff ..).mp (test _ hx)).2
    have ry := ((basisTest_iff ..).mp (test _ hy)).2
    rw [he] at ry hy
    obtain ⟨a,step⟩ := parent_step hx.valid hg hx.closed g hy.ranked
    have eqn := step_span step
    change n (g +ᵥ z) = n z; rw [← rx,← ry,← eqn,LinearEquiv.finrank_map_eq]
  obtain ⟨m,hm⟩ := erg.ae_eq_const mn (inv _) (inv _)
  refine ⟨m,?_⟩
  filter_upwards [good,hm] with z h he
  change n z = m at he; rw [← he]; exact test _ h

/-- The same rank and ray transport work on the given extension. -/
theorem exists_law_of_ranked (D : IsDrawing μ gap (output ∘ Z)) (hg : 0 < gap)
    (mZ : Measurable Z) (equiv : ParentFactor Z μ) (good : ∀ᵐ z ∂μ, ParentGood k r gap (Z z)) :
    ∃ m, Nonempty (Law k μ gap (output ∘ Z) m) := by
  obtain ⟨m,rank⟩ := exists_basis_rank D.erg hg mZ equiv good
  obtain ⟨F,mq,hF⟩ := exists_display (k := k) m (fun i => (measurable_raw i).comp mZ)
  have pres := good.and (rank.mono hF)
  have geo := pres.mono fun z h => geometry_of_parent h.1.valid hg h.1.closed h.2
  suffices H : ∃ L : Law k μ gap (output ∘ Z) m, L.view = F from ⟨m,⟨H.choose⟩⟩
  apply Law.of_rays F D mq geo
  intro g
  filter_upwards [pres,(D.erg.preserving g).quasiMeasurePreserving.tendsto_ae pres,equiv g]
    with z ⟨h,p⟩ ⟨h',p'⟩ e
  change ParentGood k r gap (Z (g +ᵥ z)) at h'
  change (F (g +ᵥ z)).Presents (raw (Z (g +ᵥ z))) at p'
  rw [e] at h' p'
  obtain ⟨a,step⟩ := parent_step h.valid hg h.closed g h'.ranked
  apply lift_rays p.faithful p'.faithful (transport (z := parent (Z z).1) h.valid hg g (repOf (Code.shift g (Z z).1) a))
  · rw [p.range_eq,p'.range_eq]; exact step_span step
  · intro i; simp only [p.read,p'.read]; exact step i

abbrev parentBits (X : Ω → Code) (z : Ω × Keep.Bits) : Base := (X z.1,z.2)

/-- Apply the chart construction to the retained rows from thinning. -/
theorem postCritical_chart [StandardBorelSpace Ω] {X : Ω → Code} (D : IsDrawing μ gap X) (hg : 0 < gap)
    (periods : ∀ᵐ z ∂μ, ∀ V : Valid gap (X z), AlgebraicPeriods (X z) V hg) :
    ∃ ν : ProbabilityMeasure (Ω × Keep.Bits), ∃ m,
      Nonempty (Law k₀ (ν : Measure (Ω × Keep.Bits)) gap (output ∘ parentBits X) m) := by
  obtain ⟨r,ν,hπ,draw,h⟩ := postCritical_thinning D hg periods
  have eqn : ParentFactor (parentBits X) (ν : Measure (Ω × Keep.Bits)) := by
    intro g; filter_upwards [hπ.quasiMeasurePreserving.tendsto_ae (D.equivariant g)] with z he
    exact Prod.ext he rfl
  exact ⟨ν,exists_law_of_ranked (r := r) draw hg ((D.measurable.comp measurable_fst).prodMk measurable_snd)
    eqn (h.mono fun _ H => ⟨H.valid,closed_parent H.periods,H.ranked⟩)⟩
end

/-! ## Clients on actual representatives and actual marked pencils -/

variable {k : Subfield ℝ} {m : ℕ} {F : Display k m} {x : Code} {gap : ℝ}

namespace Geometry
variable (H : Geometry x F)

private def test (x : Code) (p : Cell) : Col →ₗ[ℝ] ℝ :=
  (x.pos p).2 • LinearMap.proj 0 - (x.pos p).1 • LinearMap.proj 1 - LinearMap.proj 2

private theorem test_lab (p : Cell) (i : Flag) : test x p (labCol x.vel x.off i) = x.residual p i := by
  change (x.pos p).2 * 1 - (x.pos p).1 * x.vel i - x.off i = _
  rw [mul_one,mul_comm (x.pos p).1]; rfl

include H in
/-- Containment in a marked pencil is equivalent to being one of its four
witness *names*, not necessarily to a literal equality of flag indices. -/
theorem mem_pencil_iff (valid : Valid gap x) {p : Cell} (hp : x.live p = true) {i : Flag} (hi : x.live i.1 = true) :
    F.q i ∈ span k (Set.range fun a : Role => F.q (p,a)) ↔ ∃ a : Role, x.same (p,a) i = true := by
  let f := ((test x p).restrictScalars k).comp F.synth
  have eval {j : Flag} (hj : x.live j.1 = true) : ∃ t > (0 : ℝ), f (F.q j) = t*x.residual p j := by
    obtain ⟨t,ht,h⟩ := H.sees j hj; rw [F.camera_public] at h
    refine ⟨t,ht,?_⟩; change test x p (F.synth (F.q j)) = _; rw [h,map_smul,test_lab,smul_eq_mul]
  constructor
  · intro hm
    have le : span k (Set.range fun a : Role => F.q (p,a)) ≤ LinearMap.ker f := by
      apply span_le.mpr; rintro _ ⟨a,rfl⟩
      obtain ⟨_,_,e⟩ := eval (j := (p,a)) hp; exact (LinearMap.mem_ker.mpr (e.trans (by rw [show x.residual p (p,a) = 0 from x.residual_self (p,a),mul_zero])))
    obtain ⟨t,ht,e⟩ := eval hi
    have h0 := (mul_eq_zero.mp (e.symm.trans (LinearMap.mem_ker.mp (le hm)))).resolve_left ht.ne'
    exact valid.exists_same_of_residual_lt p i hp hi (by simp [h0])
  · rintro ⟨a,ha⟩; rw [← H.named ha]; exact subset_span ⟨a,rfl⟩
end Geometry
end E101.Camera
