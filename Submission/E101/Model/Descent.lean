/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Field.Periods
public import Submission.E101.Model.Normalize
public import Submission.E101.Model.Refit

@[expose] public noncomputable section

/-! # Signed comparison cycles of a whole-row mask

A first representative of a retained name is a live flag of the parent, but
need not be its *first* flag there. Conversely the parent representative may
be a dead flag of the mask. Transport by equality bits in the two labs.
-/
namespace E101.Model.DescentPeriod
open Process Stationary Gauge Critical Motion Matrix
variable {P : Code} {gap : ℝ} (VP : Valid gap P) (bits : Keep.Bits)

/-- Reselect the parent name of a genuine output name. Injectivity uses both
keep bits (known on these flags), not identity of geometric coordinates. -/
def parentRep : Rep (P.mask bits) ↪ Rep P where
  toFun l := CodeLab.name VP l (Code.mask_live_iff.mp l.property.1).2
  inj' l k h := by
    obtain ⟨bl,hl⟩ := Code.mask_live_iff.mp l.property.1
    obtain ⟨bk,hk⟩ := Code.mask_live_iff.mp k.property.1
    apply ((VP.mask bits).nameLaw.same_iff_rep_eq l k).mp
    rw [Code.mask_same_of_keep bl bk]
    exact (VP.nameLaw.same_iff_repOf_eq hl hk).mpr (congrArg Subtype.val h)

@[simp] theorem vel_parentRep (l : Rep (P.mask bits)) : P.vel (parentRep VP bits l) = (P.mask bits).vel l :=
  CodeLab.vel_name VP l (Code.mask_live_iff.mp l.property.1).2

/-- Naming a retained live flag commutes with lifting the name. -/
theorem parentRep_name (V : Valid gap (P.mask bits)) (i : Flag) (hi : (P.mask bits).live i.1 = true) :
    parentRep VP bits (CodeLab.name V i hi) = CodeLab.name VP i (Code.mask_live_iff.mp hi).2 := by
  have e := V.nameLaw.same_repOf hi
  apply Subtype.ext
  exact (VP.nameLaw.repOf_eq_of_same (Bool.and_eq_true_iff.mp e).2).symm

/-- The retained rows are selected by the *live field* of the output. -/
def liveRows (P x : Code) : Set (CodeLab.Live P) := {p | x.live p.val = true}

/-- Map visits and third witnesses, leaving the cyclic order unchanged. -/
def parentCycle {n : ℕ} (c : ComparisonCycle (Rep (P.mask bits)) n) : ComparisonCycle (Rep P) n :=
  ⟨fun e => parentRep VP bits (c.wire e), fun e => parentRep VP bits (c.third e)⟩

/-- The same cell, roles and third witness realize each lifted edge, including
its closing edge. Nothing is asserted about cycles lost under the mask. -/
theorem parentCycle_on (V : Valid gap (P.mask bits)) (hg : 0 < gap) {n : ℕ}
    {c : ComparisonCycle (Rep (P.mask bits)) n} (hc : (CodeLab.drawing V hg).CycleOn c) :
    ((CodeLab.drawing VP hg).restrict (liveRows P (P.mask bits))).CycleOn (parentCycle VP bits c) := by
  intro e
  obtain ⟨p,i,j,k,hij,hik,hjk,hi,hj,hk⟩ := hc e
  let q : CodeLab.Live P := ⟨p.val,(Code.mask_live_iff.mp p.property).2⟩
  have wire (a : Role) : (CodeLab.drawing VP hg).wire q a = parentRep VP bits ((CodeLab.drawing V hg).wire p a) :=
    (parentRep_name VP bits V (p.val,a) p.property).symm
  exact ⟨⟨q,p.property⟩,i,j,k,hij,hik,hjk,(wire i).trans (congrArg (parentRep VP bits) hi),
    (wire j).trans (congrArg (parentRep VP bits) hj),(wire k).trans (congrArg (parentRep VP bits) hk)⟩

theorem parentCycle_period {n : ℕ} (c : ComparisonCycle (Rep (P.mask bits)) n) :
    (parentCycle VP bits c).period (fun l => P.vel l) = c.period (fun l => (P.mask bits).vel l) := by
  simp only [ComparisonCycle.period,ComparisonCycle.gain,ComparisonCycle.target,parentCycle,vel_parentRep]

include VP in
/-- Pathwise flag-profile client: one polynomial per **full parent** motion
represents all its readings on the live output. Name features are only known
at output flags, not at arbitrary first representatives of `P`. -/
theorem algebraicPeriods_of_flagProfiles {x : Code} (mask : x = P.mask bits) (V : Valid gap x) (hg : 0 < gap)
    {b : ℕ} (f : Flag → Gauge.Vec b) (named : ∀ i j, x.same i j = true → f i = f j)
    (aff : ∀ p, x.live p = true → ∃ A B, ∀ a : Role, f (p,a) = B - x.vel (p,a) • A)
    (model : ∀ w ∈ full (flagRows P), ∃ Q : QPoly b,
      (∀ i : Flag, x.live i.1 = true → Q.symbol (x.vel i) (f i) = 0) ∧
      ∀ i : Flag, x.live i.1 = true → ∀ t : ℝ, w (i,0) + t*w (i,1) = f i ⬝ᵥ Q.eval (t,x.off i + x.vel i*t)) :
    Periods.AlgebraicPeriods x V hg := by
  subst x
  let F := Function.extend (parentRep VP bits) (fun l : Rep (P.mask bits) => f l) (fun _ => 0)
  have feature (i : Flag) (hl : (P.mask bits).live i.1 = true) :
      F (CodeLab.name VP i (Code.mask_live_iff.mp hl).2) = f i := by
    rw [← parentRep_name VP bits V i hl]
    exact ((parentRep VP bits).injective.extend_apply _ _ _).trans (named i _ (V.nameLaw.same_repOf hl)).symm
  intro n c hc
  rw [← parentCycle_period VP bits c]
  apply CodeLab.isAlgebraic_period VP hg (liveRows P (P.mask bits)) F ?_ ?_ (parentCycle_on VP bits V hg hc)
  · rintro ⟨⟨p,hp⟩,hl⟩
    obtain ⟨A,B,h⟩ := aff p hl
    refine ⟨A,B,fun a => ?_⟩
    change F (CodeLab.name VP (p,a) hp) = B - P.vel (CodeLab.name VP (p,a) hp) • A
    rw [feature (p,a) hl,CodeLab.vel_name]; exact h a
  · intro w hw
    obtain ⟨Q,hs,hr⟩ := model w hw
    refine ⟨Q,?_,?_⟩
    · rintro ⟨⟨p,hp⟩,hl⟩ a
      change Q.symbol (P.vel (CodeLab.name VP (p,a) hp)) (F (CodeLab.name VP (p,a) hp)) = 0
      rw [feature (p,a) hl,CodeLab.vel_name]; exact hs (p,a) hl
    · intro p hp a t
      rw [feature (p.val,a) hp]; exact hr (p.val,a) hp t
end E101.Model.DescentPeriod

/-! ## Zero-deficit period endpoint on the actual retained drawing -/
namespace E101.Model.GaugeSetup
open Process Stationary MeasureTheory E101.Bundle E101.Gauge Motion
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X P : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] {b r : ℕ}
  {D : IsDrawing μ gap X} {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b} (S : GaugeSetup D M φ)

/-- Frame-free endpoint for the actual restriction space. The bits need not
imply liveness in `P`. Neither the mask, the polynomial for a parent motion,
nor the validity proof `V` is chosen measurably. Symbol, all-time reading and
row tests are simultaneous. -/
theorem algebraicPeriods_of_parentSpace_le (hg : 0 < gap) (vp : ∀ᵐ z ∂μ, Valid gap (P z))
    (mask : ∀ᵐ z ∂μ, ∃ bits : Keep.Bits, X z = (P z).mask bits)
    (incl : ∀ᵐ z ∂μ, parentSpace (P z) (X z) ≤ S.gens.space z) :
    ∀ᵐ z ∂μ, ∀ V : Valid gap (X z), Periods.AlgebraicPeriods (X z) V hg := by
  filter_upwards [vp,mask,incl,S.ae_symbols,S.ae_reads,S.ae_affineFlags,M.named]
    with z hP hmask hG sym read rows names V
  obtain ⟨bits,hx⟩ := hmask
  refine DescentPeriod.algebraicPeriods_of_flagProfiles hP bits hx V hg (paddedFeature M φ z) ?_ rows ?_
  · rintro ⟨p,i⟩ ⟨q,j⟩ he
    obtain rfl : i = j := V.role_of_same hg he
    obtain ⟨hp,hq,_,_⟩ := V.same_data he
    simp only [paddedFeature,hp,hq,ite_true,names p q i he]
  · intro w hw
    let u := retain (liveSlots (X z)) w
    have hu : u ∈ parentSpace (P z) (X z) := ⟨w,hw,rfl⟩
    have mem : u ∈ S.gens.space z := hG hu
    rw [S.gens_space] at mem
    obtain ⟨Q,hQ⟩ := mem
    refine ⟨Q.val,fun i _ => sym Q i,fun i hi t => ?_⟩
    have slot (d : Fin 2) : S.subst z Q (i,d) = w (i,d) := by
      simpa only [u,retain_apply,liveSlots,hi,ite_true] using congrFun hQ (i,d)
    simpa only [slot] using read Q i t

/-- The framed endpoint. The parent need only be valid a.e.; if it is itself
an `IsDrawing`, pass `parent.valid`. The frame is for `P` read on `X.live`,
whereas the mark law and gauge setup are on `X`. -/
theorem algebraicPeriods_of_framesParent (hg : 0 < gap) (vp : ∀ᵐ z ∂μ, Valid gap (P z))
    (bits : Ω → Keep.Bits) (mask : ∀ᵐ z ∂μ, X z = (P z).mask (bits z))
    (U : ProfileFrame Ω r) (frame : U.FramesParent μ P X)
    (incl : ∀ᵐ z ∂μ, LinearMap.range (U.synth z) ≤ S.gens.space z) :
    ∀ᵐ z ∂μ, ∀ V : Valid gap (X z), Periods.AlgebraicPeriods (X z) V hg :=
  S.algebraicPeriods_of_parentSpace_le hg vp (mask.mono fun z h => ⟨bits z,h⟩)
    ((frame.and incl).mono fun _ ⟨hf,hgauge⟩ => hf.2.ge.trans hgauge)
end E101.Model.GaugeSetup

/-! ## Finite descent for a fixed parent and changing measured readings -/
namespace E101.Model.Descent
open Process MeasureTheory Stationary E101.Bundle Function
section
/-- Composing successive masks leaves *all* tests involving a retained pair unchanged. -/
theorem mask_mask (x : Code) (b c : Keep.Bits) :
    (x.mask b).mask c = x.mask (fun p => c p && b p) := by
  apply Prod.ext
  · funext p; simp only [Code.mask,Code.live,Bool.and_assoc]
  · funext i; simp only [Code.mask,Code.same,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]

/-- State of the descent. The full parent is `P`; only `X` is used for
row sampling. The frame tracks the true image of restrictions, not the
space of solutions when forgetting parent equations. -/
structure State (gap : ℝ) where
  Base : Type
  [ms : MeasurableSpace Base]
  [std : StandardBorelSpace Base]
  [action : AddAction Cell Base]
  [mact : MeasurableConstVAdd Cell Base]
  prob : ProbabilityMeasure Base
  P : Base → Code
  X : Base → Code
  valid : ∀ᵐ z ∂(prob : Measure Base), Valid gap (P z)
  D : IsDrawing (prob : Measure Base) gap X
  bits : Base → Keep.Bits
  mask : ∀ᵐ z ∂(prob : Measure Base), X z = (P z).mask (bits z)
  r : ℕ
  U : ProfileFrame Base r
  frame : U.FramesParent (prob : Measure Base) P X
  A : Role → Type
  [amt : ∀ i, MeasurableSpace (A i)]
  [atop : ∀ i, TopologicalSpace (A i)]
  [apolish : ∀ i, PolishSpace (A i)]
  [aborel : ∀ i, BorelSpace (A i)]
  M : StaticMarks (prob : Measure Base) X A
  b : ℕ
  φ : ∀ i, A i → Coeff b
  S : GaugeSetup D M φ
  carriers : PureCarriers S.law

attribute [instance] State.ms State.std State.action State.mact State.amt State.atop State.apolish State.aborel
variable {gap : ℝ}
namespace State
variable (s : State gap)
abbrev law := (s.prob : Measure s.Base)
abbrev space (z : s.Base) := LinearMap.range (s.U.synth z)
abbrev loss (z : s.Base) := deficit (s.space z) (s.S.gens.space z)
def Bounded (n : ℕ) := ∀ᵐ z ∂s.law, s.loss z ≤ n

theorem bounded : s.Bounded s.r := .of_forall fun z => (deficit_le ..).trans <|
  (LinearMap.finrank_range_le (s.U.synth z)).trans_eq (Module.finrank_fin_fun ℝ)

theorem physical (hg : 0 < gap) : s.U.Physical s.law s.X :=
  s.U.physical_of_framesParent s.D hg s.frame s.bits s.mask
end State

/-- Establish the initial state from the bounded-rank crop of the active drawing. -/
theorem exists_state {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω]
    [MeasurableConstVAdd Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Ω → Code}
    (D : IsDrawing μ gap P) (hg : 0 < gap) : Nonempty (State gap) := by
  obtain ⟨ν,_,parent,thin,r,_,U,frame,_⟩ := exists_framed_extension D hg
  let X (z : Ω × Keep.Bits) := (P z.1).mask z.2
  let m := (ν : Measure (Ω × Keep.Bits))
  change IsDrawing m gap X at thin
  obtain ⟨J,port,H,⟨pure⟩,_,_⟩ := exists_initial_carriers thin hg
  have equiv (g : Cell) : ∀ᵐ z ∂m, J.bits (X (g +ᵥ z)) = Keep.shift g (J.bits (X z)) :=
    (thin.equivariant g).mono fun z h => by rw [h,J.bits_shift]
  obtain ⟨_,_,U₁,f₁⟩ := U.exists_mask_parent thin.erg frame (J.bits ∘ X) (J.measurable_bits.comp thin.measurable) equiv
  obtain ⟨_,_,U₂,f₂⟩ := U₁.exists_mask_parent port.erg f₁ H.bits H.meas H.equivariant
  let M := initialMarks J port
  let S := H.setup M (fun _ => Prod.snd) (fun _ => measurable_snd) (affine_initialMarks J port)
  exact ⟨{ Base := Ω × Keep.Bits, prob := ν, P := P ∘ Prod.fst, valid := parent.valid,
           X := H.Y, D := H.drawing, bits := fun z p => H.bits z p && (J.bits (X z) p && z.2 p),
           mask := .of_forall fun z => (congrArg (·.mask (H.bits z)) (mask_mask (P z.1) z.2 (J.bits (X z)))).trans (mask_mask ..),
           r := _, U := U₂, frame := f₂, A := fun i => J.Carrier i × Coeff 2,
           M := H.marks M, b := _, φ := _, S := S, carriers := pure }⟩
end

/-! ## One strict decrease on an ergodic extension -/
section
open Radial Normalize
variable {gap : ℝ} (s : State gap) {n : ℕ}

/-- Strictly lower the integer bound or represent all measured restrictions
of full-parent motions by symbol polynomials. -/
theorem step (hg : 0 < gap) (hn : s.Bounded n) :
    (∀ᵐ z ∂s.law, s.space z ≤ s.S.gens.space z) ∨
      ∃ k < n, ∃ t : State gap, t.Bounded k := by
  classical
  obtain ⟨d,_,F,fr,phys,⟨chart⟩⟩ := s.S.prepare hg s.U (s.physical hg)
  rcases chart.outside_or_gauge phys s.carriers with ⟨η,out⟩ | equal
  swap
  · left; filter_upwards [fr,equal] with z hz he; rw [hz.2] at he; exact le_sup_left.trans_eq he
  right
  let _ := directionAction F
  let _ := F.directionCocycle.measurable_action
  let c (z : s.Base × Directions d) := z.2.val
  obtain ⟨L,ν,N,hπ,outside⟩ := out.exists_normalized hg phys (fr.mono fun _ h => h.1)
  let _ := L.action
  let _ := L.radial.measurable_action
  let Λ := (s.Base × Directions d) × Fiber ℝ
  let π (z : Λ) := z.1.1
  let m := (ν : Measure Λ)
  have comm (g : Cell) (z : Λ) : π (g +ᵥ z) = g +ᵥ π z := rfl
  let marks := N.appendMarks (pullMarks s.M out.base (fun _ _ => rfl))
  let w := profile (directionFrame F) c
  have inside : ∀ᵐ z ∂m, w z ∈ s.space (π z) ⊔ s.S.gens.space (π z) := by
    filter_upwards [hπ.quasiMeasurePreserving.ae fr] with z hz
    exact hz.2.le ((F.synth (π z)).mem_range_self _)
  have draw : IsDrawing m gap (s.X ∘ π) := N.drawing
  obtain ⟨aff,H,⟨pure⟩,_,inc⟩ := exists_augmented_carriers s.S (π := π) hπ.quasiMeasurePreserving draw marks w
    (.of_forall fun _ _ _ _ => rfl) (N.compatible.mono fun _ h => h 0)
    (N.parallel.mono fun _ h p i _ => ⟨rfl,h (p,i)⟩)
  let T := H.setup marks (appendFeature s.φ) (measurable_appendFeature s.φ s.S.meas) aff
  let U := pullFrame s.U π hπ.measurable comm
  have frame : U.FramesParent m (s.P ∘ π) (s.X ∘ π) := hπ.quasiMeasurePreserving.ae s.frame
  obtain ⟨r,_,U',frame'⟩ := U.exists_mask_parent draw.erg frame H.bits H.meas H.equivariant
  let t : State gap := {
    Base := Λ, prob := ν, P := s.P ∘ π, X := H.Y, valid := hπ.quasiMeasurePreserving.ae s.valid,
    D := H.drawing, bits := fun z p => H.bits z p && s.bits (π z) p,
    mask := (hπ.quasiMeasurePreserving.ae s.mask).mono fun z eqn =>
      (congrArg (·.mask (H.bits z)) eqn).trans (mask_mask ..),
    r := r, U := U', frame := frame', A := fun i => s.A i × ℝ, M := H.marks marks, b := _, φ := _, S := T, carriers := pure }
  have lt : ∀ᵐ z ∂m, t.loss z < n := by
    filter_upwards [inc,frame',inside,outside,hπ.quasiMeasurePreserving.ae s.frame,hπ.quasiMeasurePreserving.ae hn]
      with z hi hz hmem hnew he bound
    have : FiniteDimensional ℝ (s.S.gens.space (π z)) := by rw [s.S.gens_space]; infer_instance
    have sub := deficit_lt_after_adjoin_cut (s.space (π z)) (s.S.gens.space (π z)) hmem hnew (H.bits z) (T.gens.space z) hi
    have eqn : t.space z = (s.space (π z)).map (cut (H.bits z)) :=
      hz.2.trans ((parentSpace_mask ..).trans (congrArg (·.map (cut (H.bits z))) he.2.symm))
    change deficit (t.space z) (T.gens.space z) < n
    rw [eqn]; exact sub.trans_le bound
  obtain ⟨z,hz⟩ := lt.exists
  exact ⟨n-1,by omega,t,lt.mono fun _ h => by omega⟩
end

/-! ## The algebraic-period handoff from a dense failure -/

/-- At finite deficit, the gauge captures all restrictions on some active drawing. -/
theorem exists_periodic_state {gap : ℝ} (hg : 0 < gap) (n : ℕ) (s : State gap) (hn : s.Bounded n) :
    ∃ t : State gap, ∀ᵐ z ∂t.law, ∀ V : Valid gap (t.X z), Periods.AlgebraicPeriods (t.X z) V hg := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    obtain rep | ⟨k,lt,t,ht⟩ := step s hg hn
    · exact ⟨s,s.S.algebraicPeriods_of_framesParent hg s.valid s.bits s.mask s.U s.frame rep⟩
    · exact ih k lt t ht

/-- No thinning at this output forgets the joint capped finite redraws. -/
theorem periods_of_denseFailure (bad : DenseFailure) : ∃ gap : ℝ, ∃ hg : 0 < gap,
    ∃ t : State gap, ∀ᵐ z ∂t.law, ∀ V : Valid gap (t.X z), Periods.AlgebraicPeriods (t.X z) V hg := by
  obtain ⟨gap,hg,ν,D⟩ := exists_drawing_of_denseFailure bad
  obtain ⟨s⟩ := exists_state D hg
  exact ⟨gap,hg,exists_periodic_state hg s.r s s.bounded⟩
end E101.Model.Descent
