/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Additive.Packet
public import Submission.E101.Bridge.Local

@[expose] public noncomputable section

/-! # From a fixed rational crop word to actual normalized lab columns

The inverse seed lift transports an equation to the old public chart. The
*given* camera then reads all three lab coordinates. No injective real
camera or section, and no agreement on unmarked crossings, is required. -/
namespace E101.Bridge.Run
open Local Camera Process Weld Weld.Arithmetic Finset Matrix
open scoped Classical

/-- Distinct actual wire names, not a sum of list lengths. -/
def names (x : Code) (U : Finset Cell) := U.biUnion fun p => univ.image fun j : Role => repOf x (p,j)

/-- Normalize once per canonical *name*, including the intercept coordinate. -/
def physical (x : Code) (scale : Flag → ℝˣ) (p : Cell) (j : Role) : Periods.Col :=
  let i := repOf x (p,j)
  (scale i : ℝ) • Periods.labCol x.vel x.off i

abbrev Word (K : Type*) := Fin 2 → Fin 2 → K

def TwoLaws (x : Code) (U : Finset Cell) (word : Word ℝ) := ∃ scale : Flag → ℝˣ, ∀ p ∈ U, ∀ j,
  physical x scale p (outRole j) = word j 0 • physical x scale p 0 + word j 1 • physical x scale p 1

/-- The terminal input is on physical sites of the actual code, not on an
abstract table isomorphic only as a collection of four-pencil ratios. -/
structure Crop (x : Code) (δ B : ℝ) (n : ℕ) (word : Word ℝ) where
  sites : Finset Cell
  live : ∀ p ∈ sites, x.live p = true
  box : ∀ p ∈ sites, |(x.pos p).1| ≤ n ∧ |(x.pos p).2| ≤ n
  count : δ*(n:ℝ)^2 ≤ sites.card
  width : ((names x sites).card:ℝ) ≤ B*n
  laws : TwoLaws x sites word

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} {m : ℕ} {k : Subfield ℝ} [Countable k] {L : Law k μ gap X m}
  {A a B ε β : ℝ} {s : ℕ} {z : Ω} {d : Data L A a B ε β s} {P : Patch Flag Cell} {H : Finset Weld.Tile}

/-- Read the rational `Fixed` equations on the lab, using its own original
positions, slopes and intercepts. One representative scale works for both
outputs even when wires recur in many retained rows. -/
theorem restore_lab [NeZero m] (F : Descent d.cat) (hz : d.At z) (C : Complete (X z) gap A s H P)
    {w : Weld.Tile} {U : Finset Cell} (live : ∀ p ∈ U, (X z).live p = true)
    (Q : CropTable (F.atlas (hz.atlas C)) w U) {core : Finset U} {menu : Finset F.K}
    (V : Fixed Q.table core menu) : TwoLaws (X z) (V.kept.image Subtype.val) (fun j l => ((F.K.val (V.word j l) : k):ℝ)) := by
  obtain ⟨scale,add⟩ := Q.restore V
  let T := glEquiv (L.lift (corner s w) z)
  let measure := (L.view z).synth.comp T.symm.toLinearMap
  have evaluates (i : Flag) : measure ((F.atlas (hz.atlas C)).read w i) = (L.view z).synth ((L.view z).q i) := by
    change (L.view z).synth (T.symm ((hz.atlas C).read w i)) = _
    rw [hz.atlas_read]; exact congrArg _ (T.symm_apply_apply _)
  let seen (i : Flag) (c : ℝˣ) := (L.view z).synth ((L.view z).q i) = (c:ℝ) • Periods.labCol (X z).vel (X z).off i
  let factor (i : Flag) := if h : ∃ c, seen i c then h.choose else 1
  have correct {i : Flag} (hi : (X z).live i.1 = true) : seen i (factor i) := by
    obtain ⟨t,ht,eqn⟩ := hz.geom.sees i hi
    have ex : ∃ c, seen i c := ⟨Units.mk0 t ht.ne',eqn⟩
    simpa only [factor,dite_eq_left ex] using ex.choose_spec
  let unit (i : Flag) := Units.map k.subtype.toMonoidHom (scale i) * factor i
  refine ⟨unit,?_⟩; intro p hp j; obtain ⟨p,kept,rfl⟩ := mem_image.mp hp
  have read (b : Role) : measure ((scale (P.slot p b) : k) • (F.atlas (hz.atlas C)).read w (P.slot p b)) =
      physical (X z) unit p b := by
    have hl := (hz.valid.same_data (hz.valid.nameLaw.same_repOf (i := (p,b)) (live p p.property))).2.1
    rw [map_smul,evaluates,C.slot]
    rw [show (L.view z).synth _ = _ from correct hl,Subfield.smul_def,smul_smul]; rfl
  have eqn := congrArg measure (add p kept j)
  rw [map_add,measure.map_smul (F.K.val.toRingHom (V.word j 0)),measure.map_smul (F.K.val.toRingHom (V.word j 1)),read,read,read] at eqn
  exact eqn
end E101.Bridge.Run

/-! ## Physical columns and caps at a simultaneous metric lift -/
namespace E101.Bridge.Run.Lab
open Periods Terminal.Packet Terminal Finset Matrix Submodule Module
open scoped Classical

abbrev vec (a : ℝˣ) (v h : ℝ) : Col := (a:ℝ) • ![1,v,h]

theorem nz (a : ℝˣ) (v h : ℝ) : vec a v h ≠ 0 := fun eqn => a.ne_zero (by simpa [vec] using congrFun eqn 0)

/-- Comparing all three coordinates; the first coordinate recovers the
scalar and the remaining two recover the complete geometric name. -/
theorem data_of_scaled {a b : ℝˣ} {v h v' h' c : ℝ} (eqn : c • vec a v h = vec b v' h') : v = v' ∧ h = h' := by
  have zero : c*(a:ℝ) = (b:ℝ) := by simpa [vec] using congrFun eqn 0
  have aux {x y : ℝ} (e : c*((a:ℝ)*x) = (b:ℝ)*y) : x = y := by rw [← mul_assoc,zero] at e; exact mul_left_cancel₀ b.ne_zero e
  exact ⟨aux (congrFun eqn 1),aux (congrFun eqn 2)⟩

theorem independent {a b : ℝˣ} {v v' h h' : ℝ} (ne : v ≠ v') : LinearIndependent ℝ ![vec a v h,vec b v' h'] :=
  (LinearIndependent.pair_iff' (nz a v h)).mpr fun _ eqn => ne (data_of_scaled eqn).1

def test (p : ℝ × ℝ) : Col →ₗ[ℝ] ℝ := p.2 • LinearMap.proj 0 - p.1 • LinearMap.proj 1 - LinearMap.proj 2

theorem mem_ker {p : ℝ × ℝ} {s : ℝˣ} {v h : ℝ} : vec s v h ∈ (test p).ker ↔ v*p.1+h = p.2 := by
  change p.2*((s:ℝ)*1)-p.1*((s:ℝ)*v)-(s:ℝ)*h=0 ↔ _
  rw [show p.2*((s:ℝ)*1)-p.1*((s:ℝ)*v)-(s:ℝ)*h = (s:ℝ)*(p.2-(v*p.1+h)) by ring,
      mul_eq_zero,or_iff_right s.ne_zero,sub_eq_zero,eq_comm]

private theorem test_ne (p : ℝ × ℝ) : test p ≠ 0 := by
  intro e; have h := LinearMap.congr_fun e ![0,0,1]; change p.2*0-p.1*0-1 = 0 at h; linarith

theorem plane_le {x y : Col} {p : ℝ × ℝ} (hx : x ∈ (test p).ker) (hy : y ∈ (test p).ker) : plane x y ≤ (test p).ker := by
  apply span_le.mpr; rintro _ ⟨i,rfl⟩; fin_cases i <;> assumption

theorem onLine {a b c : Col} {p : ℝ × ℝ} (h₀ : a ∈ (test p).ker) (h₁ : b ∈ (test p).ker) (h₂ : c ∈ (test p).ker) : OnLine a b c := by
  intro ind
  have full := ind.span_eq_top_of_card_eq_finrank' (by simp)
  have le : span ℝ (Set.range ![a,b,c]) ≤ (test p).ker := by apply span_le.mpr; rintro _ ⟨i,rfl⟩; fin_cases i <;> assumption
  exact test_ne _ (LinearMap.ker_eq_top.mp (top_unique (full ▸ le)))

/-- Every bank in the actual finite lift inherits the true cap of its
FourDiagram. Rescaling is independent on different names. -/
theorem bank_cap {W R N : Type*} [Fintype W] [Fintype N] (D : FourDiagram W R) (key : N → W)
    (inj : Function.Injective key) (s : N → ℝˣ) : BankCap (fun i => vec (s i) (D.vel (key i)) (D.off (key i))) := by
  let Y i := vec (s i) (D.vel (key i)) (D.off (key i))
  refine ⟨fun i => nz (s i) _ _,fun {i j} ⟨_,_,eqn⟩ => inj (D.vel_inj (data_of_scaled eqn).1),?_⟩
  intro x y; let S := univ.filter fun i => Y i ∈ plane x y
  change S.card ≤ ambientCap; by_cases tiny : S.card ≤ 1
  · exact tiny.trans ((by decide : 1 ≤ 4).trans ambientCap_four)
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (Nat.lt_of_not_ge tiny)
  have vi := D.vel_inj.ne (inj.ne ne)
  let u := key i; let v := key j
  let t := (D.off v-D.off u)/(D.vel u-D.vel v); let p := (t,D.vel u*t+D.off u)
  have ker₀ : Y i ∈ (test p).ker := mem_ker.mpr rfl
  have ker₁ : Y j ∈ (test p).ker := by
    apply mem_ker.mpr; change D.vel v*t+D.off v = D.vel u*t+D.off u
    have e : t*(D.vel u-D.vel v) = D.off v-D.off u := div_mul_cancel₀ _ (sub_ne_zero.mpr vi)
    linarith
  have ind : LinearIndependent ℝ ![Y i,Y j] := independent vi
  have sub : plane (Y i) (Y j) ≤ plane x y := by
    apply span_le.mpr; rintro _ ⟨l,rfl⟩; fin_cases l
    · exact (mem_filter.mp hi).2
    · exact (mem_filter.mp hj).2
  have eqn : plane (Y i) (Y j) = plane x y := by
    apply eq_of_le_of_finrank_le sub; change finrank ℝ (plane x y) ≤ finrank ℝ (span ℝ (Set.range ![Y i,Y j]))
    rw [finrank_span_eq_card ind]; exact finrank_range_le_card ![x,y]
  apply le_trans _ (D.cap p.1 p.2); apply card_le_card_of_injOn key _ inj.injOn
  intro n hn; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
  apply (mem_ker (s := s n)).mp; apply plane_le ker₀ ker₁
  rw [eqn]; exact (mem_filter.mp hn).2
end E101.Bridge.Run.Lab

/-! ## Retained cell and name identities at the terminal interface -/
namespace E101.Bridge.Run.Banks
open Process Finset
open scoped Classical
variable {x : Code} {U : Finset Cell} {gap : ℝ}

abbrev N (x : Code) (U : Finset Cell) := ↥(names x U)

def slot (x : Code) {U : Finset Cell} (p : U) (j : Process.Role) : N x U :=
  ⟨repOf x (p,j),mem_biUnion.mpr ⟨_,p.property,mem_image_of_mem _ (mem_univ j)⟩⟩

theorem used (i : N x U) : ∃ p : U, ∃ j, slot x p j = i := by
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp i.property; obtain ⟨j,_,eqn⟩ := mem_image.mp h
  exact ⟨⟨p,hp⟩,j,Subtype.ext eqn⟩

def readAt (i : N x U) := (used i).choose
def readRole (i : N x U) := (used i).choose_spec.choose

theorem read_eq (i : N x U) : slot x (readAt i) (readRole i) = i := (used i).choose_spec.choose_spec

/-- Translate the calibrated word into `A+B=C`, `A+ratio•B=D`, using the
same two inputs. Only this extra *constant per bank* normalization is done. -/
def gain (w : Word ℝˣ) : Terminal.Pivot.Role → ℝˣ
  | .A => w 0 0 | .B => w 0 1 | .C => 1 | .D => w 0 0 / w 1 0

def ratio (w : Word ℝˣ) : ℝˣ := w 0 0 / w 1 0 * w 1 1 / w 0 1

def factor (w : Word ℝˣ) (scale : Flag → ℝˣ) (r : Terminal.Pivot.Role) (i : N x U) := gain w r * scale i

def label (w : Word ℝˣ) (scale : Flag → ℝˣ) (r : Terminal.Pivot.Role) (i : N x U) :=
  (factor w scale r i : ℝ) • Periods.labCol x.vel x.off i

theorem label_slot (w : Word ℝˣ) (scale : Flag → ℝˣ) (r : Terminal.Pivot.Role) (p : U) (j : Process.Role) :
    label w scale r (slot x p j) = (gain w r : ℝ) • physical x scale p j := mul_smul ..

/-- The held roles are 2 and 3, never role 1. No normalization depends on
which row of the retained relation uses a name. -/
theorem normalized (w : Word ℝˣ) (scale : Flag → ℝˣ) (p : U) (add : ∀ k,
    physical x scale p (Weld.Arithmetic.outRole k) = (w k 0 : ℝ) • physical x scale p 0 + (w k 1 : ℝ) • physical x scale p 1) :
    label w scale .C (slot x p 2) = label w scale .A (slot x p 0) + label w scale .B (slot x p 1) ∧
    label w scale .D (slot x p 3) = label w scale .A (slot x p 0) + (ratio w : ℝ) • label w scale .B (slot x p 1) := by
  simp only [label_slot,gain,Units.val_one,one_smul]; refine ⟨add 0,?_⟩
  have e : physical x scale p 3 = _ := add 1
  rw [e,smul_add,smul_smul,smul_smul,smul_smul]; simp [ratio]

/-- Actual lifted wire for a canonical name. `readAt` is needed since its
representative cell may be outside the crop being lifted. -/
def wire {η : ℝ} (D : ApproxPatchLift x U η) (i : N x U) : D.W := D.D.slot (readAt i) (readRole i)

theorem wire_slot (valid : Valid gap x) (live : ∀ p ∈ U, x.live p = true) {η : ℝ} (D : ApproxPatchLift x U η)
    (p : U) (j : Process.Role) : wire D (slot x p j) = D.D.slot p j := by
  apply (D.same_iff ..).mp
  exact (valid.nameLaw.same_iff_repOf_eq (live _ (readAt _).property) (live _ p.property)).mpr (congrArg Subtype.val (read_eq _))

theorem wire_inj (valid : Valid gap x) (live : ∀ p ∈ U, x.live p = true) {η : ℝ} (D : ApproxPatchLift x U η) :
    Function.Injective (wire D) := by
  intro i j eqn; rw [← read_eq i,← read_eq j]; apply Subtype.ext
  exact (valid.nameLaw.same_iff_repOf_eq (live _ (readAt i).property) (live _ (readAt j).property)).mp ((D.same_iff ..).mpr eqn)

theorem data (valid : Valid gap x) (live : ∀ p ∈ U, x.live p = true) (i : N x U) :
    x.vel (readAt i,readRole i) = x.vel i ∧ x.off (readAt i,readRole i) = x.off i := by
  have h := (valid.same_data (valid.nameLaw.same_repOf (i := ((readAt i).val,readRole i)) (live _ (readAt i).property))).2.2
  rwa [show repOf x ((readAt i).val,readRole i) = i.val from congrArg Subtype.val (read_eq i)] at h

open Terminal.Packet

private theorem speed_ne (valid : Valid gap x) (hg : 0 < gap) (live : ∀ p ∈ U, x.live p = true)
    (p : U) {i j : Role} (h : i < j) : x.vel (slot x p i) ≠ x.vel (slot x p j) := by
  have hn := valid.cross_vel (i := (p,i)) (j := (p,j)) (live _ p.property) (live _ p.property) h
  have row (r : Role) : x.vel (p,r) = x.vel (slot x p r) := (valid.same_data (valid.nameLaw.same_repOf (i := (p,r)) (live _ p.property))).2.2.1
  linarith only [hg,hn,row i,row j]

/-- Distinct physical outputs force the terminal mixing parameter to be
nontrivial. It is the same rational expression in the common word on all
crop sizes. -/
theorem ratio_ne_one (valid : Valid gap x) (hg : 0 < gap) (live : ∀ p ∈ U, x.live p = true)
    (p : U) (w : Word ℝˣ) (s : Flag → ℝˣ) (laws : ∀ j, physical x s p (Weld.Arithmetic.outRole j) =
      (w j 0:ℝ) • physical x s p 0 + (w j 1:ℝ) • physical x s p 1) : (ratio w : ℝ) ≠ 1 := by
  intro bad; obtain ⟨c,d⟩ := normalized w s p laws; rw [bad,one_smul] at d
  have e : (1:ℝ) • label w s .C (slot x p 2) = label w s .D (slot x p 3) := (one_smul ℝ _).trans (c.trans d.symm)
  exact speed_ne valid hg live p (by decide : (2:Role)<3) (Lab.data_of_scaled e).1
end E101.Bridge.Run.Banks

/-! ## Rational placements of a finite projective sublist -/
namespace E101.Bridge.Run
open E101.Bridge.Local Camera Process Weld Weld.Arithmetic MeasureTheory Filter Finset Weld.Local Matrix
open scoped Classical NumberField ENNReal
section
open Module
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Infinite K] {m : ℕ}

/-- Coefficientwise K-linear extraction which preserves nonsingularity of
a specified ambient matrix. The basis may be infinite: the determinant
is an ordinary finitely supported polynomial. -/
theorem linear_extraction (M : (Mat m L)ˣ) : ∃ f : L →ₗ[K] K, IsUnit ((M:Mat m L).map f) := by
  let b := Module.Free.chooseBasis K L
  let A := MvPolynomial (Module.Free.ChooseBasisIndex K L) K
  let lin : L →ₗ[K] A := b.constr K MvPolynomial.X
  let back : A →ₐ[K] L := MvPolynomial.aeval b
  have ident : back.toLinearMap.comp lin = LinearMap.id := b.ext fun i => by
    simp [lin,back]; exact MvPolynomial.aeval_X (R := K) (⇑b) i
  let P := (M:Mat m L).map lin
  have ok : back.toRingHom.mapMatrix P = (M:Mat m L) := Matrix.ext fun i j => LinearMap.congr_fun ident _
  have nz : P.det ≠ 0 := by
    intro he; apply ((isUnit_iff_isUnit_det _).mp M.isUnit).ne_zero
    rw [← ok,← RingHom.map_det,he,map_zero]
  obtain ⟨v,hv⟩ : ∃ v, MvPolynomial.eval v P.det ≠ 0 := by
    by_contra! h; exact nz (MvPolynomial.funext (fun v => by rw [h,map_zero]))
  let ev : A →ₐ[K] K := MvPolynomial.aeval v
  refine ⟨ev.toLinearMap.comp lin,(isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)⟩
  change (ev.toRingHom.mapMatrix P).det ≠ 0
  rw [← RingHom.map_det]; exact hv

omit [Infinite K] in
private theorem extract_mulVec (f : L →ₗ[K] K) (M : Mat m L) (x : Vec m K) :
    (M.map f).mulVec x = f ∘ M.mulVec (algebraMap K L ∘ x) := by
  funext i; simp only [mulVec,dotProduct,Function.comp_apply,map_sum,Matrix.map_apply]
  apply sum_congr rfl; intro j _
  rw [mul_comm (M i j),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

/-- A rational block may use a different K-matrix even when the ambient
matrix is not projectively rational. Only its action on the given rays
is prescribed. -/
theorem descend_rays {I : Type*} (U : Finset I) (x y : I → Vec m K) (yn : ∀ i ∈ U, y i ≠ 0)
    (M : (Mat m L)ˣ) (rel : ∀ i ∈ U, ∃ c : Lˣ,
      (M:Mat m L).mulVec (algebraMap K L ∘ x i) = (c:L) • (algebraMap K L ∘ y i)) :
    ∃ D : (Mat m K)ˣ, ∀ i ∈ U, ∃ a : Kˣ, y i = (a:K) • (D:Mat m K).mulVec (x i) := by
  obtain ⟨f,hf⟩ := linear_extraction (K := K) M
  refine ⟨hf.unit,?_⟩; intro i hi; obtain ⟨c,h⟩ := rel i hi
  have e : (hf.unit:Mat m K).mulVec (x i) = f c • y i := by
    rw [hf.unit_spec,extract_mulVec,h]; funext j
    change f ((c:L)*algebraMap K L (y i j)) = f c * y i j
    rw [mul_comm (c:L),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  have xn : x i ≠ 0 := by
    intro bad; rw [bad,show algebraMap K L ∘ (0 : Vec m K) = 0 by ext; simp,mulVec_zero] at h
    have zero := (smul_eq_zero.mp h.symm).resolve_left c.ne_zero
    exact yn _ hi (funext fun j => (algebraMap K L).injective ((congrFun zero j).trans (map_zero _).symm))
  have fn : f c ≠ 0 := by
    intro bad; rw [bad,zero_smul] at e
    exact xn (mulVec_injective_of_isUnit hf.unit.isUnit (e.trans (mulVec_zero _).symm))
  refine ⟨(Units.mk0 (f c) fn)⁻¹,?_⟩; rw [e,Units.val_inv_eq_inv_val,Units.val_mk0,inv_smul_smul₀ fn]
end

/-- A fixed catalogue realizing every rationally placeable *subset* of a
literal ambient template. No assumption that these slots contain a frame. -/
def Resolves {K k τ I σ J : Type*} [Field K] [Field k] {m : ℕ} (φ : K →+* k)
    (C : Catalogue τ I k m) (C' : Catalogue σ J K m) : Prop :=
  ∀ (key : τ), key ∈ C.menu → ∀ (W : Finset Flag) (num : Flag → I) (q : Flag → Weld.Local.Vec m K),
    (∀ i, q i ≠ 0) → Set.MapsTo num W (C.slots key) → Set.InjOn num W →
    ∀ M : (Weld.Local.Mat m k)ˣ, (∀ i ∈ W, ∃ c : kˣ, φ ∘ q i = (c:k) • (M:Weld.Local.Mat m k).mulVec (C.col key (num i))) →
    ∃ B : Block C' q, B.wires = W

/-! ## The actual rationalized second catalogue -/
section
variable {K L τ I : Type*} [Field K] [Field L] {m : ℕ}

structure Native (φ : K →+* L) (x : I → Vec m L) (U : Finset I) where
  q : I → Vec m K
  mat : (Mat m L)ˣ
  aligned : ∀ j ∈ U, ∃ c : Lˣ, φ ∘ q j = (c:L) • (mat:Mat m L).mulVec (x j)

variable (φ : K →+* L) (C : Catalogue τ I L m)

def subs := C.menu.biUnion fun t => ((C.slots t).powerset.image (Prod.mk t)).filter
  (fun u => Nonempty (Native φ (C.col u.1) u.2))

private theorem mem_subs {t : τ} {U : Finset I} : (t,U) ∈ subs φ C ↔
    t ∈ C.menu ∧ U ⊆ C.slots t ∧ Nonempty (Native φ (C.col t) U) := by simp [subs,and_assoc]

def nativeCols (u : τ × Finset I) : I → Vec m K :=
  if h : Nonempty (Native φ (C.col u.1) u.2) then h.some.q else 0

def rationalCatalogue : Catalogue (τ × Finset I) I K m := ⟨subs φ C,Prod.snd,nativeCols φ C⟩

/-- The original full-list absolute slice bound remains valid; restricting
to native slots does not introduce an additional error or place factor. -/
theorem rational_broad {b : ℕ} (h : C.Broad b) : (rationalCatalogue φ C).Broad b := by
  rintro ⟨t,U⟩ ht; obtain ⟨member,sub,ex⟩ := (mem_subs φ C).mp ht
  let P := ex.some; change Residue.HyperplaneCap K U (nativeCols φ C (t,U)) b
  rw [nativeCols,dite_eq_left ex]; apply cap_down φ U (X := fun i => φ ∘ P.q i) (fun _ _ => rfl)
  refine (h t member).pull id (fun _ hi => sub hi) (fun _ _ _ _ e => e) (P.mat:Mat m L).mulVecLin
    (mulVec_surjective_iff_isUnit.mpr P.mat.isUnit) ?_
  intro i hi; obtain ⟨c,e⟩ := P.aligned i hi
  exact ⟨(c:L)⁻¹,by rw [e,inv_smul_smul₀ c.ne_zero]; rfl⟩

/-- Every second block needed in a first-pass reference table exists over
K in this single preselected catalogue. Only the common ambient placement
of the specified rational rays is used. -/
theorem rational_resolves [Infinite K] : Resolves φ C (rationalCatalogue φ C) := by
  let _ : Algebra K L := φ.toAlgebra
  intro t ht W num q nz maps inj M placed
  let U := W.image num
  let pick (i : I) := if h : ∃ w ∈ W, num w = i then h.choose else default
  have chosen (w) (hw : w ∈ W) : pick (num w) = w := by
    have e : ∃ v ∈ W, num v = num w := ⟨w,hw,rfl⟩
    simp only [pick,dite_eq_left e]; exact inj e.choose_spec.1 hw e.choose_spec.2
  have ex : Nonempty (Native φ (C.col t) U) := by
    refine ⟨⟨q ∘ pick,M,?_⟩⟩; intro i hi; obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    simpa only [Function.comp_apply,chosen w hw] using placed w hw
  have key : (t,U) ∈ (rationalCatalogue φ C).menu := (mem_subs φ C).mpr ⟨ht,image_subset_iff.mpr (fun _ hw => maps hw),ex⟩
  let P := ex.some
  let H := M*P.mat⁻¹
  have cancel : (H:Mat m L)*(P.mat:Mat m L) = (M:Mat m L) := by simp [H,Matrix.mul_assoc]
  have rel (w) (hw : w ∈ W) : ∃ c : Lˣ, (H:Mat m L).mulVec (φ ∘ P.q (num w)) = (c:L) • (φ ∘ q w) := by
    obtain ⟨c,ec⟩ := P.aligned (num w) (mem_image_of_mem _ hw)
    obtain ⟨e,he⟩ := placed w hw
    refine ⟨c/e,?_⟩; rw [ec,mulVec_smul,mulVec_mulVec,cancel,he,smul_smul,Units.val_div_eq_div_val,div_mul_cancel₀ _ e.ne_zero]
  obtain ⟨D,move⟩ := descend_rays W (P.q ∘ num) q (fun i _ => nz i) H rel
  let scale w := if h : w ∈ W then (move w h).choose else 1
  refine ⟨⟨⟨(t,U),key⟩,W,num,fun w hw => mem_image_of_mem _ hw,inj,D,scale,?_⟩,rfl⟩
  intro w hw; change q w = (scale w : K) • (D:Mat m K).mulVec (nativeCols φ C (t,U) (num w))
  rw [nativeCols,dite_eq_left ex]; simpa only [scale,dite_eq_left hw,Function.comp_apply] using (move w hw).choose_spec
end

/-! ## Simultaneously paid first and second physical grids -/
open Local

abbrev firstHalo (D R : ℕ) := square (0,0) (R + Patch.halo D R)
abbrev secondGrid (s R t : ℕ) := square (0,0) (coverRadius (side s R) t)

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} {m : ℕ} {k : Subfield ℝ} [Countable k] {L : Law k μ gap X m}
  {A a B loss ε β : ℝ} {s t : ℕ}

/-- No lift, run, second chart or crop is sampled independently of another.
The miss and load price bounds count *all* second failures, before learning
which first-pass rows will actually be needed. -/
structure Trial (f : FirstRates m gap a B loss) (d : Data L A a B f.ε f.β s)
    (d₂ : Data L A a B ε β t) (places : ℕ) (charge : ℝ) (R : ℕ) (z : Ω) where
  first : d.At z
  second : d₂.At z
  patch : Patch Flag Cell
  full : Complete (X z) gap A s (firstHalo f.D R) patch
  run : patch.Run A s (d.cut (firstHalo f.D R) z) d.r d.N d.e f.D R f.η
  paid : patch.Paid s (d.cut (firstHalo f.D R) z) (0,0) R f.D f.η loss
  cover : (square (0,0) R).biUnion (fun u => rows s u (X z)) ⊆ d₂.miss (secondGrid s R t) z ∪
    (d₂.goodTiles (secondGrid s R t) z).biUnion (fun u => rows t u (X z))
  price : ((d₂.miss (secondGrid s R t) z).card : ℝ) + (d₂.goodTiles (secondGrid s R t) z).card *
    ((places:ℝ)*d₂.b*t) ≤ charge*(side s R:ℝ)^2
  width : ((patch.used (keptRows patch s (d.cut (firstHalo f.D R) z) (0,0) R f.D f.η)).card:ℝ) ≤ B*side s R

variable {f : FirstRates m gap a B loss} {d : Data L A a B f.ε f.β s} {d₂ : Data L A a B ε β t}
namespace Trial
variable {places R : ℕ} {charge : ℝ} {z : Ω} (T : Trial f d d₂ places charge R z)

abbrev seeds := T.patch.kept s (d.cut (firstHalo f.D R) z) (0,0) R f.D f.η
abbrev sites := keptRows T.patch s (d.cut (firstHalo f.D R) z) (0,0) R f.D f.η

theorem inside : T.sites ⊆ (square (0,0) R).biUnion (fun u => rows s u (X z)) := by
  intro p hp
  obtain ⟨u,hu,site⟩ : ∃ u ∈ T.seeds, p ∈ T.patch.rows s u := by simpa only [sites,keptRows,mem_biUnion] using hp
  have halo := (Data.cut_iff u).mp (T.run.good hu)
  exact mem_biUnion.mpr ⟨u,(mem_filter.mp hu).1,(T.full.rows_eq _ halo.1) ▸ site⟩

theorem live_at {p : Cell} (hp : p ∈ T.sites) : (X z).live p = true := by
  obtain ⟨u,_,row⟩ := mem_biUnion.mp (T.inside hp); exact ((mem_rows d.hs u _ _).mp row).1

theorem address {p : Cell} (hp : p ∈ T.sites) : addr s ((X z).pos p) ∈ square (0,0) R := by
  obtain ⟨u,hu,row⟩ := mem_biUnion.mp (T.inside hp); rwa [((mem_rows d.hs u _ _).mp row).2]

theorem population (ha : 0 ≤ a) : (1-loss)*a*(side s R:ℝ)^2 ≤ T.sites.card := by
  have tile := T.run.population T.paid
  have count₀ : d.r*T.seeds.card ≤ T.sites.card := T.run.kept_rows (o := (0,0))
  have count : (d.r:ℝ)*T.seeds.card ≤ T.sites.card := by exact_mod_cast count₀
  have r : a*(s:ℝ)^2 ≤ d.r := Nat.le_ceil _
  have enough := mul_le_mul_of_nonneg_left tile (mul_nonneg ha (sq_nonneg (s:ℝ)))
  have rows := mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α := ℝ) T.seeds.card)
  change _ ≤ a*(s:ℝ)^2*T.seeds.card at enough
  rw [card_square] at enough; simp only [side,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at enough ⊢
  linarith only [enough,rows,count]
end Trial

section
variable [MeasurableConstVAdd Cell Ω]

private theorem failure_pair {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {P Q : Ω → Prop} {a b : ℝ}
    (hp : μ.real {z | ¬ P z} ≤ a) (hq : μ.real {z | ¬ Q z} ≤ b) :
    μ.real {z | ¬ (P z ∧ Q z)} ≤ a+b := by
  apply le_trans _ (fail_union hp hq)
  exact measureReal_mono fun z hz => or_iff_not_imp_left.mpr fun p q => hz ⟨of_not_not p,q⟩

/-- Bound the probability of failure without selecting measurable witnesses. -/
theorem simultaneous_event (f : FirstRates m gap a B loss) (d : Data L A a B f.ε f.β s)
    (d₂ : Data L A a B ε β t) (hg : 0 < gap) (ha : 0 ≤ a) (hB : 0 ≤ B) (hl : 0 < loss)
    (places : ℕ) {γ ξ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ) :
    ∀ᶠ R : ℕ in atTop, μ.real {z | ¬ Nonempty (Trial f d d₂ places (25*(γ+places*ε)) R z)} ≤ loss+β/γ+ξ := by
  filter_upwards [d.central_event hξ,eventually_ge_atTop (max 1 t)] with R central large
  have big : t ≤ side s R := (le_max_right 1 t).trans (large.trans (radius_le_side d.hs R))
  have both := failure_pair (f.event d hg ha hB hl (0,0) (by omega : 0 < R)) (d₂.second_event d.hs big places hγ)
  apply le_trans _ (failure_pair both (central (0,0))); refine measureReal_mono ?_
  intro z bad; rintro ⟨⟨⟨one,P,C,run,paid⟩,two,cover,price⟩,width⟩; apply bad
  let Z := P.kept s (d.cut (firstHalo f.D R) z) (0,0) R f.D f.η
  have eqn : Z.biUnion (P.rows s) = keptRows P s (d.cut (firstHalo f.D R) z) (0,0) R f.D f.η := by ext; simp only [keptRows,Z,mem_biUnion]
  refine ⟨⟨one,two,P,C,run,paid,cover,price,?_⟩⟩
  rw [← eqn]; exact width _ P C Z (fun _ hu => (mem_filter.mp hu).1)
end

/-! ## The second pass on the actual first-pass named row table -/
private theorem used_iff {W P : Type*} {D : Patch W P} {U : Finset P} {w : W} :
    w ∈ D.used U ↔ ∃ p ∈ U, ∃ j, D.slot p j = w := by simp [Patch.used]

variable {z : Ω} {R : ℕ} {charge : ℝ}

namespace Trial
/-- The number of place tests is fixed from the first catalogue only. -/
abbrev placeCount (F : Descent d.cat) := Fintype.card (Places (badPrimes F.cat))

variable [NeZero m] (F : Descent d.cat) (T : Trial f d d₂ (placeCount F) charge R z)
  {σ J : Type*} {C₂ : Catalogue σ J F.K m}

abbrev blocks {places : ℕ} (_T : Trial f d d₂ places charge R z) := d₂.goodTiles (secondGrid s R t) z

private theorem touch_block {w : Weld.Tile} (Q : CropTable (F.atlas (T.first.atlas T.full)) w T.sites)
    (resolve : Resolves F.K.val.toRingHom d₂.cat C₂) (hg : 0 < gap) (u : T.blocks) :
    ∃ V : Block C₂ Q.table.q, V.wires = T.patch.used (T.sites ∩ rows t u (X z)) := by
  let P := T.patch; let W := P.used (T.sites ∩ rows t u (X z)); let num := d₂.num z u
  have listed : W ⊆ wires A t u (X z) := by
    intro i hi; obtain ⟨p,hp,j,rfl⟩ := used_iff.mp hi
    rw [T.full.slot]; exact (T.second.cover_load hg u).1 p (mem_inter.mp hp).2 j
  let fetch := L.lift (corner s w) z
  let M := fetch * d₂.frame z u
  refine resolve (d₂.key z u) (d₂.member_at (mem_filter.mp u.property).2) W num Q.table.q Q.table.nz
    (fun _ hi => (T.second.slots u).mapsTo (listed hi)) ((T.second.slots u).injOn.mono listed) M ?_
  intro i hi
  obtain ⟨c,hc,he⟩ := T.second.placed u i (listed hi)
  obtain ⟨p,hp,j,slot⟩ := used_iff.mp hi
  obtain ⟨h,eqn⟩ := Q.read p (mem_inter.mp hp).1 j
  rw [slot] at eqn
  change (T.first.atlas T.full).read w i = (h:k) • (F.K.val.toRingHom ∘ Q.table.q i) at eqn
  rw [T.first.atlas_read,he,mulVec_smul,mulVec_mulVec] at eqn
  refine ⟨h⁻¹ * Units.mk0 c hc,?_⟩
  calc _ = ((h⁻¹ : kˣ):k) • ((h:k) • (F.K.val.toRingHom ∘ Q.table.q i)) := by simp [smul_smul]
       _ = _ := by rw [← eqn,smul_smul]; rfl

/-- The `SecondPass` consumed by arithmetic. Its row type is the subtype
of the *original* first-pass rows. All four slot incidences are preserved,
and a failed second tile is charged by the cardinal of its actual sites. -/
theorem second_pass {w : Weld.Tile} (Q : CropTable (F.atlas (T.first.atlas T.full)) w T.sites)
    (resolve : Resolves F.K.val.toRingHom d₂.cat C₂) (hg : 0 < gap) :
    ∃ V : SecondPass Q.table C₂ univ T.blocks t, (V.bill (badPrimes F.cat) d₂.b:ℝ) ≤ charge*(side s R:ℝ)^2 := by
  let U := T.sites
  let portion (D : Finset Cell) := (univ : Finset U).filter fun p => p.val ∈ D
  let tile (u : T.blocks) := rows t u (X z)
  let failed := d₂.miss (secondGrid s R t) z
  choose block hblock using T.touch_block F Q resolve hg
  have on {p : U} {w : Flag} (h : Q.table.On p w) : ∃ j, repOf (X z) (p.val,j) = w := by
    rcases h with ⟨j,h⟩ | ⟨j,h⟩
    · exact ⟨inRole j,(T.full.slot ..).symm.trans ((Q.inp ..).symm.trans h)⟩
    · exact ⟨outRole j,(T.full.slot ..).symm.trans ((Q.out ..).symm.trans h)⟩
  let V : SecondPass Q.table C₂ univ T.blocks t := {
    block := block
    chunk := fun u => portion (tile u)
    miss := portion failed
    cover := by
      intro p _; simp only [mem_union,mem_biUnion,mem_univ,true_and]; rcases mem_union.mp (T.cover (T.inside p.property)) with hm | hm
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hm⟩)
      · obtain ⟨u,hu,hr⟩ := mem_biUnion.mp hm
        exact Or.inr ⟨⟨u,hu⟩,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
    contains := by
      intro u p hp w used; obtain ⟨j,hj⟩ := on used
      rw [hblock]; exact used_iff.mpr ⟨p.val,mem_inter.mpr ⟨p.property,(mem_filter.mp hp).2⟩,j,(T.full.slot ..).trans hj⟩
    load_le := by
      intro u w hw
      have sub : U ∩ tile u ⊆ tile u := inter_subset_right
      have occ := T.second.cover_load hg u
      rw [hblock] at hw; obtain ⟨p,hp,j,rfl⟩ := used_iff.mp hw
      have wi := occ.1 p (mem_inter.mp hp).2 j
      apply le_trans _ (occ.2 (U ∩ tile u) sub _ wi)
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro q hq; obtain ⟨hq,use⟩ := mem_filter.mp hq
      apply mem_filter.mpr; refine ⟨mem_inter.mpr ⟨q.property,(mem_filter.mp hq).2⟩,?_⟩
      rw [← T.full.slot]; exact on use }
  have miss : (portion failed).card ≤ failed.card := card_le_card_of_injOn Subtype.val
    (fun _ hp => (mem_filter.mp hp).2) Subtype.val_injective.injOn
  refine ⟨V,le_trans ?_ T.price⟩
  simp only [SecondPass.bill,V,Fintype.card_coe,Nat.cast_add,Nat.cast_mul,placeCount]
  exact add_le_add (Nat.cast_le.mpr miss) le_rfl
end Trial
/-! ## The deterministic simultaneous two-pass client -/
section
variable [NeZero m]

/-- Finite arithmetic plus the global row/width bookkeeping. A client may
also supply its own two fixed catalogues and deterministic paid `Trial`.
The `+1` in the denominator just avoids requiring nonemptiness of a menu
before the first concrete trial is supplied. -/
theorem finite_crops (F : Descent d.cat) {σ J : Type*} (C₂ : Catalogue σ J F.K m)
    (broad : C₂.Broad d₂.b) (resolve : Resolves F.K.val.toRingHom d₂.cat C₂) (hg : 0 < gap)
    (ha : 0 ≤ a) (hl : loss < 1) {charge : ℝ} (cheap : charge < (1-loss)*a) :
    ∃ menu : Finset F.K, 0 ∉ menu ∧ ∃ δ > (0:ℝ), ∀ {R : ℕ} {z : Ω},
      Trial f d d₂ (Trial.placeCount F) charge R z → ∃ word : Word F.K, (∀ j l, word j l ∈ menu) ∧
        Nonempty (Crop (X z) δ B (side s R) (fun j l => ((F.K.val (word j l) : k):ℝ))) := by
  obtain ⟨menu,nozero,weld⟩ := from_ambient d.cat F C₂ broad
  let surplus := (1-loss)*a - charge
  let denom := (menu.card:ℝ)^4+1
  have den : 0 < denom := by dsimp only [denom]; positivity
  refine ⟨menu,nozero,surplus/denom,div_pos (sub_pos.mpr cheap) den,?_⟩
  intro R z T
  obtain ⟨_,_,w,_,Q,finish⟩ := weld (T.first.atlas T.full) T.run d.broad (le_rfl : m*d.b ≤ d.e) hl T.paid
    (fun w _ => T.first.marked T.full w (fun _ hp => T.live_at hp))
  obtain ⟨V,price⟩ := T.second_pass F Q resolve hg
  have pop := T.population ha
  have nPos : 0 < (side s R:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) d.hs)
  have paid : V.bill (badPrimes F.cat) d₂.b < T.sites.card := Nat.cast_lt (α := ℝ) |>.mp <|
    price.trans_lt ((mul_lt_mul_of_pos_right cheap (sq_pos_of_pos nPos)).trans_le pop)
  obtain ⟨core,size,⟨fixed⟩⟩ := finish V paid
  let S := fixed.kept.image Subtype.val
  have sub : S ⊆ T.sites := by intro p hp; obtain ⟨q,_,rfl⟩ := mem_image.mp hp; exact q.property
  have same : S.card = fixed.kept.card := card_image_of_injective _ Subtype.val_injective
  have enough : surplus*(side s R:ℝ)^2 ≤ (S.card:ℝ)*denom := by
    have card₁ : (T.sites.card:ℝ) ≤ V.bill (badPrimes F.cat) d₂.b + (core.card:ℝ) := by exact_mod_cast size
    have card₂ : (core.card:ℝ) ≤ (menu.card:ℝ)^4*fixed.kept.card := by exact_mod_cast fixed.population
    rw [same]; dsimp only [surplus,denom]; linarith only [pop,price,card₁,card₂,Nat.cast_nonneg (α := ℝ) fixed.kept.card]
  refine ⟨fixed.word,fixed.member,⟨⟨S,fun _ hp => T.live_at (sub hp),?_,?_,?_,restore_lab F T.first T.full (fun _ hp => T.live_at hp) Q fixed⟩⟩⟩
  · intro p hp; simpa using within d.hs (T.address (sub hp))
  · rw [div_mul_eq_mul_div]; exact (div_le_iff₀ den).mpr enough
  · apply le_trans _ T.width; apply Nat.cast_le.mpr; apply card_le_card
    intro i hi; obtain ⟨p,hp,hslot⟩ := mem_biUnion.mp hi; obtain ⟨j,_,rfl⟩ := mem_image.mp hslot
    simp only [Patch.used,mem_biUnion,mem_image,mem_univ,true_and]; exact ⟨p,by simpa only [Trial.sites,keptRows,mem_biUnion] using sub hp,j,T.full.slot ..⟩
end

section
open Set

/-- If almost every sample eventually failed, the increasing union of
permanently failing tails would have full measure. -/
theorem often_on_one {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℕ → Ω → Prop} {G : Ω → Prop} (regular : ∀ᵐ z ∂μ, G z) {p : ℝ} (pos : p < 1)
    (events : ∀ᶠ n : ℕ in atTop, μ.real {z | ¬ P n z} ≤ p) : ∃ z, G z ∧ ∃ᶠ n in atTop, P n z := by
  by_contra none
  let S (k : ℕ) := {z | ∀ j ≥ k, ¬ P j z}
  have mono : Monotone S := fun _ _ h _ hz j hj => hz j (h.trans hj)
  have full : (Set.univ : Set Ω) ≤ᵐ[μ] ⋃ k, S k := by
    filter_upwards [regular] with z hz _
    exact mem_iUnion.mpr (eventually_atTop.mp (not_frequently.mp (fun h => none ⟨z,hz,h⟩)))
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop mono)
  have bound : μ.real (⋃ k, S k) ≤ p :=
    le_of_tendsto lim (events.mono fun k hk => (measureReal_mono (fun z (h : z ∈ S k) => h k le_rfl)).trans hk)
  exact pos.not_ge (by simpa [measureReal_def] using (real_mono_ae full).trans bound)
end

/-! ## Fixing one sample and one actual arithmetic word on unbounded sides -/
section
/-- Pass from cofinally many radii to cofinally many *physical sides*, then
apply the finite-word pigeonhole. Both the code and its positive density
constant remain the same throughout. -/
theorem common_word {K : Type*} (menu : Finset K) {s : ℕ} (hs : 0 < s) {P : ℕ → Word K → Prop}
    (run : ∃ᶠ R in atTop, ∃ w : Word K, (∀ j l, w j l ∈ menu) ∧ P (side s R) w) :
    ∃ w : Word K, (∀ j l, w j l ∈ menu) ∧ ∃ᶠ n in atTop, P n w := by
  have hit : ∃ᶠ R in atTop, ∃ w : Word ↥menu, P (side s R) (fun i j => w i j) := by
    apply run.mono; rintro R ⟨w,hw,h⟩
    exact ⟨fun i j => ⟨_,hw i j⟩,h⟩
  obtain ⟨w,h⟩ := Filter.frequently_exists.mp hit
  exact ⟨fun i j => w i j,fun i j => (w i j).property,(side_tendsto hs).frequently h⟩

variable [MeasurableConstVAdd Cell Ω] [NeZero m]

/-- Expected-bill client with explicit numerical margins. No probabilistic
input about intersections, K-valued frames, or choices of blocks is needed. -/
theorem from_bills (F : Descent d.cat) {σ J : Type*} (C₂ : Catalogue σ J F.K m)
    (broad : C₂.Broad d₂.b) (resolve : Resolves F.K.val.toRingHom d₂.cat C₂) (hg : 0 < gap)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hl : 0 < loss) (hl' : loss < 1) {γ ξ : ℝ}
    (hγ : 0 < γ) (hξ : 0 < ξ) (chance : loss+β/γ+ξ < 1)
    (cheap : 25*(γ+(Trial.placeCount F:ℝ)*ε) < (1-loss)*a) :
    ∃ menu : Finset F.K, 0 ∉ menu ∧ ∃ δ > (0:ℝ), ∃ z, Valid gap (X z) ∧ PatchLiftable (X z) ∧
      ∃ word : Word F.K, (∀ j l, word j l ∈ menu) ∧ ∃ᶠ n : ℕ in atTop,
        Nonempty (Crop (X z) δ B n (fun j l => ((F.K.val (word j l) : k):ℝ))) := by
  obtain ⟨menu,nz,δ,pos,finite⟩ := finite_crops F C₂ broad resolve hg ha hl' cheap
  obtain ⟨z,⟨valid,lift⟩,often⟩ := often_on_one (L.drawing.valid.and L.drawing.liftable) chance
    (simultaneous_event f d d₂ hg ha hB hl (Trial.placeCount F) hγ hξ)
  refine ⟨menu,nz,δ,pos,z,valid,lift,?_⟩
  exact common_word menu d.hs (often.mono fun _ pass => finite pass.some)
end

/-! ## Positive quadratic physical crops from the concrete broad camera -/

variable [MeasurableConstVAdd Cell Ω]

/-- Produce a common nonzero real word by descent to a single number field. -/
theorem physical_crops (L : Law Periods.k₀ μ gap X m) (hg : 0 < gap)
    (hb : Breadth.Broad (Breadth.ofChart L) (m-1)) : ∃ B > (0:ℝ), ∃ δ > (0:ℝ), ∃ word : Word ℝ,
    (∀ j l, word j l ≠ 0) ∧ ∃ z, Valid gap (X z) ∧ PatchLiftable (X z) ∧
      ∃ᶠ n : ℕ in atTop, Nonempty (Crop (X z) δ B n word) := by
  let _ : NeZero m := NeZero.of_pos ((by decide : 0 < 2).trans_le (Breadth.chart_two_le L))
  let loss : ℝ := 1/4; have hl : 0 < loss := by norm_num [loss]
  obtain ⟨a,ha,B,hB,again,f,first⟩ := first_and_reuse L hg hb (A := 2) le_rfl hl
  obtain ⟨s,⟨d⟩⟩ := first.exists
  let F := d.k₀Descent
  let P := Trial.placeCount F
  let γ := a/200; have hγ : 0 < γ := by dsimp [γ]; positivity
  let ε := γ/((P:ℝ)+1); have hε : 0 < ε := div_pos hγ (by positivity)
  let β := γ/4; have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨t,⟨d₂⟩⟩ := (again ε hε β hβ).exists
  let C₂ := rationalCatalogue F.K.val.toRingHom d₂.cat
  have chance : loss + β/γ + 1/4 < 1 := by dsimp [loss,β]; field_simp; linarith
  have paid : (P:ℝ)*ε ≤ γ := calc
    _ ≤ ((P:ℝ)+1)*ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
    _ = _ := by dsimp [ε]; field_simp
  have cheap : 25*(γ+(P:ℝ)*ε) < (1-loss)*a := by dsimp only [γ,loss] at *; linarith only [paid,ha]
  obtain ⟨menu,nz,δ,pos,z,valid,lift,word,mem,hit⟩ := from_bills F C₂
    (rational_broad _ _ d₂.broad) (rational_resolves F.K.val.toRingHom d₂.cat) hg ha.le hB.le hl (by norm_num [loss]) hγ
    (by norm_num : 0 < (1/4:ℝ)) chance cheap
  refine ⟨B,hB,δ,pos,_,?_,z,valid,lift,hit⟩; intro j l
  exact (map_ne_zero (Periods.k₀.subtype.comp F.K.val.toRingHom)).mpr (fun eqn => nz (eqn ▸ mem j l))
end E101.Bridge.Run
