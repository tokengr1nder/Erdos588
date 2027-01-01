/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Process.Code
public import Submission.E101.Geometry.DenseSource
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

@[expose] public noncomputable section

/-! # Finite code-visible tests for distinct used wires

`distinct x M F` is the largest number of live strip flags one can select
from `F` with all off-diagonal equality bits false. It is defined on the
whole compact code space, and does not choose representatives by rounding
metric coordinates. `ListWitness` is the corresponding predicate on a
concrete list of representatives, disallowing repetitions.
-/
namespace E101.Process
open Finset MeasureTheory Filter Topology
open scoped Classical ENNReal Pointwise

/-- Entirely code-visible finitary witness: only positive live bits, strict
strip inequalities and negative name-equality bits are tested. -/
def FinsetWitness (x : Code) (M : ℝ) (A : Finset Flag) : Prop :=
  (∀ i ∈ A, x.live i.1 = true ∧ |x.off i| < M) ∧
  (A : Set Flag).Pairwise (fun i j => x.same i j = false)

@[simp] theorem finsetWitness_empty (x : Code) (M : ℝ) : FinsetWitness x M ∅ := by simp [FinsetWitness]

/-- Distinct-strip count on any supplied finite flag set (`l.toFinset` for a
list, which need not itself be a witness and may contain repetitions). -/
def distinct (x : Code) (M : ℝ) (F : Finset Flag) : ℕ :=
  (F.powerset.filter (FinsetWitness x M)).sup Finset.card

theorem le_distinct_iff (x : Code) (M : ℝ) (F : Finset Flag) (n : ℕ) :
    n ≤ distinct x M F ↔ ∃ A ⊆ F, FinsetWitness x M A ∧ n ≤ A.card := by
  let T := F.powerset.filter (FinsetWitness x M)
  have nonempty : T.Nonempty := ⟨∅, by simp [T]⟩
  constructor
  · intro h
    obtain ⟨A,hA,e⟩ := exists_mem_eq_sup T nonempty Finset.card
    exact ⟨A,mem_powerset.1 (mem_filter.1 hA).1,(mem_filter.1 hA).2,h.trans_eq e⟩
  · rintro ⟨A,sub,w,hn⟩
    exact hn.trans (le_sup (s := T) (f := Finset.card) (mem_filter.2 ⟨mem_powerset.2 sub,w⟩))

theorem distinct_mono {x : Code} {M : ℝ} {F G : Finset Flag} (h : F ⊆ G) :
    distinct x M F ≤ distinct x M G := by
  obtain ⟨A,sub,w,e⟩ := (le_distinct_iff x M F _).1 le_rfl
  exact (le_distinct_iff x M G _).2 ⟨A,sub.trans h,w,e⟩

/-! ## Exact finite encoding in half-open cells -/

section
variable {gap c B : ℝ} (S : Restart.Sample gap c B)

/-- Integer address, in `(time,height)` order. -/
def siteCell (r : S.R) : Cell := (⌊(S.D.pos r).1⌋, ⌊(S.D.pos r).2⌋)

theorem abs_sub_lt_one_of_floor_eq {a b : ℝ} (h : ⌊a⌋ = ⌊b⌋) : |a-b| < 1 := by
  obtain ⟨lo,hi⟩ := Int.floor_eq_iff.mp h
  rw [abs_lt]; constructor <;> linarith [Int.floor_le b,Int.lt_floor_add_one b]

theorem dist_lt_one_of_cell_eq {a b : ℝ × ℝ} (h : (⌊a.1⌋,⌊a.2⌋) = (⌊b.1⌋,⌊b.2⌋)) : dist a b < 1 :=
  max_lt (abs_sub_lt_one_of_floor_eq (congrArg Prod.fst h)) (abs_sub_lt_one_of_floor_eq (congrArg Prod.snd h))

theorem siteCell_injective : Function.Injective (siteCell S) :=
  fun _ _ h => Classical.byContradiction fun ne => (S.good.separated ne).not_gt (dist_lt_one_of_cell_eq h)

/-- Partial inverse to `siteCell`. No nonemptiness of the row type is needed. -/
def siteAt (p : Cell) : Option S.R := if h : ∃ r, siteCell S r = p then some h.choose else none

@[simp] theorem siteAt_eq_some_iff {p : Cell} {r : S.R} :
    siteAt S p = some r ↔ siteCell S r = p := by
  unfold siteAt
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun e => siteCell_injective S (h.choose_spec.trans e.symm)⟩
  · exact ⟨by simp, fun e => (h ⟨_,e⟩).elim⟩

/-- Unlike a real tile in the compact alphabet, a finite fractional part
never takes the value 1. -/
def unitFrac (z : ℝ) : UnitSeg := ⟨Int.fract z, Int.fract_nonneg z, (Int.fract_lt_one z).le⟩

def emptyTile : Tile := (false, (⟨0, by simp⟩, ⟨0, by simp⟩), fun _ => ⟨0, by simp⟩)

def rowTile (r : S.R) : Tile :=
  (true, (unitFrac (S.D.pos r).1, unitFrac (S.D.pos r).2),
    fun k => ⟨S.D.vel (S.D.slot r k), abs_le.mp (S.good.speed _)⟩)

/-- The original name at a flag, or no name on an empty cell. -/
def wireAt (i : Flag) : Option S.W := (siteAt S i.1).map fun r => S.D.slot r i.2

theorem wireAt_eq_some_iff (i : Flag) (w : S.W) : wireAt S i = some w ↔
    ∃ r, siteCell S r = i.1 ∧ S.D.slot r i.2 = w := by
  simp only [wireAt, Option.map_eq_some_iff, siteAt_eq_some_iff]

/-- All rows are encoded. Equality is *named*, not tested by comparing two
floating geometric readings, and is false unless both flags have a name. -/
def encode : Code :=
  (fun p => match siteAt S p with | some r => rowTile S r | none => emptyTile,
   fun ij => decide (∃ w, wireAt S ij.1 = some w ∧ wireAt S ij.2 = some w))

def rootCode (g : Cell) : Code := Code.shift g (encode S)

/-- Actual translated intercept `h + v*g.t - g.y`. -/
def rootOff (g : Cell) (w : S.W) : ℝ := S.D.off w + S.D.vel w * (g.1 : ℝ) - (g.2 : ℝ)

theorem encode_tile_of_cell {r : S.R} {p : Cell} (hr : siteCell S r = p) :
    (encode S).1 p = rowTile S r := by simp [encode, (siteAt_eq_some_iff S).2 hr]

theorem encode_tile_of_empty {p : Cell} (h : ¬ ∃ r, siteCell S r = p) :
    (encode S).1 p = emptyTile := by simp [encode, siteAt, h]

@[simp] theorem root_live_iff (g p : Cell) :
    (rootCode S g).live p = true ↔ ∃ r, siteCell S r = g + p := by
  by_cases h : ∃ r, siteCell S r = g + p
  · obtain ⟨r, hr⟩ := h
    exact iff_of_true (by simp [rootCode, Code.live, Code.shift, encode_tile_of_cell S hr, rowTile]) ⟨r,hr⟩
  · simp [rootCode, Code.live, Code.shift, encode_tile_of_empty S h, emptyTile, h]

theorem root_vel_of_cell (g : Cell) (i : Flag) {r : S.R} (hr : siteCell S r = g + i.1) :
    (rootCode S g).vel i = S.D.vel (S.D.slot r i.2) := by
  simp only [rootCode, Code.vel, Code.shift, encode_tile_of_cell S hr, rowTile]

theorem root_pos_of_cell (g p : Cell) {r : S.R} (hr : siteCell S r = g+p) :
    (rootCode S g).pos p = S.D.pos r - ((g.1 : ℝ), (g.2 : ℝ)) := by
  have orig : (encode S).pos (siteCell S r) = S.D.pos r := by
    simp only [Code.pos, Code.loc, encode_tile_of_cell S (rfl : siteCell S r = _)]
    apply Prod.ext <;> dsimp only [siteCell, rowTile, unitFrac, Int.fract] <;> ring
  rw [rootCode, Code.shift_pos, ← hr, orig]

theorem root_off_of_cell (g : Cell) (i : Flag) {r : S.R} (hr : siteCell S r = g + i.1) :
    (rootCode S g).off i = rootOff S g (S.D.slot r i.2) := by
  rw [Code.off, root_pos_of_cell S _ _ hr, root_vel_of_cell S _ _ hr]
  dsimp only [rootOff, Prod.fst_sub, Prod.snd_sub]
  linear_combination -(S.D.on_wire r i.2)

theorem root_same_iff (g : Cell) (i j : Flag) : (rootCode S g).same i j = true ↔
    ∃ r s, siteCell S r = g+i.1 ∧ siteCell S s = g+j.1 ∧ S.D.slot r i.2 = S.D.slot s j.2 := by
  change decide (∃ w, wireAt S (Code.moveFlag g i) = some w ∧
    wireAt S (Code.moveFlag g j) = some w) = true ↔ _
  rw [decide_eq_true_eq]
  simp only [wireAt_eq_some_iff, Code.moveFlag]
  constructor
  · rintro ⟨_, ⟨r,hr,rfl⟩, s,hs,e⟩; exact ⟨r,s,hr,hs,e.symm⟩
  · rintro ⟨r,s,hr,hs,e⟩; exact ⟨_,⟨r,hr,rfl⟩,s,hs,e.symm⟩

theorem root_same_of_cells (g : Cell) (i j : Flag) {r s : S.R}
    (hr : siteCell S r = g+i.1) (hs : siteCell S s = g+j.1) :
    (rootCode S g).same i j = true ↔ S.D.slot r i.2 = S.D.slot s j.2 := by
  rw [root_same_iff]; constructor
  · rintro ⟨r',s',hr',hs',h⟩
    rwa [siteCell_injective S (hr'.trans hr.symm), siteCell_injective S (hs'.trans hs.symm)] at h
  · exact fun h => ⟨r,s,hr,hs,h⟩
end

/-! ## Reading validity and capped lifts from the finite code -/

section
variable {gap c B : ℝ} (S : Restart.Sample gap c B) (g : Cell)

theorem root_same_refl_iff (i : Flag) : (rootCode S g).same i i = true ↔
    (rootCode S g).live i.1 = true := by
  rw [root_same_iff, root_live_iff]
  exact ⟨fun ⟨r,_,h,_,_⟩ => ⟨r,h⟩, fun ⟨r,h⟩ => ⟨r,r,h,h,rfl⟩⟩

theorem root_same_symm (i j : Flag) : (rootCode S g).same i j = (rootCode S g).same j i := by
  apply Bool.eq_iff_iff.mpr
  simp only [root_same_iff]
  exact ⟨fun ⟨r,s,hr,hs,e⟩ => ⟨s,r,hs,hr,e.symm⟩, fun ⟨r,s,hr,hs,e⟩ => ⟨s,r,hs,hr,e.symm⟩⟩

theorem root_same_trans {i j k : Flag} (hij : (rootCode S g).same i j = true)
    (hjk : (rootCode S g).same j k = true) : (rootCode S g).same i k = true := by
  obtain ⟨r,s,hr,hs,e⟩ := (root_same_iff S g i j).1 hij
  obtain ⟨s',t,hs',ht,e'⟩ := (root_same_iff S g j k).1 hjk
  rw [siteCell_injective S (hs'.trans hs.symm)] at e'
  exact (root_same_iff S g i k).2 ⟨r,t,hr,ht,e.trans e'⟩

/-- A positive equality bit implies *both* flags are used, and equality
of the complete metric wire reading, in the current lab. -/
theorem root_same_data {i j : Flag} (h : (rootCode S g).same i j = true) :
    (rootCode S g).live i.1 = true ∧ (rootCode S g).live j.1 = true ∧
    (rootCode S g).vel i = (rootCode S g).vel j ∧ (rootCode S g).off i = (rootCode S g).off j := by
  obtain ⟨r,s,hr,hs,e⟩ := (root_same_iff S g i j).1 h
  exact ⟨(root_live_iff S g i.1).2 ⟨r,hr⟩, (root_live_iff S g j.1).2 ⟨s,hs⟩,
    by rw [root_vel_of_cell S g i hr, root_vel_of_cell S g j hs, e],
    by rw [root_off_of_cell S g i hr, root_off_of_cell S g j hs, e]⟩

theorem root_same_at_live (p : Cell) (hp : (rootCode S g).live p = true) (k l : Role) :
    (rootCode S g).same (p,k) (p,l) = true ↔ k = l := by
  obtain ⟨r, hr⟩ := (root_live_iff S g p).1 hp
  exact (root_same_of_cells S g _ _ hr hr).trans (S.D.slot r).injective.eq_iff

theorem root_separated {p q : Cell} (hp : (rootCode S g).live p = true)
    (hq : (rootCode S g).live q = true) (ne : p ≠ q) :
    1 ≤ dist ((rootCode S g).pos p) ((rootCode S g).pos q) := by
  obtain ⟨r,hr⟩ := (root_live_iff S g p).1 hp
  obtain ⟨s,hs⟩ := (root_live_iff S g q).1 hq
  rw [root_pos_of_cell S g p hr, root_pos_of_cell S g q hs, dist_sub_right]
  apply S.good.separated
  rintro rfl; exact ne (add_left_cancel (hr.symm.trans hs))

theorem root_cross_vel {i j : Flag} (hi : (rootCode S g).live i.1 = true)
    (hj : (rootCode S g).live j.1 = true) (ord : i.2 < j.2) :
    (rootCode S g).vel i + gap ≤ (rootCode S g).vel j := by
  obtain ⟨r,hr⟩ := (root_live_iff S g i.1).1 hi
  obtain ⟨s,hs⟩ := (root_live_iff S g j.1).1 hj
  rw [root_vel_of_cell S g i hr, root_vel_of_cell S g j hs]
  let T := S.good.ports.some
  exact (add_le_add (T.hits r (mem_univ r) i.2).2 (le_refl gap)).trans
    ((T.gaps _ _ ord).trans (T.hits s (mem_univ s) j.2).1)

/-- The true signed vertical residual is invariant under a common shift.
All four negative bits at a live site guard against this used wire. -/
theorem root_nonwitness {p : Cell} {i : Flag} (hp : (rootCode S g).live p = true)
    (hi : (rootCode S g).live i.1 = true) (other : ∀ k : Role, (rootCode S g).same (p,k) i = false) :
    1 < |((rootCode S g).pos p).2 - (rootCode S g).vel i * ((rootCode S g).pos p).1 -
      (rootCode S g).off i| := by
  obtain ⟨r,hr⟩ := (root_live_iff S g p).1 hp
  obtain ⟨s,hs⟩ := (root_live_iff S g i.1).1 hi
  have guard := S.good.shield.guard r (mem_univ _) (S.D.slot s i.2) (mem_univ _) (by
    intro k e
    have bit := (root_same_of_cells S g (p,k) i hr hs).2 e
    simp [other k] at bit)
  rw [root_pos_of_cell S g p hr, root_vel_of_cell S g i hs, root_off_of_cell S g i hs]
  convert guard using 2
  dsimp only [Prod.snd_sub, Prod.fst_sub, FourDiagram.residual, rootOff]; ring

/-- A joint exact metric lift of the specified live cells. The row type is
literally `P` and *every* name in `W` occurs in a slot. `D.cap` is global:
it bounds concurrency even at points other than the specified sites. -/
structure ExactPatchLift (x : Code) (P : Finset Cell) where
  W : Type
  [finW : Fintype W]
  D : FourDiagram W P
  used : ∀ w, ∃ (p : P) (k : Role), D.slot p k = w
  pos_eq : ∀ p : P, D.pos p = x.pos p
  vel_eq : ∀ (p : P) (k : Role), D.vel (D.slot p k) = x.vel (p,k)
  off_eq : ∀ (p : P) (k : Role), D.off (D.slot p k) = x.off (p,k)
  same_iff : ∀ (p q : P) (k l : Role), x.same (p,k) (q,l) = true ↔ D.slot p k = D.slot q l

attribute [instance] ExactPatchLift.finW

def pullRows {W R A : Type*} [Fintype W] (D : FourDiagram W R) (f : A ↪ R) :
    FourDiagram W A where
  __ := D
  pos p := D.pos (f p)
  slot p := D.slot (f p)
  pos_inj := D.pos_inj.comp f.injective
  on_wire p := D.on_wire (f p)

/-- Exact lift of *any* finite list of selected cells (take the live filter
of an arbitrary window). This also witnesses metric liftability with any
positive error tolerance, simultaneously for the positions, velocities,
intercepts, and all Boolean equalities. -/
def root_patchLift (P : Finset Cell) (hP : ∀ p ∈ P, (rootCode S g).live p = true) :
    ExactPatchLift (rootCode S g) P := by
  have existsRow (p : P) := (root_live_iff S g p).1 (hP _ p.property)
  let row (p : P) := (existsRow p).choose
  have addr (p : P) : siteCell S (row p) = g + p.val := (existsRow p).choose_spec
  let T := S.D.recenterScale ((g.1 : ℝ), (g.2 : ℝ)) 1 zero_lt_one
  let A := univ.image row
  let U := T.witnessWires A
  let E := T.crop U A (fun r hr k => FourDiagram.mem_witnessWires.2 ⟨r,hr,k,rfl⟩)
  let f : P ↪ A := ⟨fun p => ⟨row p, mem_image_of_mem _ (mem_univ p)⟩, by
    intro p q e
    apply Subtype.ext; apply add_left_cancel (a := g)
    rw [← addr p, ← addr q, show row p = row q from congrArg Subtype.val e]⟩
  refine { W := U, D := pullRows E f, used := ?_, pos_eq := ?_, vel_eq := ?_, off_eq := ?_, same_iff := ?_ }
  · intro w
    obtain ⟨r,hr,k,hw⟩ := FourDiagram.mem_witnessWires.1 w.property
    obtain ⟨p,_,rfl⟩ := mem_image.1 hr
    exact ⟨p,k,Subtype.ext hw⟩
  · intro p
    rw [root_pos_of_cell S g p (addr p)]
    change (1:ℝ) • _ = _; exact one_smul _ _
  · intro p k
    exact (root_vel_of_cell S g (p,k) (addr p)).symm
  · intro p k
    rw [root_off_of_cell S g (p,k) (addr p)]
    change 1 * (S.D.vel (S.D.slot (row p) k) * (g.1 : ℝ) + S.D.off (S.D.slot (row p) k) - g.2) = _
    unfold rootOff; ring
  · intro p q k l
    rw [root_same_of_cells S g (p,k) (q,l) (addr p) (addr q)]
    exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
end

/-! ## Uniform lattice origins for an actual finite sample -/

section
/-- The exact one-dimensional axis used for both origin coordinates. -/
def rootAxis (L : ℕ) : Finset ℤ := Icc (-(L : ℤ)-2) ((L : ℤ)+2)

def rootWindow (L : ℕ) : Finset Cell := rootAxis L ×ˢ rootAxis L

@[simp] theorem rootAxis_card (L : ℕ) : (rootAxis L).card = 2*L+5 := by rw [rootAxis, Int.card_Icc]; omega

@[simp] theorem rootWindow_card (L : ℕ) : (rootWindow L).card = (2*L+5)^2 := by
  rw [rootWindow, card_product, rootAxis_card, sq]

theorem rootWindow_nonempty (L : ℕ) : (rootWindow L).Nonempty := by
  rw [← card_pos, rootWindow_card]; positivity

theorem rootWindow_card_le {L : ℕ} (hL : 1 ≤ L) : ((rootWindow L).card : ℝ) ≤ 49*(L : ℝ)^2 := by
  rw [rootWindow_card]
  exact_mod_cast (Nat.pow_le_pow_left (by omega : 2*L+5 ≤ 7*L) 2).trans_eq (by ring : (7*L)^2 = 49*L^2)

/-- Normalized sum, with the equal weight attached to each lattice origin. -/
def rootMean (L : ℕ) (f : Cell → ℝ) : ℝ := (∑ g ∈ rootWindow L, f g) / (rootWindow L).card

variable {gap c B : ℝ} (S : Restart.Sample gap c B)

def sampleMean (F : Code → ℝ) : ℝ := rootMean S.L (fun g => F (rootCode S g))

/-- The finite rooted probability law, including repeated atoms with their
correct multiplicities. -/
def rootLaw : ProbabilityMeasure Code :=
  ⟨((rootWindow S.L).card : ℝ≥0∞)⁻¹ • ∑ g ∈ rootWindow S.L, Measure.dirac (rootCode S g), ⟨by
    simp only [Measure.smul_apply, Measure.finsetSum_apply, measure_univ, sum_const, nsmul_eq_mul,
      mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (rootWindow_nonempty S.L).card_pos.ne') (by finiteness)⟩⟩

private theorem codeSingle : MeasurableSingletonClass Code := by
  let : MeasurableSingletonClass Tile := inferInstance
  let : MeasurableSingletonClass (Cell → Tile) := Pi.instMeasurableSingletonClass (X := fun _ : Cell => Tile)
  exact Prod.instMeasurableSingletonClass

theorem integral_rootLaw (F : Code → ℝ) : ∫ x, F x ∂(rootLaw S : Measure Code) = sampleMean S F := by
  let : MeasurableSingletonClass Code := codeSingle
  rw [rootLaw, ProbabilityMeasure.coe_mk, integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, sampleMean,
      rootMean, div_eq_inv_mul]
  · exact fun _ _ => integrable_dirac (by finiteness)

/-- The full half-open-cell image fits in the sampling window, including
negative sites and sites on the boundary of the closed source box. -/
theorem siteCell_mem_rootWindow (r : S.R) : siteCell S r ∈ rootWindow S.L := by
  have bd : max |(S.D.pos r).1-0| |(S.D.pos r).2-0| ≤ (S.L : ℝ)/2 := S.good.box r
  simp only [sub_zero] at bd
  have axis {z : ℝ} (hz : |z| ≤ (S.L : ℝ)/2) : ⌊z⌋ ∈ rootAxis S.L := by
    obtain ⟨lo,hi⟩ := abs_le.mp hz
    apply mem_Icc.mpr
    constructor
    · apply Int.le_floor.2
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) S.L]
    · have upper : (⌊z⌋ : ℝ) ≤ (S.L : ℝ)+2 := by linarith [Int.floor_le z, Nat.cast_nonneg (α := ℝ) S.L]
      exact_mod_cast upper
  exact mem_product.2 ⟨axis ((le_max_left ..).trans bd), axis ((le_max_right ..).trans bd)⟩

/-- The root is live at precisely the origins in the image of the row set. -/
theorem rootWindow_live_filter :
    (rootWindow S.L).filter (fun g => (rootCode S g).live 0 = true) = univ.image (siteCell S) := by
  ext g
  simp only [mem_filter, root_live_iff, add_zero, mem_image, mem_univ, true_and, and_iff_right_iff_imp]
  rintro ⟨r,rfl⟩; exact siteCell_mem_rootWindow S r

/-- Exactly one rooted occurrence of every true site. -/
theorem rootWindow_live_card : ((rootWindow S.L).filter (fun g => (rootCode S g).live 0 = true)).card =
    Fintype.card S.R := by rw [rootWindow_live_filter, card_image_of_injective _ (siteCell_injective S), card_univ]

def liveAtZero (x : Code) : ℝ := if x.live 0 = true then 1 else 0

theorem continuous_liveAtZero : Continuous liveAtZero := by
  let f (b : Bool) : ℝ := if b = true then 1 else 0
  have h : Continuous (fun x : Code => x.live 0) := by unfold Code.live; fun_prop
  exact (continuous_of_discreteTopology : Continuous f).comp h

theorem sampleMean_live_exact : sampleMean S liveAtZero = (Fintype.card S.R : ℝ) / (rootWindow S.L).card := by
  simp only [sampleMean, rootMean, liveAtZero, sum_boole, rootWindow_live_card]

/-- Explicit absolute constant independent of side length. -/
theorem sampleMean_live_lower : c / 49 ≤ sampleMean S liveAtZero := by
  rw [sampleMean_live_exact]
  have hN : 0 < ((rootWindow S.L).card : ℝ) := by exact_mod_cast (rootWindow_nonempty S.L).card_pos
  by_cases hc : 0 ≤ c
  · rw [div_le_div_iff₀ (by norm_num) hN]
    have hcN := rootWindow_card_le S.good.one_le
    calc
      _ ≤ c * (49*(S.L : ℝ)^2) := mul_le_mul_of_nonneg_left hcN hc
      _ = (c*(S.L : ℝ)^2)*49 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right S.good.rows (by norm_num)
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (by norm_num)).trans (by positivity)

theorem integral_rootLaw_live_lower : c / 49 ≤ ∫ x, liveAtZero x ∂(rootLaw S : Measure Code) := by
  rw [integral_rootLaw]; exact sampleMean_live_lower S
end

/-! ## Boundary of the exact rooting windows -/

open scoped symmDiff

private theorem axis_sdiff (L : ℕ) (d : ℤ) :
    ((d +ᵥ rootAxis L) \ rootAxis L).card ≤ d.natAbs := by
  let lo := if 0 ≤ d then (L:ℤ)+3 else -(L:ℤ)-2+d
  let hi := if 0 ≤ d then (L:ℤ)+2+d else -(L:ℤ)-3
  calc
    _ ≤ (Icc lo hi).card := by
      apply card_le_card; intro p hp
      obtain ⟨mem,notmem⟩ := mem_sdiff.1 hp
      obtain ⟨a,ha,e⟩ := mem_vadd_finset.1 mem
      change d+a = p at e
      simp only [rootAxis,mem_Icc] at ha notmem
      apply mem_Icc.2; unfold lo hi; split <;> omega
    _ = _ := by rw [Int.card_Icc]; unfold lo hi; split <;> omega

theorem rootWindow_boundary_card (L : ℕ) (g : Cell) :
    ((g +ᵥ rootWindow L) ∆ rootWindow L).card ≤ 2 * (g.1.natAbs + g.2.natAbs) * (2*L+5) := by
  let A := rootAxis L
  let T := g.1 +ᵥ A
  let Y := g.2 +ᵥ A
  have shifted : g +ᵥ rootWindow L = T ×ˢ Y := by
    ext p
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩ := mem_vadd_finset.1 h
      obtain ⟨hx,hy⟩ := mem_product.1 hq
      exact mem_product.2 ⟨mem_vadd_finset.2 ⟨q.1,hx,rfl⟩, mem_vadd_finset.2 ⟨q.2,hy,rfl⟩⟩
    · intro h
      obtain ⟨ht,hy⟩ := mem_product.1 h
      obtain ⟨t,ht,et⟩ := mem_vadd_finset.1 ht
      obtain ⟨y,hy,ey⟩ := mem_vadd_finset.1 hy
      exact mem_vadd_finset.2 ⟨(t,y),mem_product.2 ⟨ht,hy⟩,Prod.ext et ey⟩
  have oneSide : ((g +ᵥ rootWindow L) \ rootWindow L).card ≤ (g.1.natAbs+g.2.natAbs) * (2*L+5) := calc
    _ ≤ (((T \ A) ×ˢ Y) ∪ (T ×ˢ (Y \ A))).card := by
      apply card_le_card
      rw [shifted]
      intro p hp
      obtain ⟨h,hn⟩ := mem_sdiff.1 hp
      obtain ⟨ht,hy⟩ := mem_product.1 h
      by_cases hx : p.1 ∈ A
      · exact mem_union_right _ (mem_product.2 ⟨ht,mem_sdiff.2 ⟨hy,fun e => hn (mem_product.2 ⟨hx,e⟩)⟩⟩)
      · exact mem_union_left _ (mem_product.2 ⟨mem_sdiff.2 ⟨ht,hx⟩,hy⟩)
    _ ≤ ((T \ A) ×ˢ Y).card + (T ×ˢ (Y \ A)).card := card_union_le ..
    _ ≤ _ := by
      simp only [card_product, T, Y, card_vadd_finset, A, rootAxis_card]
      rw [add_mul g.1.natAbs g.2.natAbs, mul_comm g.2.natAbs]
      gcongr <;> exact axis_sdiff L _
  have equalSides : (rootWindow L \ (g +ᵥ rootWindow L)).card = ((g +ᵥ rootWindow L) \ rootWindow L).card := by
    rw [card_sdiff, card_sdiff, card_vadd_finset, inter_comm]
  rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff, equalSides]
  exact (add_le_add oneSide oneSide).trans_eq (by ring)

/-- The symmetric-difference-to-volume ratio tends to zero for *every*
lattice shift on precisely the boxes used by `rootLaw`. -/
theorem tendsto_rootWindow_boundary (g : Cell) :
    Tendsto (fun L : ℕ => (((g +ᵥ rootWindow L) ∆ rootWindow L).card : ℝ) / (rootWindow L).card)
      atTop (𝓝 0) := by
  let K : ℝ := (2 * (g.1.natAbs + g.2.natAbs) : ℕ)
  have grow : Tendsto (fun L : ℕ => ((2*L+5 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => by exact_mod_cast (by omega : ∀ L : ℕ, L ≤ 2*L+5) _) tendsto_natCast_atTop_atTop
  refine squeeze_zero (fun _ => by positivity) (fun L => ?_) (grow.const_div_atTop K)
  have bd : (((g +ᵥ rootWindow L) ∆ rootWindow L).card : ℝ) ≤ K*((2*L+5 : ℕ) : ℝ) := by
    dsimp only [K]; exact_mod_cast rootWindow_boundary_card L g
  have pos : 0 < ((2*L+5 : ℕ) : ℝ) := by positivity
  rw [rootWindow_card, Nat.cast_pow]
  calc
    _ ≤ (K * ((2*L+5 : ℕ) : ℝ)) / ((2*L+5 : ℕ) : ℝ)^2 := div_le_div_of_nonneg_right bd (by positivity)
    _ = _ := by field_simp

/-! ## Global distinct-name strip bill before taking a limit -/

section
variable {gap c B : ℝ} (S : Restart.Sample gap c B)

/-- The original name read in the new lab. -/
def rootWire (g : Cell) (i : Flag) : Option S.W := wireAt S (Code.moveFlag g i)

theorem rootWire_eq_some_iff (g : Cell) (i : Flag) (w : S.W) : rootWire S g i = some w ↔
    ∃ r, siteCell S r = g+i.1 ∧ S.D.slot r i.2 = w := wireAt_eq_some_iff S _ _

theorem root_live_iff_wire (g : Cell) (i : Flag) : (rootCode S g).live i.1 = true ↔
    ∃ w, rootWire S g i = some w := by simp_all [root_live_iff, rootWire_eq_some_iff]

theorem root_same_iff_wire (g : Cell) (i j : Flag) : (rootCode S g).same i j = true ↔
    ∃ w, rootWire S g i = some w ∧ rootWire S g j = some w := by
  change decide _ = true ↔ _
  rw [decide_eq_true_eq]; rfl

theorem root_off_of_wire (g : Cell) (i : Flag) {w : S.W} (h : rootWire S g i = some w) :
    (rootCode S g).off i = rootOff S g w := by
  obtain ⟨r,hr,rfl⟩ := (rootWire_eq_some_iff S g i w).1 h
  exact root_off_of_cell S g i hr

/-- The set of names in the open intercept strip in the translated lab. -/
def stripWires (g : Cell) (M : ℝ) : Finset S.W := univ.filter fun w => |rootOff S g w| < M

@[simp] theorem mem_stripWires (g : Cell) (M : ℝ) (w : S.W) :
    w ∈ stripWires S g M ↔ |rootOff S g w| < M := by simp [stripWires]

/-- Integer height origins for a single affine wire at a fixed time. The
ambient finite axis can be arbitrary, and `M` need not be integral. -/
theorem strip_axis_card_le (A : Finset ℤ) (u : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ((A.filter (fun y : ℤ => |u-(y:ℝ)| < M)).card : ℝ) ≤ 2*M+2 := by
  let lo := ⌊u-M⌋
  let hi := ⌊u+M⌋
  have ord : lo ≤ hi := Int.floor_mono (by linarith)
  have sub : A.filter (fun y : ℤ => |u-(y:ℝ)| < M) ⊆ Icc lo hi := by
    intro y hy
    obtain ⟨a,b⟩ := abs_lt.1 (mem_filter.1 hy).2
    refine mem_Icc.2 ⟨?_,Int.le_floor.2 (by linarith)⟩
    simpa only [Int.floor_intCast] using (Int.floor_mono (by linarith : u-M ≤ (y:ℝ)))
  have len : (((Icc lo hi).card : ℕ) : ℤ) = hi+1-lo := by rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
  calc
    _ ≤ ((Icc lo hi).card : ℝ) := by exact_mod_cast card_le_card sub
    _ = (hi : ℝ)+1-lo := by exact_mod_cast len
    _ ≤ _ := by dsimp only [hi, lo]; linarith [Int.floor_le (u+M), Int.lt_floor_add_one (u-M)]

/-- Fubini on finite sets: first charge a name, then choose the time origin,
then count admissible integer heights. -/
theorem sum_stripWires_eq (M : ℝ) :
    ∑ g ∈ rootWindow S.L, ((stripWires S g M).card : ℝ) =
      ∑ w : S.W, ∑ t ∈ rootAxis S.L, (((rootAxis S.L).filter (fun y : ℤ =>
        |S.D.off w + S.D.vel w * (t : ℝ) - (y : ℝ)| < M)).card : ℝ) := by
  calc
    _ = ∑ g ∈ rootWindow S.L, ∑ w : S.W, if |rootOff S g w| < M then (1:ℝ) else 0 := by
      simp only [sum_boole, stripWires]
    _ = ∑ w : S.W, ∑ g ∈ rootWindow S.L, if |rootOff S g w| < M then (1:ℝ) else 0 := sum_comm
    _ = _ := by
      simp only [rootWindow, sum_product, rootOff]
      apply sum_congr rfl; intro w _
      apply sum_congr rfl; intro t _
      exact sum_boole (fun y : ℤ => |S.D.off w + S.D.vel w * (t : ℝ) - (y : ℝ)| < M) _

theorem sum_stripWires_le {M : ℝ} (hM : 0 ≤ M) :
    ∑ g ∈ rootWindow S.L, ((stripWires S g M).card : ℝ) ≤
      (Fintype.card S.W : ℝ) * (rootAxis S.L).card * (2*M+2) := by
  rw [sum_stripWires_eq]
  calc
    _ ≤ ∑ _w : S.W, ∑ _t ∈ rootAxis S.L, (2*M+2) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => strip_axis_card_le _ _ hM
    _ = _ := by simp only [sum_const, nsmul_eq_mul, card_univ, mul_assoc]

/-- The normalized global bill, uniform in the sample, with absolute
constant **one**. Only `card W ≤ B*L` is used here; no regularity of the
positions or distribution of the slopes is needed for the estimate. -/
theorem rootMean_stripWires_le {M : ℝ} (hM : 0 ≤ M) :
    rootMean S.L (fun g => ((stripWires S g M).card : ℝ)) ≤ B*(M+1) := by
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt S.good.one_le)
  have hB := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans S.good.wires) hL
  have axis : 2*(S.L : ℝ) ≤ (rootAxis S.L).card := by rw [rootAxis_card]; push_cast; linarith
  have wireArea : (Fintype.card S.W : ℝ)*2 ≤ B*(rootAxis S.L).card := calc
    _ ≤ B*S.L*2 := mul_le_mul_of_nonneg_right S.good.wires (by norm_num)
    _ = B*(2*S.L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left axis hB
  rw [rootMean, div_le_iff₀ (by exact_mod_cast (rootWindow_nonempty S.L).card_pos)]
  calc
    _ ≤ _ := sum_stripWires_le S hM
    _ = ((Fintype.card S.W : ℝ)*2)*(rootAxis S.L).card*(M+1) := by ring
    _ ≤ (B*(rootAxis S.L).card)*(rootAxis S.L).card*(M+1) := by gcongr
    _ = _ := by rw [rootWindow, card_product, Nat.cast_mul]; ring
end

/-! ## From code-only witnesses to the uniform distinct-wire estimate -/

section
variable {gap c B : ℝ} (S : Restart.Sample gap c B)

/-- Subset of the global name strip actually read in `F`. -/
def seenStripWires (g : Cell) (M : ℝ) (F : Finset Flag) : Finset S.W :=
  (stripWires S g M).filter fun w => ∃ i ∈ F, rootWire S g i = some w

/-- Assign a label to every eligible flag. If sharing a label forces the
same-name bit, a distinct witness cannot exceed the supply of labels. -/
theorem distinct_le_labels {α : Type*} (x : Code) (M : ℝ) (F : Finset Flag)
    (W : Finset α) (R : Flag → α → Prop)
    (supply : ∀ i ∈ F, x.live i.1 = true → |x.off i| < M → ∃ w ∈ W, R i w)
    (same : ∀ i j w, R i w → R j w → x.same i j = true) :
    distinct x M F ≤ W.card := by
  obtain ⟨A,sub,h,le⟩ := (le_distinct_iff x M F _).mp le_rfl
  choose f hf hr using fun i : A => supply i (sub i.property) (h.1 _ i.property).1 (h.1 _ i.property).2
  have inj : Function.Injective f := by
    intro i j e; apply Subtype.ext; by_contra ne
    exact Bool.eq_false_iff.mp (h.2 i.property j.property ne) (same i j _ (hr i) (e.symm ▸ hr j))
  have maps : Set.MapsTo f (univ : Finset A) W := fun i _ => hf i
  exact le.trans (by simpa only [card_univ,Fintype.card_coe] using card_le_card_of_injOn f maps inj.injOn)

/-- Expectation of the code-only distinct count, on *any* prescribed local
flag window (e.g. `l.toFinset` for any list `l`). -/
theorem integral_rootLaw_distinct_le {M : ℝ} (hM : 0 ≤ M) (F : Finset Flag) :
    ∫ x, (distinct x M F : ℝ) ∂(rootLaw S : Measure Code) ≤ B*(M+1) := by
  rw [integral_rootLaw]
  refine le_trans ?_ (rootMean_stripWires_le S hM)
  refine div_le_div_of_nonneg_right (sum_le_sum fun g _ => Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  refine distinct_le_labels _ _ _ _ (fun i w => rootWire S g i = some w) ?_
    (fun i j w hi hj => (root_same_iff_wire S g i j).mpr ⟨w,hi,hj⟩)
  intro i _ live off
  obtain ⟨w,hw⟩ := (root_live_iff_wire S g i).mp live
  exact ⟨w,(mem_stripWires S g M w).mpr (root_off_of_wire S g i hw ▸ off),hw⟩
end

/-! ## Openness of the distinct-name tests -/

private theorem isOpen_liveBit (p : Cell) : IsOpen {x : Code | x.live p = true} := by
  have hc : Continuous (fun x : Code => x.live p) := by unfold Code.live; fun_prop
  exact hc.isOpen_preimage {true} (isOpen_discrete _)

private theorem isOpen_negativeBit (i j : Flag) : IsOpen {x : Code | x.same i j = false} := by
  have hc : Continuous (fun x : Code => x.same i j) := by unfold Code.same; fun_prop
  exact hc.isOpen_preimage {false} (isOpen_discrete _)

private theorem isOpen_abs_off_lt (i : Flag) (M : ℝ) : IsOpen {x : Code | |x.off i| < M} := by
  have hc : Continuous (fun x : Code => x.off i) := by unfold Code.off Code.pos Code.vel Code.loc; fun_prop
  exact isOpen_lt hc.abs continuous_const

theorem isOpen_finsetWitness (M : ℝ) (A : Finset Flag) : IsOpen {x : Code | FinsetWitness x M A} := by
  refine isOpen_iff_eventually.2 fun x hx => ?_
  have used : ∀ᶠ y : Code in 𝓝 x, ∀ i ∈ A, y.live i.1 = true ∧ |y.off i| < M :=
    (eventually_all_finset A).2 fun i hi =>
      ((isOpen_liveBit i.1).inter (isOpen_abs_off_lt i M)).mem_nhds (hx.1 i hi)
  have neg : ∀ᶠ y : Code in 𝓝 x, ∀ i ∈ A, ∀ j ∈ A, i ≠ j → y.same i j = false := by
    apply (eventually_all_finset A).2; intro i hi
    apply (eventually_all_finset A).2; intro j hj
    by_cases e : i = j
    · exact .of_forall fun _ ne => (ne e).elim
    · have bit : ∀ᶠ y : Code in 𝓝 x, y.same i j = false := (isOpen_negativeBit i j).mem_nhds (hx.2 hi hj e)
      exact bit.mono fun _ ny _ => ny
  filter_upwards [used,neg] with y u n
  exact ⟨u,fun i hi j hj ne => n i hi j hj ne⟩

theorem isOpen_le_distinct (M : ℝ) (F : Finset Flag) (n : ℕ) :
    IsOpen {x : Code | n ≤ distinct x M F} := by
  refine isOpen_iff_forall_mem_open.2 fun x h => ?_
  obtain ⟨A,sub,w,size⟩ := (le_distinct_iff x M F n).1 h
  exact ⟨_,fun y wy => (le_distinct_iff y M F n).2 ⟨A,sub,wy,size⟩, isOpen_finsetWitness M A, w⟩

theorem lowerSemicontinuous_distinct (M : ℝ) (F : Finset Flag) :
    LowerSemicontinuous fun x => distinct x M F := by
  apply lowerSemicontinuous_iff_isOpen_preimage.2
  intro n; exact isOpen_le_distinct M F (n+1)

theorem lowerSemicontinuous_real_distinct (M : ℝ) (F : Finset Flag) :
    LowerSemicontinuous fun x => (distinct x M F : ℝ) :=
  (continuous_of_discreteTopology : Continuous (Nat.cast : ℕ → ℝ)).comp_lowerSemicontinuous
    (lowerSemicontinuous_distinct M F) Nat.mono_cast
end E101.Process
