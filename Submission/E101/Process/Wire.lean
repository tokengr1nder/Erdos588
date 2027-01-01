/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Submission.E101.Process.Valid

@[expose] public noncomputable section

/-! # First representatives of the used wire names

The fixed rank enumerates *flags*, not metric wires. At each rank look only at
live bits and equality bits to earlier live flags. The resulting sparse enumeration
has no dummy wire, in particular on an empty code. All measurability statements
hold on the full code space; the name laws are needed for correctness, not for
choosing a measurable version on a conull set.
-/

namespace E101.Process
-- Use the existing product σ-algebra without importing the orbit-limit construction.
/-- The name portion of validity; these fields have the `root_same_*` signatures. -/
structure NameLaw (x : Code) : Prop where
  refl_iff (i : Flag) : x.same i i = true ↔ x.live i.1 = true
  symm (i j : Flag) : x.same i j = x.same j i
  trans {i j k : Flag} (hij : x.same i j = true) (hjk : x.same j k = true) : x.same i k = true
  same_data {i j : Flag} (hij : x.same i j = true) :
    x.live i.1 = true ∧ x.live j.1 = true ∧ x.vel i = x.vel j ∧ x.off i = x.off j

/-- Read the cells in the fixed denumerable pairing order and the four roles in order. -/
def flagRank : Flag ≃ ℕ :=
  ((Denumerable.eqv Cell).prodCongr (Equiv.refl Role)).trans (Nat.divModEquiv 4).symm

/-- A live flag, with no earlier live flag reading its name. -/
def isRep (x : Code) (i : Flag) : Prop :=
  x.live i.1 = true ∧ ∀ n : Fin (flagRank i),
    ¬(x.live (flagRank.symm n).1 = true ∧ x.same i (flagRank.symm n) = true)

instance (x : Code) (i : Flag) : Decidable (isRep x i) := by unfold isRep; infer_instance

abbrev Rep (x : Code) := {i : Flag // isRep x i}

theorem isRep_iff (x : Code) (i : Flag) : isRep x i ↔ x.live i.1 = true ∧
    ∀ j, x.live j.1 = true → x.same i j = true → flagRank i ≤ flagRank j := by
  constructor
  · rintro ⟨hi, h⟩; refine ⟨hi, fun j hj hij ↦ le_of_not_gt fun lt ↦ ?_⟩
    exact h ⟨flagRank j, lt⟩ (by simpa only [Equiv.symm_apply_apply] using And.intro hj hij)
  · rintro ⟨hi, h⟩; refine ⟨hi, fun n ⟨hj, hij⟩ ↦ n.isLt.not_ge ?_⟩
    simpa only [Equiv.apply_symm_apply] using h _ hj hij

private theorem clopen_live (p : Cell) : IsClopen {x : Code | x.live p = true} :=
  (isClopen_discrete {true}).preimage (show Continuous (fun x : Code ↦ x.live p) by unfold Code.live; fun_prop)

private theorem clopen_same (i j : Flag) : IsClopen {x : Code | x.same i j = true} :=
  (isClopen_discrete {true}).preimage (show Continuous (fun x : Code ↦ x.same i j) by unfold Code.same; fun_prop)

/-- In fact only a finite prefix of the occupancy and name coordinates is tested. -/
theorem isClopen_isRep (i : Flag) : IsClopen {x : Code | isRep x i} := by
  apply (clopen_live i.1).inter
  change IsClopen {x : Code | ∀ n : Fin (flagRank i),
    ¬(x.live (flagRank.symm n).1 = true ∧ x.same i (flagRank.symm n) = true)}
  rw [Set.ofPred_forall]; apply isClopen_iInter_of_finite
  intro n; exact ((clopen_live (flagRank.symm n).1).inter (clopen_same i (flagRank.symm n))).compl

theorem measurableSet_isRep (i : Flag) : MeasurableSet {x : Code | isRep x i} :=
  (isClopen_isRep i).isOpen.measurableSet

@[fun_prop] theorem measurable_isRep (i : Flag) : Measurable (fun x : Code ↦ isRep x i) :=
  measurableSet_setOfPred.mp (measurableSet_isRep i)

/-! A total measurable selector for transporting marks indexed by flags. On arbitrary
ill-formed codes it still returns a flag: `i` itself is a candidate fallback. -/

def candidates (x : Code) (i : Flag) : Set Flag := {j | j = i ∨ x.live j.1 = true ∧ x.same i j = true}

noncomputable def repOf (x : Code) (i : Flag) : Flag :=
  Function.argminOn flagRank (candidates x i) ⟨i, Or.inl rfl⟩

private theorem repOf_mem (x : Code) (i : Flag) : repOf x i ∈ candidates x i := Function.argminOn_mem ..

private theorem repOf_le {x : Code} {i j : Flag} (hj : j ∈ candidates x i) :
    flagRank (repOf x i) ≤ flagRank j := Function.argminOn_le _ _ hj

private theorem repOf_eq_iff (x : Code) (i j : Flag) : repOf x i = j ↔
    j ∈ candidates x i ∧ ∀ k ∈ candidates x i, flagRank j ≤ flagRank k := by
  refine ⟨fun e ↦ e ▸ ⟨repOf_mem x i, fun _ hk ↦ repOf_le hk⟩, ?_⟩
  rintro ⟨hj, h⟩; exact flagRank.injective (le_antisymm (repOf_le hj) (h _ (repOf_mem x i)))

@[fun_prop] theorem measurable_repOf (i : Flag) : Measurable (fun x : Code ↦ repOf x i) := by
  have cand (j : Flag) : Measurable (fun x ↦ j ∈ candidates x i) :=
    measurable_const.or ((measurableSet_setOfPred.mp (clopen_live j.1).isOpen.measurableSet).and
      (measurableSet_setOfPred.mp (clopen_same i j).isOpen.measurableSet))
  apply measurable_to_countable'; intro j
  change MeasurableSet {x : Code | repOf x i = j}
  simp only [repOf_eq_iff]
  exact ((cand j).and (.forall fun k ↦ (cand k).imp measurable_const)).setOf

namespace NameLaw
variable {x : Code} (h : NameLaw x)
include h

theorem same_rev {i j : Flag} (hij : x.same i j = true) : x.same j i = true := (h.symm j i).trans hij

theorem eq_of_isRep_same {i j : Flag} (hi : isRep x i) (hj : isRep x j) (e : x.same i j = true) :
    i = j := flagRank.injective (le_antisymm ((isRep_iff ..).mp hi |>.2 j hj.1 e)
      ((isRep_iff ..).mp hj |>.2 i hi.1 (h.same_rev e)))

theorem same_repOf {i : Flag} (hi : x.live i.1 = true) : x.same i (repOf x i) = true := by
  rcases repOf_mem x i with e | e
  · rw [e]; exact (h.refl_iff i).mpr hi
  · exact e.2

theorem isRep_repOf {i : Flag} (hi : x.live i.1 = true) : isRep x (repOf x i) := by
  have e := h.same_repOf hi
  exact (isRep_iff ..).mpr ⟨(h.same_data e).2.1, fun j hj ej ↦ repOf_le (Or.inr ⟨hj, h.trans e ej⟩)⟩

theorem repOf_eq_of_same {i j : Flag} (e : x.same i j = true) : repOf x i = repOf x j := by
  obtain ⟨hi, hj, _⟩ := h.same_data e
  exact h.eq_of_isRep_same (h.isRep_repOf hi) (h.isRep_repOf hj)
    (h.trans (h.same_rev (h.same_repOf hi)) (h.trans e (h.same_repOf hj)))

/-- Equality of canonical indices is an exact equality-bit test on live flags. -/
theorem same_iff_repOf_eq {i j : Flag} (hi : x.live i.1 = true) (hj : x.live j.1 = true) :
    x.same i j = true ↔ repOf x i = repOf x j := by
  refine ⟨h.repOf_eq_of_same, fun e ↦ ?_⟩
  have bit := h.same_repOf hi
  rw [e] at bit; exact h.trans bit (h.same_rev (h.same_repOf hj))

theorem same_iff_rep_eq (i j : Rep x) : x.same i j = true ↔ i = j :=
  ⟨fun e ↦ Subtype.ext (h.eq_of_isRep_same i.property j.property e), fun e ↦ e ▸ (h.refl_iff j).2 j.property.1⟩
end NameLaw
end E101.Process

/-! ## Reindexing first representatives when the origin moves -/
namespace E101.Process.NameLaw
open Code
variable {x : Code} (h : NameLaw x)
include h

theorem shift (g : Cell) : NameLaw (Code.shift g x) where
  refl_iff i := h.refl_iff (moveFlag g i)
  symm i j := h.symm (moveFlag g i) (moveFlag g j)
  trans {i j k} := h.trans (i := moveFlag g i) (j := moveFlag g j) (k := moveFlag g k)
  same_data {i j} e := by
    obtain ⟨hi, hj, hv, ho⟩ := h.same_data (i := moveFlag g i) (j := moveFlag g j) e
    exact ⟨hi, hj, hv, by simp only [shift_off, hv, ho]⟩

omit h in
theorem live_back (g : Cell) {j : Flag} (hj : x.live j.1 = true) :
    (Code.shift g x).live (moveFlag (-g) j).1 = true := by simpa [moveFlag] using hj

/-- New lab to old lab. Neither first flag has to lie in any prescribed finite box. -/
noncomputable def shiftRepEquiv (g : Cell) : Rep (Code.shift g x) ≃ Rep x := by
  let f (i : Rep (Code.shift g x)) : Rep x := ⟨_, h.isRep_repOf (i := moveFlag g i) i.property.1⟩
  let b (j : Rep x) : Rep (Code.shift g x) :=
    ⟨_, (h.shift g).isRep_repOf (i := moveFlag (-g) j) (live_back g j.property.1)⟩
  have hf (i : Rep (Code.shift g x)) : x.same (moveFlag g i) (f i) = true := h.same_repOf i.property.1
  have hb (j : Rep x) : x.same j (moveFlag g (b j)) = true := by
    have e : (Code.shift g x).same (moveFlag (-g) j) (b j) = true :=
      (h.shift g).same_repOf (live_back g j.property.1)
    simpa only [shift_same, ← moveFlag_add, neg_add_cancel, moveFlag_zero] using e
  exact ⟨f, b, fun i ↦ Subtype.ext <| (h.shift g).eq_of_isRep_same (b (f i)).property i.property
      (h.same_rev (h.trans (hf i) (hb (f i)))),
    fun j ↦ Subtype.ext <| h.eq_of_isRep_same (f (b j)).property j.property
      (h.same_rev (h.trans (hb j) (hf (b j))))⟩

theorem shiftRepEquiv_same (g : Cell) (i : Rep (Code.shift g x)) :
    x.same (moveFlag g i) (h.shiftRepEquiv g i) = true := h.same_repOf i.property.1

theorem shiftRepEquiv_vel (g : Cell) (i : Rep (Code.shift g x)) :
    (Code.shift g x).vel i = x.vel (h.shiftRepEquiv g i) :=
  (h.same_data (h.shiftRepEquiv_same g i)).2.2.1

theorem shiftRepEquiv_off (g : Cell) (i : Rep (Code.shift g x)) :
    (Code.shift g x).off i = x.off (h.shiftRepEquiv g i) + x.vel (h.shiftRepEquiv g i) * (g.1 : ℝ) - (g.2 : ℝ) := by
  obtain ⟨_, _, hv, ho⟩ := h.same_data (h.shiftRepEquiv_same g i)
  rw [shift_off, hv, ho]

/-- Canonicalizing before a move is redundant. This also gives composition of
reindexings without dependent casts between iterated shifts. -/
theorem repOf_moveFlag_repOf (g : Cell) {i : Flag} (hi : (Code.shift g x).live i.1 = true) :
    repOf x (moveFlag g (repOf (Code.shift g x) i)) = repOf x (moveFlag g i) :=
  (h.repOf_eq_of_same (i := moveFlag g i) (j := moveFlag g _) ((h.shift g).same_repOf hi)).symm
end E101.Process.NameLaw

/-! ## Nonnegative weighted sampling of used names -/
namespace E101.Process
open Set MeasureTheory
open scoped ENNReal Classical
section
namespace Code
@[fun_prop] theorem measurable_vel (i : Flag) : Measurable (fun x : Code ↦ x.vel i) := by unfold vel; fun_prop

@[fun_prop] theorem measurable_off (i : Flag) : Measurable (fun x : Code ↦ x.off i) := by
  unfold off vel pos loc; fun_prop

@[fun_prop] theorem measurable_shift (g : Cell) : Measurable (shift g) := by unfold shift; fun_prop
end Code

/-- Extended total mass of a marking, one summand per emitted flag. -/
def wireSum (x : Code) (w : Flag → ℝ≥0∞) : ℝ≥0∞ := ∑' i : Rep x, w i

theorem wireSum_eq_tsum (x : Code) (w : Flag → ℝ≥0∞) :
    wireSum x w = ∑' i : Flag, if isRep x i then w i else 0 := by
  calc wireSum x w = ∑' i, {j | isRep x j}.indicator w i := tsum_subtype _ _
       _ = _ := tsum_congr fun i ↦ by by_cases hi : isRep x i <;> simp [hi]

@[fun_prop] theorem measurable_wireSum {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Code}
    (hX : Measurable X) {w : Ω → Flag → ℝ≥0∞} (hw : ∀ i, Measurable fun z ↦ w z i) :
    Measurable fun z ↦ wireSum (X z) (w z) := by
  simp only [wireSum_eq_tsum]
  exact .tsum fun i ↦ Measurable.ite ((measurableSet_isRep i).preimage hX) (hw i) measurable_const

theorem wireSum_congr {x : Code} {w v : Flag → ℝ≥0∞} (hw : ∀ i : Rep x, w i = v i) :
    wireSum x w = wireSum x v := tsum_congr hw

theorem wireSum_mono {x : Code} {w v : Flag → ℝ≥0∞} (hw : ∀ i : Rep x, w i ≤ v i) :
    wireSum x w ≤ wireSum x v := ENNReal.tsum_le_tsum hw

theorem wireSum_const_mul (x : Code) (C : ℝ≥0∞) (w : Flag → ℝ≥0∞) :
    wireSum x (fun i ↦ C * w i) = C * wireSum x w := ENNReal.tsum_mul_left

theorem wireSum_finsetSum {ι : Type*} (x : Code) (s : Finset ι) (w : ι → Flag → ℝ≥0∞) :
    wireSum x (fun i ↦ ∑ a ∈ s, w a i) = ∑ a ∈ s, wireSum x (w a) :=
  Summable.tsum_finsetSum (f := fun a (i : Rep x) ↦ w a i) fun _ _ ↦ ENNReal.summable

variable {x : Code}

/-- Transport using equality of weights on matched representatives only. There
is no condition on skipped flags, and both sides may be infinite. -/
theorem wireSum_shift (h : NameLaw x) (g : Cell) {u w : Flag → ℝ≥0∞}
    (hw : ∀ i : Rep (Code.shift g x), u i = w (h.shiftRepEquiv g i)) :
    wireSum (Code.shift g x) u = wireSum x w :=
  (tsum_congr hw).trans ((h.shiftRepEquiv g).tsum_eq (fun j : Rep x ↦ w j))
end

/-! ## Weighted intercept strips -/

/-- Count only representatives with intercept in `s`, retaining their weights. -/
def wireStrip (x : Code) (s : Set ℝ) (w : Flag → ℝ≥0∞) : ℝ≥0∞ :=
  wireSum x fun i ↦ if x.off i ∈ s then w i else 0

def unitStrip (x : Code) (k : ℤ) (w : Flag → ℝ≥0∞) : ℝ≥0∞ := wireStrip x (Ico (k : ℝ) (k + 1)) w

@[fun_prop] theorem measurable_wireStrip {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Code}
    (hX : Measurable X) {s : Set ℝ} (hs : MeasurableSet s) {w : Ω → Flag → ℝ≥0∞}
    (hw : ∀ i, Measurable fun z ↦ w z i) : Measurable fun z ↦ wireStrip (X z) s (w z) :=
  measurable_wireSum hX fun i ↦ Measurable.ite (hs.preimage ((Code.measurable_off i).comp hX)) (hw i) measurable_const

theorem wireStrip_shift {x : Code} (h : NameLaw x) (g : Cell) (s : Set ℝ) {u w : Flag → ℝ≥0∞}
    (hw : ∀ i : Rep (Code.shift g x), u i = w (h.shiftRepEquiv g i)) :
    wireStrip (Code.shift g x) s u =
      wireSum x (fun j ↦ if x.off j + x.vel j * (g.1 : ℝ) - (g.2 : ℝ) ∈ s then w j else 0) := by
  apply wireSum_shift h g; intro i; rw [h.shiftRepEquiv_off, hw]

theorem wireStrip_shift_vertical {x : Code} (h : NameLaw x) (b : ℤ) (s : Set ℝ) {u w : Flag → ℝ≥0∞}
    (hw : ∀ i : Rep (Code.shift (0,b) x), u i = w (h.shiftRepEquiv (0,b) i)) :
    wireStrip (Code.shift (0,b) x) s u = wireStrip x ((fun t ↦ t - (b : ℝ)) ⁻¹' s) w := by
  rw [wireStrip_shift h (0,b) s hw]; simp [wireStrip]

theorem unitStrip_shift_vertical {x : Code} (h : NameLaw x) (b k : ℤ) {u w : Flag → ℝ≥0∞}
    (hw : ∀ i : Rep (Code.shift (0,b) x), u i = w (h.shiftRepEquiv (0,b) i)) :
    unitStrip (Code.shift (0,b) x) k u = unitStrip x (k + b) w := by
  unfold unitStrip; rw [wireStrip_shift_vertical h b _ hw]; congr 1; ext t
  simp only [Set.mem_preimage, mem_Ico, Int.cast_add]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

theorem unitStrip_eq_floor (x : Code) (k : ℤ) (w : Flag → ℝ≥0∞) :
    unitStrip x k w = wireSum x (fun i ↦ if ⌊x.off i⌋ = k then w i else 0) := by
  simp only [unitStrip, wireStrip, Int.floor_eq_iff, mem_Ico]

/-- Includes empty/reversed slabs and bins at negative heights. -/
theorem wireStrip_Ico_eq_sum_unitStrip (x : Code) (a b : ℤ) (w : Flag → ℝ≥0∞) :
    wireStrip x (Ico (a : ℝ) (b : ℝ)) w = ∑ k ∈ Finset.Ico a b, unitStrip x k w := by
  simp only [unitStrip_eq_floor, ← wireSum_finsetSum, wireStrip]
  apply wireSum_congr; intro i
  rw [Finset.sum_ite_eq (Finset.Ico a b) ⌊x.off i⌋ (fun _ ↦ w i)]
  simp only [mem_Ico, Finset.mem_Ico, Int.le_floor, Int.floor_lt]

/-! ## Identification with the finite distinct-name budget -/
open Finset

/-- Extended number of used names with `|off| < M`. In particular `M` is
not rounded and endpoints are excluded, just as in `FinsetWitness`. -/
def stripCount (x : Code) (M : ℝ) : ℝ≥0∞ := wireStrip x {r | |r| < M} fun _ ↦ 1

@[fun_prop] theorem measurable_stripCount (M : ℝ) : Measurable (fun x ↦ stripCount x M) :=
  measurable_wireStrip measurable_id (measurableSet_lt measurable_id.abs measurable_const) fun _ ↦ measurable_const

theorem stripCount_eq_tsum (x : Code) (M : ℝ) :
    stripCount x M = ∑' i : Flag, if isRep x i ∧ |x.off i| < M then 1 else 0 := by
  rw [stripCount, wireStrip, wireSum_eq_tsum]; apply tsum_congr; intro i
  by_cases hi : isRep x i <;> simp [hi]

theorem stripCount_eq_count (x : Code) (M : ℝ) :
    stripCount x M = Measure.count {i : Flag | isRep x i ∧ |x.off i| < M} := by
  rw [stripCount_eq_tsum, Measure.count, Measure.sum_apply _ (Set.to_countable _).measurableSet]
  apply tsum_congr; intro i; rw [Measure.dirac_apply, Set.indicator_apply]; rfl

theorem stripCount_lt_top_iff (x : Code) (M : ℝ) :
    stripCount x M < ∞ ↔ {i : Flag | isRep x i ∧ |x.off i| < M}.Finite := by
  rw [stripCount_eq_count, Measure.count_apply_lt_top]

private theorem stripCount_eq_iSup_card (x : Code) (M : ℝ) : stripCount x M =
    ⨆ F : Finset Flag, ((F.filter (fun i ↦ isRep x i ∧ |x.off i| < M)).card : ℝ≥0∞) := by
  simp only [stripCount_eq_tsum, ENNReal.tsum_eq_iSup_sum, Finset.sum_boole]

/-- There is no assumption of metric separation (or of positive gap). -/
theorem stripCount_le_iSup_distinct {x : Code} (h : NameLaw x) (M : ℝ) :
    stripCount x M ≤ ⨆ F : Finset Flag, (distinct x M F : ℝ≥0∞) := by
  rw [stripCount_eq_iSup_card]; apply iSup_mono; intro F
  apply Nat.cast_le.mpr; apply (le_distinct_iff ..).mpr
  refine ⟨_, filter_subset .., ⟨?_, ?_⟩, le_rfl⟩
  · intro i hi; obtain ⟨_, hr, lt⟩ := mem_filter.mp hi; exact ⟨hr.1, lt⟩
  · intro i hi j hj ne; exact Bool.eq_false_iff.mpr fun e ↦ ne <|
      h.eq_of_isRep_same (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1 e

theorem distinct_le_stripCount {x : Code} (h : NameLaw x) (M : ℝ) (F : Finset Flag) :
    (distinct x M F : ℝ≥0∞) ≤ stripCount x M := by
  rw [stripCount_eq_iSup_card]
  refine le_trans ?_ (le_iSup _ (F.image (repOf x)))
  refine Nat.cast_le.mpr (distinct_le_labels x M F _ (fun i j => x.same i j = true) ?_
    (fun i j k a b => h.trans a ((h.symm j k) ▸ b)))
  intro i hi live off
  have e := h.same_repOf (i := i) live
  exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ hi,h.isRep_repOf live,(h.same_data e).2.2.2 ▸ off⟩,e⟩

/-- Exact on the entire name-law locus, including infinitely many strip names. -/
theorem stripCount_eq_iSup_distinct {x : Code} (h : NameLaw x) (M : ℝ) :
    stripCount x M = ⨆ F : Finset Flag, (distinct x M F : ℝ≥0∞) :=
  le_antisymm (stripCount_le_iSup_distinct h M) (iSup_le (distinct_le_stripCount h M))

theorem stripCount_mono (x : Code) {M N : ℝ} (h : M ≤ N) : stripCount x M ≤ stripCount x N := by
  unfold stripCount wireStrip; apply wireSum_mono; intro i
  by_cases hi : |x.off i| < M
  · simp only [Set.mem_ofPred_eq, ite_eq_left hi, ite_eq_left (hi.trans_le h), le_rfl]
  · simp [hi]

/-- A sampler need only bound its marks on the representatives that survive
its own strip test. A missing representative outside that strip costs nothing. -/
theorem wireStrip_le_mul_stripCount {x : Code} {s : Set ℝ} {M : ℝ} {C : ℝ≥0∞} {w : Flag → ℝ≥0∞}
    (hs : s ⊆ {r | |r| < M}) (hw : ∀ i : Rep x, x.off i ∈ s → w i ≤ C) :
    wireStrip x s w ≤ C * stripCount x M := by
  unfold stripCount wireStrip; rw [← wireSum_const_mul]; apply wireSum_mono; intro i
  by_cases hi : x.off i ∈ s
  · simp only [ite_eq_left hi, ite_eq_left (hs hi), mul_one]; exact hw i hi
  · simp [hi]

/-! ## First moments of marked wire observations -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Code} {μ : Measure Ω}

theorem lintegral_stripCount_eq (h : ∀ᵐ z ∂μ, NameLaw (X z)) (M : ℝ) :
    ∫⁻ z, stripCount (X z) M ∂μ = ∫⁻ z, ⨆ F : Finset Flag, (distinct (X z) M F : ℝ≥0∞) ∂μ :=
  lintegral_congr_ae (h.mono fun _ hz ↦ stripCount_eq_iSup_distinct hz M)

/-- Countably many budgets give simultaneous, actual local finiteness (not
a `toReal` convention at infinity). There is no uniform-in-radius bound. -/
theorem ae_locallyFinite_reps (hX : Measurable X)
    (hb : ∀ n : ℕ, ∫⁻ z, stripCount (X z) (n : ℝ) ∂μ < ∞) :
    ∀ᵐ z ∂μ, ∀ M : ℝ, {i : Flag | isRep (X z) i ∧ |(X z).off i| < M}.Finite := by
  have hn (n : ℕ) := ae_lt_top ((measurable_stripCount (n : ℝ)).comp hX) (hb n).ne
  filter_upwards [ae_all_iff.mpr hn] with z hz M
  obtain ⟨n, lt⟩ := exists_nat_gt M
  exact ((stripCount_lt_top_iff (X z) n).mp (hz n)).subset fun _ ⟨hr, hm⟩ ↦ ⟨hr, hm.trans lt⟩

variable {s : Set ℝ} {M : ℝ} {C : ℝ≥0∞} {w : Ω → Flag → ℝ≥0∞}

theorem lintegral_wireStrip_le (hX : Measurable X) (hs : s ⊆ {r | |r| < M})
    (hw : ∀ᵐ z ∂μ, ∀ i : Rep (X z), (X z).off i ∈ s → w z i ≤ C) :
    ∫⁻ z, wireStrip (X z) s (w z) ∂μ ≤ C * ∫⁻ z, stripCount (X z) M ∂μ :=
  (lintegral_mono_ae <| hw.mono fun _ hz ↦ wireStrip_le_mul_stripCount hs hz).trans_eq
    (lintegral_const_mul C ((measurable_stripCount M).comp hX))

/-- The real observable for a box mean is genuinely `L¹`. The extended mass
is finite a.e.; using `toReal` has not silently discarded infinite samples. -/
theorem wireStrip_firstMoment (hX : Measurable X) (hs : MeasurableSet s) (sub : s ⊆ {r | |r| < M})
    (hm : ∀ i, Measurable fun z ↦ w z i) (hw : ∀ᵐ z ∂μ, ∀ i : Rep (X z), (X z).off i ∈ s → w z i ≤ C)
    (hC : C < ∞) (hb : ∫⁻ z, stripCount (X z) M ∂μ < ∞) :
    (∀ᵐ z ∂μ, wireStrip (X z) s (w z) < ∞) ∧ Integrable (fun z ↦ (wireStrip (X z) s (w z)).toReal) μ := by
  have hfin := (lintegral_wireStrip_le hX sub hw).trans_lt (ENNReal.mul_lt_top hC hb)
  have meas := measurable_wireStrip hX hs hm
  exact ⟨ae_lt_top meas hfin.ne, integrable_toReal_of_lintegral_ne_top meas.aemeasurable hfin.ne⟩

theorem unitStrip_firstMoment (hX : Measurable X) (k : ℤ) (hm : ∀ i, Measurable fun z ↦ w z i)
    (hw : ∀ᵐ z ∂μ, ∀ i : Rep (X z), w z i ≤ C) (hC : C < ∞)
    (hb : ∫⁻ z, stripCount (X z) (|(k : ℝ)| + 1) ∂μ < ∞) :
    (∀ᵐ z ∂μ, unitStrip (X z) k (w z) < ∞) ∧ Integrable (fun z ↦ (unitStrip (X z) k (w z)).toReal) μ := by
  refine wireStrip_firstMoment hX measurableSet_Ico ?_ hm (hw.mono fun z hz i _ ↦ hz i) hC hb
  intro r ⟨hl, hr⟩; change |r| < |(k : ℝ)| + 1
  rw [abs_lt]; constructor <;> linarith [le_abs_self (k : ℝ), neg_le_abs (k : ℝ)]
end

/-! ## Optional finite-source and limit-law clients of the wire API -/

theorem Valid.nameLaw {gap : ℝ} {x : Code} (h : Valid gap x) : NameLaw x :=
  ⟨h.refl_iff, h.symm, h.trans, h.same_data⟩

variable {gap c B : ℝ}

namespace IsRootLawLimit
variable {S : ℕ → Restart.Sample gap c B} {s : ℕ → ℕ} {μ : ProbabilityMeasure Code} (h : IsRootLawLimit S s μ)
include h

theorem lintegral_stripCount_le {M : ℝ} (hM : 0 ≤ M) :
    ∫⁻ x, stripCount x M ∂(μ : Measure Code) ≤ ENNReal.ofReal (B * (M + 1)) :=
  (lintegral_stripCount_eq (X := id) (h.ae_valid_patchLiftable.mono fun _ hx ↦ hx.1.nameLaw) M).trans_le
    (h.lintegral_iSup_distinct_le hM)

/-- Keep the score and *finite* strip first moments on one jointly ergodic
component. The source mean budget is not asserted on that component. -/
theorem exists_pairErgodic_wireMoments {score : Code → ℝ} (hi : Integrable score (μ : Measure Code)) :
    ∃ ν : ProbabilityMeasure Code,
      Stationary.PairErgodic (Code.shift (1,0)) (Code.shift (0,1)) (ν : Measure Code) ∧
      (∫ x, score x ∂(μ : Measure Code)) ≤ ∫ x, score x ∂(ν : Measure Code) ∧
      (∀ x ∈ (ν : Measure Code).support, Valid gap x ∧ PatchLiftable x) ∧
      (∀ M : ℝ, ∫⁻ x, stripCount x M ∂(ν : Measure Code) < ∞) := by
  obtain ⟨ν, he, hs, hull, hc⟩ := h.exists_pairErgodic
    (fun n : ℕ ↦ measurable_stripCount (n : ℝ))
    (fun n ↦ (h.lintegral_stripCount_le (Nat.cast_nonneg n)).trans_lt ENNReal.ofReal_lt_top) hi
  refine ⟨ν, he, hs, fun _ hx ↦ valid_patchLiftable_of_mem_orbitTailClosure (hull 0 hx), fun M ↦ ?_⟩
  obtain ⟨n, lt⟩ := exists_nat_gt M
  exact (lintegral_mono fun x ↦ stripCount_mono x lt.le).trans_lt (hc n)
end IsRootLawLimit

/-! # Active lattice drawings

The base may include randomness or observed profiles besides the geometry.  It is
not identified with its factor `X` of named sites.  This way a mark chosen on an
extension can be read on the same base as the (possibly thinned) fourfolds.
-/
open Filter Function

instance Code.instAddAction : AddAction Cell Code where
  vadd := Code.shift
  zero_vadd := Code.shift_zero
  add_vadd := fun g k z => Code.shift_add z g k

instance Code.instMeasurableConstVAdd : MeasurableConstVAdd Cell Code := ⟨Code.measurable_shift⟩

/-- An active record of used names: a code-valued factor, not a system of
independent observations at its four roles. -/
structure IsDrawing {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω]
    (μ : Measure Ω) (gap : ℝ) (X : Ω → Code) : Prop where
  erg : Stationary.PairErgodic (((1,0) : Cell) +ᵥ ·) (((0,1) : Cell) +ᵥ ·) μ
  measurable : Measurable X
  equivariant : ∀ g : Cell, ∀ᵐ z ∂μ, X (g +ᵥ z) = Code.shift g (X z)
  valid : ∀ᵐ z ∂μ, Valid gap (X z)
  liftable : ∀ᵐ z ∂μ, PatchLiftable (X z)
  moment : ∀ M : ℝ, (∫⁻ z, stripCount (X z) M ∂μ) < ∞
  active : 0 < ∫ z, liveAtZero (X z) ∂μ

namespace IsDrawing
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [AddAction Cell Ω] [AddAction Cell Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {gap : ℝ} {X : Ω → Code} (D : IsDrawing μ gap X)
include D

/-- Pass to a law on an extension without losing the exact base law. -/
theorem comap {π : Ω' → Ω} (hπ : MeasurePreserving π ν μ)
    (erg : Stationary.PairErgodic (((1,0) : Cell) +ᵥ ·) (((0,1) : Cell) +ᵥ ·) ν)
    (he : ∀ g : Cell, ∀ᵐ y ∂ν, π (g +ᵥ y) = g +ᵥ π y) : IsDrawing ν gap (X ∘ π) where
  erg := erg
  measurable := D.measurable.comp hπ.measurable
  equivariant g := by
    filter_upwards [he g, hπ.quasiMeasurePreserving.tendsto_ae (D.equivariant g)] with y hy hy'
    exact (congrArg X hy).trans hy'
  valid := hπ.quasiMeasurePreserving.tendsto_ae D.valid
  liftable := hπ.quasiMeasurePreserving.tendsto_ae D.liftable
  moment M := by
    rw [Function.comp_def, hπ.lintegral_comp (f := fun z => stripCount (X z) M) ((measurable_stripCount M).comp D.measurable)]
    exact D.moment M
  active := by
    rw [Function.comp_def, ← integral_map hπ.measurable.aemeasurable (f := fun z => liveAtZero (X z))
      (continuous_liveAtZero.measurable.comp D.measurable).aestronglyMeasurable, hπ.map_eq]
    exact D.active

/-- There are a.s. only finitely many distinct used names in *every*
bounded intercept window, not merely in each fixed finite flag test. -/
theorem locallyFinite : ∀ᵐ z ∂μ, ∀ M : ℝ, {i : Flag | isRep (X z) i ∧ |(X z).off i| < M}.Finite :=
  ae_locallyFinite_reps D.measurable fun n => D.moment n

end IsDrawing

/-- Failure of the finite extremal estimate supplies an actual active,
metrically liftable jointly ergodic drawing. The component strip moments
are finite, not necessarily bounded by the source component's constants. -/
theorem exists_drawing_of_denseFailure (bad : DenseFailure) :
    ∃ gap > 0, ∃ ν : ProbabilityMeasure Code, IsDrawing (ν : Measure Code) gap id := by
  classical
  obtain ⟨gap,hgap,c,hc,B,_,hs⟩ := Restart.unbounded_samples_of_denseFailure bad
  choose S hS using hs
  obtain ⟨s, μ, h⟩ := exists_rootLaw_limit S (tendsto_atTop_mono hS tendsto_id)
  obtain ⟨ν,erg,hscore,hgood,hmom⟩ := h.exists_pairErgodic_wireMoments
    (continuous_liveAtZero.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have H : ∀ᵐ x ∂(ν : Measure Code), Valid gap x ∧ PatchLiftable x := by
    filter_upwards [Measure.support_mem_ae (μ := (ν : Measure Code))] with x hx using hgood x hx
  exact ⟨gap,hgap,ν,erg,measurable_id,fun _ => .of_forall fun _ => rfl,
    H.mono fun _ hz => hz.1, H.mono fun _ hz => hz.2, hmom,
    ((div_pos hc (by norm_num)).trans_le h.live_lower).trans_le hscore⟩

end E101.Process
