/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Field.Critical
public import Submission.E101.Process.Wire

@[expose] public noncomputable section

/-!
# Extendible motions of a sparse row system

Only the *tests* are finitely supported. A motion is an arbitrary real-valued
function on the slots, satisfying every row of the parent simultaneously. The
quotient is algebraic: we take no closure of the row span and impose no
continuity on the dual. No countability is needed until the Borel tests.
-/

namespace E101.Motion
open Module LinearMap Matrix Submodule Set Finset
section
abbrev Sparse (X : Type*) := X →₀ ℝ
abbrev System (J X : Type*) := J → Sparse X

variable {J X T : Type*} (R : System J X)

/-- A single evaluation slot, regarded as a test. -/
def coord (i : X) : Sparse X := Finsupp.single i 1

/-- Pair an unrestricted profile with a finitely supported test. -/
abbrev pairing (w : X → ℝ) : Dual ℝ (Sparse X) := Finsupp.linearCombination ℝ w

@[simp] theorem pairing_coord (w : X → ℝ) (i : X) : pairing w (coord i) = w i := by simp [pairing, coord]

/-- Only finite linear combinations of the parent rows. -/
def rowSpan : Submodule ℝ (Sparse X) := span ℝ (Set.range R)

abbrev Presented := Sparse X ⧸ rowSpan R

/-- Every profile killing the parent rows, in the original function coordinates. -/
def full : Submodule ℝ (X → ℝ) := (rowSpan R).dualAnnihilator.comap (Finsupp.llift ℝ ℝ ℝ X).toLinearMap

theorem mem_full_iff (w : X → ℝ) : w ∈ full R ↔ ∀ j, pairing w (R j) = 0 := by
  change (Finsupp.llift ℝ ℝ ℝ X w) ∈ (span ℝ (Set.range R)).dualAnnihilator ↔ _
  rw [← SetLike.mem_coe, coe_dualAnnihilator_span]
  exact Set.forall_mem_range

/-- In particular the dual parameterizes *all* compatible profiles, with no
boundedness, summability, or extension condition left to impose. -/
def fullEquivDual : full R ≃ₗ[ℝ] Dual ℝ (Presented R) :=
  ((Finsupp.llift ℝ ℝ ℝ X).ofSubmodules _ _
    (map_comap_eq_of_surjective (Finsupp.llift ℝ ℝ ℝ X).surjective _)).trans
    (rowSpan R).dualQuotEquivDualAnnihilator.symm

@[simp] theorem fullEquivDual_mkQ (w : full R) (b : Sparse X) :
    fullEquivDual R w ((rowSpan R).mkQ b) = pairing w.val b := rfl

theorem mem_rowSpan_iff (b : Sparse X) : b ∈ rowSpan R ↔
    ∃ d : J →₀ ℝ, Finsupp.linearCombination ℝ R d = b := by
  rw [rowSpan, ← Finsupp.range_linearCombination]; rfl

/-- An identity on all full parent motions always has a finite row certificate. -/
theorem vanishes_iff_certificate (b : Sparse X) : (∀ w : full R, pairing w.val b = 0) ↔
    ∃ d : J →₀ ℝ, Finsupp.linearCombination ℝ R d = b := by
  rw [← mem_rowSpan_iff, ← Quotient.mk_eq_zero (rowSpan R), ← Module.forall_dual_apply_eq_zero_iff ℝ]
  exact ((fullEquivDual R).surjective.forall (p := fun f => f ((rowSpan R).mkQ b) = 0)).symm

/-- Simultaneous restrictions/readings of full motions; an evaluation may itself
be any sparse real linear combination of literal slots. -/
def read (a : T → Sparse X) : full R →ₗ[ℝ] (T → ℝ) :=
  (Finsupp.llift ℝ ℝ ℝ T).symm.toLinearMap ∘ₗ
    (Finsupp.linearCombination ℝ ((rowSpan R).mkQ ∘ a)).dualMap ∘ₗ (fullEquivDual R).toLinearMap

@[simp] theorem read_apply (a : T → Sparse X) (w : full R) (i : T) :
    read R a w i = pairing w.val (a i) := by
  change fullEquivDual R w (Finsupp.linearCombination ℝ _ (Finsupp.single i 1)) = _
  rw [Finsupp.linearCombination_single, one_smul]; rfl

def readRank (a : T → Sparse X) := finrank ℝ (LinearMap.range (read R a))

/-- For finite `T` these are ordinary finite dimensions. No finite-dimensionality
hypothesis on the parent or the presented quotient is used. -/
theorem readRank_eq (a : T → Sparse X) : readRank R a =
    finrank ℝ (span ℝ (Set.range ((rowSpan R).mkQ ∘ a))) := by
  rw [readRank, read, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, LinearEquiv.finrank_map_eq, finrank_range_dualMap_eq_finrank_range,
    Finsupp.range_linearCombination]

/-- Coordinate restriction, allowing repeated slots, arbitrary order and the empty list. -/
abbrev restrictSlots (i : T → X) := read R (coord ∘ i)

@[simp] theorem restrictSlots_apply (i : T → X) (w : full R) (j : T) :
    restrictSlots R i w j = w.val (i j) := by simp [restrictSlots]

abbrev restrictionRank (i : T → X) := readRank R (coord ∘ i)
end

/-! ## Borel tests for the parent motion space -/
section
variable {Ω J X T : Type*} [MeasurableSpace Ω]

/-- Coordinatewise measurability; in particular no fixed finite support is required. -/
abbrev MeasurableSparse (b : Ω → Sparse X) := ∀ i, Measurable fun ω => b ω i

abbrev MeasurableRows (R : Ω → System J X) := ∀ j, MeasurableSparse fun ω => R ω j

private def pivot (i : X) (p : Sparse X) : Sparse X →ₗ[ℝ] Sparse X :=
  LinearMap.id - (Finsupp.lapply i).smulRight ((p i)⁻¹ • p)

private theorem pivot_ker (i : X) (p : Sparse X) (hp : p i ≠ 0) :
    ker (pivot i p) = span ℝ {p} := by
  apply le_antisymm
  · intro x hx
    change x - x i • ((p i)⁻¹ • p) = 0 at hx
    exact mem_span_singleton.mpr ⟨x i * (p i)⁻¹, (smul_smul ..).symm.trans (sub_eq_zero.mp hx).symm⟩
  · rw [span_singleton_le_iff_mem]
    change p - p i • ((p i)⁻¹ • p) = 0
    rw [smul_smul, mul_inv_cancel₀ hp, one_smul, sub_self]

private theorem pivot_test (i : X) (p b : Sparse X) (S : Set (Sparse X)) (hp : p i ≠ 0) :
    pivot i p b ∈ span ℝ (pivot i p '' S) ↔ b ∈ span ℝ (insert p S) := by
  rw [← Submodule.map_span, ← Submodule.mem_comap, comap_map_eq, pivot_ker i p hp, span_insert, sup_comm]

private theorem measurable_pivot (i : X) {p b : Ω → Sparse X}
    (hp : MeasurableSparse p) (hb : MeasurableSparse b) :
    MeasurableSparse fun ω => pivot i (p ω) (b ω) := fun k =>
  (hb k).sub ((hb i).mul ((hp i).inv.mul (hp k)))

private theorem measurable_zero [Countable X] {b : Ω → Sparse X} (hb : MeasurableSparse b) :
    Measurable fun ω => b ω = 0 := by
  have test (x : Sparse X) : x = 0 ↔ ∀ i, x i = 0 := ⟨fun h => h ▸ fun _ => rfl, fun h => Finsupp.ext h⟩
  simp_rw [test]
  exact .forall fun i => (hb i).eq_const 0

/-- Finite elimination (including zero, repeated, or redundant rows). -/
theorem measurable_mem_finite_span [Countable X] (s : Finset J) (R : Ω → System J X)
    (b : Ω → Sparse X) (hR : MeasurableRows R) (hb : MeasurableSparse b) :
    Measurable fun ω => b ω ∈ span ℝ (R ω '' (s : Set J)) := by
  classical
  induction s using Finset.induction_on generalizing R b with
  | empty => simpa using measurable_zero hb
  | insert j s _ ih =>
    let P (i : X) (ω : Ω) := pivot i (R ω j)
    have test (ω) : b ω ∈ span ℝ (R ω '' (↑(insert j s) : Set J)) ↔
        (R ω j = 0 ∧ b ω ∈ span ℝ (R ω '' (s : Set J))) ∨
        ∃ i, R ω j i ≠ 0 ∧ P i ω (b ω) ∈ span ℝ ((P i ω ∘ R ω) '' (s : Set J)) := by
      rw [Finset.coe_insert, image_insert_eq]
      constructor
      · intro h
        by_cases h0 : R ω j = 0
        · exact .inl ⟨h0, by simpa [h0] using h⟩
        · obtain ⟨i, hi⟩ : ∃ i, R ω j i ≠ 0 := by by_contra! hn; exact h0 (Finsupp.ext hn)
          exact .inr ⟨i, hi, by rw [Set.image_comp]; exact (pivot_test _ _ _ _ hi).mpr h⟩
      · rintro (⟨h0,h⟩ | ⟨i,hi,h⟩)
        · simpa [h0] using h
        · rw [Set.image_comp] at h; exact (pivot_test _ _ _ _ hi).mp h
    simp_rw [test]
    exact ((measurable_zero (hR j)).and (ih R b hR hb)).or (.exists fun i =>
      ((hR j i).eq_const 0).not.and (ih (fun ω => P i ω ∘ R ω) _
        (fun k => measurable_pivot i (hR j) (hR k)) (measurable_pivot i (hR j) hb)))

/-- Countably many choices of finite sets of row *indices* suffice. -/
theorem mem_rowSpan_iff_finite (R : System J X) (b : Sparse X) : b ∈ rowSpan R ↔
    ∃ s : Finset J, b ∈ span ℝ (R '' (s : Set J)) := by
  constructor
  · rw [mem_rowSpan_iff]
    rintro ⟨d, rfl⟩
    exact ⟨d.support, (Finsupp.mem_span_image_iff_linearCombination ℝ).mpr ⟨d, Finsupp.mem_supported_support .., rfl⟩⟩
  · rintro ⟨s, hs⟩; exact span_mono (image_subset_range ..) hs

/-- Measurable on the base itself (not just universally measurable). -/
theorem measurable_mem_rowSpan [Countable J] [Countable X] (R : Ω → System J X)
    (b : Ω → Sparse X) (hR : MeasurableRows R) (hb : MeasurableSparse b) :
    Measurable fun ω => b ω ∈ rowSpan (R ω) := by
  simp_rw [mem_rowSpan_iff_finite]
  exact .exists fun s => measurable_mem_finite_span s R b hR hb

/-- Membership in a coordinate span *after* imposing the parent equations. -/
theorem mkQ_mem_span_iff (R : System J X) (a : T → Sparse X) (s : Set T) (b : Sparse X) :
    (rowSpan R).mkQ b ∈ span ℝ (((rowSpan R).mkQ ∘ a) '' s) ↔
      b ∈ rowSpan (Sum.elim R fun i : s => a i) := by
  rw [Set.image_comp, ← Submodule.map_span, ← Submodule.mem_comap, comap_map_mkQ,
    rowSpan, rowSpan, Set.Sum.elim_range, span_union, Set.image_eq_range]

/-- The additional evaluations can vary measurably too. -/
theorem measurable_mkQ_mem_span [Countable J] [Countable X] [Countable T]
    (R : Ω → System J X) (a : Ω → T → Sparse X) (s : Set T) (b : Ω → Sparse X)
    (hR : MeasurableRows R) (ha : MeasurableRows a) (hb : MeasurableSparse b) :
    Measurable fun ω => (rowSpan (R ω)).mkQ (b ω) ∈ span ℝ (((rowSpan (R ω)).mkQ ∘ a ω) '' s) := by
  simp_rw [mkQ_mem_span_iff]
  exact measurable_mem_rowSpan _ _ (fun j => Sum.rec (motive := fun j =>
    MeasurableSparse (fun ω => Sum.elim (R ω) (fun i : s => a ω i) j)) hR (fun i => ha i) j) hb

/-- Each independent-evaluation test needed for a chart is measurable. -/
theorem measurable_linearIndepOn [Countable J] [Countable X] [Countable T]
    (R : Ω → System J X) (a : Ω → T → Sparse X) (s : Set T)
    (hR : MeasurableRows R) (ha : MeasurableRows a) :
    Measurable fun ω => LinearIndepOn ℝ ((rowSpan (R ω)).mkQ ∘ a ω) s := by
  simp_rw [linearIndepOn_iff_notMem_span]
  exact .forall fun i => measurable_const.imp
    (measurable_mkQ_mem_span R a _ (fun ω => a ω i) hR ha (ha i)).not

/-- A rank stratum can be tested with bases selected *among* the specified readings. -/
theorem basis_criterion (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    (v : T → V) (n : ℕ) :
    (FiniteDimensional K (span K (Set.range v)) ∧ finrank K (span K (Set.range v)) = n) ↔
    ∃ f : Fin n → T, LinearIndependent K (v ∘ f) ∧ ∀ j, v j ∈ span K (v '' Set.range f) := by
  classical
  constructor
  · rintro ⟨_,rfl⟩
    obtain ⟨g, hg, hsp, hli⟩ := exists_fun_fin_finrank_span_eq K (Set.range v)
    choose f hf using hg
    have he : v ∘ f = g := funext hf
    exact ⟨f, he ▸ hli, fun j => by
      rw [← Set.range_comp, he, hsp]; exact subset_span (Set.mem_range_self j)⟩
  · rintro ⟨f, hli, hall⟩
    have he : span K (v '' Set.range f) = span K (Set.range v) :=
      le_antisymm (span_mono (image_subset_range ..)) (span_le.mpr (Set.forall_mem_range.mpr hall))
    rw [← he, ← Set.range_comp]
    exact ⟨Module.Finite.span_of_finite _ (Set.finite_range _),(finrank_span_eq_card hli).trans (Fintype.card_fin n)⟩

/-- A uniform bound on the ranks of finite lists controls the entire span. -/
theorem finite_of_lists (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {r : ℕ} (X : T → V) (H : ∀ n (b : Fin n → T), finrank K (span K (Set.range (X ∘ b))) ≤ r) :
    FiniteDimensional K (span K (Set.range X)) ∧ finrank K (span K (Set.range X)) ≤ r := by
  obtain ⟨κ,b,_,he,li⟩ := exists_linearIndependent' K X
  cases finite_or_infinite κ with
  | inl h =>
    let _ := Fintype.ofFinite κ
    let e := (Fintype.equivFin κ).symm
    refine ⟨by rw [← he]; exact Module.Finite.span_of_finite _ (Set.finite_range _),?_⟩
    have h := H _ (b ∘ e)
    change finrank K (span K (Set.range ((X ∘ b) ∘ e))) ≤ r at h
    rwa [e.surjective.range_comp,he] at h
  | inr h =>
    let e : Fin (r+1) → κ := (Infinite.natEmbedding κ) ∘ Fin.val
    have hi := li.comp e ((Infinite.natEmbedding κ).injective.comp Fin.val_injective)
    have hr := H _ (b ∘ e)
    change finrank K (span K (Set.range ((X ∘ b) ∘ e))) ≤ r at hr
    rw [finrank_span_eq_card hi,Fintype.card_fin] at hr; omega

private theorem span_rank_test {V : Type*} [AddCommGroup V] [Module ℝ V] [Finite T]
    (v : T → V) (n : ℕ) : finrank ℝ (span ℝ (Set.range v)) = n ↔
    ∃ f : Fin n → T, LinearIndependent ℝ (v ∘ f) ∧ ∀ j, v j ∈ span ℝ (v '' Set.range f) := by
  exact (and_iff_right (Module.Finite.span_of_finite ℝ (Set.finite_range v))).symm.trans (basis_criterion ℝ v n)

/-- The dimension of the simultaneous readings of **full** parent motions is a
measurable natural number. In particular all thresholds are measurable base events. -/
theorem measurable_readRank [Countable J] [Countable X] [Finite T]
    (R : Ω → System J X) (a : Ω → T → Sparse X) (hR : MeasurableRows R) (ha : MeasurableRows a) :
    Measurable fun ω => readRank (R ω) (a ω) := by
  classical
  apply measurable_to_countable'; intro n
  change MeasurableSet {ω | readRank (R ω) (a ω) = n}
  simp_rw [readRank_eq, span_rank_test]
  apply Measurable.setOf
  refine .exists fun f => Measurable.and ?_ (.forall fun i =>
    measurable_mkQ_mem_span R a _ (fun ω => a ω i) hR ha (ha i))
  simpa only [linearIndepOn_univ_iff, Function.comp_def] using
    measurable_linearIndepOn R (fun ω j => a ω (f j)) Set.univ hR (fun j => ha (f j))

theorem measurable_restrictionRank [Countable J] [Countable X] [Finite T]
    (R : Ω → System J X) (hR : MeasurableRows R) (slots : T → X) :
    Measurable fun ω => restrictionRank (R ω) slots :=
  measurable_readRank R _ hR fun _ _ => measurable_const
end

/-! ## Exhausting finite restrictions -/
section
variable {J X T : Type*} {n : ℕ}

/-- Independent modulo parent equations, and spanning all of the requested
(possibly infinitely many) readings modulo those same equations. -/
def IsReadChart (R : System J X) (a : T → Sparse X) (f : Fin n → T) : Prop :=
  LinearIndependent ℝ (((rowSpan R).mkQ ∘ a) ∘ f) ∧
  ∀ i, (rowSpan R).mkQ (a i) ∈ span ℝ (((rowSpan R).mkQ ∘ a) '' Set.range f)

theorem exists_readChart_of_bounded (R : System J X) (a : T → Sparse X) (r : ℕ)
    (h : ∀ n (f : Fin n → T), readRank R (a ∘ f) ≤ r) :
    ∃ n ≤ r, ∃ f : Fin n → T, IsReadChart R a f := by
  let v := (rowSpan R).mkQ ∘ a
  obtain ⟨hf,hn⟩ := finite_of_lists ℝ v (r := r) fun n f => (readRank_eq R (a ∘ f)).symm.le.trans (h n f)
  exact ⟨_,hn,(basis_criterion ℝ v _).mp ⟨hf,rfl⟩⟩

/-- Read the chart coordinates of an already restricted full motion. -/
def chartMap (R : System J X) (a : T → Sparse X) (f : Fin n → T) :
    LinearMap.range (read R a) →ₗ[ℝ] (Fin n → ℝ) := (funLeft ℝ ℝ f).comp (LinearMap.range (read R a)).subtype

theorem chartMap_bijective (R : System J X) (a : T → Sparse X) (f : Fin n → T)
    (hf : IsReadChart R a f) : Function.Bijective (chartMap R a f) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr ?_
    rintro ⟨_, w, rfl⟩ hz
    have hk : span ℝ (((rowSpan R).mkQ ∘ a) '' Set.range f) ≤ ker (fullEquivDual R w) := by
      rw [span_le, ← Set.range_comp]
      rintro _ ⟨i, rfl⟩
      change fullEquivDual R w ((rowSpan R).mkQ (a (f i))) = 0
      rw [fullEquivDual_mkQ, ← read_apply R a w (f i)]
      exact congrFun hz i
    apply Subtype.ext; funext i
    change read R a w i = 0
    rw [read_apply, ← fullEquivDual_mkQ R w]
    exact hk (hf.2 i)
  · have hi : LinearIndependent ℝ ((rowSpan R).mkQ ∘ (a ∘ f)) := hf.1
    have hr : readRank R (a ∘ f) = n := by rw [readRank_eq, finrank_span_eq_card hi, Fintype.card_fin]
    intro z
    obtain ⟨w, hw⟩ := range_eq_top.mp (eq_top_of_finrank_eq (hr.trans (Module.finrank_fin_fun ℝ).symm)) z
    refine ⟨⟨_, (read R a).mem_range_self w⟩, ?_⟩
    funext i
    change read R a w (f i) = z i
    simpa only [read_apply, Function.comp_apply] using congrFun hw i

/-- Actual finite dimensionality of the retained parent restrictions. -/
theorem finiteDimensional_of_bounded (R : System J X) (a : T → Sparse X) (r : ℕ)
    (h : ∀ n (f : Fin n → T), readRank R (a ∘ f) ≤ r) :
    FiniteDimensional ℝ (LinearMap.range (read R a)) ∧ readRank R a ≤ r := by
  obtain ⟨n, hn, f, hf⟩ := exists_readChart_of_bounded R a r h
  let e := LinearEquiv.ofBijective _ (chartMap_bijective R a f hf)
  exact ⟨Module.Finite.equiv e.symm, (e.finrank_eq.trans (Module.finrank_fin_fun ℝ)).le.trans hn⟩

section Borel
variable {Ω : Type*} [MeasurableSpace Ω] [Countable J] [Countable X] [Countable T]
    (R : Ω → System J X) (a : Ω → T → Sparse X) (hR : MeasurableRows R) (ha : MeasurableRows a)

include hR ha

theorem measurable_isReadChart (f : Fin n → T) : Measurable fun ω => IsReadChart (R ω) (a ω) f := by
  refine Measurable.and ?_ (.forall fun i => measurable_mkQ_mem_span R a _ _ hR ha (ha i))
  simpa only [linearIndepOn_univ_iff, Function.comp_def] using
    measurable_linearIndepOn R (fun ω j => a ω (f j)) Set.univ hR (fun j => ha (f j))
end Borel
end

/-! ## Borel membership in the range of full-parent restrictions -/
section
variable {J X T : Type*}

/-- Old slots are `some i`; `none` carries the common homogenizing scalar. -/
def augmentedRows (R : System J X) (a : T → Sparse X) (z : T → ℝ) : System (J ⊕ T) (Option X) :=
  Sum.elim (fun j => (R j).embDomain .some) (fun i => (a i).embDomain .some - z i • coord none)

private theorem pairing_some (w : Option X → ℝ) (b : Sparse X) :
    pairing w (b.embDomain .some) = pairing (w ∘ some) b := Finsupp.linearCombination_embDomain ..

private theorem mem_full_augmented_iff (R : System J X) (a : T → Sparse X) (z : T → ℝ)
    (u : Option X → ℝ) : u ∈ full (augmentedRows R a z) ↔
    u ∘ some ∈ full R ∧ ∀ i, pairing (u ∘ some) (a i) = z i * u none := by
  simp only [mem_full_iff, Sum.forall, augmentedRows, Sum.elim_inl, Sum.elim_inr, pairing_some,
    map_sub, map_smul, pairing_coord, smul_eq_mul, sub_eq_zero]

theorem mem_readRange_iff (R : System J X) (a : T → Sparse X) (z : T → ℝ) :
    z ∈ LinearMap.range (read R a) ↔ coord none ∉ rowSpan (augmentedRows R a z) := by
  classical
  rw [mem_rowSpan_iff, ← vanishes_iff_certificate]
  simp only [pairing_coord, not_forall]
  constructor
  · rintro ⟨w, rfl⟩
    let u (i : Option X) := i.elim 1 w.val
    have hu : u ∈ full (augmentedRows R a (read R a w)) := by
      refine (mem_full_augmented_iff ..).mpr ⟨w.property, fun i => ?_⟩
      change pairing w.val (a i) = read R a w i * 1
      rw [read_apply, mul_one]
    exact ⟨⟨u, hu⟩, one_ne_zero⟩
  · rintro ⟨u, hn⟩
    obtain ⟨hu, ha⟩ := (mem_full_augmented_iff ..).mp u.property
    refine ⟨(u.val none)⁻¹ • (⟨u.val ∘ some, hu⟩ : full R), ?_⟩
    funext i
    rw [map_smul, Pi.smul_apply, read_apply, smul_eq_mul, ha i, mul_comm, mul_assoc,
      mul_inv_cancel₀ hn, mul_one]

variable {Ω : Type*} [MeasurableSpace Ω] [Countable J] [Countable X] [Countable T]

/-- No choice of an extending motion needs to be measurable. -/
theorem measurable_mem_readRange (R : Ω → System J X) (a : Ω → T → Sparse X) (z : Ω → T → ℝ)
    (hR : MeasurableRows R) (ha : MeasurableRows a) (hz : ∀ i, Measurable fun ω => z ω i) :
    Measurable fun ω => z ω ∈ LinearMap.range (read (R ω) (a ω)) := by
  simp_rw [mem_readRange_iff]
  apply Measurable.not <| measurable_mem_rowSpan _ _ ?_ fun _ => measurable_const
  rintro (j | i) (_ | x) <;>
    simp only [augmentedRows, Sum.elim_inl, Sum.elim_inr, Finsupp.sub_apply, Finsupp.smul_apply,
      Finsupp.embDomain_some_none, Finsupp.embDomain_some_some, smul_eq_mul]
  · exact measurable_const
  · exact hR j x
  · exact measurable_const.sub ((hz i).mul measurable_const)
  · exact (ha i x).sub ((hz i).mul measurable_const)

theorem measurableSet_readGraph (R : Ω → System J X) (a : Ω → T → Sparse X)
    (hR : MeasurableRows R) (ha : MeasurableRows a) :
    MeasurableSet {p : Ω × (T → ℝ) | p.2 ∈ LinearMap.range (read (R p.1) (a p.1))} :=
  (measurable_mem_readRange _ _ _ (fun j i => (hR j i).comp measurable_fst)
    (fun j i => (ha j i).comp measurable_fst) (fun i => (measurable_pi_apply i).comp measurable_snd)).setOf
end

/-! ## Sparse Jacobian rows for arbitrary parent wire sets -/
section
variable {σ ι : Type*}

/-- Omit one role, using the actual signed triple weights in the lab columns
`(offset, velocity)`. The parent can have infinitely many wires. -/
def siteRow (label : Fin 4 → ι) (v : Fin 4 → ℝ) (t : ℝ) (o : Fin 4) : Sparse (ι × Fin 2) :=
  ∑ j, Gram.tripleWeights v o j • (coord (label j, 0) + t • coord (label j, 1))

theorem pairing_siteRow (w : ι × Fin 2 → ℝ) (label : Fin 4 → ι) (v : Fin 4 → ℝ) (t : ℝ)
    (o : Fin 4) : pairing w (siteRow label v t o) =
    (Gram.tripleWeights v *ᵥ fun j => w (label j,0) + t * w (label j,1)) o := by
  simp [siteRow, mulVec, dotProduct, mul_add]
end

/-! ## A fixed countable presentation over the compact code -/
section
open E101.Process

abbrev FlagSlot := Flag × Fin 2
abbrev FlagRow := (Cell × Role) ⊕ ((Flag × Flag) × Fin 2) ⊕ FlagSlot

/-- A zero row disables a test. This makes sense even before restricting the
code law to its good locus. -/
def flagRows (x : Code) : System FlagRow FlagSlot
  | .inl (p, o) => if x.live p then
      siteRow (Prod.mk p) (fun j => x.vel (p,j)) (x.pos p).1 o else 0
  | .inr (.inl ((i,j),c)) => if x.same i j then coord (i,c) - coord (j,c) else 0
  | .inr (.inr (i,c)) => if x.live i.1 then 0 else coord (i,c)

/-- The flag tests express the physical profile condition at all live sites,
plus name consistency and zero padding, not just compatibility at tested sites. -/
theorem mem_full_flagRows_iff (x : Code) (w : FlagSlot → ℝ)
    (hv : ∀ p, x.live p = true → x.vel (p,0) ≠ x.vel (p,1)) : w ∈ full (flagRows x) ↔
    (∀ p, x.live p = true → ∃ b a : ℝ, ∀ j : Role,
      w ((p,j),0) + (x.pos p).1 * w ((p,j),1) = b + a * x.vel (p,j)) ∧
    (∀ i j, x.same i j = true → ∀ c, w (i,c) = w (j,c)) ∧
    ∀ i, x.live i.1 = false → ∀ c, w (i,c) = 0 := by
  rw [mem_full_iff]
  constructor
  · intro h
    refine ⟨fun p hp => (Gram.tripleWeights_kernel_iff _ _ (hv p hp)).mp ?_,
      fun i j hij c => ?_, fun i hi c => ?_⟩
    · funext o; simpa [flagRows, hp, pairing_siteRow] using h (.inl (p,o))
    · simpa [flagRows, hij, sub_eq_zero] using h (.inr (.inl ((i,j),c)))
    · simpa [flagRows, hi] using h (.inr (.inr (i,c)))
  · rintro ⟨hs, hn, hz⟩ (⟨p,o⟩ | (⟨⟨i,j⟩,c⟩ | ⟨i,c⟩))
    · cases hp : x.live p with
      | false => simp [flagRows, hp]
      | true => simpa [flagRows, hp, pairing_siteRow] using
          congrFun ((Gram.tripleWeights_kernel_iff _ _ (hv p hp)).mpr (hs p hp)) o
    · cases h : x.same i j with
      | false => simp [flagRows, h]
      | true => simp [flagRows, h, hn i j h c]
    · cases h : x.live i.1 with
      | false => simp [flagRows, h, hz i h c]
      | true => simp [flagRows, h]

private theorem measurable_weight (p : Cell) (o j : Role) :
    Measurable fun x : Code => Gram.tripleWeights (fun k => x.vel (p,k)) o j := by
  fin_cases o <;> fin_cases j <;> simp [Gram.tripleWeights, Code.vel] <;> fun_prop

/-- All coefficients of the fixed presentation are measurable on the full code. -/
theorem measurable_flagRows : MeasurableRows flagRows := by
  rintro (⟨p,o⟩ | (⟨⟨i,j⟩,c⟩ | ⟨i,c⟩)) k
  · have h : MeasurableSet {x : Code | x.live p = true} := by
      apply Measurable.setOf; unfold Code.live; fun_prop
    simp only [flagRows, apply_ite (fun f : Sparse FlagSlot => f k)]
    apply Measurable.ite h _ measurable_const
    simp only [siteRow, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
    have ht : Measurable fun x : Code => (x.pos p).1 := by unfold Code.pos Code.loc; fun_prop
    exact Finset.measurable_fun_sum _ fun j _ => (measurable_weight p o j).mul
      (measurable_const.add (ht.mul measurable_const))
  · have h : MeasurableSet {x : Code | x.same i j = true} := by
      apply Measurable.setOf; unfold Code.same; fun_prop
    simp only [flagRows, apply_ite (fun f : Sparse FlagSlot => f k)]
    exact Measurable.ite h measurable_const measurable_const
  · have h : MeasurableSet {x : Code | x.live i.1 = true} := by
      apply Measurable.setOf; unfold Code.live; fun_prop
    simp only [flagRows, apply_ite (fun f : Sparse FlagSlot => f k)]
    exact Measurable.ite h measurable_const measurable_const

/-- Borel base test for a specified finite list of witness slots. -/
theorem measurable_flagRestrictionRank {T : Type*} [Finite T] (slots : T → FlagSlot) :
    Measurable fun x : Code => restrictionRank (flagRows x) slots :=
  measurable_restrictionRank flagRows measurable_flagRows slots
end

/-! ## Passing a single finite core bound to full-parent restrictions -/

variable {J X C K T : Type*}

/-- Abstract factorization, with aliases: tested slots need only agree on full
motions with their selected core columns. -/
theorem restrictionRank_le_nullity [Fintype C] (R : System J X) (A : Matrix K C ℝ)
    (core : C → X) (slots : T → X) (pick : T → C)
    (hcore : ∀ w : full R, restrictSlots R core w ∈ ker A.mulVecLin)
    (hsame : ∀ (w : full R) i, w.val (core (pick i)) = w.val (slots i)) :
    restrictionRank R slots ≤ Gram.nullity A := by
  let sample := (funLeft ℝ ℝ pick).comp (ker A.mulVecLin).subtype
  have hr : LinearMap.range (restrictSlots R slots) ≤ LinearMap.range sample := by
    rintro _ ⟨w, rfl⟩
    refine ⟨⟨_, hcore w⟩, ?_⟩
    funext i
    change restrictSlots R core w (pick i) = restrictSlots R slots w i
    simpa only [restrictSlots_apply] using hsame w i
  exact (Submodule.finrank_mono hr).trans sample.finrank_range_le

variable {σ ι S I : Type*}

/-- Map both lab slots along a wire labelling. -/
abbrev wireSlot (f : ι → I) (c : ι × Fin 2) := (f c.1, c.2)

open Process

/-- Occurrences of names in one finite four-witness table. These are just
indices and live/equality bits, not a spatial core extraction theorem. -/
structure FlagCore (x : Code) (L : σ → Fin 4 ↪ ι) where
  cell : σ → Cell
  wire : ι → Flag
  live : ∀ s, x.live (cell s) = true
  same : ∀ s j, x.same (cell s,j) (wire (L s j)) = true

namespace FlagCore
variable {x : Code} {L : σ → Fin 4 ↪ ι} (D : FlagCore x L)

abbrev speed (i : ι) := x.vel (D.wire i)
abbrev offset (i : ι) := x.off (D.wire i)
abbrev time (s : σ) := (x.pos (D.cell s)).1
abbrev height (s : σ) := (x.pos (D.cell s)).2

private theorem profile_same (w : full (flagRows x)) {i j : Flag} (h : x.same i j = true)
    (c : Fin 2) : w.val (i,c) = w.val (j,c) := by
  simpa [flagRows, h, sub_eq_zero] using (mem_full_iff ..).mp w.property (.inr (.inl ((i,j),c)))

/-- Restriction to the chosen finite names lands in this particular labelled
Jacobian kernel. Site flags need not themselves be name representatives. -/
theorem restrict_mem_ker [Fintype ι] (N : NameLaw x) (w : full (flagRows x)) :
    restrictSlots (flagRows x) (wireSlot D.wire) w ∈ ker (Gram.fourJacobian L D.speed D.time).mulVecLin := by
  change Gram.fourJacobian L _ _ *ᵥ _ = 0
  funext ⟨s,o⟩
  rw [Gram.fourJacobian_mulVec]
  have hw := (mem_full_iff ..).mp w.property (.inl (D.cell s,o))
  have hv (j) : D.speed (L s j) = x.vel (D.cell s,j) := (N.same_data (D.same s j)).2.2.1.symm
  have hs (j c) : w.val (D.wire (L s j),c) = w.val ((D.cell s,j),c) :=
    (profile_same w (D.same s j) c).symm
  simpa only [flagRows, D.live, ite_true, pairing_siteRow, Function.comp_def, restrictSlots_apply,
    wireSlot, hv, hs, time, Pi.zero_apply] using hw

/-- Test arbitrary occurrences of core names (not just the chosen `wire` flags).
Only one finite Gram nullity appears on the right. -/
theorem restrictionRank_le [Fintype ι] (N : NameLaw x) (slots : T → FlagSlot)
    (pick : T → ι) (hsame : ∀ i, x.same (slots i).1 (D.wire (pick i)) = true) :
    restrictionRank (flagRows x) slots ≤ Gram.nullity (Gram.fourJacobian L D.speed D.time) := by
  apply restrictionRank_le_nullity _ _ (wireSlot D.wire) _ (fun i => (pick i,(slots i).2))
    (D.restrict_mem_ker N)
  intro w i
  exact (profile_same w (hsame i) (slots i).2).symm
end FlagCore
end E101.Motion
