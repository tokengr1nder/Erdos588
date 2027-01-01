/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Model.GaugeChart

@[expose] public noncomputable section

/-! # The competitors for carrier minimization

A competitor is an actual positive whole-row mask of the given drawing on the
*same* base law. A further test at one role gives another such competitor,
not a conditional probability measure or a new ergodic component.
-/
namespace E101.Model
open MeasureTheory
open scoped Classical ENNReal
open Process Stationary Set
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω]
  {μ : Measure Ω} {gap : ℝ} {X : Ω → Code} {A : Role → Type*} [∀ i, MeasurableSpace (A i)]

structure RowMask (D : IsDrawing μ gap X) where
  bits : Ω → Keep.Bits
  meas : Measurable bits
  equivariant : ∀ g : Cell, ∀ᵐ z ∂μ, bits (g +ᵥ z) = Keep.shift g (bits z)
  live : ∀ᵐ z ∂μ, ∀ p, bits z p = true → (X z).live p = true
  active : 0 < ∫ z, Keep.score (bits z) ∂μ

namespace RowMask
variable {D : IsDrawing μ gap X} (H : RowMask D)

abbrev Y (z : Ω) := (X z).mask (H.bits z)

theorem drawing : IsDrawing μ gap H.Y := D.mask H.meas H.equivariant H.live H.active

abbrev marks (M : StaticMarks μ X A) := M.mask H.bits

def full (D : IsDrawing μ gap X) : RowMask D where
  bits z := (X z).live
  meas := Measurable.of_eval fun p => (Code.continuous_live p).measurable.comp D.measurable
  equivariant g := (D.equivariant g).mono fun z h => by rw [h]; rfl
  live := .of_forall fun _ _ h => h
  active := D.active

theorem affine (M : StaticMarks μ X A) {b : ℕ} {φ : ∀ i, A i → FitLaw.Coeff b}
    (h : M.AffineOnRows φ) : (H.marks M).AffineOnRows φ :=
  h.mono fun _ hz hl => hz (Code.mask_live_iff.mp hl).2

omit [AddAction Cell Ω] in
theorem measurable_bits {P : Ω → Cell → Prop} (h : ∀ p, Measurable fun z => P z p) :
    Measurable fun z p => decide (P z p) :=
  Measurable.of_eval fun p => (measurable_of_countable (fun a : Prop => decide a)).comp (h p)

/-- A covariant family of live events with positive root mass defines a row mask. -/
theorem of_events (D : IsDrawing μ gap X) (E : Cell → Set Ω) (meas : ∀ p, MeasurableSet (E p))
    (mass : μ (E 0) ≠ 0) (live : ∀ z p, z ∈ E p → (X z).live p = true)
    (shift : ∀ g : Cell, ∀ᵐ z ∂μ, ∀ p, g +ᵥ z ∈ E p ↔ z ∈ E (g+p)) :
    ∃ K : RowMask D, ∀ z p, (K.Y z).live p = true ↔ z ∈ E p := by
  let b (z : Ω) (p : Cell) := decide (z ∈ E p)
  have mb : Measurable b := measurable_bits (P := fun z p => z ∈ E p) fun p => (meas p).mem
  refine ⟨⟨b,mb,fun g => (shift g).mono fun z h => funext fun p => by simp only [b,Keep.shift_apply,h],
    .of_forall fun z p hp => live z p (of_decide_eq_true hp),?_⟩,?_⟩
  · have a := D.active
    rw [integral_liveAtZero_eq D.measurable,measureReal_def] at a
    have fin := (measure_mono (μ := μ) (show E 0 ⊆ liveEvent X 0 from fun z => live z 0)).trans_lt (ENNReal.toReal_pos_iff.mp a).2
    rw [Keep.integral_score_eq_real mb,measureReal_def]
    simpa only [b,decide_eq_true_eq,ofPred_mem_eq] using ENNReal.toReal_pos mass fin.ne
  · intro z p; change (b z p && (X z).live p) = true ↔ z ∈ E p
    simp only [Bool.and_eq_true,b,decide_eq_true_eq,and_iff_left_of_imp (live z p)]

variable [MeasurableConstVAdd Cell Ω] (M : StaticMarks μ X A)

/-- A submask cannot create mass on an old null mark set. Compare the two
root restrictions, not the two choices of first representative of a wire. -/
theorem rho_ac_of_sub (K : RowMask D) (sub : liveEvent K.Y 0 ⊆ liveEvent H.Y 0) (i : Role) :
    (K.marks M).rho K.drawing i ≪ (H.marks M).rho H.drawing i :=
  ((K.marks M).single_ac K.drawing i).trans <|
    (Measure.map_mono (μ.restrict_mono_set sub) (M.measurable_code i)).absolutelyContinuous.trans
      ((H.marks M).code_ac_rho H.drawing i)

/-- A fixed Borel mark test with nonzero retained strip mass has positive
true-root load. Its bit is tested on live rows only (padding need not shift).
The new bit is already a mask of the original `X`. -/
theorem exists_select (i : Role) {s : Set (A i)} (hs : MeasurableSet s)
    (pos : (H.marks M).rho H.drawing i s ≠ 0) : ∃ K : RowMask D,
    ∀ z p, (K.Y z).live p = true ↔ (H.Y z).live p = true ∧ M.mark z p i ∈ s := by
  let E (p : Cell) := liveEvent H.Y p ∩ (fun z => M.mark z p i) ⁻¹' s
  have mE p : MeasurableSet (E p) := (measurableSet_liveEvent H.drawing.measurable p).inter
    (hs.preimage (M.measurable_mark p i))
  have mass : μ (E 0) ≠ 0 := by
    have h := mt ((H.marks M).single_ac H.drawing i (s := s)) pos
    change (rowMeasure μ H.Y).map (M.code i) s ≠ 0 at h
    rw [Measure.map_apply (M.measurable_code i) hs, rowMeasure,
      Measure.restrict_apply (hs.preimage (M.measurable_code i)), inter_comm] at h
    exact h
  apply of_events D E mE mass (fun _ _ h => (Code.mask_live_iff.mp h.1).2)
  intro g; filter_upwards [H.drawing.equivariant g,(H.marks M).covariant g] with z hx hm p
  change ((H.Y (g +ᵥ z)).live p = true ∧ _) ↔ ((H.Y z).live (g+p) = true ∧ _)
  rw [hx,Code.shift_live]
  apply and_congr_right; intro hl
  exact Iff.of_eq (congrArg (· ∈ s) (hm p i hl))
end RowMask
end E101.Model

/-! ## Essential linear carriers of individual role laws -/
namespace E101.Process.StaticMarks
open MeasureTheory Set FitLaw
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] (M : StaticMarks μ X A) (D : IsDrawing μ gap X)
  {b : ℕ} (φ : ∀ i, A i → Coeff b)

/-- Unlike `featureSpan`, this is the span of just *one* feature marginal. -/
def roleSpan (i : Role) : Submodule ℝ (Coeff b) := Submodule.span ℝ ((M.rho D i).map (φ i)).support

theorem ae_mem_roleSpan (mφ : ∀ i, Measurable (φ i)) (i : Role) :
    ∀ᵐ a ∂M.rho D i, φ i a ∈ M.roleSpan D φ i :=
  (ae_of_ae_map (mφ i).aemeasurable (Measure.support_mem_ae (μ := (M.rho D i).map (φ i)))).mono
    fun _ h => Submodule.subset_span h

theorem roleSpan_le_iff (mφ : ∀ i, Measurable (φ i)) (i : Role) (T : Submodule ℝ (Coeff b)) :
    M.roleSpan D φ i ≤ T ↔ ∀ᵐ a ∂M.rho D i, φ i a ∈ T := by
  refine ⟨fun h => (M.ae_mem_roleSpan D φ mφ i).mono fun _ ha => h ha, fun h => ?_⟩
  apply Submodule.span_le.mpr; apply Measure.support_subset_of_isClosed T.closed_of_finiteDimensional
  exact (ae_map_iff (mφ i).aemeasurable T.closed_of_finiteDimensional.measurableSet).mpr h

theorem featureSpan_eq_iSup : M.featureSpan D φ = ⨆ i, M.roleSpan D φ i := Submodule.span_iUnion _

variable [MeasurableConstVAdd Cell Ω]

/-- Exactly the fixed conull mark properties may be imposed at the true root.
Both singleton dominations refer to the same unconditioned drawing. -/
theorem ae_mem_iff_root (i : Role) {s : Set (A i)} (hs : MeasurableSet s) :
    (∀ᵐ a ∂M.rho D i, a ∈ s) ↔ (∀ᵐ z ∂μ, (X z).live 0 = true → M.code i z ∈ s) := by
  change _ ↔ ∀ᵐ z ∂μ, z ∈ liveEvent X 0 → M.code i z ∈ s
  rw [← ae_restrict_iff' (measurableSet_liveEvent D.measurable 0)]
  change _ ↔ ∀ᵐ z ∂rowMeasure μ X, M.code i z ∈ s
  have e : (∀ᵐ a ∂(rowMeasure μ X).map (M.code i), a ∈ s) ↔ _ :=
    ae_map_iff (M.measurable_code i).aemeasurable hs
  exact ⟨fun h => e.mp ((M.code_ac_rho D i).ae_le h), fun h => (M.single_ac D i).ae_le (e.mpr h)⟩

/-- Simultaneous over the countable cells; nothing is asserted at padding. -/
theorem ae_mem_iff_used (i : Role) {s : Set (A i)} (hs : MeasurableSet s) :
    (∀ᵐ a ∂M.rho D i, a ∈ s) ↔ (∀ᵐ z ∂μ, ∀ p, (X z).live p = true → M.mark z p i ∈ s) := by
  refine ⟨fun h => ?_, fun h => (M.ae_mem_iff_root D i hs).mpr (h.mono fun _ hz => hz 0)⟩
  exact M.ae_avoid_of_rho_null D i hs.compl (ae_iff.mp h) |>.mono fun _ hz p hl => not_not.mp (hz p hl)
end E101.Process.StaticMarks

/-! ## Simultaneous purification by one integer minimum -/
namespace E101.Model
open Process Stationary MeasureTheory Set Module
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] (D : IsDrawing μ gap X) (M : StaticMarks μ X A)
  {b : ℕ} (φ : ∀ i, A i → FitLaw.Coeff b)

/-- Purity before reducing coordinates. The test is even for arbitrary linear
subspaces, not just kernels of nonzero ambient functionals. -/
def SubspacePure : Prop := ∀ i (T : Submodule ℝ (FitLaw.Coeff b)),
  M.roleSpan D φ i ≤ T ∨ ∀ᵐ a ∂M.rho D i, φ i a ∉ T

/-- Minimize the sum of the four *marginal* dimensions over positive masks.
A charged proper cut at a minimizing mask gives a new positive competitor;
it need not preserve the first representatives or the mass of other roles. -/
theorem exists_subspacePure (mφ : ∀ i, Measurable (φ i)) :
    ∃ H : RowMask D, SubspacePure H.drawing (H.marks M) φ := by
  classical
  let V (H : RowMask D) := (H.marks M).roleSpan H.drawing φ
  let weight (H : RowMask D) := ∑ i, finrank ℝ (V H i)
  let _ : Nonempty (RowMask D) := ⟨RowMask.full D⟩
  let H := Function.argmin weight
  refine ⟨H,fun i T => or_iff_not_imp_left.mpr fun bad => ?_⟩
  let s := φ i ⁻¹' (T : Set (FitLaw.Coeff b))
  have ms : MeasurableSet s := T.closed_of_finiteDimensional.measurableSet.preimage (mφ i)
  change ∀ᵐ a ∂(H.marks M).rho H.drawing i, a ∉ s
  apply measure_eq_zero_iff_ae_notMem.mp
  by_contra pos
  obtain ⟨K,hK⟩ := H.exists_select M i ms pos
  have ac := H.rho_ac_of_sub M K (fun z hz => ((hK z 0).mp hz).1)
  have le (j : Role) : V K j ≤ V H j := ((K.marks M).roleSpan_le_iff K.drawing φ mφ j _).mpr
    ((ac j).ae_le ((H.marks M).ae_mem_roleSpan H.drawing φ mφ j))
  have inside : V K i ≤ T := by
    apply ((K.marks M).roleSpan_le_iff K.drawing φ mφ i T).mpr
    exact ((K.marks M).ae_mem_iff_root K.drawing i ms).mpr
      (.of_forall fun z hz => ((hK z 0).mp hz).2)
  have lt : V K i < V H i := lt_iff_le_not_ge.mpr ⟨le i,fun rev => bad (rev.trans inside)⟩
  exact Function.not_lt_argmin weight K (show weight K < weight H from Finset.sum_lt_sum
    (fun j _ => Submodule.finrank_mono (le j)) ⟨i,Finset.mem_univ _,Submodule.finrank_lt_finrank_of_lt lt⟩)
end E101.Model

/-! ## Two different roles span the whole essential feature space -/
namespace E101.Process.StaticMarks
open FitLaw MeasureTheory Set
section
private theorem affine_mem_of_two {b : ℕ} (T : Submodule ℝ (Coeff b)) {u v : Coeff b} {x y : ℝ}
    (ne : x ≠ y) (hx : v - x • u ∈ T) (hy : v - y • u ∈ T) (t : ℝ) : v - t • u ∈ T := by
  have hu : u ∈ T := (T.smul_mem_iff (sub_ne_zero.mpr ne)).mp (by
    rw [sub_smul,show x • u - y • u = (v - y • u) - (v - x • u) by abel]
    exact T.sub_mem hy hx)
  have hv : v ∈ T := by simpa using T.add_mem hx (T.smul_mem x hu)
  exact T.sub_mem hv (T.smul_mem t hu)

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} {gap : ℝ} {X : Ω → Code} {A : Role → Type*} [∀ i, MeasurableSpace (A i)]
  (M : StaticMarks μ X A) (D : IsDrawing μ gap X) {b : ℕ} {φ : ∀ i, A i → Coeff b}

theorem sup_roleSpan (mφ : ∀ i, Measurable (φ i)) (aff : M.AffineOnRows φ) {i j : Role} (ne : i ≠ j) :
    M.roleSpan D φ i ⊔ M.roleSpan D φ j = M.featureSpan D φ := by
  let V := M.roleSpan D φ
  let T := V i ⊔ V j
  have root k : ∀ᵐ z ∂μ, (X z).live 0 = true → φ k (M.code k z) ∈ V k :=
    (M.ae_mem_iff_root D k ((V k).closed_of_finiteDimensional.measurableSet.preimage (mφ k))).mp
      (M.ae_mem_roleSpan D φ mφ k)
  rw [M.featureSpan_eq_iSup]; refine le_antisymm (sup_le (le_iSup V i) (le_iSup V j)) (iSup_le fun k => ?_)
  apply (M.roleSpan_le_iff D φ mφ k T).mpr
  apply (M.ae_mem_iff_root D k (T.closed_of_finiteDimensional.measurableSet.preimage (mφ k))).mpr
  filter_upwards [root i,root j,aff,M.speed_eq] with z hi hj ha hs hl
  obtain ⟨u,v,h⟩ := ha hl
  have diff : (X z).vel (0,i) ≠ (X z).vel (0,j) := by
    rw [← hs 0 i hl,← hs 0 j hl]; exact M.transverse_of_ne i j ne _ _
  change φ k (M.code k z) ∈ T; rw [h k]
  apply affine_mem_of_two T diff
  · rw [← h i]; exact (le_sup_left : V i ≤ T) (hi hl)
  · rw [← h j]; exact (le_sup_right : V j ≤ T) (hj hl)
end

/-! ## Deterministic readback from the compressed chart -/
open Module
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] (M : StaticMarks μ X A) (D : IsDrawing μ gap X)
  {b : ℕ} (φ : ∀ i, A i → Coeff b)

abbrev reducedDim := finrank ℝ (M.featureSpan D φ)
abbrev reducedFeature (i : Role) (a : A i) : Coeff (M.reducedDim D φ) := M.reduce D φ (φ i a)

/-- The inverse of `reduce` on the common span, followed by its inclusion
in the original coordinates. No extension on exceptional marks is inverted. -/
def recover : Coeff (M.reducedDim D φ) →ₗ[ℝ] Coeff b :=
  let S := M.featureSpan D φ
  S.subtype.comp (finBasis ℝ S).equivFun.symm.toLinearMap

theorem recover_mem (y : Coeff (M.reducedDim D φ)) : M.recover D φ y ∈ M.featureSpan D φ :=
  ((finBasis ℝ (M.featureSpan D φ)).equivFun.symm y).property

theorem recover_reduce {x : Coeff b} (hx : x ∈ M.featureSpan D φ) : M.recover D φ (M.reduce D φ x) = x := by
  let w : M.featureSpan D φ := ⟨x,hx⟩
  change (((finBasis ℝ (M.featureSpan D φ)).equivFun.symm (M.reduce D φ w) : M.featureSpan D φ) : Coeff b) = x
  rw [M.reduce_on_span D φ w,LinearEquiv.symm_apply_apply]

theorem reduce_recover (y : Coeff (M.reducedDim D φ)) : M.reduce D φ (M.recover D φ y) = y :=
  (M.reduce_on_span D φ ((finBasis ℝ (M.featureSpan D φ)).equivFun.symm y)).trans (LinearEquiv.apply_symm_apply ..)

theorem map_reduce_featureSpan : (M.featureSpan D φ).map (M.reduce D φ) = ⊤ :=
  top_unique fun y _ => ⟨_,M.recover_mem D φ y,M.reduce_recover D φ y⟩

theorem measurable_reducedFeature (mφ : ∀ i, Measurable (φ i)) (i : Role) : Measurable (M.reducedFeature D φ i) :=
  (M.reduce D φ).continuous_of_finiteDimensional.measurable.comp (mφ i)

theorem continuous_reducedFeature [∀ i, TopologicalSpace (A i)] (cφ : ∀ i, Continuous (φ i)) (i : Role) :
    Continuous (M.reducedFeature D φ i) := (M.reduce D φ).continuous_of_finiteDimensional.comp (cφ i)

theorem AffineOnRows.linearMap {c : ℕ} {φ : ∀ i, A i → Coeff b} {M : StaticMarks μ X A}
    (h : M.AffineOnRows φ) (L : Coeff b →ₗ[ℝ] Coeff c) : M.AffineOnRows (fun i a => L (φ i a)) := by
  filter_upwards [h] with z hz hl
  obtain ⟨u,v,h⟩ := hz hl
  exact ⟨L u,L v, fun k => by rw [h k,map_sub,map_smul]⟩

theorem affine_reducedFeature (aff : M.AffineOnRows φ) : M.AffineOnRows (M.reducedFeature D φ) :=
  aff.linearMap (M.reduce D φ)

/-- On one conull event this *same* deterministic linear map reads every
old coordinate on every used flag. There is no claim on dead padding. -/
theorem ae_recover_used [MeasurableConstVAdd Cell Ω] (mφ : ∀ i, Measurable (φ i)) :
    ∀ᵐ z ∂μ, ∀ (p : Cell) (i : Role), (X z).live p = true →
      M.recover D φ (M.reducedFeature D φ i (M.mark z p i)) = φ i (M.mark z p i) := by
  have h i := (M.ae_mem_iff_used D i ((M.featureSpan D φ).closed_of_finiteDimensional.measurableSet.preimage (mφ i))).mp
    (M.ae_mem_featureSpan D φ mφ i)
  filter_upwards [ae_all_iff.mpr h] with z hz p i hl using M.recover_reduce D φ (hz i p hl)
end E101.Process.StaticMarks

/-! ## Carrier input to pair-coupling identification on a positive mask -/
namespace E101.Model
open Process Stationary MeasureTheory Set Matrix
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] {b : ℕ}

/-- Send the four purified carriers through the linear chart on their common
span. This is the `PureCarriers` of `PairCoupling`, for the actual row law. -/
def SubspacePure.reducedCarriers {D : IsDrawing μ gap X} {M : StaticMarks μ X A}
    {φ : ∀ i, A i → Coeff b} (h : SubspacePure D M φ) (mφ : ∀ i, Measurable (φ i)) (aff : M.AffineOnRows φ) :
    PureCarriers (M.reducedRowLaw D φ mφ aff) where
  carrier i := (M.roleSpan D φ i).map (M.reduce D φ)
  mem_ae i := (M.ae_mem_roleSpan D φ mφ i).mono fun a ha => ⟨φ i a,ha,rfl⟩
  null_or_all i e := by
    let T := (LinearMap.ker (linearRead e)).comap (M.reduce D φ)
    rcases h i T with hall | hn
    · left; rintro _ ⟨x,hx,rfl⟩; rw [dotProduct_comm]; exact hall hx
    · right; filter_upwards [hn] with a ha
      exact fun he => ha ((dotProduct_comm ..).trans he)
  pairs_span i j ne := by rw [← Submodule.map_sup,M.sup_roleSpan D mφ aff ne,M.map_reduce_featureSpan]

/-- Starting with *any* measurable finite list affine on true rows, retain
a positive equivariant subset and use the automatic `StaticMarks.reduce`.
No spanning, pair hypothesis, feature moment, positive dimension, or
continuity of the features is assumed. -/
theorem exists_pureCarriers (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (φ : ∀ i, A i → Coeff b)
    (mφ : ∀ i, Measurable (φ i)) (aff : M.AffineOnRows φ) : ∃ H : RowMask D,
    Nonempty (PureCarriers ((H.marks M).reducedRowLaw H.drawing φ mφ (H.affine M aff))) := by
  obtain ⟨H,h⟩ := exists_subspacePure D M φ mφ
  exact ⟨H,⟨h.reducedCarriers mφ (H.affine M aff)⟩⟩
end E101.Model

/-! ## Code supports, before and after carrier reduction -/
namespace E101.Process.StaticMarks
open MeasureTheory Set E101.Gauge
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {μ : Measure Ω}
  {gap : ℝ} {X : Ω → Code} {A : Role → Type*} [∀ i, MeasurableSpace (A i)]
  (M : StaticMarks μ X A) (D : IsDrawing μ gap X) {b : ℕ} (φ : ∀ i, A i → Vec b)

/-- `Gauge.codeSupport` without requiring the old features to span. -/
def featureCodes : Set (ℝ × Vec b) := ⋃ i, ((M.rho D i).map fun a => (M.speed i a,φ i a)).support

/-- Closedness in speed/feature coordinates detects the deterministic support
from the used flags. No topology on the mark types and no spanning assumption. -/
theorem featureCodes_subset_iff (mφ : ∀ i, Measurable (φ i)) {C : Set (ℝ × Vec b)} (hc : IsClosed C) :
    M.featureCodes D φ ⊆ C ↔ ∀ᵐ z ∂μ, ∀ p i, (X z).live p = true → ((X z).vel (p,i),φ i (M.mark z p i)) ∈ C := by
  let f i (a : A i) := (M.speed i a,φ i a)
  have mf i : Measurable (f i) := (M.measurable_speed i).prodMk (mφ i)
  have e i : ((M.rho D i).map (f i)).support ⊆ C ↔ ∀ᵐ a ∂M.rho D i, f i a ∈ C := by
    refine ⟨fun sub => (ae_of_ae_map (mf i).aemeasurable Measure.support_mem_ae).mono fun _ h => sub h,
      fun h => Measure.support_subset_of_isClosed hc ?_⟩
    exact (ae_map_iff (mf i).aemeasurable hc.measurableSet).mpr h
  constructor
  · intro h
    have used i := (M.ae_mem_iff_used D i (hc.measurableSet.preimage (mf i))).mp
      ((e i).mp ((subset_iUnion _ i).trans h))
    filter_upwards [ae_all_iff.mpr used,M.speed_eq] with z hu hs p i hl
    rw [← hs p i hl]; exact hu i p hl
  · intro used; apply iUnion_subset; intro i; apply (e i).mpr
    apply (M.ae_mem_iff_used D i (hc.measurableSet.preimage (mf i))).mpr
    filter_upwards [used,M.speed_eq] with z hu hs p hl
    simpa only [mem_preimage,f,hs p i hl] using! hu p i hl

omit [MeasurableConstVAdd Cell Ω] in
theorem isClosed_featureCodes : IsClosed (M.featureCodes D φ) := isClosed_iUnion_of_finite fun _ => Measure.isClosed_support
end E101.Process.StaticMarks

namespace E101.Model.RowMask
open MeasureTheory Process
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} {A : Role → Type*} [∀ i, MeasurableSpace (A i)]
  {D : IsDrawing μ gap X} (H : RowMask D) (M : StaticMarks μ X A) {b : ℕ} (φ : ∀ i, A i → Coeff b)

/-- A gauge setup for *exactly* the features of the masked `reducedRowLaw`. -/
abbrev setup (mφ : ∀ i, Measurable (φ i)) (aff : M.AffineOnRows φ) :
    GaugeSetup H.drawing (H.marks M) ((H.marks M).reducedFeature H.drawing φ) :=
  ⟨(H.marks M).measurable_reducedFeature H.drawing φ mφ,(H.marks M).essentiallySpans_reduce H.drawing φ mφ,
   (H.marks M).affine_reducedFeature H.drawing φ (H.affine M aff)⟩
end E101.Model.RowMask

/-! ## Pulling a coefficient polynomial back along a linear feature readback -/
namespace E101.Gauge
open Matrix Process Stationary E101.Bundle
namespace QPoly
variable {b d : ℕ} (L : Vec d →ₗ[ℝ] Vec b)

/-- Pullback of covectors, in the dot-product coordinates used by `Gauge`. -/
def pullCoeff : Vec b →ₗ[ℝ] Vec d := (LinearMap.toMatrix' L).transpose.toLin'

@[simp] theorem dot_pullCoeff (x : Vec d) (c : Vec b) : x ⬝ᵥ pullCoeff L c = L x ⬝ᵥ c := by
  rw [pullCoeff,Matrix.toLin'_apply,dotProduct_transpose_mulVec,LinearMap.toMatrix'_mulVec,dotProduct_comm]

/-- One deterministic coefficient polynomial, independent of the sample. -/
def pullFeature : QPoly b →ₗ[ℝ] QPoly d := (pullCoeff L).compLeft (Fin 6)

theorem pullFeature_apply (P : QPoly b) (k : Fin 6) : pullFeature L P k = pullCoeff L (P k) := rfl

@[simp] theorem symbol_pullFeature (P : QPoly b) (v : ℝ) (x : Vec d) :
    (pullFeature L P).symbol v x = P.symbol v (L x) := by simp [symbol,pullFeature_apply]

@[simp] theorem offset_pullFeature (P : QPoly b) (h : ℝ) (x : Vec d) :
    (pullFeature L P).offset h x = P.offset h (L x) := by simp [offset,pullFeature_apply]

@[simp] theorem slope_pullFeature (P : QPoly b) (h v : ℝ) (x : Vec d) :
    (pullFeature L P).slope h v x = P.slope h v (L x) := by simp [slope,wireL,pullFeature_apply]
end QPoly
variable {b d : ℕ}

theorem profileMap_pullFeature {W : Type*} (h v : W → ℝ) (f : W → Vec d) (L : Vec d →ₗ[ℝ] Vec b) (P : QPoly b) :
    profileMap h v f (QPoly.pullFeature L P) = profileMap h v (L ∘ f) P := by
  funext ⟨i,k⟩; fin_cases k <;> simp

/-- Killing both slots at a deleted row is exactly zero-padding its feature. -/
theorem profileMap_cut (x : Code) (keep : Keep.Bits) (f : Flag → Vec b) (P : QPoly b) :
    profileMap x.off x.vel (fun i => if keep i.1 then f i else 0) P = cut keep (profileMap x.off x.vel f P) := by
  funext ⟨i,k⟩; fin_cases k <;> cases h : keep i.1 <;> simp [cut,h,QPoly.offset,QPoly.slope,QPoly.wireL]
end E101.Gauge

/-! ## Exact restriction of a gauge to the new code support -/
namespace E101.Model
open Process Stationary MeasureTheory Matrix E101.Gauge E101.Bundle Motion Set
section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} {D : IsDrawing μ gap X}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] {b d : ℕ}

/-- Unbundled old chart: `C` is the old joint speed/feature code support;
the old features need not span. `L` reads old features from new ones. -/
structure GaugeTransfer (H : RowMask D) {N : StaticMarks μ H.Y A} {ψ : ∀ i, A i → Coeff d}
    (T : GaugeSetup H.drawing N ψ) (C : Set (ℝ × Coeff b)) (f : Ω → Flag → Coeff b)
    (L : Coeff d →ₗ[ℝ] Coeff b) : Prop where
  codes : ∀ c ∈ T.codes, (c.1,L c.2) ∈ C
  profiles : ∀ᵐ z ∂μ, ∀ P : QPoly b,
    profileMap (H.Y z).off (H.Y z).vel (GaugeSetup.paddedFeature N ψ z) (QPoly.pullFeature L P) =
    cut (H.bits z) (profileMap (X z).off (X z).vel (f z) P)

namespace GaugeTransfer
variable {H : RowMask D} {N : StaticMarks μ H.Y A} {ψ : ∀ i, A i → Coeff d} {T : GaugeSetup H.drawing N ψ}
  {C : Set (ℝ × Coeff b)} {f : Ω → Flag → Coeff b} {L : Coeff d →ₗ[ℝ] Coeff b} (G : GaugeTransfer H T C f L)

/-- Coefficient pullback restricted to the two deterministic symbol spaces. -/
def onSymbol : QPoly.symbolSpace C →ₗ[ℝ] T.E :=
  ((QPoly.pullFeature L).domRestrict (QPoly.symbolSpace C)).codRestrict T.E fun P c hc =>
    (QPoly.symbol_pullFeature L P.val ..).trans (P.property _ (G.codes c hc))

theorem ae_subst : ∀ᵐ z ∂μ, ∀ P : QPoly.symbolSpace C,
    T.subst z (G.onSymbol P) = cut (H.bits z) (profileMap (X z).off (X z).vel (f z) P.val) :=
  G.profiles.mono fun _ h P => h P.val

include G in
/-- The image of the *entire* old gauge, even if its rank drops. -/
theorem ae_cut_le : ∀ᵐ z ∂μ,
    ((QPoly.symbolSpace C).map (profileMap (X z).off (X z).vel (f z))).map (cut (H.bits z)) ≤ T.gens.space z := by
  filter_upwards [G.ae_subst] with z hz
  rw [T.gens_space]; rintro _ ⟨_,⟨P,hP,rfl⟩,rfl⟩
  exact ⟨_,hz ⟨P,hP⟩⟩
end GaugeTransfer

namespace RowMask
variable (H : RowMask D)

/-- A readback on used flags suffices: the inverse image of a closed code set
under `(v,x) ↦ (v,L x)` is closed. In particular we don't substitute at an
exceptional mark outside the support, or assume a typical row has a product law. -/
theorem gaugeTransfer {N : StaticMarks μ H.Y A} {ψ : ∀ i, A i → Coeff d} (T : GaugeSetup H.drawing N ψ)
    {C : Set (ℝ × Coeff b)} (hc : IsClosed C) (f : Ω → Flag → Coeff b) (L : Coeff d →ₗ[ℝ] Coeff b)
    (used : ∀ᵐ z ∂μ, ∀ p i, (H.Y z).live p = true → ((X z).vel (p,i),f z (p,i)) ∈ C)
    (read : ∀ᵐ z ∂μ, ∀ p i, (H.Y z).live p = true → L (ψ i (N.mark z p i)) = f z (p,i)) :
    GaugeTransfer H T C f L := by
  constructor
  · let g (c : ℝ × Coeff d) := (c.1,L c.2)
    have hg : Continuous g := continuous_fst.prodMk (L.continuous_of_finiteDimensional.comp continuous_snd)
    apply (N.featureCodes_subset_iff H.drawing ψ T.meas (hc.preimage hg)).mpr
    filter_upwards [used,read] with z hu hr p i hl
    change ((X z).vel (p,i), L (ψ i (N.mark z p i))) ∈ C
    rw [hr p i hl]; exact hu p i hl
  · filter_upwards [read,H.live] with z hr hb P
    have eq : L ∘ GaugeSetup.paddedFeature N ψ z = fun i : Flag => if H.bits z i.1 then f z i else 0 := by
      funext ⟨p,i⟩; by_cases h : H.bits z p = true
      · have hl := Code.mask_live_iff.mpr ⟨h,hb p h⟩
        simpa only [Function.comp_apply,GaugeSetup.paddedFeature,hl,ite_true,h] using! hr p i hl
      · simp [GaugeSetup.paddedFeature,Y,h]
    rw [profileMap_pullFeature,eq]; exact profileMap_cut (X z) (H.bits z) (f z) P

variable (M : StaticMarks μ X A) {n : ℕ} (φ : ∀ i, A i → Coeff n) (mφ : ∀ i, Measurable (φ i)) (aff : M.AffineOnRows φ)

/-- Also works for an *augmented* input list: `J` may project away its new
coordinates. The old polynomial law and old flags can be on a factor. -/
theorem transfer_recovered {C : Set (ℝ × Coeff b)} (hc : IsClosed C) (f : Ω → Flag → Coeff b) (J : Coeff n →ₗ[ℝ] Coeff b)
    (used : ∀ᵐ z ∂μ, ∀ p i, (X z).live p = true → ((X z).vel (p,i),f z (p,i)) ∈ C)
    (read : ∀ᵐ z ∂μ, ∀ p i, (X z).live p = true → J (φ i (M.mark z p i)) = f z (p,i)) :
    GaugeTransfer H (H.setup M φ mφ aff) C f (J.comp ((H.marks M).recover H.drawing φ)) := by
  apply H.gaugeTransfer _ hc
  · exact used.mono fun z hz p i hl => hz p i (Code.mask_live_iff.mp hl).2
  · filter_upwards [(H.marks M).ae_recover_used H.drawing φ mφ,read] with z recov hr p i hl
    exact (congrArg J (recov p i hl)).trans (hr p i (Code.mask_live_iff.mp hl).2)
end RowMask
end

/-! ## A continuous chart for an additional static scalar mark -/
section
open FitLaw
variable {A : Role → Type*} {b : ℕ} (φ : ∀ i, A i → FitLaw.Coeff b)

/-- The fresh wire reading is coordinate zero; the old coordinates keep
exactly their old order in the tail. This convention includes an empty tail. -/
def appendFeature (i : Role) (a : A i × ℝ) : FitLaw.Coeff (b+1) := Fin.cons a.2 (φ i a.1)

def oldCoords (b : ℕ) : FitLaw.Coeff (b+1) →ₗ[ℝ] FitLaw.Coeff b := LinearMap.funLeft ℝ ℝ Fin.succ

theorem measurable_appendFeature [∀ i, MeasurableSpace (A i)] (mφ : ∀ i, Measurable (φ i)) (i : Role) :
    Measurable (appendFeature φ i) :=
  (Fin.consEquivL ℝ (fun _ : Fin (b+1) => ℝ)).continuous.measurable.comp (measurable_snd.prodMk ((mφ i).comp measurable_fst))

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {X : Ω → Code} [∀ i, MeasurableSpace (A i)]

theorem affine_appendFeature (N : StaticMarks μ X (fun i => A i × ℝ))
    (old : N.AffineOnRows (fun i a => φ i a.1))
    (fresh : ∀ᵐ z ∂μ, (X z).live 0 = true → ∃ B A : ℝ, ∀ i, (N.code i z).2 = B + A*(X z).vel (0,i)) :
    N.AffineOnRows (appendFeature φ) := by
  filter_upwards [old,fresh] with z ho hf hl
  obtain ⟨u,v,hu⟩ := ho hl; obtain ⟨c,s,hs⟩ := hf hl
  refine ⟨Fin.cons (-s) u,Fin.cons c v, fun i => ?_⟩
  funext j; refine Fin.cases ?_ (fun k => ?_) j
  · change (N.code i z).2 = c - (X z).vel (0,i)*(-s)
    rw [hs i]; ring
  · exact congrFun (hu i) k
end

/-! ## The strict gauge-enlargement inclusion after adjoining a channel -/
section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} {D : IsDrawing μ gap X}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] {b : ℕ} {φ : ∀ i, A i → Coeff b} {M : StaticMarks μ X A}

theorem GaugeSetup.subst_const_k (S : GaugeSetup D M φ) (z : Ω) (i : Flag) (c : Coeff b) :
    S.subst z (GaugePoly.constMap S.codes c) (i,0) = GaugeSetup.paddedFeature M φ z i ⬝ᵥ c := by
  simp [QPoly.offset,QPoly.mk]

theorem GaugeSetup.subst_const_a (S : GaugeSetup D M φ) (z : Ω) (i : Flag) (c : Coeff b) :
    S.subst z (GaugePoly.constMap S.codes c) (i,1) = 0 := by simp [QPoly.slope,QPoly.wireL,QPoly.mk]

/-- A stationary parallel reading in input coordinate `j` is represented by
one *constant polynomial* in the compressed gauge. The witness is given in
coordinates, and the conclusion compares the two full padded profiles. -/
theorem RowMask.cut_coordinate (H : RowMask D) (M : StaticMarks μ X A) (φ : ∀ i, A i → Coeff b)
    (mφ : ∀ i, Measurable (φ i)) (aff : M.AffineOnRows φ) (j : Fin b) (w : Ω → Profile)
    (slots : ∀ᵐ z ∂μ, ∀ p i, (X z).live p = true →
      w z ((p,i),0) = φ i (M.mark z p i) j ∧ w z ((p,i),1) = 0) :
    let T := H.setup M φ mφ aff
    let c := QPoly.pullCoeff ((H.marks M).recover H.drawing φ) (Pi.single j 1)
    ∀ᵐ z ∂μ, T.subst z (GaugePoly.constMap T.codes c) = cut (H.bits z) (w z) := by
  intro T c
  filter_upwards [H.live,(H.marks M).ae_recover_used H.drawing φ mφ,slots] with z live recov hw
  funext ⟨⟨p,i⟩,s⟩
  by_cases hb : H.bits z p = true
  · have hl := live p hb; have hk : (H.Y z).live p = true := Code.mask_live_iff.mpr ⟨hb,hl⟩
    have read := congrFun (recov p i hk) j
    rcases (show s = 0 ∨ s = 1 by decide +revert) with rfl|rfl
    · rw [T.subst_const_k]; simpa only [GaugeSetup.paddedFeature,hk,ite_true,c,QPoly.dot_pullCoeff,
        dotProduct_single_one,cut,retain_apply,hb] using! read.trans (hw p i hl).1.symm
    · simp [T.subst_const_a,cut,hb,(hw p i hl).2]
  · have hk : (H.Y z).live p ≠ true := fun h => hb (Code.mask_live_iff.mp h).1
    fin_cases s <;> simp [T.subst_const_k,T.subst_const_a,GaugeSetup.paddedFeature,hk,cut,hb]

variable {Λ : Type*} [MeasurableSpace Λ] [AddAction Cell Λ] [MeasurableConstVAdd Cell Λ]
  {ν : Measure Λ} [IsProbabilityMeasure ν] {π : Λ → Ω}

/-- Handoff over a factor, including the identity factor. The old marks need
only agree on live flags. `w` is the actual parallel profile, not an extra
column assumed to be in the new gauge. The last conclusion is the inclusion
needed by `Bundle.deficit_lt_after_adjoin_cut`. -/
theorem exists_augmented_carriers (S : GaugeSetup D M φ) (hπ : Measure.QuasiMeasurePreserving π ν μ)
    (D' : IsDrawing ν gap (X ∘ π)) (N : StaticMarks ν (X ∘ π) (fun i => A i × ℝ)) (w : Λ → Profile)
    (old : ∀ᵐ z ∂ν, ∀ p i, (X (π z)).live p = true → (N.mark z p i).1 = M.mark (π z) p i)
    (fresh : ∀ᵐ z ∂ν, (X (π z)).live 0 = true → ∃ B A : ℝ, ∀ i, (N.code i z).2 = B + A*(X (π z)).vel (0,i))
    (slots : ∀ᵐ z ∂ν, ∀ p i, (X (π z)).live p = true → w z ((p,i),0) = (N.mark z p i).2 ∧ w z ((p,i),1) = 0) :
    ∃ aff : N.AffineOnRows (appendFeature φ), ∃ H : RowMask D',
      let T := H.setup N (appendFeature φ) (measurable_appendFeature φ S.meas) aff
      Nonempty (PureCarriers T.law) ∧
      GaugeTransfer H T S.codes (fun z => GaugeSetup.paddedFeature M φ (π z))
        ((oldCoords b).comp ((H.marks N).recover H.drawing (appendFeature φ))) ∧
      ∀ᵐ z ∂ν, ((S.gens.space (π z) ⊔ ℝ ∙ w z).map (cut (H.bits z))) ≤ T.gens.space z := by
  have ao : N.AffineOnRows (fun i a => φ i a.1) := by
    filter_upwards [hπ.ae S.affine,old] with z ha ho hl
    obtain ⟨u,v,h⟩ := ha hl
    exact ⟨u,v,fun i => (congrArg (φ i) (ho 0 i hl)).trans (h i)⟩
  have aff := affine_appendFeature φ N ao fresh
  let m := measurable_appendFeature φ S.meas
  obtain ⟨H,pure⟩ := exists_pureCarriers D' N _ m aff
  let T := H.setup N _ m aff
  let f z := GaugeSetup.paddedFeature M φ (π z)
  have tr := H.transfer_recovered N _ m aff (C := S.codes) (M.isClosed_featureCodes D φ) f (oldCoords b)
    ((hπ.ae S.ae_codes).mono fun z hz p i hl => hz (p,i) hl)
    (old.mono fun z ho p i hl => by
      change (X (π z)).live p = true at hl
      simpa [f,GaugeSetup.paddedFeature,hl] using! congrArg (φ i) (ho p i hl))
  refine ⟨aff,H,pure,tr,?_⟩
  filter_upwards [tr.ae_cut_le,H.cut_coordinate N _ m aff 0 w slots] with z hold hw
  rw [Submodule.map_sup]; apply sup_le
  · rwa [S.gens_space,GaugeSetup.subst,LinearMap.range_domRestrict]
  · rw [Submodule.map_span,Set.image_singleton,Submodule.span_singleton_le_iff_mem,T.gens_space]
    exact ⟨_,hw⟩
end

/-! ## Continuous initial charts on the rational speed ports -/

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}

/-- Continuous payload chart on `port × ℝᵇ`; the mark types are unchanged by
the mask. In particular their standard Borel and topological instances are
not needed as new hypotheses after reducing the dimension. -/
theorem exists_payload_carriers (P : SpeedPorts) (D : IsDrawing μ gap X) {b : ℕ}
    (M : StaticMarks μ X (fun i => P.Carrier i × Coeff b)) (aff : M.AffineOnRows (fun _ => Prod.snd)) :
    ∃ H : RowMask D, let T := H.setup M (fun _ => Prod.snd) (fun _ => measurable_snd) aff
      Nonempty (PureCarriers T.law) ∧ ∀ i, Continuous (T.law.feature i) := by
  obtain ⟨H,pure⟩ := exists_pureCarriers D M _ (fun _ => measurable_snd) aff
  exact ⟨H,pure,(H.marks M).continuous_reducedFeature H.drawing _ (fun _ => continuous_snd)⟩

/-- Attach the two initial named channels `(1,v)` to the speed marks by
`withPayload`, keeping the physical speed as the first mark projection. -/
def initialMarks (P : SpeedPorts) (D : IsDrawing μ gap (P.retain ∘ X)) :
    StaticMarks μ (P.retain ∘ X) (fun i => P.Carrier i × Coeff 2) :=
  let M := P.retainedMarks D
  let lab z p i : Coeff 2 := ![1, (M.mark z p i : ℝ)]
  M.withPayload lab (fun p i => by
    apply Measurable.of_eval; intro j; fin_cases j
    · exact measurable_const
    · exact measurable_subtype_coe.comp (M.measurable_mark p i))
    (M.named.mono fun z hz p q i bit => by simp only [lab,hz p q i bit])
    (fun g => (M.covariant g).mono fun z hz p i hl => by simp only [lab,hz p i hl])

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
theorem affine_initialMarks (P : SpeedPorts) (D : IsDrawing μ gap (P.retain ∘ X)) :
    (initialMarks P D).AffineOnRows (fun _ => Prod.snd) := by
  filter_upwards [(P.retainedMarks D).speed_eq] with z hs hl
  refine ⟨![0,-1],![1,0],fun i => ?_⟩; funext j; fin_cases j
  · simp [initialMarks,StaticMarks.withPayload,StaticMarks.code]
  · have e : ((P.retainedMarks D).mark z 0 i : ℝ) = _ := hs 0 i hl
    simpa [initialMarks,StaticMarks.withPayload,StaticMarks.code] using e

/-- Start from the active unmarked drawing at positive gap. Both mask steps
use the given law. The scalar speed and the reduced feature are continuous
functions of the same port/payload marks. -/
theorem exists_initial_carriers (D : IsDrawing μ gap X) (hg : 0 < gap) :
    ∃ P : SpeedPorts, ∃ D' : IsDrawing μ gap (P.retain ∘ X), ∃ H : RowMask D',
      let T := H.setup (initialMarks P D') (fun _ => Prod.snd) (fun _ => measurable_snd) (affine_initialMarks P D')
      Nonempty (PureCarriers T.law) ∧ (∀ i, Continuous (T.law.speed i)) ∧ ∀ i, Continuous (T.law.feature i) := by
  obtain ⟨P,D'⟩ := D.exists_speedPorts hg
  obtain ⟨H,pure,c⟩ := exists_payload_carriers P D' _ (affine_initialMarks P D')
  exact ⟨P,D',H,pure,fun _ => continuous_subtype_val.comp continuous_fst,c⟩
end E101.Model
