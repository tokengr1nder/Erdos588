/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Field.Gauge
public import Submission.E101.Model.Probe

@[expose] public noncomputable section

/-! # The deterministic translation representation on the actual symbol space

We use the six coefficients directly, with the same (positive) origin-change
convention as `QPoly.translate`. Both unit differences cube to zero; their
common fixed space is exactly the constants, for any physical code support.
-/
namespace E101.Model.GaugePoly
open E101.Gauge E101.Radial
variable {b : ℕ} (C : Set (ℝ × Vec b))

abbrev Space := QPoly.symbolSpace C

private theorem six (k : Fin 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide +revert

private theorem tr0 (P : QPoly b) (g : Plane) : P.translate g 0 = P.eval g := rfl
private theorem tr1 (P : QPoly b) (g : Plane) : P.translate g 1 = P 1 + (2*g.1) • P 3 + g.2 • P 4 := rfl
private theorem tr2 (P : QPoly b) (g : Plane) : P.translate g 2 = P 2 + g.1 • P 4 + (2*g.2) • P 5 := rfl
private theorem tr3 (P : QPoly b) (g : Plane) : P.translate g 3 = P 3 := rfl
private theorem tr4 (P : QPoly b) (g : Plane) : P.translate g 4 = P 4 := rfl
private theorem tr5 (P : QPoly b) (g : Plane) : P.translate g 5 = P 5 := rfl

local macro "coefficient_ring" : tactic => `(tactic|
  (funext k j; rcases six k with e|e|e|e|e|e <;> subst k <;> simp only [tr0,tr1,tr2,tr3,tr4,tr5,QPoly.eval,QPoly.quad,
  Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,Submodule.coe_add,Submodule.coe_smul_of_tower,
  Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,smul_eq_mul] <;> ring))

theorem translate_add (P : QPoly b) (g h : Plane) :
    (P.translate g).translate h = P.translate (g+h) := by coefficient_ring

theorem translate_zero (P : QPoly b) : P.translate 0 = P := by coefficient_ring

/-- Exact polynomial chart change, restricted to the deterministic test space. -/
def shift (g : Plane) : Space C ≃ₗ[ℝ] Space C where
  toFun P := ⟨P.val.translate g,P.property⟩
  invFun P := ⟨P.val.translate (-g),P.property⟩
  left_inv P := Subtype.ext (by change (P.val.translate g).translate (-g) = P.val; rw [translate_add,add_neg_cancel,translate_zero])
  right_inv P := Subtype.ext (by change (P.val.translate (-g)).translate g = P.val; rw [translate_add,neg_add_cancel,translate_zero])
  map_add' P Q := by
    apply Subtype.ext; change (P.val+Q.val).translate g = P.val.translate g + Q.val.translate g
    coefficient_ring
  map_smul' a P := by
    apply Subtype.ext; change (a • P.val).translate g = a • P.val.translate g
    coefficient_ring

@[simp] theorem shift_val (g : Plane) (P : Space C) : (shift C g P).val = P.val.translate g := rfl

/-- Constant vectors give elements of every symbol space, including the zero-dimensional case. -/
def constMap : Vec b →ₗ[ℝ] Space C where
  toFun c := ⟨QPoly.mk c 0 0 0 0 0,by intro u _; simp [QPoly.symbol,QPoly.mk]⟩
  map_add' c d := by apply Subtype.ext; funext k; fin_cases k <;> simp [QPoly.mk]
  map_smul' a c := by apply Subtype.ext; funext k; fin_cases k <;> simp [QPoly.mk]

@[simp] theorem constMap_val (v : Vec b) : (constMap C v).val = QPoly.mk v 0 0 0 0 0 := rfl

theorem constMap_injective : Function.Injective (constMap C) := fun _ _ h => congrArg (fun P : Space C => P.val 0) h

/-- Total degree drops at every difference; this is on the subspace itself. -/
theorem shift_nilpotent (g : Plane) : IsNilpotent (delta (shift C g)) := by
  refine ⟨3,LinearMap.ext fun v => Subtype.ext ?_⟩
  simp only [pow_succ',pow_zero,mul_one,Module.End.mul_apply,delta_apply,Submodule.coe_sub,shift_val,
    LinearMap.zero_apply,Submodule.coe_zero]
  coefficient_ring

/-- No one-generator ergodicity is needed: intersection of the two fixed spaces. -/
theorem const_of_fixed {P : Space C} (ht : shift C (1,0) P = P) (hy : shift C (0,1) P = P) :
    constMap C (P.val 0) = P := by
  have t (k : Fin 6) (j : Fin b) := congrArg (fun Q : Space C => Q.val k j) ht
  have y (k : Fin 6) (j : Fin b) := congrArg (fun Q : Space C => Q.val k j) hy
  apply Subtype.ext; funext k j
  have hh := t 1 j; have hm := t 2 j; have hv := y 2 j; have h₁ := t 0 j; have h₂ := y 0 j
  simp [QPoly.translate,QPoly.mk,QPoly.eval,QPoly.quad] at hh hm hv h₁ h₂
  change QPoly.mk (P.val 0) 0 0 0 0 0 k j = P.val k j
  rcases six k with rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | (change 0 = _; linarith only [hh,hm,hv,h₁,h₂])

end E101.Model.GaugePoly

/-! ## Physical substitution on the live named drawing -/
namespace E101.Model
open Process Stationary MeasureTheory E101.Bundle E101.Gauge Motion Set Matrix
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] {b r : ℕ}

structure GaugeSetup (D : IsDrawing μ gap X) (M : StaticMarks μ X A) (φ : ∀ k, A k → Coeff b) : Prop where
  meas : ∀ k, Measurable (φ k)
  spans : FitLaw.EssentiallySpans (M.rho D) φ
  affine : M.AffineOnRows φ

variable {D : IsDrawing μ gap X} {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b}
namespace GaugeSetup
private theorem slot_cases (k : Fin 2) : k = 0 ∨ k = 1 := by decide +revert
variable (S : GaugeSetup D M φ)

abbrev law := M.rowLaw D φ S.meas S.spans S.affine
abbrev codes := codeSupport S.law
abbrev E := QPoly.symbolSpace S.codes

/-- The mark at a dead flag contributes no constant or slope. -/
def paddedFeature (M : StaticMarks μ X A) (φ : ∀ k, A k → Coeff b) (z : Ω) (i : Flag) : Coeff b :=
  if (X z).live i.1 then φ i.2 (M.mark z i.1 i.2) else 0

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
include S in
theorem measurable_feature (i : Flag) : Measurable fun z => paddedFeature M φ z i :=
  Measurable.ite (measurableSet_liveEvent D.measurable i.1) ((S.meas i.2).comp (M.measurable_mark ..)) measurable_const

/-- All flag slots in the lab of `z`. -/
def subst (z : Ω) : S.E →ₗ[ℝ] Profile :=
  (profileMap (X z).off (X z).vel (paddedFeature M φ z)).domRestrict S.E

/-- Generators in a fixed basis of the **source**, not a choice of basis on the drawing. -/
def gens : Generators Ω (Fin (Module.finrank ℝ S.E)) FlagSlot :=
  generators S.E (fun z => (X z).off) (fun z => (X z).vel) (paddedFeature M φ)
    (fun i => (Code.measurable_off i).comp D.measurable) (fun i => (Code.measurable_vel i).comp D.measurable) S.measurable_feature

theorem gens_space (z : Ω) : S.gens.space z = LinearMap.range (S.subst z) := by
  rw [gens,generators_space,subst,LinearMap.range_domRestrict]

@[simp] theorem subst_k (z : Ω) (P : S.E) (i : Flag) :
    S.subst z P (i,0) = P.val.offset ((X z).off i) (paddedFeature M φ z i) := rfl
@[simp] theorem subst_a (z : Ω) (P : S.E) (i : Flag) :
    S.subst z P (i,1) = P.val.slope ((X z).off i) ((X z).vel i) (paddedFeature M φ z i) := rfl

theorem measurable_subst (P : S.E) : Measurable fun z => S.subst z P := by
  apply Measurable.of_eval; rintro ⟨i,c⟩
  have mf := S.measurable_feature i
  have mh := (Code.measurable_off i).comp D.measurable
  have mv := (Code.measurable_vel i).comp D.measurable
  rcases slot_cases c with rfl|rfl
  · simp only [subst_k,QPoly.offset,dotProduct]; fun_prop
  · simp only [subst_a,QPoly.slope,QPoly.wireL,dotProduct]; fun_prop

/-- One conull event for all code supports, hence all polynomials. -/
theorem ae_codes : ∀ᵐ z ∂μ, ∀ i : Flag, (X z).live i.1 = true →
    ((X z).vel i, paddedFeature M φ z i) ∈ S.codes := by
  let f k (a : A k) := (M.speed k a,φ k a)
  have H k : ∀ᵐ z ∂μ, ∀ p, (X z).live p = true → f k (M.mark z p k) ∈ ((M.rho D k).map (f k)).support := by
    have mf : Measurable (f k) := (M.measurable_speed k).prodMk (S.meas k)
    have hm := (((M.rho D k).map (f k)).isClosed_support.measurableSet.compl).preimage mf
    simpa only [mem_preimage,mem_compl_iff,not_not] using M.ae_avoid_of_rho_null D k hm (by rw [← Measure.map_apply mf ((Measure.isClosed_support).measurableSet.compl)]; exact Measure.measure_compl_support)
  filter_upwards [ae_all_iff.mpr H,M.speed_eq] with z hz hs ⟨p,k⟩ hl
  apply mem_iUnion.mpr; refine ⟨k,?_⟩
  simpa only [f,hs p k hl,paddedFeature,hl,ite_true] using hz k p hl

theorem ae_symbols : ∀ᵐ z ∂μ, ∀ (P : S.E) (i : Flag), P.val.symbol ((X z).vel i) (paddedFeature M φ z i) = 0 := by
  filter_upwards [S.ae_codes] with z h P i
  by_cases hl : (X z).live i.1 = true
  · exact P.property _ (h i hl)
  · simp [paddedFeature,hl,QPoly.symbol]

/-- Every time, including off the fourfolds. -/
theorem ae_reads : ∀ᵐ z ∂μ, ∀ (P : S.E) (i : Flag) (t : ℝ),
    S.subst z P (i,0) + t * S.subst z P (i,1) =
      paddedFeature M φ z i ⬝ᵥ P.val.eval (t,(X z).off i + (X z).vel i*t) :=
  S.ae_symbols.mono fun _ h P i t => (P.val.affine_on_wire _ _ _ (h P i) t).symm

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
include D in
private theorem ae_feature_shift (g : Cell) : ∀ᵐ z ∂μ, ∀ i : Flag,
    paddedFeature M φ (g +ᵥ z) i = paddedFeature M φ z (Code.moveFlag g i) := by
  filter_upwards [D.equivariant g,M.covariant g] with z hx hm ⟨p,k⟩
  by_cases h : (X z).live (g+p) = true <;> simp [paddedFeature,hx,Code.moveFlag,h,hm]

/-- Translation acts on the full symbol chart, not just its image space. -/
theorem ae_subst_shift (g : Cell) : ∀ᵐ z ∂μ, ∀ P : S.E,
    S.subst (g +ᵥ z) (GaugePoly.shift S.codes (g.1,g.2) P) = lab g (S.subst z P) := by
  filter_upwards [S.ae_reads,(D.erg.preserving g).quasiMeasurePreserving.ae S.ae_reads,
    D.equivariant g,ae_feature_shift (D := D) (M := M) (φ := φ) g] with z old new hx hf P
  let Q := GaugePoly.shift S.codes (g.1,g.2) P
  have eq (i : Flag) (t : ℝ) : S.subst (g +ᵥ z) Q (i,0) + t*S.subst (g +ᵥ z) Q (i,1) =
      S.subst z P (Code.moveFlag g i,0) + ((g.1 : ℝ)+t)*S.subst z P (Code.moveFlag g i,1) := by
    rw [new Q i t,old,hf,hx,Code.shift_off,Code.shift_vel]
    simp only [Q,GaugePoly.shift_val,QPoly.eval_translate]
    congr 2; exact Prod.ext rfl (by dsimp; ring)
  funext ⟨i,c⟩; have h := eq i 0; have h' := eq i 1
  rcases slot_cases c with rfl|rfl
  · simpa only [zero_mul,add_zero,lab_apply,labMap_k] using h
  · change S.subst (g +ᵥ z) Q (i,1) = S.subst z P (Code.moveFlag g i,1); linarith

theorem covariant : Covariant μ S.gens.space := fun g => by
  filter_upwards [S.ae_subst_shift g] with z h
  rw [S.gens_space,S.gens_space]; ext w; constructor
  · rintro ⟨_,⟨P,rfl⟩,rfl⟩; exact ⟨_,h P⟩
  · rintro ⟨Q,rfl⟩; obtain ⟨P,rfl⟩ := (GaugePoly.shift S.codes (g.1,g.2)).surjective Q
    exact ⟨_,⟨P,rfl⟩,(h P).symm⟩

omit [IsProbabilityMeasure μ] in
include S in
/-- Reroot normal affinity, which `S.affine` only states at the origin.
One conull event works at every true site of a sample. -/
theorem ae_affineFlags : ∀ᵐ z ∂μ, ∀ p, (X z).live p = true → ∃ U B : Coeff b, ∀ k : Role,
    paddedFeature M φ z (p,k) = B - (X z).vel (p,k) • U := by
  apply ae_all_iff.mpr; intro p
  filter_upwards [(D.erg.preserving p).quasiMeasurePreserving.ae S.affine,D.equivariant p,M.covariant p]
    with z ha hx hm hp
  obtain ⟨U,B,h⟩ := ha (show (X (p +ᵥ z)).live 0 = true by simpa [hx] using hp)
  refine ⟨U,B,fun k => ?_⟩
  simpa [paddedFeature,hp,StaticMarks.code,hm 0 k (by simpa using hp),hx,Code.moveFlag] using h k

/-- The physical generator property needed to adjoin/reframe, with no rigidity input. -/
theorem ae_mem_full (hg : 0 < gap) : ∀ᵐ z ∂μ, ∀ P : S.E, S.subst z P ∈ full (flagRows (X z)) := by
  filter_upwards [S.ae_reads,S.ae_affineFlags,D.valid,M.named,M.ae_role_of_same D] with z read rows v names roles P
  apply (mem_full_flagRows_iff _ _ (live_vel_ne v hg)).mpr
  refine ⟨?_,?_,?_⟩
  · intro p hp; obtain ⟨U,V,h⟩ := rows p hp
    let q := (X z).pos p
    refine ⟨V ⬝ᵥ P.val.eval q,-(U ⬝ᵥ P.val.eval q),fun k => ?_⟩
    rw [read,h k,show ((X z).off (p,k) + (X z).vel (p,k) * ((X z).pos p).1) = q.2 by dsimp [Code.off,q]; ring]
    simp [q,sub_dotProduct,smul_dotProduct]; ring
  · rintro ⟨p,i⟩ ⟨q,j⟩ h c; obtain rfl : i = j := roles _ _ h
    obtain ⟨hi,hj,hv,ho⟩ := v.same_data h
    have hf : paddedFeature M φ z (p,i) = paddedFeature M φ z (q,i) := by simp [paddedFeature,hi,hj,names p q i h]
    rcases slot_cases c with rfl|rfl <;> simp only [subst_k,subst_a,hv,ho,hf]
  · intro i hi c; rcases slot_cases c with rfl|rfl <;> simp [paddedFeature,hi,QPoly.offset,QPoly.slope,QPoly.wireL]

/-- Ready for the first sampler: adjoin the real gauge and keep physicality. -/
theorem exists_frame [StandardBorelSpace Ω] (hg : 0 < gap) (F : ProfileFrame Ω r) (phys : F.Physical μ X) :
    ∃ d ≤ r + Module.finrank ℝ S.E, ∃ H : ProfileFrame Ω d,
      (H.Frames μ fun z => LinearMap.range (F.synth z) ⊔ S.gens.space z) ∧ H.Physical μ X :=
  F.exists_addGauge_physical D.erg D hg phys S.gens S.covariant ((S.ae_mem_full hg).mono fun _ h j => h (Module.finBasis ℝ S.E j))

/-! ## Almost-sure simultaneous faithfulness of physical substitution -/
open Filter
open scoped Topology ENNReal

include S in
/-- Each positive feature patch supplies actual live flags at arbitrarily high offsets.
The countable intersection is over balls about a fixed, deterministic support point. -/
theorem ae_escape (k : Role) (w : Coeff b) (hw : w ∈ ((M.rho D k).map (φ k)).support) :
    ∀ᵐ z ∂μ, ∃ i : ℕ → Flag, Tendsto (fun n => (X z).off (i n)) atTop atTop ∧
      Tendsto (fun n => paddedFeature M φ z (i n)) atTop (𝓝 w) := by
  classical
  let B (j : ℕ) := φ k ⁻¹' Metric.ball w (1 / ((j:ℝ)+1))
  have mb j : MeasurableSet (B j) := Metric.isOpen_ball.measurableSet.preimage (S.meas k)
  have pos j : 0 < (M.rho D k).real (B j) := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    have h := (Measure.mem_support_iff_forall _).mp hw _ (Metric.ball_mem_nhds w (by positivity : 0 < 1 / ((j:ℝ)+1)))
    rw [Measure.map_apply (S.meas k) Metric.isOpen_ball.measurableSet] at h
    exact h.ne'
  obtain ⟨s,hs,H⟩ := (M.isStripKernel D k).exists_stripIntegral_subseq D.erg
    (fun j => StripWeight.indicator (B j) (mb j)) (fun _ => (by norm_num : (1:ℝ) ≤ 2))
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [H] with z hz
  have ex (j : ℕ) : ∃ p : RoleRep (X z) k, (j:ℝ) ≤ (X z).off (p,k) ∧ M.mark z p k ∈ B j := by
    have ht := hz j
    have mean : (∫ a, StripWeight.indicator (B j) (mb j) a ∂stripMarkMarginal μ (M.kernel D k)) = (M.rho D k).real (B j) :=
      integral_indicator_one (mb j)
    rw [mean] at ht; norm_num at ht
    obtain ⟨n,hn,hn'⟩ := ((ht.eventually (lt_mem_nhds (pos j))).and (hs.tendsto_atTop.eventually_ge_atTop j)).exists
    rw [stripIntegral_indicator _ _ _ (mb j)] at hn
    by_contra! bad
    have empty : (M.kernel D k z) (Ico (s n:ℝ) (2*(s n:ℝ)) ×ˢ B j) = 0 := by
      rw [M.kernel_apply,Measure.sum_apply _ (measurableSet_Ico.prod (mb j))]
      apply ENNReal.tsum_eq_zero.mpr; intro p
      rw [Measure.dirac_apply' _ (measurableSet_Ico.prod (mb j))]; apply indicator_of_notMem
      exact fun h => bad p ((by exact_mod_cast hn' : (j:ℝ) ≤ s n).trans h.1.1) h.2
    simp [measureReal_def,empty] at hn
  choose p hhigh hnear using ex
  refine ⟨fun n => (p n,k),tendsto_atTop_mono hhigh tendsto_natCast_atTop_atTop,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  simpa [paddedFeature,(p n).property.1] using (Metric.mem_ball.mp (hnear n)).le

private theorem lead {a d h : ℕ → ℝ} {A D : ℝ} (ha : Tendsto a atTop (𝓝 A)) (hd : Tendsto d atTop (𝓝 D))
    (hh : Tendsto h atTop atTop) (hz : ∀ᶠ n in atTop, a n + h n * d n = 0) : D = 0 := by
  have H := (ha.mul (tendsto_inv_atTop_zero.comp hh)).add hd
  simp only [mul_zero, zero_add] at H
  apply tendsto_nhds_unique H
  apply tendsto_const_nhds.congr'
  filter_upwards [hh.eventually_gt_atTop 0, hz] with n hn he
  dsimp; field_simp [hn.ne']; linarith

/-- A single full-measure set works even for polynomials chosen *after* seeing the drawing. -/
theorem ae_injective : ∀ᵐ z ∂μ, Function.Injective (S.subst z) := by
  classical
  let T := ⋃ k, ((M.rho D k).map (φ k)).support
  have full : Submodule.span ℝ T = ⊤ := S.spans _ (M.ae_mem_featureSpan D φ S.meas)
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset T).mp (by rw [full]; exact Module.Finite.fg_top)
  have escape (u : (s : Set (Coeff b))) : ∀ᵐ z ∂μ, ∃ i : ℕ → Flag,
      Tendsto (fun n => (X z).off (i n)) atTop atTop ∧ Tendsto (fun n => paddedFeature M φ z (i n)) atTop (𝓝 u.val) := by
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hs u.property)
    exact S.ae_escape k u hk
  filter_upwards [ae_all_iff.mpr escape,S.ae_symbols] with z high symbols
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro P hP
  have detect (v : Coeff b) (hv : ∀ u : (s : Set (Coeff b)), u.val ⬝ᵥ v = 0) : v = 0 := by
    have h : Submodule.span ℝ (s : Set (Coeff b)) ≤ LinearMap.ker (linearRead v) := by
      apply Submodule.span_le.mpr; intro w hw; exact (dotProduct_comm v w).trans (hv ⟨w,hw⟩)
    rw [← he,full] at h
    exact dotProduct_self_eq_zero.mp (h (show v ∈ ⊤ from trivial))
  choose i hh hw using high
  let f (u : (s : Set (Coeff b))) (n : ℕ) := paddedFeature M φ z (i u n)
  let h (u : (s : Set (Coeff b))) (n : ℕ) := (X z).off (i u n)
  let v (u : (s : Set (Coeff b))) (n : ℕ) := (X z).vel (i u n)
  have lim u (c : Fin 6) : Tendsto (fun n => f u n ⬝ᵥ P.val c) atTop (𝓝 (u.val ⬝ᵥ P.val c)) :=
    (show Continuous (fun x : Coeff b => x ⬝ᵥ P.val c) by unfold dotProduct; fun_prop).continuousAt.tendsto.comp (hw u)
  have off u n : f u n ⬝ᵥ P.val 0 + h u n * (f u n ⬝ᵥ P.val 2) + (h u n)^2 * (f u n ⬝ᵥ P.val 5) = 0 :=
    congrFun hP (i u n,0)
  have slope u n : f u n ⬝ᵥ P.val 1 + v u n*(f u n ⬝ᵥ P.val 2) +
      h u n*((f u n ⬝ᵥ P.val 4 + v u n*(f u n ⬝ᵥ P.val 5)) + v u n*(f u n ⬝ᵥ P.val 5)) = 0 :=
    congrFun hP (i u n,1)
  have yy := detect _ fun u => by
    apply lead (((lim u 0).mul (tendsto_inv_atTop_zero.comp (hh u))).add (lim u 2)) (lim u 5) (hh u)
    filter_upwards [(hh u).eventually_gt_atTop 0] with n hn
    dsimp; field_simp [hn.ne']; linarith [off u n]
  have y := detect _ fun u => lead (lim u 0) (lim u 2) (hh u) (.of_forall fun n => by simpa [yy] using off u n)
  have ty := detect _ fun u => lead (lim u 1) (lim u 4) (hh u) (.of_forall fun n => by simpa [yy,y] using slope u n)
  have eqZero (k : Fin 6) (hz : ∀ u n, f u n ⬝ᵥ P.val k = 0) : P.val k = 0 :=
    detect _ fun u => tendsto_nhds_unique (lim u k) (tendsto_const_nhds.congr fun n => (hz u n).symm)
  have c := eqZero 0 fun u n => by simpa [yy,y] using off u n
  have t := eqZero 1 fun u n => by simpa [yy,y,ty] using slope u n
  have tt := eqZero 3 fun u n => by simpa [QPoly.symbol,yy,ty,f] using symbols P (i u n)
  apply Subtype.ext; funext k; fin_cases k <;> assumption

end GaugeSetup
end E101.Model

/-! ## A Borel field of injective linear maps on the radial compacta -/
namespace E101.Model
section
open E101.Radial MeasureTheory Function Set
variable {Ω V W : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]

structure LinearChart (Ω V W : Type*) [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] where
  map : Ω → V →ₗ[ℝ] W
  inj : ∀ z, Injective (map z)
  meas : ∀ v, Measurable fun z => map z v

/-- Merely Borel outside the image; a genuine left inverse on each fiber. -/
def inverseField {I O : Type*} (f : Ω → I → O) (d : I) (z : Ω) (y : O) : I :=
  extend (fun p : Ω × I => (p.1,f p.1 p.2)) Prod.snd (fun _ => d) (z,y)

omit [MeasurableSpace Ω] in
private theorem injective_graph {I O : Type*} {f : Ω → I → O} (hf : ∀ z, Injective (f z)) :
    Injective (fun p : Ω × I => (p.1,f p.1 p.2)) := by
  rintro ⟨z,x⟩ ⟨z',x'⟩ h; obtain rfl : z = z' := congrArg Prod.fst h
  exact Prod.ext rfl (hf _ (congrArg Prod.snd h))

omit [MeasurableSpace Ω] in
theorem inverseField_left {I O : Type*} (f : Ω → I → O) (hf : ∀ z, Injective (f z)) (d : I) (z : Ω) :
    LeftInverse (inverseField f d z) (f z) := fun x => (injective_graph hf).extend_apply _ _ (z,x)

theorem measurable_inverseField [StandardBorelSpace Ω] {I O : Type*} [MeasurableSpace I] [StandardBorelSpace I]
    [MeasurableSpace O] [StandardBorelSpace O] {f : Ω → I → O} (hm : Measurable (uncurry f))
    (hf : ∀ z, Injective (f z)) (d : I) : Measurable (uncurry (inverseField f d)) :=
  ((measurable_fst.prodMk hm).measurableEmbedding (injective_graph hf)).measurable_extend measurable_snd measurable_const

namespace LinearChart
variable (J : LinearChart Ω V W) [FiniteDimensional ℝ V]

/-- Compactify by changing coordinates onto the range, then including that range isometrically. -/
def radial (z : Ω) : C(Fiber V,Fiber W) :=
  (subFiber (LinearMap.range (J.map z))).comp (transport (.ofInjective (J.map z) (J.inj z)))

theorem radial_injective (z : Ω) : Injective (J.radial z) := by
  let e := LinearEquiv.ofInjective (J.map z) (J.inj z)
  change Injective ((subFiber (LinearMap.range (J.map z))) ∘ (transportEquiv e))
  exact (isometry_subFiber _).injective.comp (transportEquiv e).injective

@[simp] theorem radial_val (z : Ω) (x : Fiber V) :
    (J.radial z x).val = (height x + ‖J.map z x.val‖)⁻¹ • J.map z x.val := rfl

omit [FiniteDimensional ℝ V] in
theorem pos (z : Ω) (x : Fiber V) : 0 < height x + ‖J.map z x.val‖ :=
  denom_pos (.ofInjective (J.map z) (J.inj z)) x

@[simp] theorem radial_finite (z : Ω) (v : V) : J.radial z (finite v) = finite (J.map z v) := by
  simp [radial,subFiber_finite]

theorem radial_range (z : Ω) : range (J.radial z) = {x : Fiber W | x.val ∈ LinearMap.range (J.map z)} := by
  change range ((subFiber _) ∘ (transportEquiv (.ofInjective (J.map z) (J.inj z)))) = _
  rw [(transportEquiv (.ofInjective (J.map z) (J.inj z))).surjective.range_comp,range_subFiber]

theorem radial_height (z : Ω) (x : Fiber V) :
    height (J.radial z x) = (height x + ‖J.map z x.val‖)⁻¹ * height x := by
  apply normalized_height (J.pos z x)
  rw [radial_val,smul_smul,mul_inv_cancel₀ (J.pos z x).ne',one_smul]

theorem radial_reads (z : Ω) (x : Fiber V) (L : W →ₗ[ℝ] ℝ) (y : Fiber ℝ) :
    Reads L (J.radial z x) y ↔ Reads (L.comp (J.map z)) x y := by
  simp only [Reads,radial_val,radial_height,map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr (J.pos z x)),
    LinearMap.comp_apply,← mul_add,mul_assoc,mul_right_inj' (inv_pos.mpr (J.pos z x)).ne']

variable [BorelSpace W] [FiniteDimensional ℝ W]

theorem measurable_radial (c : Fiber V) : Measurable fun z => J.radial z c :=
  ((measurable_const.add (J.meas c.val).norm).inv.smul (J.meas c.val)).subtype_mk

variable [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ W] in
theorem measurable_map : Measurable (uncurry (fun z v => J.map z v)) :=
  (measurable_uncurry_of_continuous_of_measurable (fun z => (J.map z).continuous_of_finiteDimensional) J.meas).comp measurable_swap

theorem measurable_put : Measurable (uncurry (fun z x => J.radial z x)) :=
  (E101.Stationary.measurable_skewMap (b := id (α := Ω)) measurable_id J.measurable_radial).snd

/-- The same construction on the compactified chart. -/
def radialTake := inverseField (fun z x => J.radial z x) (finite 0)

omit [BorelSpace W] [FiniteDimensional ℝ W] [MeasurableSpace V] [BorelSpace V] in
theorem radialTake_left (z : Ω) : LeftInverse (J.radialTake z) (J.radial z) := inverseField_left _ J.radial_injective _ z

theorem measurable_radialTake [StandardBorelSpace Ω] : Measurable (uncurry J.radialTake) :=
  measurable_inverseField J.measurable_put J.radial_injective _

/-- Borel graph of the closed fiber locus, including on totalized exceptional base points. -/
theorem measurableSet_radialGraph [StandardBorelSpace Ω] :
    MeasurableSet {p : Ω × Fiber W | p.2 ∈ range (J.radial p.1)} := by
  have emb := (measurable_fst.prodMk J.measurable_put).measurableEmbedding (injective_graph J.radial_injective)
  have H : range (fun p : Ω × Fiber V => (p.1,J.radial p.1 p.2)) = {p : Ω × Fiber W | p.2 ∈ range (J.radial p.1)} := by
    ext ⟨z,w⟩; constructor
    · rintro ⟨⟨u,v⟩,h⟩; obtain rfl : u = z := congrArg Prod.fst h; exact ⟨v,congrArg Prod.snd h⟩
    · rintro ⟨v,hv⟩; exact ⟨(z,v),Prod.ext rfl hv⟩
  exact H ▸ emb.measurableSet_range

end LinearChart
end

/-! ## Coordinates of the physical gauge in a moving frame -/
open Process Stationary MeasureTheory E101.Bundle E101.Gauge Motion Set Function Matrix Radial
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] {b r : ℕ}
  {D : IsDrawing μ gap X} {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b}

structure GaugeField (S : GaugeSetup D M φ) (F : ProfileFrame Ω r) extends LinearChart Ω S.E (Coeff r) where
  represents : ∀ᵐ z ∂μ, ∀ P, F.synth z (map z P) = S.subst z P
  frame_injective : ∀ᵐ z ∂μ, Injective (F.synth z)

/-- Construct the Borel field in the *given* frame by inverting its joint synthesis map on
one Borel conull set. In particular no continuity of the moving frame on the base is used. -/
theorem GaugeSetup.exists_field [StandardBorelSpace Ω] (S : GaugeSetup D M φ) (F : ProfileFrame Ω r)
    (inc : ∀ᵐ z ∂μ, Injective (F.synth z) ∧ S.gens.space z ≤ LinearMap.range (F.synth z)) :
    Nonempty (GaugeField S F) := by
  classical
  obtain ⟨s,hs,ms,h⟩ := (inc.and S.ae_injective).exists_measurable_mem
  let _ := ms.standardBorel
  let e (z : s) := LinearEquiv.ofInjective (F.synth z.val) (h z z.property).1.1
  have mem (z : s) (P : S.E) : S.subst z P ∈ LinearMap.range (F.synth z) := by
    apply (h z z.property).1.2; rw [S.gens_space]; exact (S.subst z).mem_range_self P
  let L (z : s) := (e z).symm.toLinearMap.comp ((S.subst z).codRestrict _ (mem z))
  have read (z : s) (P : S.E) : F.synth z (L z P) = S.subst z P :=
    LinearEquiv.ofInjective_symm_apply (h := (h z z.property).1.1) _ _
  have inj (z : s) : Injective (L z) := fun P Q e => (h z z.property).2 <| by rw [← read,← read,e]
  let f (p : s × Coeff r) : s × Profile := (p.1,F.synth p.1.val p.2)
  have mf : Measurable f := by
    refine measurable_fst.prodMk (Measurable.of_eval fun i => ?_)
    simp only [F.read_eq_sum]; apply Finset.measurable_fun_sum; intro j _
    exact ((measurable_pi_apply j).comp measurable_snd).mul ((F.measurable_eval i j).comp (measurable_subtype_coe.comp measurable_fst))
  have ef := mf.measurableEmbedding (show Injective f by
    rintro ⟨z,c⟩ ⟨w,d⟩ he; obtain rfl : z = w := congrArg Prod.fst he
    exact Prod.ext rfl ((h z z.property).1.1 (congrArg Prod.snd he)))
  have mL (P : S.E) : Measurable fun z => L z P := by
    have H : Measurable fun z : s => (z,L z P) := ef.measurable_comp_iff.mp (by
      change Measurable fun z : s => (z,F.synth z.val (L z P)); simp_rw [read]
      exact measurable_id.prodMk ((S.measurable_subst P).comp measurable_subtype_coe))
    exact H.snd
  obtain ⟨z₀,h₀⟩ := (show ∀ᵐ z ∂μ, z ∈ s from hs).exists
  let G (z : Ω) := if hz : z ∈ s then L ⟨z,hz⟩ else L ⟨z₀,h₀⟩
  refine ⟨{ map := G, inj := fun z => by dsimp only [G]; split <;> exact inj _
            meas := fun P => ?_, represents := ?_, frame_injective := inc.mono fun _ h => h.1 }⟩
  · simp only [G,apply_dite (fun f : S.E →ₗ[ℝ] Coeff r => f P)]
    exact (mL P).dite measurable_const ms
  · filter_upwards [hs] with z hz P; simpa only [G,dite_eq_left hz] using read ⟨z,hz⟩ P

theorem GaugeSetup.field_of_frames [StandardBorelSpace Ω] (S : GaugeSetup D M φ) (F : ProfileFrame Ω r)
    {U : Ω → Submodule ℝ Profile} (hF : F.Frames μ fun z => U z ⊔ S.gens.space z) : Nonempty (GaugeField S F) :=
  S.exists_field F (hF.mono fun _ h => ⟨h.1,h.2.symm ▸ le_sup_right⟩)

namespace GaugeField
variable {S : GaugeSetup D M φ} {F : ProfileFrame Ω r} (G : GaugeField S F)

/-- The closed radial locus can equivalently be tested directly on the physical profile. -/
theorem ae_range_iff : ∀ᵐ z ∂μ, ∀ c, c ∈ LinearMap.range (G.map z) ↔ F.synth z c ∈ S.gens.space z := by
  filter_upwards [G.frame_injective,G.represents] with z inj rep c
  rw [S.gens_space]; constructor
  · rintro ⟨P,rfl⟩; exact ⟨P,(rep P).symm⟩
  · rintro ⟨P,hP⟩; exact ⟨P,inj ((rep P).trans hP)⟩

theorem ae_shift (g : Cell) : ∀ᵐ z ∂μ, ∀ P,
    G.map (g +ᵥ z) (GaugePoly.shift S.codes (g.1,g.2) P) = F.T g z (G.map z P) := by
  have mp := (D.erg.preserving g).quasiMeasurePreserving
  filter_upwards [G.represents,mp.ae G.represents,mp.ae G.frame_injective,S.ae_subst_shift g] with z rep rep' inj cov P
  exact inj (by rw [rep',F.shift,rep,cov])

theorem ae_radial_shift (g : Cell) : ∀ᵐ z ∂μ, ∀ x,
    G.radial (g +ᵥ z) (transport (GaugePoly.shift S.codes (g.1,g.2)) x) =
      transport (F.T g z) (G.radial z x) := by
  filter_upwards [G.ae_shift g] with z h
  exact congrFun (denseRange_finite.equalizer ((G.radial _).continuous.comp (transport _).continuous)
    ((transport _).continuous.comp (G.radial _).continuous) (by funext P; simp [h]))

/-- The deterministic constant-polynomial inclusion, with its intrinsic radial normalization. -/
def constChart (S : GaugeSetup D M φ) : LinearChart Unit (Coeff b) S.E where
  map _ := GaugePoly.constMap S.codes
  inj _ := GaugePoly.constMap_injective _
  meas _ := measurable_const

/-- Constants represented in the actual moving coordinates (before compactification). -/
theorem ae_constant_read : ∀ᵐ z ∂μ, ∀ (i : Flag), (X z).live i.1 = true → ∀ t c,
    atTimeRead F z i t (G.map z (GaugePoly.constMap S.codes c)) = linearRead (φ i.2 (M.mark z i.1 i.2)) c := by
  filter_upwards [G.represents,S.ae_reads] with z hz read i hi t c
  simp only [atTimeRead_apply,ProfileFrame.atTime,hz,read,GaugePoly.constMap_val]
  simp [GaugeSetup.paddedFeature,hi,QPoly.eval,QPoly.quad,QPoly.mk,linearRead]

/-- The `Probe` interface, including blind boundary evaluations. -/
def constantChart [StandardBorelSpace Ω] : ConstantChart M φ F where
  put z := (G.radial z).comp ((constChart S).radial ())
  meas x := G.measurable_radial _
  take z x := (constChart S).radialTake () (G.radialTake z x)
  mTake := ((constChart S).measurable_radialTake.comp (measurable_const.prodMk G.measurable_radialTake))
  leftInv := .of_forall fun z => (G.radialTake_left z).comp ((constChart S).radialTake_left ())
  reads := by
    filter_upwards [G.ae_constant_read] with z h i hi t c y
    rw [ContinuousMap.comp_apply,G.radial_reads,(constChart S).radial_reads]
    have eq : ((atTimeRead F z i t).comp (G.map z)).comp ((constChart S).map ()) = linearRead (φ i.2 (M.mark z i.1 i.2)) :=
      LinearMap.ext (h i hi t)
    rw [eq]
  finite_height := .of_forall fun z c => by
    rw [ContinuousMap.comp_apply,G.radial_height,mul_pos_iff_of_pos_left (inv_pos.mpr (G.pos z _)),
      LinearChart.radial_height,mul_pos_iff_of_pos_left (inv_pos.mpr ((constChart S).pos () _))]

/-! ## The invariant closed-fiber event in a probed scenery -/
open Scenery ProbabilityTheory

/-- Closed radial gauge image at the observed base point. No constraint on the pair tags. -/
def locus : Set (Ω × Probed r) := {u | u.2.1 ∈ range (G.radial u.1)}

def Inside (κ : Kernel Plane (Ω × Probed r)) : Prop := ∀ᵐ q ∂volume, ∀ᵐ u ∂κ q, u ∈ G.locus

theorem mem_locus_iff (u : Ω × Probed r) : u ∈ G.locus ↔ u.2.1.val ∈ LinearMap.range (G.map u.1) := by
  change _ ∈ range _ ↔ _; rw [G.radial_range]; rfl

theorem mem_locus_iff_put_take (u : Ω × Probed r) : u ∈ G.locus ↔ G.radial u.1 (G.radialTake u.1 u.2.1) = u.2.1 :=
  ⟨fun ⟨x,h⟩ => by rw [← h,G.radialTake_left],fun e => ⟨_,e⟩⟩

theorem measurableSet_locus [StandardBorelSpace Ω] : MeasurableSet G.locus := by
  let f (u : Ω × Probed r) : Ω × Fiber (Coeff r) := (u.1,u.2.1)
  have mf : Measurable f := measurable_fst.prodMk measurable_snd.fst
  have H := G.toLinearChart.measurableSet_radialGraph.preimage (f := f) mf
  exact H

theorem ae_locus_shift (g : Cell) : ∀ᵐ z ∂μ, ∀ a, (probedCocycle F).shift g (z,a) ∈ G.locus ↔ (z,a) ∈ G.locus := by
  filter_upwards [G.ae_radial_shift g] with z cov a
  change transport (F.T g z) a.1 ∈ range (G.radial (g +ᵥ z)) ↔ a.1 ∈ range (G.radial z)
  constructor
  · rintro ⟨x,h⟩; obtain ⟨v,rfl⟩ := (transportEquiv (GaugePoly.shift S.codes (g.1,g.2))).surjective x
    exact ⟨v,(transportEquiv (F.T g z)).injective ((cov v).symm.trans h)⟩
  · rintro ⟨x,h⟩; exact ⟨_,(cov x).trans (congrArg (transport (F.T g z)) h)⟩

end GaugeField

/-! ## Positive outside charge gives an ergodic extension by an oriented direction -/
open Scenery ProbabilityTheory NormedSpace Metric
open scoped ENNReal
variable {S : GaugeSetup D M φ} {F : ProfileFrame Ω r}

/-- Install locally on the direction extension; the two generators below are its actual shifts. -/
@[instance_reducible] def directionAction (F : ProfileFrame Ω r) : AddAction Cell (Ω × Directions r) :=
  F.directionCocycle.action

structure OutsideDirection (S : GaugeSetup D M φ) (F : ProfileFrame Ω r) (ν : Measure (Ω × Directions r)) : Prop where
  erg : PairErgodic (F.directionCocycle.shift (1,0)) (F.directionCocycle.shift (0,1)) ν
  base : MeasurePreserving Prod.fst ν μ
  outside : ∀ᵐ u ∂ν, F.synth u.1 u.2.val ∉ S.gens.space u.1

/-- The projected drawing on the actual skew-action extension has the original law. -/
theorem OutsideDirection.drawing {ν : Measure (Ω × Directions r)} (H : OutsideDirection S F ν) :
    let _ := directionAction F; IsDrawing ν gap (X ∘ Prod.fst) := by
  let _ := directionAction F
  exact D.comap H.base H.erg (fun _ => .of_forall fun _ => rfl)

namespace GaugeField
variable (G : GaugeField S F)

private def dir (d : Directions r) (v : Coeff r) : Directions r :=
  ⟨if v = 0 then d.val else normalize v,by
    split_ifs with h
    · exact d.property
    · exact mem_sphere_zero_iff_norm.mpr (norm_normalize h)⟩

private theorem measurable_dir (d : Directions r) : Measurable (dir d) :=
  (Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_id.norm.inv.smul measurable_id)).subtype_mk

private theorem dir_val (d : Directions r) {v : Coeff r} (h : v ≠ 0) : (dir d v).val = normalize v := ite_eq_right h

omit [MeasurableConstVAdd Cell Ω] in
private theorem dir_shift (d : Directions r) (g : Cell) (z : Ω) (a : Fiber (Coeff r)) (ha : a.val ≠ 0) :
    dir d (transport (F.T g z) a).val = F.directionMap g z (dir d a.val) := by
  let T := F.T g z
  have hp := inv_pos.mpr (denom_pos T a)
  have hn := T.map_ne_zero_iff.mpr ha
  apply Subtype.ext
  change (dir d ((denom T a)⁻¹ • T a.val)).val = normalize (T (dir d a.val).val)
  rw [dir_val d (smul_ne_zero hp.ne' hn),normalize_smul_of_pos hp,dir_val d ha]
  change _ = normalize (T (‖a.val‖⁻¹ • a.val))
  rw [map_smul,normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr ha))]

private theorem dir_mem_iff (d : Directions r) {v : Coeff r} (h : v ≠ 0) (U : Submodule ℝ (Coeff r)) :
    (dir d v).val ∈ U ↔ v ∈ U := by
  rw [dir_val _ h]; exact U.smul_mem_iff (inv_ne_zero (norm_ne_zero_iff.mpr h))

/-- Pointwise alternative, usable for any stationary probability with the specified marginal. -/
theorem outside_at [StandardBorelSpace Ω] (ν : Measure (Ω × Probed r)) [IsProbabilityMeasure ν]
    (base : ν.fst = μ) (inv : ∀ g : Cell, MeasurePreserving ((probedCocycle F).shift g) ν ν)
    (charge : ν G.locusᶜ ≠ 0) : ∃ m : ProbabilityMeasure (Ω × Directions r), OutsideDirection S F m := by
  classical
  let B := G.locusᶜ
  have mb : MeasurableSet B := G.measurableSet_locus.compl
  have π : MeasurePreserving Prod.fst ν μ := ⟨measurable_fst,base⟩
  have binv (g : Cell) : (probedCocycle F).shift g ⁻¹' B =ᵐ[ν] B := by
    filter_upwards [π.quasiMeasurePreserving.ae (G.ae_locus_shift g)] with u hu
    exact propext (not_congr (hu u.2))
  have : StandardBorelSpace (Probed r) := StandardBorelSpace.prod (α := Fiber (Coeff r)) (β := PairTags)
  let H := PairInvariant.mk (inv (1,0)) (inv (0,1))
  obtain ⟨l,hR,baseR,mem⟩ := H.charged_component D.erg π .rfl .rfl mb charge (binv _) (binv _)
  let R := H.componentKernel l
  have nz (u : Ω × Probed r) (hu : u ∈ B) : u.2.1.val ≠ 0 := fun e => hu ((G.mem_locus_iff u).mpr (by rw [e]; exact Submodule.zero_mem _))
  obtain ⟨u₀,h₀⟩ := nonempty_of_measure_ne_zero charge
  let d : Directions r := ⟨normalize u₀.2.1.val,mem_sphere_zero_iff_norm.mpr (norm_normalize (nz u₀ h₀))⟩
  let proj (u : Ω × Probed r) : Ω × Directions r := (u.1,dir d u.2.1.val)
  have mProj : Measurable proj := measurable_fst.prodMk ((measurable_dir d).comp (measurable_subtype_coe.comp measurable_snd.fst))
  have comm (g : Cell) : proj ∘ (probedCocycle F).shift g =ᵐ[R] F.directionCocycle.shift g ∘ proj :=
    mem.mono fun u hu => Prod.ext rfl (dir_shift d g u.1 u.2.1 (nz u hu))
  let η := R.map proj
  have probη : IsProbabilityMeasure η := (MeasureTheory.Measure.isProbabilityMeasure_map_iff mProj.aemeasurable).mpr inferInstance
  have act : PairInvariant (F.directionCocycle.shift (1,0)) (F.directionCocycle.shift (0,1)) η :=
    hR.toPairInvariant.map_of_ae mProj (F.directionCocycle.measurable_shift _) (F.directionCocycle.measurable_shift _) (comm _) (comm _)
  have baseη : MeasurePreserving Prod.fst η μ := MeasurePreserving.map_of_comp (f := proj) (g := Prod.fst) baseR measurable_fst mProj
  have test : ∀ᵐ u ∂η, F.synth u.1 u.2.val ∉ S.gens.space u.1 := by
    have hm : Measurable (fun u : Ω × Directions r => (u.1,F.synth u.1 u.2.val)) := by
      refine measurable_fst.prodMk (Measurable.of_eval fun i => ?_)
      simp only [F.read_eq_sum]; apply Finset.measurable_fun_sum; intro j _
      exact ((measurable_pi_apply j).comp (measurable_subtype_coe.comp measurable_snd)).mul ((F.measurable_eval i j).comp measurable_fst)
    apply (ae_map_iff mProj.aemeasurable ((S.gens.finiteField.graph.preimage hm).compl)).mpr
    filter_upwards [mem,baseR.quasiMeasurePreserving.ae G.ae_range_iff] with u hu hr
    exact fun e => hu ((G.mem_locus_iff u).mpr ((dir_mem_iff d (nz u hu) _).mp ((hr _).mpr e)))
  obtain ⟨c,he,hπ,ho⟩ := (act.ae_component_ergodic.and ((act.ae_component_factor D.erg baseη .rfl .rfl).and
    (act.ae_component_of_ae test))).exists
  exact ⟨⟨act.componentKernel c,inferInstance⟩,he,hπ,ho⟩

/-- Failure of a.e.-in-position, a.s.-in-state inclusion suffices: no condition on a preselected exceptional `q`. -/
theorem outside_of_not_inside [StandardBorelSpace Ω] (κ : Kernel Plane (Ω × Probed r)) [IsMarkovKernel κ]
    (stat : StationaryOver κ μ (probedCocycle F)) (bad : ¬ G.Inside κ) :
    ∃ m : ProbabilityMeasure (Ω × Directions r), OutsideDirection S F m := by
  have h : ∃ᶠ q in ae (volume : Measure Plane), ¬ (∀ᵐ u ∂κ q, u ∈ G.locus) := by simpa only [Filter.Frequently,not_not,Inside] using bad
  obtain ⟨q,hq,base,inv⟩ := (h.and_eventually stat).exists
  exact G.outside_at (κ q) base inv (fun hz => hq (mem_ae_iff.mpr hz))

/-! ## No outside charge: a constant-vector marginal over the original base -/
variable [StandardBorelSpace Ω]

/-- Discard the tags and read the (compactified) polynomial in its deterministic coordinates. -/
def pull (u : Ω × Probed r) : Ω × Fiber S.E := (u.1,G.radialTake u.1 u.2.1)

@[fun_prop] theorem measurable_pull : Measurable G.pull :=
  measurable_fst.prodMk (G.measurable_radialTake.comp (measurable_fst.prodMk measurable_snd.fst))

private theorem pull_invariant (ν : Measure (Ω × Probed r)) (base : ν.fst = μ)
    (inv : ∀ g : Cell, MeasurePreserving ((probedCocycle F).shift g) ν ν) (hin : ∀ᵐ u ∂ν, u ∈ G.locus) :
    PairInvariant (Prod.map (((1,0):Cell) +ᵥ ·) (transport (GaugePoly.shift S.codes (1,0))))
      (Prod.map (((0,1):Cell) +ᵥ ·) (transport (GaugePoly.shift S.codes (0,1)))) (ν.map G.pull) := by
  have π : MeasurePreserving Prod.fst ν μ := ⟨measurable_fst,base⟩
  have comm (g : Cell) : G.pull ∘ (probedCocycle F).shift g =ᵐ[ν]
      Prod.map (g +ᵥ ·) (transport (GaugePoly.shift S.codes (g.1,g.2))) ∘ G.pull := by
    filter_upwards [π.quasiMeasurePreserving.ae (G.ae_radial_shift g),hin] with u cov hu
    refine Prod.ext rfl ?_
    have he := (cov (G.radialTake u.1 u.2.1)).trans (congrArg (transport (F.T g u.1)) ((G.mem_locus_iff_put_take u).mp hu))
    change G.radialTake (g +ᵥ u.1) (transport (F.T g u.1) u.2.1) = _
    rw [← he,G.radialTake_left]; rfl
  exact (PairInvariant.mk (inv (1,0)) (inv (0,1))).map_of_ae G.measurable_pull
    ((measurable_const_vadd _).prodMap (transport _).continuous.measurable)
    ((measurable_const_vadd _).prodMap (transport _).continuous.measurable)
    (by simpa only [Int.cast_one,Int.cast_zero] using comm (1,0))
    (by simpa only [Int.cast_one,Int.cast_zero] using comm (0,1))

/-- The kernel is one fixed Borel readback; no parameter or support is selected in `q`. -/
def constantKernel (κ : Kernel Plane (Ω × Probed r)) : Kernel Plane (Fiber (Coeff b)) :=
  κ.map (fun u => (constChart S).radialTake () (G.pull u).2)

omit [StandardBorelSpace Ω] in
private theorem measurable_param : Measurable ((constChart S).radialTake ()) :=
  (constChart S).measurable_radialTake.comp (measurable_const.prodMk measurable_id)

instance (κ : Kernel Plane (Ω × Probed r)) [IsMarkovKernel κ] : IsMarkovKernel (G.constantKernel κ) :=
  Kernel.IsMarkovKernel.map κ ((measurable_param (S := S)).comp G.measurable_pull.snd)

/-- Inside-image classification. Physical frame transport is not claimed to be unipotent:
`Radial.unipotent_joining` is applied to the inverted joining on the symbol space. -/
theorem hasConstantMarginal (κ : Kernel Plane (Ω × Probed r)) [IsMarkovKernel κ]
    (stat : StationaryOver κ μ (probedCocycle F)) (hin : G.Inside κ) :
    HasConstantMarginal G.constantChart κ (G.constantKernel κ) := by
  let J := constChart S
  let ins := J.radial ()
  let par := J.radialTake ()
  have mp : Measurable par := measurable_param
  let push (x : Ω × Fiber S.E) := (x.1,G.radial x.1 x.2)
  have mPush : Measurable push := measurable_fst.prodMk G.measurable_put
  filter_upwards [stat,hin] with q hq hi
  let ν := κ q
  let ξ := ν.map G.pull
  have : IsProbabilityMeasure ξ := (MeasureTheory.Measure.isProbabilityMeasure_map_iff G.measurable_pull.aemeasurable).mpr inferInstance
  have fst : ξ.fst = μ := (Measure.fst_map_prodMk G.measurable_pull.fst G.measurable_pull.snd).trans hq.1
  have inv := G.pull_invariant ν hq.1 hq.2 hi
  obtain ⟨prodEq,fixed⟩ := unipotent_joining _ _ (GaugePoly.shift_nilpotent S.codes (1,0))
    (GaugePoly.shift_nilpotent S.codes (0,1)) ξ (fst.symm ▸ D.erg) inv
  have round : ins ∘ par =ᵐ[ξ.snd] id := by
    filter_upwards [fixed] with x hx
    have H : x ∈ range ins := by
      rw [show range ins = _ from J.radial_range ()]
      exact ⟨x.val.val 0,GaugePoly.const_of_fixed _ hx.1 hx.2⟩
    obtain ⟨c,rfl⟩ := H
    exact congrArg ins (J.radialTake_left () c)
  have marginal : (G.constantKernel κ) q = ξ.snd.map par := by
    change (κ.map (par ∘ fun a => (G.pull a).2)) q = _
    rw [Kernel.map_apply κ (mp.comp G.measurable_pull.snd)]
    change _ = (((κ q).map G.pull).map Prod.snd).map par
    rw [Measure.map_map mp measurable_snd,Measure.map_map (mp.comp measurable_snd) G.measurable_pull]; rfl
  have decomp : ξ = μ.prod (((G.constantKernel κ) q).map ins) := by
    rw [marginal,Measure.map_map ins.continuous.measurable mp,Measure.map_congr round,Measure.map_id]
    exact prodEq.trans (congrArg (fun m : Measure Ω => m.prod ξ.snd) fst)
  calc (κ q).map (fun u => (u.1,u.2.1)) = ξ.map push := by
        rw [show ξ.map push = ν.map (push ∘ G.pull) from Measure.map_map mPush G.measurable_pull]
        exact Measure.map_congr (hi.mono fun u h => Prod.ext rfl ((G.mem_locus_iff_put_take u).mp h).symm)
    _ = (μ.prod ((G.constantKernel κ) q)).map (fun u => (u.1,G.constantChart.put u.1 u.2)) := by
        rw [decomp,show μ.prod (((G.constantKernel κ) q).map ins) = (μ.prod ((G.constantKernel κ) q)).map (Prod.map id ins) by
          simpa only [Measure.map_id] using Measure.map_prod_map μ ((G.constantKernel κ) q) measurable_id ins.continuous.measurable,
          Measure.map_map mPush (measurable_id.prodMap ins.continuous.measurable)]
        rfl

end GaugeField

/-! ## Physical polynomial chart and no-outside classification -/
variable [StandardBorelSpace Ω]

/-- Setup before the first sampler. `F` frames the sum, not the full motion space of a new drawing. -/
theorem GaugeSetup.prepare (S : GaugeSetup D M φ) (hg : 0 < gap) (U : ProfileFrame Ω r) (phys : U.Physical μ X) :
    ∃ d ≤ r + Module.finrank ℝ S.E, ∃ F : ProfileFrame Ω d,
      (F.Frames μ fun z => LinearMap.range (U.synth z) ⊔ S.gens.space z) ∧ F.Physical μ X ∧ Nonempty (GaugeField S F) := by
  obtain ⟨d,hd,F,frame,physical⟩ := S.exists_frame hg U phys
  exact ⟨d,hd,F,frame,physical,S.field_of_frames F frame⟩

namespace GaugeField
variable (G : GaugeField S F)

/-- A global alternative: extract the outside extension, or use the *one fixed chart* on all
subsequent probed sceneries. The spatial parameter kernel may still depend on the scenery. -/
theorem before_sampler : (∃ ν : ProbabilityMeasure (Ω × Directions r), OutsideDirection S F ν) ∨
    ∀ (κ : Kernel Plane (Ω × Probed r)) [IsMarkovKernel κ], StationaryOver κ μ (probedCocycle F) →
      HasConstantMarginal G.constantChart κ (G.constantKernel κ) := by
  classical
  apply or_iff_not_imp_left.mpr; intro no κ _ stat
  exact G.hasConstantMarginal κ stat (by_contra fun bad => no (G.outside_of_not_inside κ stat bad))

end GaugeField
end E101.Model
