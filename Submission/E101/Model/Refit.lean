/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Model.Compare
public import Submission.E101.Model.GaugeChart
public import Submission.E101.Model.Identify

@[expose] public noncomputable section

/-! # The unit crop at positive integer scales

The corner law is exactly the law of the lower left corner of the cell of
an area-uniform point. No boundary-discarding estimate is used for the fit.
-/
namespace E101.Model.Refit
open Process Stationary Scenery MeasureTheory ProbabilityTheory Filter Set Radial E101.Bundle TopologicalSpace
open scoped Topology ProbabilityTheory ENNReal
section
def unitWindow : Window := (⟨(0,1), by decide⟩, ⟨(0,1), by decide⟩)

@[simp] theorem unit_region : unitWindow.region = Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1 := by
  norm_num [unitWindow,Window.region,rect]

def area : Measure Plane := volume.restrict unitWindow.region

theorem area_eq_open : area = volume.restrict FitLaw.unitSquare := by
  rw [area,unit_region,FitLaw.unitSquare,Measure.volume_eq_prod,← Measure.prod_restrict,← Measure.prod_restrict,
    restrict_Ioo_eq_restrict_Ico]

instance : IsProbabilityMeasure area := ⟨by rw [area_eq_open,Measure.restrict_apply_univ,FitLaw.volume_unitSquare]⟩

theorem ae_unit : ∀ᵐ q ∂area, q ∈ unitWindow.region := ae_restrict_mem (measurableSet_rect ..)

theorem rounded_unit {N : ℕ} (hN : 0 < N) : unitWindow.rounded 0 N = unitWindow.region := by
  have h : (N:ℝ) ≠ 0 := by positivity
  simp [Window.rounded,Window.region,unitWindow,edge,startAt,h]

abbrev root (N : ℕ) (q : Plane) := cell N q
abbrev corner (N : ℕ) (q : Plane) := location N (root N q)

theorem root_bounds {N : ℕ} (hN : 0 < N) {q : Plane} (hq : q ∈ unitWindow.region) :
    root N q ∈ (Ico (0:ℤ) N ×ˢ Ico (0:ℤ) N) := by
  have hr : (0:ℝ) < N := by exact_mod_cast hN
  have axis {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : ⌊x * N⌋ ∈ Ico (0:ℤ) N :=
    ⟨Int.floor_nonneg.mpr (mul_nonneg hx.1 hr.le),Int.floor_lt.mpr (by push_cast; nlinarith [mul_lt_mul_of_pos_right hx.2 hr])⟩
  rw [unit_region] at hq; exact ⟨axis hq.1,axis hq.2⟩

theorem corner_mem {N : ℕ} (hN : 0 < N) {q : Plane} (hq : q ∈ unitWindow.region) : corner N q ∈ unitWindow.region := by
  obtain ⟨h,k⟩ := root_bounds hN hq
  have hr : (0:ℝ) < N := by exact_mod_cast hN
  have axis {i : ℤ} (hi : i ∈ Ico (0:ℤ) N) : (i:ℝ)/N ∈ Ico (0:ℝ) 1 := by
    exact ⟨div_nonneg (by exact_mod_cast hi.1) hr.le,(div_lt_iff₀ hr).mpr (by simpa using (show (i:ℝ) < ((N:ℤ):ℝ) by exact_mod_cast hi.2))⟩
  rw [unit_region]; exact ⟨axis h,axis k⟩

variable {Y : Type*} [MeasurableSpace Y]

def observe (N : ℕ) (s : Cell → Y) (q : Plane) : Plane × Y := (corner N q,s (root N q))

@[fun_prop] theorem measurable_observe (N : ℕ) (s : Cell → Y) : Measurable (observe N s) :=
  (measurable_of_countable fun g : Cell => (location N g,s g)).comp (measurable_cell _)

theorem map_observe {N : ℕ} (hN : 0 < N) (s : Cell → Y) : area.map (observe N s) = jointLaw unitWindow N 0 s := by
  have h := map_cell_rounded unitWindow 0 (N:ℝ) (show 0 < (N:ℝ) by exact_mod_cast hN) (fun g => (location N g,s g))
  rw [rounded_unit hN] at h; exact h
end

/-! ## Least dyadic majority radius of one frozen coefficient -/
section
open Metric
variable {Ω E : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [AddCommGroup E] [Module ℝ E]
  {r : ℕ} (F : ProfileFrame Ω r) (z : Ω) (u : Coeff r) (J : E →ₗ[ℝ] Coeff r)

def Fits (N : ℕ) (s : ℝ) (B : E) : Prop := 3/4 < area.real {q | ‖F.T (root N q) z (u - J B)‖ < s}

structure Choice (N : ℕ) where
  exponent : ℤ
  poly : E
  fits : Fits F z u J N (2 ^ exponent) poly
  least : ∀ k B, Fits F z u J N (2 ^ k) B → exponent ≤ k

/-- Exact existence, not an infimum which might be zero or fail to fit. -/
theorem exists_choice {N : ℕ} (hN : 0 < N) (hu : u ∉ LinearMap.range J) : Nonempty (Choice F z u J N) := by
  let L := Ico (0:ℤ) N ×ˢ Ico (0:ℤ) N
  have fin : L.Finite := (Set.finite_Ico _ _).prod (Set.finite_Ico _ _)
  let V (g : Cell) := LinearMap.range ((F.T g z).toLinearMap.comp J)
  let d (g : Cell) := infDist (F.T g z u) (V g)
  have pos g : 0 < d g := by
    apply ((V g).closed_of_finiteDimensional.notMem_iff_infDist_pos ⟨_,(V g).zero_mem⟩).mp
    rintro ⟨B,h⟩; exact hu ⟨B,(F.T g z).injective h⟩
  have gap g B : d g ≤ ‖F.T g z (u-J B)‖ := by
    simpa only [map_sub,← dist_eq_norm] using
      (infDist_le_dist_of_mem (x := F.T g z u) (show F.T g z (J B) ∈ V g from ⟨B,rfl⟩))
  have small : ∀ᶠ n : ℕ in atTop, ∀ g ∈ L, ((2:ℝ)⁻¹)^n < d g := fin.eventually_all.mpr fun g _ =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually_lt_const (pos g)
  obtain ⟨a,ha⟩ := small.exists
  have large : ∀ᶠ n : ℕ in atTop, ∀ g ∈ L, ‖F.T g z u‖ < (2:ℝ)^n := fin.eventually_all.mpr fun g _ =>
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually_gt_atTop _
  obtain ⟨b,hb⟩ := large.exists
  let p (k : ℤ) := ∃ B, Fits F z u J N (2^k) B
  have low : ∀ k, p k → -(a:ℤ) ≤ k := by
    rintro k ⟨B,hB⟩; by_contra! lt
    have ek : (2:ℝ)^k ≤ ((2:ℝ)⁻¹)^a := by simpa using zpow_le_zpow_right₀ (a := (2:ℝ)) (by norm_num) lt.le
    have he : {q | ‖F.T (root N q) z (u-J B)‖ < 2^k} =ᵐ[area] (∅ : Set Plane) := by
      filter_upwards [ae_unit] with q hq
      apply propext; change (_ < _) ↔ False; rw [iff_false,not_lt]
      exact ek.trans ((ha _ (root_bounds hN hq)).le.trans (gap _ _))
    have hz := measureReal_congr he; simp only [measureReal_empty] at hz
    unfold Fits at hB; linarith
  have yes : p b := by
    refine ⟨0,?_⟩; unfold Fits; simp only [map_zero,sub_zero,zpow_natCast]
    have he : {q | ‖F.T (root N q) z u‖ < (2:ℝ)^b} =ᵐ[area] univ := by
      filter_upwards [ae_unit] with q hq; exact propext (iff_true_intro (hb _ (root_bounds hN hq)))
    rw [measureReal_congr he]; norm_num
  obtain ⟨k,⟨B,h⟩,h'⟩ := Int.exists_least_of_bdd (P := p) ⟨_,low⟩ ⟨_,yes⟩
  exact ⟨⟨k,B,h,fun j A hj => h' _ ⟨A,hj⟩⟩⟩

variable {F z u J} {N : ℕ}
namespace Choice
def radius (c : Choice F z u J N) : ℝ := 2^c.exponent

theorem pos (c : Choice F z u J N) : 0 < c.radius := by unfold radius; positivity

theorem not_half (c : Choice F z u J N) (B : E) : ¬ Fits F z u J N (c.radius/2) B := by
  intro h
  have hh := c.least (c.exponent-1) B (by simpa [radius,zpow_sub₀] using h)
  omega

/-- Seed the actual-crossing sampler with this coefficient (not one choice per cell). -/
def coeff (c : Choice F z u J N) : Coeff r := c.radius⁻¹ • (u - J c.poly)

/-- Undoing normalization uses one scalar and one polynomial for the entire crop. -/
theorem residual (c : Choice F z u J N) (A : E) (g : Cell) :
    F.T g z (u-J (c.poly+c.radius • A)) = c.radius • (F.T g z c.coeff - F.T g z (J A)) := by
  rw [← map_sub,← map_smul,smul_sub,coeff,smul_smul,mul_inv_cancel₀ c.pos.ne',one_smul,map_add,map_smul]; abel_nf

/-- Normalize one correction of the fitted polynomial at any relative radius. -/
theorem fits_adjust (c : Choice F z u J N) (A : E) (t : ℝ) :
    Fits F z u J N (c.radius*t) (c.poly+c.radius • A) ↔
      3/4 < area.real {q | ‖F.T (root N q) z c.coeff - F.T (root N q) z (J A)‖ < t} := by
  simp only [Fits,c.residual,norm_smul,Real.norm_of_nonneg c.pos.le,mul_lt_mul_iff_right₀ c.pos]

theorem majority (c : Choice F z u J N) : 3/4 < area.real {q | ‖F.T (root N q) z c.coeff‖ < 1} := by
  simpa using (c.fits_adjust 0 1).mp (by simpa [radius] using c.fits)
end Choice
end

/-! ## The closed majority test in the actual probed scenery -/
section
variable {Ω E B : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [TopologicalSpace B]
  {r b : ℕ} {F : ProfileFrame Ω r} {X : Ω → Code} {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev Sample (Ω : Type*) (r : ℕ) := Plane × (Ω × Probed r)

def score (v : Sample Ω r) : ℝ := - height v.2.2.1

omit [AddAction Cell Ω] in
@[fun_prop] theorem measurable_score : Measurable (score (Ω := Ω) (r := r)) :=
  (continuous_height.measurable.comp measurable_snd.snd.fst).neg

def closedTest (m : ℕ) (_ : Ω) : C(B × Probed r,ℝ) :=
  ⟨fun a => closedProbe (-(1/2)) m (-height a.2.1), (continuous_closedProbe ..).comp (continuous_height.comp continuous_snd.fst).neg⟩

omit [AddAction Cell Ω] in
theorem integrable_closedTest (m : ℕ) [CompactSpace B] : Integrable (closedTest (B := B) (r := r) m) μ :=
  integrable_const _

abbrev record (F : ProfileFrame Ω r) (X : Ω → Code) (z : Ω) (N : ℕ) (c : Coeff r) := observe N (frozenAt F X z c)

@[simp] theorem record_fst (z : Ω) (N : ℕ) (c : Coeff r) (q : Plane) :
    (record F X z N c q).2.2.1 = finite (F.T (root N q) z c) := transport_actualSeed_fst ..

theorem initial_mass [AddCommGroup E] [Module ℝ E] {N : ℕ} (hN : 0 < N) {z : Ω} {u : Coeff r} {J : E →ₗ[ℝ] Coeff r}
    (c : Choice F z u J N) : 3/4 ≤ (jointLaw unitWindow N 0 (frozenAt F X z c.coeff)).real {v | score v ≤ -(1/2)} := by
  rw [← map_observe hN,measureReal_def,Measure.map_apply (measurable_observe ..) (measurableSet_le measurable_score measurable_const)]
  apply c.majority.le.trans (measureReal_mono ?_); intro q h
  change -height (record F X z N c.coeff q).2.2.1 ≤ -(1/2); rw [record_fst,height_finite]
  have hpos : 0 < 1 + ‖F.T (root N q) z c.coeff‖ := by positivity
  change ‖F.T (root N q) z c.coeff‖ < 1 at h
  rw [neg_le_neg_iff,← one_div]; exact one_div_le_one_div_of_le hpos (by linarith)

variable {A : Role → Type*} [∀ i, MeasurableSpace (A i)] {M : StaticMarks μ X A} {φ : ∀ i, A i → Coeff b}
  (C : ConstantChart M φ F) {κ : Kernel Plane (Ω × Probed r)} {K : Kernel Plane (Fiber (Coeff b))}

theorem projected_finite_mass [IsMarkovKernel K] (marg : HasConstantMarginal C κ K) :
    ∀ᵐ q ∂volume, (κ q).real {u | 0 < height u.2.1} = FitLaw.eventMass K JetSample.finitePart q := by
  let H : Set (Ω × Fiber (Coeff r)) := Prod.snd ⁻¹' JetSample.finitePart
  have mH : MeasurableSet H := JetSample.measurableSet_finitePart.preimage measurable_snd
  have mproj : Measurable (localPair (Ω := Ω) (r := r)) := measurable_fst.prodMk measurable_snd.fst
  let put (t : Ω × Fiber (Coeff b)) := (t.1,C.put t.1 t.2)
  have mput : Measurable put := measurable_fst.prodMk C.measurable_put
  filter_upwards [marg] with q hq
  have e := congrArg (fun ν : Measure (Ω × Fiber (Coeff r)) => ν H) hq
  change ((κ q).map localPair) H = ((μ.prod (K q)).map put) H at e
  rw [Measure.map_apply mproj mH,Measure.map_apply mput mH] at e
  have he : put ⁻¹' H =ᵐ[μ.prod (K q)] univ ×ˢ JetSample.finitePart := by
    filter_upwards [Measure.quasiMeasurePreserving_fst (ν := K q) |>.ae C.finite_height] with t ht
    apply propext; exact (ht t.2).trans (and_iff_right trivial).symm
  rw [measure_congr he,Measure.prod_prod,measure_univ,one_mul] at e
  exact congrArg ENNReal.toReal e

/-- From the named probes alone, at the unchanged kernel used by identification. -/
theorem finite_mass [IsMarkovKernel κ] [IsMarkovKernel K] (marg : HasConstantMarginal C κ K)
    [AddCommGroup E] [Module ℝ E] {z : Ω} {u : Coeff r} {J : E →ₗ[ℝ] Coeff r}
    {N : ℕ → ℕ} (pos : ∀ n, 0 < N n) (c : ∀ n, Choice F z u J (N n)) {s : ℕ → ℕ} {tag : Plane → B}
    (pass : Passes (fun n => (N n : ℝ)) (fun n => frozenAt F X z (c n).coeff) s κ tag closedTest) :
    3/4 ≤ ∫ q in FitLaw.unitSquare, FitLaw.eventMass K JetSample.finitePart q := by
  let law := localLaw κ unitWindow
  have h := closed_mass_of_probes _ law score measurable_score (-(1/2)) (pass unitWindow)
    (.of_forall fun n => initial_mass (X := X) (pos (s n)) (c (s n)))
  let U := {u : Ω × Probed r | 0 < height u.2.1}
  have mU : MeasurableSet U := measurableSet_lt measurable_const (continuous_height.measurable.comp measurable_snd.fst)
  have hm : 3/4 ≤ law.real (Prod.snd ⁻¹' U) := h.trans (measureReal_mono (fun v hv => by
    change -height v.2.2.1 ≤ -(1/2) at hv; change 0 < height v.2.2.1; linarith))
  rw [← integral_indicator_one (mU.preimage measurable_snd)] at hm
  have hi : Integrable ((Prod.snd ⁻¹' U).indicator (1 : Sample Ω r → ℝ)) law := (integrable_const _).indicator (mU.preimage measurable_snd)
  rw [show law = area ⊗ₘ κ from rfl,Measure.integral_compProd (μ := area) (κ := κ) hi] at hm
  change 3/4 ≤ ∫ q, ∫ u, U.indicator (1 : Ω × Probed r → ℝ) u ∂κ q ∂area at hm
  simp_rw [integral_indicator_one mU] at hm
  rw [area_eq_open] at hm
  exact hm.trans_eq (integral_congr_ae (ae_restrict_of_ae (projected_finite_mass C marg)))
end

/-! ## Compact macro coordinates and the lab dilation -/
section
open E101.Gauge

abbrev Tag := unitInterval × unitInterval

def tag : C(Plane,Tag) := ⟨fun q => (projIcc 0 1 zero_le_one q.1,projIcc 0 1 zero_le_one q.2),
  (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)⟩

def point (a : Tag) : Plane := (a.1.val,a.2.val)

@[fun_prop] theorem continuous_point : Continuous point :=
  (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)

theorem point_tag {q : Plane} (hq : q ∈ unitWindow.region) : point (tag q) = q := by
  rw [unit_region] at hq
  exact Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one (Ico_subset_Icc_self hq.1)))
    (congrArg Subtype.val (projIcc_of_mem zero_le_one (Ico_subset_Icc_self hq.2)))

variable {b : ℕ} {C : Set (ℝ × Gauge.Vec b)}
abbrev Poly (C : Set (ℝ × Gauge.Vec b)) := GaugePoly.Space C

/-- A constant *local polynomial*, not the input polynomial. -/
def target (P : Poly C) (q : Plane) : Poly C := GaugePoly.constMap C (P.val.eval q)

@[fun_prop] theorem continuous_target : Continuous (fun u : Poly C × Plane => target u.1 u.2) :=
  (GaugePoly.constMap C).continuous_of_finiteDimensional.comp
    (QPoly.continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))

abbrev polyList (C : Set (ℝ × Gauge.Vec b)) := denseSeq (Poly C)

/-- One member of the fixed dense list approximates the adaptive target on the *entire* macro tag. -/
theorem exists_uniform_poly (P : Poly C) {ε : ℝ} (hε : 0 < ε) : ∃ i : ℕ, ∀ a : Tag,
    ‖target P (point a) - target (polyList C i) (point a)‖ < ε := by
  let f : C(Poly C × Tag,Poly C) := ⟨_,continuous_target.comp (continuous_fst.prodMk (continuous_point.comp continuous_snd))⟩
  have h := f.curry.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f.curry P) hε)
  obtain ⟨i,hi⟩ := (denseRange_denseSeq (Poly C)).mem_nhds h
  have hh : dist (f.curry P) (f.curry (polyList C i)) < ε := (dist_comm ..).trans_lt hi
  refine ⟨i,fun a => ?_⟩
  exact (ContinuousMap.dist_apply_le_dist (f := f.curry P) (g := f.curry (polyList C i)) a).trans_lt hh

/-- This same polynomial is used at every root of a fixed crop. -/
def labPoly (P : Poly C) (t : ℝ) : Poly C := ⟨P.val.dilate t,fun x hx => by rw [QPoly.symbol_dilate,P.property x hx,mul_zero]⟩

private theorem six (j : Fin 6) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by decide +revert

private theorem translate_dilate (P : QPoly b) (g : Plane) (t : ℝ) :
    (P.dilate t).translate g = (P.translate (t • g)).dilate t := by
  funext k j; rcases six k with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp [QPoly.dilate,QPoly.translate,QPoly.mk,QPoly.eval,QPoly.quad] <;> (try simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]) <;> ring

private theorem dilate_sub_bound (Q : QPoly b) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖Q.dilate t - QPoly.mk (Q 0) 0 0 0 0 0‖ ≤ t * ‖Q‖ := by
  have h₁ i : t*‖Q i‖ ≤ t * ‖Q‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm Q i) ht.1
  have h₂ i : t^2*‖Q i‖ ≤ t * ‖Q‖ := (mul_le_mul_of_nonneg_right (show t^2 ≤ t by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]) (norm_nonneg _)).trans (h₁ i)
  have h₀ : 0 ≤ t*‖Q‖ := mul_nonneg ht.1 (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg h₀).mpr; intro i
  rcases six i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [QPoly.dilate,QPoly.mk,norm_smul,Real.norm_of_nonneg ht.1,h₁,h₂,h₀]

/-- Uniform `O(1/R)` in the actual coefficient space. No assumption on offsets or on local norming slots. -/
theorem slow_lab_bound (P : Poly C) : ∃ D : ℝ, ∀ {N : ℕ}, 0 < N → ∀ q ∈ unitWindow.region,
    ‖GaugePoly.shift C (((root N q).1:ℝ),((root N q).2:ℝ)) (labPoly P (1/N)) - target P (corner N q)‖ ≤ (1/N) * D := by
  let f : C(Tag,QPoly b) := ⟨fun a => P.val.translate (point a),by
    apply continuous_pi; intro i; rcases six i with rfl|rfl|rfl|rfl|rfl|rfl
    · exact QPoly.continuous_eval.comp (continuous_const.prodMk continuous_point)
    all_goals dsimp [QPoly.translate,QPoly.mk]; fun_prop⟩
  refine ⟨‖f‖,fun {N} hN q hq => ?_⟩
  let t := 1/(N:ℝ); let g : Plane := ((root N q).1,(root N q).2)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨by dsimp [t]; positivity,by simpa [t] using (one_div_le_one_div_of_le zero_lt_one hn)⟩
  have eq : t • g = corner N q := by ext <;> dsimp [t,g,corner,location] <;> ring
  change ‖(P.val.dilate t).translate g - QPoly.mk (P.val.eval (corner N q)) 0 0 0 0 0‖ ≤ _
  rw [translate_dilate,eq]
  have h := dilate_sub_bound (P.val.translate (corner N q)) ht
  apply h.trans (mul_le_mul_of_nonneg_left _ ht.1)
  have hh := f.norm_coe_le_norm (tag (corner N q)); simpa only [f,ContinuousMap.coe_mk,point_tag (corner_mem hN hq)] using hh
end

/-! ## A preassigned countable family of coefficient error tests -/
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def overrun (h : ℝ) (v : V) (x : Fiber V) := max 0 (‖x.val - height x • v‖ - h * height x)

def gate (h : ℝ) (v : V) (x : Fiber V) : ℝ := overrun h v x / max (overrun h v x) (h * height x)

private theorem denom_pos {h : ℝ} (hh : 0 < h) (v : V) (x : Fiber V) : 0 < max (overrun h v x) (h*height x) := by
  rcases finite_or_boundary x with ⟨u,rfl⟩ | ⟨e,rfl⟩
  · exact lt_max_of_lt_right (mul_pos hh (height_finite_pos u))
  · simp [overrun,norm_eq_of_mem_sphere e]

@[fun_prop] theorem continuous_gate {h : ℝ} (hh : 0 < h) : Continuous (fun a : V × Fiber V => gate h a.1 a.2) := by
  have c : Continuous (fun a : V × Fiber V => overrun h a.1 a.2) := by unfold overrun; fun_prop
  exact c.div (c.max (continuous_const.mul (continuous_height.comp continuous_snd))) (fun _ => (denom_pos hh ..).ne')

theorem gate_mem {h : ℝ} (hh : 0 < h) (v : V) (x : Fiber V) : gate h v x ∈ Icc 0 1 :=
  ⟨div_nonneg (le_max_left ..) (denom_pos hh ..).le, (div_le_one (denom_pos hh ..)).mpr (le_max_left ..)⟩

private theorem scaled_error (u v : V) : ‖(finite u).val - height (finite u) • v‖ = height (finite u) * ‖u-v‖ := by
  rw [finite_val,← height_finite]
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (height_nonneg _)]

theorem gate_zero {h : ℝ} {u v : V} (hv : ‖u-v‖ ≤ h) : gate h v (finite u) = 0 := by
  have e : overrun h v (finite u) = 0 := by
    rw [overrun,scaled_error,max_eq_left]; nlinarith [mul_le_mul_of_nonneg_left hv (height_nonneg (finite u))]
  simp [gate,e]

theorem gate_one {h : ℝ} (hh : 0 < h) {u v : V} (hv : 2*h ≤ ‖u-v‖) : gate h v (finite u) = 1 := by
  have le : h * height (finite u) ≤ overrun h v (finite u) := by
    unfold overrun; rw [scaled_error]; apply le_max_of_le_right
    nlinarith [mul_le_mul_of_nonneg_left hv (height_nonneg (finite u))]
  rw [gate,max_eq_left le,div_self ((mul_pos hh (height_finite_pos u)).trans_le le).ne']

variable {Ω : Type*} [MeasurableSpace Ω] {b r : ℕ} {C : Set (ℝ × Coeff b)}
  (J : LinearChart Ω (Poly C) (Coeff r))

/-- Testing on a dense list makes the operator norm truncation visibly Borel. -/
def layer (k : ℕ) : Set Ω := {z | ∀ i, ‖J.map z (polyList C i)‖ ≤ k * ‖polyList C i‖}

theorem measurableSet_layer (k : ℕ) : MeasurableSet (layer J k) := by
  simp only [layer,ofPred_forall]; exact MeasurableSet.iInter (fun i => measurableSet_le (J.meas _).norm measurable_const)

theorem layer_le {k z} (hz : z ∈ layer J k) (P : Poly C) : ‖J.map z P‖ ≤ k * ‖P‖ :=
  (denseRange_denseSeq (Poly C)).induction_on P (isClosed_le (J.map z).continuous_of_finiteDimensional.norm (continuous_const.mul continuous_norm)) hz

theorem eventually_layer (z : Ω) : ∀ᶠ k : ℕ in atTop, z ∈ layer J k := by
  let f := LinearMap.toContinuousLinearMap (J.map z)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually_ge_atTop ‖f‖] with k hk i
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

theorem tight_layers (μ : Measure Ω) [IsFiniteMeasure μ] : Tendsto (fun k => μ.real (layer J k)ᶜ) atTop (𝓝 0) := by
  let f k := (layer J k)ᶜ.indicator (1 : Ω → ℝ)
  have e : Tendsto (fun k => ∫ z, f k z ∂μ) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun k => (measurable_one.indicator (measurableSet_layer J k).compl).aestronglyMeasurable) (integrable_const _)
    · intro k; apply ae_of_all; intro z; by_cases h : z ∈ layer J k <;> simp [h]
    · apply ae_of_all; intro z; apply tendsto_const_nhds.congr'; filter_upwards [eventually_layer J z] with k hk; simp [hk]
  simpa only [f,integral_indicator_one (measurableSet_layer J _).compl,integral_zero] using e

def tolerance (m : ℕ) : ℝ := 1/(m+1 : ℝ)

theorem tolerance_pos (m : ℕ) : 0 < tolerance m := by unfold tolerance; positivity

abbrev Index := ℕ × ℕ × ℕ

/-- Indices are (polynomial, truncation layer, tolerance). The spatial slot is compact. -/
def graphTest (i : Index) (z : Ω) : C(Tag × Probed r,ℝ) := by
  classical
  refine ⟨fun a => if z ∈ layer J i.2.1 then gate (tolerance i.2.2) (J.map z (target (polyList C i.1) (point a.1))) a.2.1 else 1,?_⟩
  by_cases hz : z ∈ layer J i.2.1
  · simp only [ite_eq_left hz]; exact (continuous_gate (tolerance_pos _)).comp
      (((J.map z).continuous_of_finiteDimensional.comp (continuous_target.comp (continuous_const.prodMk (continuous_point.comp continuous_fst)))).prodMk continuous_snd.fst)
  · simp only [ite_eq_right hz]; exact continuous_const

theorem graphTest_mem (i : Index) (z : Ω) (a : Tag × Probed r) : graphTest J i z a ∈ Icc 0 1 := by
  classical
  by_cases hz : z ∈ layer J i.2.1 <;> simp only [graphTest,ContinuousMap.coe_mk,hz,↓reduceIte]
  · exact gate_mem (tolerance_pos _) ..
  · exact ⟨zero_le_one,le_rfl⟩

theorem graphTest_borel (i : Index) (a : Tag × Probed r) : Measurable fun z => graphTest J i z a := by
  classical
  exact Measurable.ite (measurableSet_layer J _) ((continuous_gate (tolerance_pos _)).measurable.comp ((J.meas _).prodMk measurable_const)) measurable_const

theorem measurable_graph_reading (i : Index) : Measurable (reading (K := Probed r) tag (graphTest J i)) := by
  classical
  let t (q : Plane) := target (polyList C i.1) (point (tag q))
  have mt : Measurable t := (continuous_target.comp (continuous_const.prodMk (continuous_point.comp tag.continuous))).measurable
  let a (v : Sample Ω r) := J.map v.2.1 (t v.1)
  have ma : Measurable a := J.measurable_map.comp (measurable_snd.fst.prodMk (mt.comp measurable_fst))
  exact Measurable.ite ((measurableSet_layer J i.2.1).preimage measurable_snd.fst)
    ((continuous_gate (tolerance_pos i.2.2)).measurable.comp (ma.prodMk measurable_snd.snd.fst)) measurable_const

theorem integrable_graphTest (μ : Measure Ω) [IsFiniteMeasure μ] (i : Index) : Integrable (graphTest J i) μ := by
  have : Nonempty (Probed r) := ⟨(finite 0,fun _ => (finite 0,finite 0))⟩
  apply integrable_test_of_envelope _ (graphTest_borel J i) (integrable_const 1)
  exact ae_of_all _ fun z a => by rw [Real.norm_of_nonneg (graphTest_mem J i z a).1]; exact (graphTest_mem J i z a).2

/-- Separate base-only truncations allow the slow-lab estimate even without identifying a graph. -/
def tailTest (k : ℕ) (z : Ω) : C(Tag × Probed r,ℝ) := .const _ ((layer J k)ᶜ.indicator (1 : Ω → ℝ) z)

theorem integrable_tailTest (μ : Measure Ω) [IsFiniteMeasure μ] (k : ℕ) : Integrable (tailTest J k) μ := by
  have : Nonempty (Probed r) := ⟨(finite 0,fun _ => (finite 0,finite 0))⟩
  apply integrable_test_of_envelope _ (fun _ => measurable_one.indicator (measurableSet_layer J k).compl) (integrable_const 1)
  apply ae_of_all; intro z _; by_cases h : z ∈ layer J k <;> simp [tailTest,h]

/-- Complete deterministic list to supply to `exists_sceneSample`, before picking a sample. -/
def tests : ℕ ⊕ ℕ ⊕ Index → Ω → C(Tag × Probed r,ℝ) := Sum.elim closedTest (Sum.elim (tailTest J) (graphTest J))

theorem integrable_tests (μ : Measure Ω) [IsProbabilityMeasure μ] : ∀ i, Integrable (tests J i) μ
  | .inl _ => integrable_closedTest _
  | .inr (.inl k) => integrable_tailTest J μ k
  | .inr (.inr i) => integrable_graphTest J μ i
end

/-! ## A fixed graph test detects a forbidden refit -/
section
variable {Ω : Type*} [MeasurableSpace Ω] {b r : ℕ} {C : Set (ℝ × Coeff b)}
  (J : LinearChart Ω (Poly C) (Coeff r)) {κ : Kernel Plane (Ω × Probed r)}

/-- A support statement for the projected vector, not a Dirac assertion for the pair tags. -/
def OnGraph (κ : Kernel Plane (Ω × Probed r)) (P : Poly C) : Prop :=
  ∀ᵐ q ∂volume, ∀ᵐ u ∂κ q, u.2.1 = finite (J.map u.1 (target P q))

private theorem integrable_unit_test {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {f : Y → ℝ} (mf : Measurable f) (hf : ∀ y, f y ∈ Icc 0 1) : Integrable f ν :=
  (integrable_const (1:ℝ)).mono' mf.aestronglyMeasurable
    (ae_of_all _ fun y => (Real.norm_of_nonneg (hf y).1).trans_le (hf y).2)

private theorem integral_graphTest [IsMarkovKernel κ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (base : ∀ᵐ q ∂volume, (κ q).fst = μ) {P : Poly C} (graph : OnGraph J κ P) (i k m : ℕ)
    (close : ∀ z ∈ layer J k, ∀ a : Tag,
      ‖J.map z (target P (point a)) - J.map z (target (polyList C i) (point a))‖ ≤ tolerance m) :
    ∫ v, reading tag (graphTest J (i,k,m)) v ∂localLaw κ unitWindow = μ.real (layer J k)ᶜ := by
  classical
  let f := reading tag (graphTest J (i,k,m))
  have hi : Integrable f (localLaw κ unitWindow) :=
    integrable_unit_test (measurable_graph_reading J _) fun v => graphTest_mem J _ v.2.1 (tag v.1,v.2.2)
  change ∫ v, f v ∂area ⊗ₘ κ = _
  rw [Measure.integral_compProd (μ := area) hi]
  have mT := (measurableSet_layer J k).compl
  calc ∫ q, ∫ u, f (q,u) ∂κ q ∂area = ∫ _ : Plane, μ.real (layer J k)ᶜ ∂area := by
         apply integral_congr_ae
         filter_upwards [ae_unit,(ae_restrict_of_ae base : ∀ᵐ q ∂area, (κ q).fst = μ),
           (ae_restrict_of_ae graph : ∀ᵐ q ∂area, _)] with q hq hb hg
         rw [← integral_indicator_one mT,← hb,Measure.fst,integral_map measurable_fst.aemeasurable (measurable_one.indicator mT).aestronglyMeasurable]
         apply integral_congr_ae; filter_upwards [hg] with u hu
         by_cases hz : u.1 ∈ layer J k
         · have h := close u.1 hz (tag q)
           simp only [f,reading,graphTest,ContinuousMap.coe_mk,ite_eq_left hz,hu,point_tag hq] at h ⊢
           rw [gate_zero h,indicator_of_notMem (notMem_compl_iff.mpr hz)]
         · simp [f,reading,graphTest,hz]
       _ = _ := by simp

variable [AddAction Cell Ω] {F : ProfileFrame Ω r} {X : Ω → Code} {z : Ω}
  {N s : ℕ → ℕ} {c : ℕ → Coeff r} {μ : Measure Ω} [IsProbabilityMeasure μ] [IsMarkovKernel κ]

abbrev localBase (z : Ω) (N : ℕ) (q : Plane) := root N q +ᵥ z
abbrev localCoeff (F : ProfileFrame Ω r) (z : Ω) (N : ℕ) (c : Coeff r) (q : Plane) := F.T (root N q) z c
abbrev reference (P : Poly C) (N : ℕ) (q : Plane) := target P (point (tag (corner N q)))

end

variable {Ω : Type*} [MeasurableSpace Ω] {b r : ℕ} {C : Set (ℝ × Coeff b)}
  (J : LinearChart Ω (Poly C) (Coeff r))

/-- Tightness in the pathwise experiments, at any required error probability. -/
def TightLayers (x : ℕ → Plane → Ω) : Prop := ∀ δ : ℝ, 0 < δ → ∃ k : ℕ,
  ∀ᶠ n in atTop, area.real {q | x n q ∉ layer J k} < δ

abbrev localLab (P : Poly C) (R : ℕ) (q : Plane) :=
  GaugePoly.shift C (((root R q).1:ℝ),((root R q).2:ℝ)) (labPoly P (1/R))

variable [AddAction Cell Ω] {F : ProfileFrame Ω r} {X : Ω → Code} {z : Ω} {u : Coeff r}
  {N s : ℕ → ℕ} {κ : Kernel Plane (Ω × Probed r)} [IsMarkovKernel κ] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- One test suffices. Off the layer its value is one. On the layer a value
below one leaves room for both the approximation by a fixed polynomial
and the error of the translated lab polynomial at the same cell corner. -/
theorem not_onGraph (pos : ∀ n, 0 < N n) (grow : Tendsto (fun n => (N (s n) : ℝ)) atTop atTop)
    (c : ∀ n, Choice F z u (J.map z) (N n))
    (pass : Passes (fun n => (N n : ℝ)) (fun n => frozenAt F X z (c n).coeff) s κ tag (tests J))
    (base : ∀ᵐ q ∂volume, (κ q).fst = μ)
    (cov : ∀ g : Cell, ∀ A, J.map (g +ᵥ z) (GaugePoly.shift C (g.1,g.2) A) = F.T g z (J.map z A))
    (P : Poly C) : ¬ OnGraph J κ P := by
  intro graph
  classical
  obtain ⟨k,hk⟩ := ((tight_layers J μ).eventually_lt_const (by norm_num : (0:ℝ) < 1/4)).exists
  let m := 9
  have hm : 4*tolerance m < 1/2 := by norm_num [m,tolerance]
  let d := tolerance m / ((k:ℝ)+1)
  have hd : 0 < d := div_pos (tolerance_pos _) (by positivity)
  have kd : (k:ℝ) * d ≤ tolerance m := by
    have e : d * ((k:ℝ)+1) = tolerance m := div_mul_cancel₀ _ (by positivity); nlinarith
  obtain ⟨i,hp⟩ := exists_uniform_poly P hd
  have lift {x : Ω} (hx : x ∈ layer J k) {A B : Poly C} (hab : ‖A-B‖ ≤ d) :
      ‖J.map x A - J.map x B‖ ≤ tolerance m := by
    rw [← map_sub]; exact (layer_le J hx _).trans ((mul_le_mul_of_nonneg_left hab (by positivity)).trans kd)
  have close x (hx : x ∈ layer J k) (a : Tag) := lift hx (hp a).le
  let idx : Index := (i,k,m)
  let w n := reading tag (graphTest J idx) ∘ record F X z (N (s n)) (c (s n)).coeff
  have limit : Tendsto (fun n => ∫ q, w n q ∂area) atTop (𝓝 (μ.real (layer J k)ᶜ)) := by
    rw [← integral_graphTest J base graph i k m close]; apply (pass unitWindow (.inr (.inr idx))).congr; intro n
    rw [← map_observe (pos (s n))]; exact integral_map (measurable_observe ..).aemeasurable (measurable_graph_reading J idx).aestronglyMeasurable
  obtain ⟨D,hD⟩ := slow_lab_bound P
  have slow : Tendsto (fun n => (1/(N (s n):ℝ))*D) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_const_nhds (x := (1:ℝ))).div_atTop grow).mul_const D
  obtain ⟨n,small,step⟩ := ((limit.eventually_lt_const hk).and (slow.eventually_le_const hd)).exists
  have mw : Measurable (w n) := (measurable_graph_reading J idx).comp (measurable_observe ..)
  have hw q : w n q ∈ Icc 0 1 := graphTest_mem J idx _ _
  have low := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun q => (hw q).1) (integrable_unit_test (ν := area) mw hw) 1
  have high : 3/4 < area.real {q | 1 ≤ w n q}ᶜ := by
    rw [probReal_compl_eq_one_sub (measurableSet_le measurable_const mw)]; linarith only [low,small]
  let R := N (s n); let y := c (s n); let A := labPoly P (1/R)
  apply y.not_half (y.poly + y.radius • A); rw [div_eq_mul_inv,y.fits_adjust]
  refine high.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [ae_unit] with q hq passq
  let x := localBase z R q; let a := tag (corner R q)
  let v := localCoeff F z R y.coeff q; let B := target (polyList C i) (point a)
  change ¬ 1 ≤ (if x ∈ layer J k then gate (tolerance m) (J.map x B) (record F X z R y.coeff q).2.2.1 else 1) at passq
  rw [record_fst] at passq; split_ifs at passq with hx
  · have near : ‖v-J.map x B‖ < 2*tolerance m :=
      lt_of_not_ge fun far => passq (gate_one (tolerance_pos _) far).ge
    have lab : ‖J.map x (localLab P R q) - J.map x (reference P R q)‖ ≤ tolerance m := by
      apply lift hx; rw [reference,point_tag (corner_mem (pos _) hq)]; exact (hD (pos _) q hq).trans step
    have err : ‖J.map x (localLab P R q) - J.map x B‖ ≤ tolerance m + tolerance m :=
      (norm_sub_le_norm_sub_add_norm_sub _ (J.map x (reference P R q)) _).trans (add_le_add lab (close x hx a))
    change ‖v - F.T (root R q) z (J.map z A)‖ < (2:ℝ)⁻¹
    rw [← cov]; change ‖v - J.map x (localLab P R q)‖ < _
    apply lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (J.map x B) _)
    rw [norm_sub_rev (J.map x B)]; linarith only [near,err,hm]
  · exact (passq le_rfl).elim
end E101.Model.Refit

namespace E101.Model
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open Process Stationary Scenery Set Radial E101.Bundle
namespace GaugeField
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] {b r : ℕ}
  {D : IsDrawing μ gap X} {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b}
  {S : GaugeSetup D M φ} {F : ProfileFrame Ω r} (G : GaugeField S F)

/-- Use only the projected identity; the crossing tags need not be functions of the graph point. -/
theorem onGraph_of_dirac {κ : Kernel Plane (Ω × Probed r)} {K : Kernel Plane (Fiber (Coeff b))}
    (marg : HasConstantMarginal G.constantChart κ K) (P : S.E)
    (field : ∀ᵐ q ∂volume, K q = Measure.dirac (finite (P.val.eval q))) : Refit.OnGraph G.toLinearChart κ P := by
  filter_upwards [marg,field] with q hq hfield
  let H := {t : Ω × Fiber (Coeff r) | t.2 = finite (G.map t.1 (Refit.target P q))}
  have mH : MeasurableSet H := measurableSet_eq_fun measurable_snd ((continuous_finite.measurable.comp (G.meas _)).comp measurable_fst)
  have mproj : Measurable (localPair (Ω := Ω) (r := r)) := measurable_fst.prodMk measurable_snd.fst
  apply ae_of_ae_map (p := (· ∈ H)) mproj.aemeasurable
  change ∀ᵐ t ∂(κ q).map (fun u => (u.1,u.2.1)), t ∈ H
  have ins : Measurable (fun z : Ω => (z,finite (P.val.eval q))) := measurable_id.prodMk measurable_const
  rw [hq,hfield,Measure.prod_dirac,Measure.map_map (measurable_fst.prodMk G.constantChart.measurable_put) ins]
  apply (ae_map_iff (p := (· ∈ H)) ((measurable_fst.prodMk G.constantChart.measurable_put).comp ins).aemeasurable mH).mpr
  apply ae_of_all; intro z
  change G.constantChart.put z (finite (P.val.eval q)) = finite (G.map z (Refit.target P q))
  simp [constantChart,constChart,Refit.target]
/-! ## Majority choice and final refit -/
variable [T : ∀ i, TopologicalSpace (A i)] [P : ∀ i, PolishSpace (A i)] [bA : ∀ i, BorelSpace (A i)]

include G

/-- If no outside direction exists, the *entire* framed space consists of actual
padded polynomial substitutions, almost surely. Seeds are chosen after the preliminary
sampler's good event; the polynomial from identification only after its further extraction. -/
theorem outside_or_gauge (phys : F.Physical μ X) (pure : PureCarriers S.law) :
    (∃ ν : ProbabilityMeasure (Ω × Directions r), OutsideDirection S F ν) ∨
      ∀ᵐ z ∂μ, LinearMap.range (F.synth z) = S.gens.space z := by
  classical
  rcases G.before_sampler with out | clean
  · exact Or.inl out
  right
  let I := G.toLinearChart
  -- The conclusion only uses measurable couplings. Keep the refined topology throughout sampling.
  choose T' leT hc P' using fun i => (M.measurable_speed i).exists_continuous
  have bA' (i) : @BorelSpace (A i) (T' i) _ := ⟨(bA i).measurable_eq.trans (borel_eq_borel_of_le (P' i) (P i) (leT i)).symm⟩
  obtain ⟨t,ht,good⟩ := @exists_sceneSample Ω _ _ μ X gap r A _ T' P' bA' _ _ _ _ _ _ _ _ _ _ _ D M F phys hc
    Refit.tag (Refit.tests I) (Refit.integrable_tests I μ)
  let N (n : ℕ) := (t n).factorial
  have pos n : 0 < N n := Nat.factorial_pos _
  filter_upwards [good,ae_all_iff.mpr G.ae_shift,G.ae_range_iff,G.represents] with z hz cov range rep
  have allIn (u : Coeff r) : u ∈ LinearMap.range (I.map z) := by
    by_contra hu
    let c (n : ℕ) := Classical.choice (Refit.exists_choice F z u (I.map z) (pos n) hu)
    obtain ⟨s,hs,κ,L,lim⟩ := hz (fun n => (c n).coeff)
    let _ := lim.spatial
    let _ := lim.jets
    have marg := clean κ lim.stationary
    have pass : Passes (fun n => (N n : ℝ)) (fun n => frozenAt F X z (c n).coeff) s κ Refit.tag (Refit.tests I) := lim.extra
    have fit := Refit.finite_mass G.constantChart marg pos c (fun W j => pass W (.inl j))
    have pairs := pairCouplings_of_stationary D G.constantChart S.meas S.spans S.affine
      lim.stationary lim.reads lim.same marg
    obtain ⟨P,symbol,identified⟩ := pairs.exists_qpoly pure fit
    let B : S.E := ⟨P,symbol⟩
    have graph := G.onGraph_of_dirac marg B identified
    have grow : Tendsto (fun n => (N (s n) : ℝ)) atTop atTop := tendsto_factorialScale.comp (ht.comp hs).tendsto_atTop
    exact Refit.not_onGraph I pos grow c pass (lim.stationary.mono fun _ h => h.1) cov B graph
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩; exact (range u).mp (allIn u)
  · rw [S.gens_space]; rintro _ ⟨P,rfl⟩; exact ⟨_,rep P⟩
end GaugeField
end E101.Model
