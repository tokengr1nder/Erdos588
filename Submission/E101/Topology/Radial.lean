/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Submission.E101.Linear.Bundle
public import Mathlib.Dynamics.Ergodic.Conservative

@[expose] public noncomputable section

/-! # The compact radial fiber

The closed unit ball, not the one-point compactification or projective space:
its boundary remembers the **oriented** direction of escape. In finite real
dimension it inherits `CompactSpace` and `MetricSpace`; no basis, choice of a
Euclidean norm, or positive-rank assumption is required.
-/

namespace E101.Radial
open Stationary MeasureTheory Set Filter Function Metric Topology NormedSpace
section
abbrev Fiber (V : Type*) [NormedAddCommGroup V] := ↥(closedBall (0 : V) 1)
abbrev Direction (V : Type*) [NormedAddCommGroup V] := ↥(sphere (0 : V) 1)

variable {V : Type*} [NormedAddCommGroup V]

/-- The missing radial coordinate. Zero exactly on the sphere. -/
def height (x : Fiber V) : ℝ := 1 - ‖x.val‖

/-- The same height identity for a scalar readout and a vector chart. -/
theorem normalized_height {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {x : Fiber V} {w : W} {y : Fiber W} (hd : 0 < height x + ‖w‖) (h : (height x + ‖w‖) • y.val = w) :
    height y = (height x + ‖w‖)⁻¹ * height x := by
  have eqn := congrArg norm h
  rw [norm_smul,Real.norm_of_nonneg hd.le] at eqn
  rw [← div_eq_inv_mul,eq_div_iff hd.ne',mul_comm,show height y = 1 - ‖y.val‖ from rfl,
    mul_sub,mul_one,eqn,add_sub_cancel_right]

theorem norm_le_one (x : Fiber V) : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property

theorem height_nonneg (x : Fiber V) : 0 ≤ height x := sub_nonneg.mpr (norm_le_one x)

@[fun_prop] theorem continuous_height : Continuous (height (V := V)) :=
  continuous_const.sub continuous_subtype_val.norm

/-- Include a unit direction, without identifying antipodes. -/
def boundary (e : Direction V) : Fiber V := ⟨e.val, sphere_subset_closedBall e.property⟩

@[simp] theorem boundary_val (e : Direction V) : (boundary e).val = e.val := rfl

@[simp] theorem height_boundary (e : Direction V) : height (boundary e) = 0 := by
  simp [height, norm_eq_of_mem_sphere e]

theorem scale_pos (v : V) : 0 < 1 + ‖v‖ := by positivity

variable [NormedSpace ℝ V]

theorem norm_scaled (v : V) : ‖(1 + ‖v‖)⁻¹ • v‖ = ‖v‖ / (1 + ‖v‖) := by
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (scale_pos v)).le, div_eq_inv_mul]

/-- The finite chart, `v ↦ v / (1 + ‖v‖)`. -/
def finite (v : V) : Fiber V := ⟨(1 + ‖v‖)⁻¹ • v, mem_closedBall_zero_iff.mpr <| by
  rw [norm_scaled, div_le_one (scale_pos v)]; linarith⟩

@[simp] theorem finite_val (v : V) : (finite v).val = (1 + ‖v‖)⁻¹ • v := rfl

@[simp] theorem height_finite (v : V) : height (finite v) = (1 + ‖v‖)⁻¹ := by
  rw [height, finite_val, norm_scaled]; field_simp [(scale_pos v).ne']; ring

theorem height_finite_pos (v : V) : 0 < height (finite v) := by
  rw [height_finite]; exact inv_pos.mpr (scale_pos v)

@[fun_prop] theorem continuous_finite : Continuous (finite (V := V)) :=
  (((continuous_const.add continuous_norm).inv₀ fun v => (scale_pos v).ne').smul continuous_id).subtype_mk _

/-- Only a finite readback when `0 < height x`. Use `decode` to distinguish
infinity from a vector. -/
def unscale (x : Fiber V) : V := (height x)⁻¹ • x.val

@[simp] theorem unscale_finite (v : V) : unscale (finite v) = v := by
  simp [unscale, smul_smul, (scale_pos v).ne']

theorem finite_unscale {x : Fiber V} (hx : 0 < height x) : finite (unscale x) = x := by
  apply Subtype.ext
  rw [finite_val, unscale, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hx).le, smul_smul]
  suffices (1 + (height x)⁻¹ * ‖x.val‖)⁻¹ * (height x)⁻¹ = 1 by rw [this, one_smul]
  have h : height x + ‖x.val‖ = 1 := sub_add_cancel ..
  field_simp [hx.ne']; linarith

/-- The vector chart is a homeomorphism onto the relative open interior. -/
def finiteChart : V ≃ₜ {x : Fiber V // 0 < height x} where
  toFun v := ⟨finite v, height_finite_pos v⟩
  invFun x := unscale x.val
  left_inv := unscale_finite
  right_inv x := Subtype.ext (finite_unscale x.property)
  continuous_toFun := continuous_finite.subtype_mk _
  continuous_invFun := ((continuous_height.comp continuous_subtype_val).inv₀ fun x => x.property.ne').smul
    (continuous_subtype_val.comp continuous_subtype_val)

theorem isOpenEmbedding_finite : Topology.IsOpenEmbedding (finite (V := V)) :=
  (isOpen_lt continuous_const continuous_height).isOpenEmbedding_subtypeVal.comp finiteChart.isOpenEmbedding

theorem range_finite : range (finite (V := V)) = {x | 0 < height x} := by
  ext x; exact ⟨fun ⟨v, hv⟩ => hv ▸ height_finite_pos v, fun hx => ⟨_, finite_unscale hx⟩⟩

theorem denseRange_finite : DenseRange (finite (V := V)) := by
  intro x
  rw [closure_subtype, range_finite]
  have h : Subtype.val '' {y : Fiber V | 0 < height y} = ball (0 : V) 1 := by
    ext v
    simp only [mem_image, mem_ofPred_eq, mem_ball_zero_iff]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ sub_pos.mp hy,
      fun hv => ⟨⟨v, mem_closedBall_zero_iff.mpr hv.le⟩, sub_pos.mpr hv, rfl⟩⟩
  rw [h, closure_ball _ one_ne_zero]; exact x.property

/-- Exhaustion of the *entire* closed ball, including in dimension zero. -/
theorem finite_or_boundary (x : Fiber V) : (∃ v, finite v = x) ∨ (∃ e, boundary e = x) := by
  by_cases h : 0 < height x
  · exact .inl ⟨_, finite_unscale h⟩
  · refine .inr ⟨⟨x.val, mem_sphere_zero_iff_norm.mpr ?_⟩, rfl⟩
    exact le_antisymm (norm_le_one x) (by simpa [height, not_lt] using h)

instance : Nonempty (Fiber V) := ⟨finite (0 : V)⟩

section Borel
end Borel
end

/-! ## Linear readouts at oriented infinity -/
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The compact scalar line is the radial interval, with signed endpoints `±1`. -/
def Reads (L : V →ₗ[ℝ] ℝ) (x : Fiber V) (y : Fiber ℝ) : Prop := (height x + |L x.val|) * y.val = L x.val

theorem reads_finite_iff (L : V →ₗ[ℝ] ℝ) (v : V) (y : Fiber ℝ) :
    Reads L (finite v) y ↔ y = finite (L v) := by
  have hp : 0 < 1 + ‖v‖ := by positivity
  have hq : 0 < 1 + |L v| := by positivity
  rw [Reads, height_finite, finite_val, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp),
    ← mul_one_add, mul_assoc, mul_right_inj' (inv_pos.mpr hp).ne', Subtype.ext_iff, finite_val,
    smul_eq_mul, Real.norm_eq_abs]
  constructor <;> intro h <;> field_simp [hq.ne'] at * <;> linarith only [h]

/-- Taking absolute values removes the sign of the reading. The output height
is the input height divided by the normalization at every nonblind point. -/
theorem Reads.finite_iff {L : V →ₗ[ℝ] ℝ} {x : Fiber V} {y : Fiber ℝ} (h : Reads L x y)
    (good : height x + |L x.val| ≠ 0) : 0 < height y ↔ 0 < height x := by
  have pos := lt_of_le_of_ne (add_nonneg (height_nonneg x) (abs_nonneg _)) good.symm
  have hp : 0 < height x + ‖L x.val‖ := pos
  rw [normalized_height (y := y) hp h,mul_pos_iff_of_pos_left (inv_pos.mpr hp)]

abbrev PairState (V : Type*) [NormedAddCommGroup V] := Fiber V × Fiber ℝ × Fiber ℝ

/-- Two readings of the *same* fiber point, allowed to be independently blind. -/
def PairReads (L M : V →ₗ[ℝ] ℝ) (z : PairState V) : Prop := Reads L z.1 z.2.1 ∧ Reads M z.1 z.2.2

theorem pairReads_finite (L M : V →ₗ[ℝ] ℝ) (v : V) :
    PairReads L M (finite v, finite (L v), finite (M v)) :=
  ⟨(reads_finite_iff ..).mpr rfl, (reads_finite_iff ..).mpr rfl⟩

variable [FiniteDimensional ℝ V]

section Divergence
end Divergence
end

/-! ## Functorial compactification of invertible linear charts -/
section
variable {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Positive even at the sphere, since an isomorphism cannot kill a direction. -/
def denom (E : V ≃ₗ[ℝ] W) (x : Fiber V) : ℝ := height x + ‖E x.val‖

theorem denom_pos (E : V ≃ₗ[ℝ] W) (x : Fiber V) : 0 < denom E x := by
  by_cases h : x.val = 0
  · simp [denom, height, h]
  · exact add_pos_of_nonneg_of_pos (height_nonneg x) (norm_pos_iff.mpr (E.map_ne_zero_iff.mpr h))

/-- On the sphere the only normalization is by a **positive** scalar. -/
def mapDirection (E : V ≃ₗ[ℝ] W) (e : Direction V) : Direction W :=
  ⟨normalize (E e.val), mem_sphere_zero_iff_norm.mpr <|
    norm_normalize (E.map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere e))⟩

variable [FiniteDimensional ℝ V]

/-- `x ↦ E x / (1 - ‖x‖ + ‖E x‖)` on the whole compactum. -/
def transport (E : V ≃ₗ[ℝ] W) : C(Fiber V, Fiber W) where
  toFun x := ⟨(denom E x)⁻¹ • E x.val, mem_closedBall_zero_iff.mpr <| by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (denom_pos E x)).le, ← div_eq_inv_mul,
      div_le_one (denom_pos E x)]; exact le_add_of_nonneg_left (height_nonneg x)⟩
  continuous_toFun := by
    have hc := E.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_subtype_val (p := (· ∈ closedBall (0 : V) 1)))
    exact (((continuous_height.add hc.norm).inv₀ fun x => (denom_pos E x).ne').smul hc).subtype_mk _

@[simp] theorem transport_val (E : V ≃ₗ[ℝ] W) (x : Fiber V) :
    (transport E x).val = (denom E x)⁻¹ • E x.val := rfl

@[simp] theorem transport_finite (E : V ≃ₗ[ℝ] W) (v : V) :
    transport E (finite v) = finite (E v) := by
  have hp : 0 < 1 + ‖v‖ := by positivity
  have hd : denom E (finite v) = (1 + ‖v‖)⁻¹ * (1 + ‖E v‖) := by
    rw [denom, height_finite, finite_val, map_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le]
    ring
  apply Subtype.ext
  simp [hd, smul_smul, hp.ne']

@[simp] theorem transport_boundary (E : V ≃ₗ[ℝ] W) (e : Direction V) :
    transport E (boundary e) = boundary (mapDirection E e) := by
  apply Subtype.ext; simp [denom, mapDirection, NormedSpace.normalize]

@[simp] theorem transport_refl (x : Fiber V) : transport (.refl ℝ V) x = x := by
  apply Subtype.ext; simp [denom, height]

variable [FiniteDimensional ℝ W]

/-- Composition on finite *and* infinite arguments. The dense finite chart
also shows that there is only one possible continuous extension. -/
theorem transport_trans (E : V ≃ₗ[ℝ] W) (F : W ≃ₗ[ℝ] U) (x : Fiber V) :
    transport (E.trans F) x = transport F (transport E x) := by
  apply congrFun (denseRange_finite.equalizer (transport (E.trans F)).continuous
    ((transport F).continuous.comp (transport E).continuous) ?_) x
  funext v; simp [comp_def]

/-- A compactified change of coordinates is a homeomorphism. -/
def transportEquiv (E : V ≃ₗ[ℝ] W) : Fiber V ≃ₜ Fiber W where
  toFun := transport E
  invFun := transport E.symm
  left_inv x := by rw [← transport_trans, LinearEquiv.self_trans_symm, transport_refl]
  right_inv x := by rw [← transport_trans, LinearEquiv.symm_trans_self, transport_refl]
  continuous_toFun := (transport E).continuous
  continuous_invFun := (transport E.symm).continuous
end

/-! ## Binomial growth of unipotent powers -/
section
open Finset Asymptotics
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The forward-difference operator. Our unipotence hypothesis is just
`IsNilpotent (delta E)`. -/
def delta (E : V ≃ₗ[ℝ] V) : Module.End ℝ V := E.toLinearMap - 1

@[simp] theorem delta_apply (E : V ≃ₗ[ℝ] V) (v : V) : delta E v = E v - v := rfl

/-- Exact Newton expansion on vectors, before any radial normalization. -/
theorem pow_binomial (E : V ≃ₗ[ℝ] V) (v : V) (n : ℕ) :
    (E ^ n) v = ∑ j ∈ range (n+1), (n.choose j : ℝ) • (delta E ^ j) v := by
  calc (E ^ n) v = (E.toLinearMap ^ n) v := by rw [LinearEquiv.pow_apply, Module.End.pow_apply]; rfl
    _ = ((delta E + 1) ^ n) v := by simp [delta]
    _ = _ := by
      rw [(Commute.one_right _).add_pow]
      simp only [one_pow, mul_one, LinearMap.sum_apply, Module.End.mul_apply, Module.End.natCast_apply,
        map_nsmul, Nat.cast_smul_eq_nsmul]

/-- Once a difference vanishes, all subsequent differences vanish too. -/
theorem pow_apply_zero_of_le (D : Module.End ℝ V) {k j : ℕ} (h : k ≤ j) {v : V}
    (hk : (D ^ k) v = 0) : (D ^ j) v = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, pow_add, Module.End.mul_apply, hk, map_zero]

theorem pow_binomial_truncated (E : V ≃ₗ[ℝ] V) (v : V) {k : ℕ} (hk : (delta E ^ (k+1)) v = 0)
    (n : ℕ) : (E ^ n) v = ∑ j ∈ range (k+1), (n.choose j : ℝ) • (delta E ^ j) v := by
  rw [pow_binomial]
  rcases le_total (n+1) (k+1) with h | h
  · apply sum_subset (range_mono h); intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (by simpa using hj : n < j)]
  · symm; apply sum_subset (range_mono h); intro j _ hj
    simp [pow_apply_zero_of_le (delta E) (by simpa using hj : k+1 ≤ j) hk]

private theorem choose_rescaled (j k : ℕ) (hj : j ≤ k) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ k)⁻¹ * (n.choose j : ℝ)) atTop
      (𝓝 (if j = k then (j.factorial : ℝ)⁻¹ else 0)) := by
  simp_rw [← div_eq_inv_mul]
  apply ((isEquivalent_choose j).div (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ)^k))).tendsto_nhds_iff.mpr
  change Tendsto (fun n : ℕ => (n : ℝ)^j / (j.factorial : ℝ) / (n : ℝ)^k) _ _
  simp_rw [div_right_comm _ (j.factorial : ℝ)]
  rcases hj.eq_or_lt with rfl | hj
  · rw [ite_eq_left rfl]; apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [(pow_ne_zero j (Nat.cast_ne_zero.mpr hn.ne') : (n : ℝ)^j ≠ 0)]
  · rw [ite_eq_right hj.ne]
    simpa only [Function.comp_apply, zero_div] using ((tendsto_pow_div_pow_atTop_zero hj (𝕜 := ℝ)).comp
      tendsto_natCast_atTop_atTop).div_const (j.factorial : ℝ)

/-- The leading term of the binomial orbit. In particular a nonconstant
finite orbit has polynomial divergence, not merely an unbounded subsequence. -/
theorem tendsto_rescaled_pow (E : V ≃ₗ[ℝ] V) (v : V) {k : ℕ} (hk : (delta E ^ (k+1)) v = 0) :
    Tendsto (fun n : ℕ => ((n : ℝ)^k)⁻¹ • (E^n) v) atTop (𝓝 ((k.factorial : ℝ)⁻¹ • (delta E ^ k) v)) := by
  have h := tendsto_finsetSum (range (k+1)) (fun j hj =>
    (choose_rescaled j k (Nat.le_of_lt_succ (mem_range.mp hj))).smul_const ((delta E ^ j) v))
  simp only [ite_smul, zero_smul] at h
  simpa only [pow_binomial_truncated E v hk, Finset.smul_sum, smul_smul, sum_ite_eq', Finset.mem_range,
    Nat.lt_succ_self, ite_true] using h
end

/-! ## A compactified subspace inside a larger chart -/
section
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Include the radial ball of a subspace, isometrically. -/
def subFiber (S : Submodule ℝ V) : C(Fiber S, Fiber V) where
  toFun x := ⟨x.val.val, mem_closedBall_zero_iff.mpr (norm_le_one x)⟩
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem isometry_subFiber (S : Submodule ℝ V) : Isometry (subFiber S) := fun _ _ => rfl

@[simp] theorem subFiber_finite (S : Submodule ℝ V) (v : S) : subFiber S (finite v) = finite v.val := rfl

theorem range_subFiber (S : Submodule ℝ V) : range (subFiber S) = {x : Fiber V | x.val ∈ S} := by
  ext x
  exact ⟨fun ⟨y, h⟩ => h ▸ y.val.property, fun h => ⟨⟨⟨x.val, h⟩, mem_closedBall_zero_iff.mpr (norm_le_one x)⟩, rfl⟩⟩
end

/-! ## Radial fibers for strict Borel matrix cocycles -/
section
open Scenery
variable {Ω V : Type*} [MeasurableSpace Ω] [AddAction Site Ω]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A scenery transport on the compactum, not just on its finite stratum. -/
def linearCocycle (T : Site → Ω → V ≃ₗ[ℝ] V)
    (hm : ∀ g v, Measurable fun ω => T g ω v)
    (h0 : ∀ ω v, T 0 ω v = v)
    (ha : ∀ g p ω v, T (g+p) ω v = T g (p +ᵥ ω) (T p ω v)) : Scenery.Cocycle Ω (Fiber V) where
  transport g ω := transport (T g ω)
  meas g x := ((measurable_const.add (hm g x.val).norm).inv.smul (hm g x.val)).subtype_mk
  zero ω x := by rw [show T 0 ω = .refl ℝ V from LinearEquiv.ext (h0 ω), transport_refl]
  add g p ω x := by
    rw [show T (g+p) ω = (T p ω).trans (T g (p +ᵥ ω)) from LinearEquiv.ext (ha g p ω), transport_trans]

/-- Finite-rank constructor checking only the scalar coefficients of each column. -/
def matrixCocycle {r : ℕ} (T : Site → Ω → Bundle.Vec r ≃ₗ[ℝ] Bundle.Vec r)
    (hm : ∀ g i j, Measurable fun ω => T g ω (Pi.single j 1) i)
    (h0 : ∀ ω v, T 0 ω v = v)
    (ha : ∀ g p ω v, T (g+p) ω v = T g (p +ᵥ ω) (T p ω v)) : Scenery.Cocycle Ω (Fiber (Bundle.Vec r)) :=
  linearCocycle T (fun g v => Measurable.of_eval fun i => by
    have he (ω : Ω) : T g ω v i = ∑ j, v j * T g ω (Pi.single j 1) i := by
      have h := congrArg (fun c => T g ω c i) ((Pi.basisFun ℝ (Fin r)).sum_repr v)
      simpa [Pi.basisFun_apply, Finset.sum_apply] using h.symm
    simp_rw [he]; exact Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (hm g i j)) h0 ha

/-- In particular the actual rebasing cocycle of a profile frame admits frozen
radial seeds, with no artificial scale or radius cutoff. -/
def _root_.E101.Bundle.ProfileFrame.radialCocycle {r : ℕ} (F : Bundle.ProfileFrame Ω r) :
    Scenery.Cocycle Ω (Fiber (Bundle.Vec r)) :=
  matrixCocycle F.T (fun g i j => F.measurable_T g (Pi.single j 1) i) F.zero F.add
end

/-! ## Recurrence of deterministic unipotent transport -/
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The compactified powers are actual iterates of one continuous self-map. -/
theorem iterate_transport (E : V ≃ₗ[ℝ] V) (x : Fiber V) (n : ℕ) :
    (transport E)^[n] x = transport (E^n) x := by
  induction n with
  | zero => exact (transport_refl x).symm
  | succ n ih => rw [iterate_succ_apply', ih, ← transport_trans, pow_succ']; rfl

/-- A positive rescaling may be performed simultaneously in the numerator
and denominator to compute a radial limit. -/
theorem tendsto_transport_rescaled {ι : Type*} {l : Filter ι} (x : Fiber V)
    (E : ι → V ≃ₗ[ℝ] V) {a : ι → ℝ} (ha : ∀ᶠ i in l, 0 < a i) (hz : Tendsto a l (𝓝 0))
    {w : V} (hw : w ≠ 0) (h : Tendsto (fun i => a i • E i x.val) l (𝓝 w)) :
    Tendsto (fun i => transport (E i) x) l
      (𝓝 (boundary ⟨NormedSpace.normalize w, mem_sphere_zero_iff_norm.mpr (norm_normalize hw)⟩)) := by
  apply tendsto_subtype_rng.mpr
  have hd := (hz.mul_const (height x)).add h.norm
  simp only [zero_mul, zero_add] at hd
  apply ((hd.inv₀ (norm_ne_zero_iff.mpr hw)).smul h).congr'
  filter_upwards [ha] with i hi
  simp only [transport_val, norm_smul, Real.norm_of_nonneg hi.le, ← mul_add, mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ hi.ne', mul_one, denom]

/-- The forward limit, given its highest active difference. -/
theorem tendsto_iterate_topDirection (E : V ≃ₗ[ℝ] V) (x : Fiber V) {k : ℕ} (hk : k ≠ 0)
    (ht : (delta E ^ k) x.val ≠ 0) (hz : (delta E ^ (k+1)) x.val = 0) :
    Tendsto (fun n => (transport E)^[n] x) atTop (𝓝 (boundary
      ⟨NormedSpace.normalize ((delta E ^ k) x.val), mem_sphere_zero_iff_norm.mpr (norm_normalize ht)⟩)) := by
  have hc : 0 < (k.factorial : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr k.factorial_pos)
  simp_rw [iterate_transport]
  have h := tendsto_transport_rescaled x (fun n : ℕ => E^n)
    (a := fun n => ((n : ℝ)^k)⁻¹)
    ((eventually_gt_atTop 0).mono fun n hn => inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hn) _))
    (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop))
    (smul_ne_zero hc.ne' ht) (tendsto_rescaled_pow E x.val hz)
  simpa only [normalize_smul_of_pos hc] using h

/-- Every nonfixed starting point, on either stratum, goes to a fixed
*oriented* boundary vector (equality as vectors, not just collinearity). -/
theorem nonfixed_tends_to_fixed_boundary (E : V ≃ₗ[ℝ] V) (hU : IsNilpotent (delta E))
    (x : Fiber V) (hx : E x.val ≠ x.val) : ∃ e : Direction V, E e.val = e.val ∧
      Tendsto (fun n => (transport E)^[n] x) atTop (𝓝 (boundary e)) := by
  classical
  have hex : ∃ n : ℕ, (delta E ^ n) x.val = 0 := by
    obtain ⟨m, hm⟩ := hU; exact ⟨m, by rw [hm, LinearMap.zero_apply]⟩
  have hspec := Nat.find_spec hex
  cases hfind : Nat.find hex with
  | zero =>
    rw [hfind, pow_zero, Module.End.one_apply] at hspec
    exact (hx (by simp [hspec])).elim
  | succ k =>
    rw [hfind] at hspec
    have ht : (delta E ^ k) x.val ≠ 0 := Nat.find_min hex (by omega)
    have hk : k ≠ 0 := by
      rintro rfl
      exact hx (sub_eq_zero.mp (by simpa only [Nat.zero_add, pow_one, delta_apply] using hspec))
    let w := (delta E ^ k) x.val
    have hfix : E w = w := sub_eq_zero.mp (by simpa only [pow_succ', Module.End.mul_apply, delta_apply] using hspec)
    exact ⟨⟨NormedSpace.normalize w, mem_sphere_zero_iff_norm.mpr (norm_normalize ht)⟩,
      by change E (‖w‖⁻¹ • w) = ‖w‖⁻¹ • w; rw [map_smul, hfix],
      tendsto_iterate_topDirection E x hk ht hspec⟩

/-- A recurrent point in the radial ball is fixed already in the original
linear coordinates. -/
theorem fixed_of_recurrent (E : V ≃ₗ[ℝ] V) (hU : IsNilpotent (delta E)) (x : Fiber V)
    (hr : MapClusterPt x atTop (fun n => (transport E)^[n] x)) : E x.val = x.val := by
  by_contra hx
  obtain ⟨e, he, ht⟩ := nonfixed_tends_to_fixed_boundary E hU x hx
  obtain ⟨s, hs, hs'⟩ := hr.exists_seq_tendsto
  have h := tendsto_nhds_unique hs (ht.comp hs')
  exact hx (h ▸ he)

variable [MeasurableSpace V] [BorelSpace V]

/-- Finite invariant measures (in particular probabilities) charge only the
closed ball of the fixed subspace. Invariance is equality of the push-forward. -/
theorem ae_fixed (E : V ≃ₗ[ℝ] V) (hU : IsNilpotent (delta E)) (μ : Measure (Fiber V))
    [IsFiniteMeasure μ] (hinv : μ.map (transport E) = μ) : ∀ᵐ x ∂μ, E x.val = x.val := by
  have hm : MeasurePreserving (transport E) μ μ := ⟨(transport E).continuous.measurable, hinv⟩
  filter_upwards [hm.conservative.ae_frequently_mem_of_mem_nhds] with x hx
  exact fixed_of_recurrent E hU x (mapClusterPt_iff_frequently.mpr hx)
end

/-! ## The fixed polynomial parameter over an ergodic microscopic base -/
open Measure
variable {X K V : Type*} [MeasurableSpace X] [MeasurableSpace K]

private theorem fixed_joining {t y : X → X} (ρ : Measure (X × K)) [IsProbabilityMeasure ρ]
    (erg : PairErgodic t y ρ.fst) (h : PairInvariant (Prod.map t id) (Prod.map y id) ρ) :
    ρ = ρ.fst.prod ρ.snd := by
  apply Measure.ext_prod; intro s u hs hu
  let ν := (ρ.restrict (Prod.snd ⁻¹' u)).fst
  have inv : PairInvariant t y ν := by
    have h' : PairInvariant (Prod.map t id) (Prod.map y id) (ρ.restrict (Prod.snd ⁻¹' u)) :=
      ⟨h.time.restrict_preimage (measurable_snd hu), h.space.restrict_preimage (measurable_snd hu)⟩
    exact h'.map_of_ae measurable_fst erg.time.measurable erg.space.measurable .rfl .rfl
  have hac : ν ≪ ρ.fst := absolutelyContinuous_of_le (Measure.fst_mono restrict_le_self)
  obtain ⟨c, hc⟩ := erg.ae_eq_const (measurable_rnDeriv ν ρ.fst) (inv.time.rnDeriv_comp_aeEq erg.time)
    (inv.space.rnDeriv_comp_aeEq erg.space)
  have he : ν = c • ρ.fst := by
    ext S hS
    calc ν S = ∫⁻ z in S, ν.rnDeriv ρ.fst z ∂ρ.fst := (setLIntegral_rnDeriv hac _).symm
      _ = ∫⁻ _ in S, c ∂ρ.fst := lintegral_congr_ae (hc.filter_mono (ae_mono restrict_le_self))
      _ = _ := by simp
  have mass : c = ρ.snd u := by
    calc c = ν univ := by rw [he]; simp
      _ = ρ.snd u := by dsimp only [ν]; rw [Measure.fst_univ, Measure.restrict_apply_univ, Measure.snd_apply hu]
  calc ρ (s ×ˢ u) = ν s := by dsimp only [ν]; rw [Measure.fst_apply hs, Measure.restrict_apply (measurable_fst hs)]; rfl
    _ = _ := by rw [he, Measure.smul_apply, Measure.prod_prod, mass, smul_eq_mul, mul_comm]

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- For deterministic unipotent shifts over a **jointly** ergodic base,
independence follows, not merely constancy of the first marginal. -/
theorem unipotent_joining {t y : X → X} (A B : V ≃ₗ[ℝ] V)
    (hA : IsNilpotent (delta A)) (hB : IsNilpotent (delta B))
    (ρ : Measure (X × Fiber V)) [IsProbabilityMeasure ρ] (erg : PairErgodic t y ρ.fst)
    (h : PairInvariant (Prod.map t (transport A)) (Prod.map y (transport B)) ρ) :
    ρ = ρ.fst.prod ρ.snd ∧ ∀ᵐ x ∂ρ.snd, A x.val = x.val ∧ B x.val = x.val := by
  have hm : PairInvariant (transport A) (transport B) ρ.snd := h.map_of_ae measurable_snd
    (transport A).continuous.measurable (transport B).continuous.measurable .rfl .rfl
  have fa := ae_fixed A hA ρ.snd hm.time.map_eq
  have fb := ae_fixed B hB ρ.snd hm.space.map_eq
  refine ⟨fixed_joining ρ erg ⟨?_, ?_⟩, fa.and fb⟩
  all_goals
    have proj : MeasurePreserving Prod.snd ρ ρ.snd := ⟨measurable_snd, rfl⟩
  · refine ⟨erg.time.measurable.prodMap measurable_id, (Measure.map_congr ?_).trans h.time.map_eq⟩
    filter_upwards [proj.quasiMeasurePreserving.ae fa] with z hz
    exact Prod.ext rfl (Subtype.ext (by simp [denom, height, hz]))
  · refine ⟨erg.space.measurable.prodMap measurable_id, (Measure.map_congr ?_).trans h.space.map_eq⟩
    filter_upwards [proj.quasiMeasurePreserving.ae fb] with z hz
    exact Prod.ext rfl (Subtype.ext (by simp [denom, height, hz]))
end E101.Radial
