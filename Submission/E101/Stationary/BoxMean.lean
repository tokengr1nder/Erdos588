/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Submission.E101.Stationary.ErgComponent

@[expose] public section

/-!
# Orbit averages of observations

`lpOrbitMean` is the average of the pullback iterates in `Lp`. Its values are
represented by the *actual* real orbit averages `birkhoffAverage ℝ T f n`,
even when the input is specified only up to a.e. equality. These lemmas do
not require invertibility or ergodicity. At length zero the average is zero.
-/

namespace E101.Stationary
open MeasureTheory Function Filter Finset
open scoped ENNReal Topology
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T S : X → X} {f g : X → ℝ}

/-- Change of variables for an a.e. strongly measurable observation; the map
need not be an embedding. -/
theorem integral_observation_comp (hS : MeasurePreserving S μ μ) (hf : AEStronglyMeasurable f μ) :
    (∫ x, f (S x) ∂μ) = ∫ x, f x ∂μ := by
  calc
    _ = ∫ x, f x ∂μ.map S := (integral_map hS.measurable.aemeasurable (by simpa only [hS.map_eq] using hf)).symm
    _ = _ := by rw [hS.map_eq]

/-- Identify a distance in `L¹` with the mean absolute difference of any
specified representatives, without selecting new representatives. -/
theorem integral_abs_sub_eq_dist {u v : Lp ℝ 1 μ} (hu : ⇑u =ᵐ[μ] f) (hv : ⇑v =ᵐ[μ] g) :
    (∫ x, |f x - g x| ∂μ) = dist u v := by
  rw [L1.dist_eq_integral_dist]
  exact integral_congr_ae <| (hu.sub hv).symm.fun_comp abs

/-- Norm convergence in `L¹` in terms of the observed, real-valued errors. -/
theorem tendsto_L1_iff_integral_abs_sub {ι : Type*} {l : Filter ι} {U : ι → Lp ℝ 1 μ}
    {F : ι → X → ℝ} {v : Lp ℝ 1 μ} (hU : ∀ i, ⇑(U i) =ᵐ[μ] F i) (hv : ⇑v =ᵐ[μ] g) :
    Tendsto U l (𝓝 v) ↔ Tendsto (fun i => ∫ x, |F i x - g x| ∂μ) l (𝓝 0) := by
  simp_rw [fun i => integral_abs_sub_eq_dist (hU i) hv]
  exact tendsto_iff_dist_tendsto_zero

theorem integrable_orbitMean (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (n : ℕ) :
    Integrable (birkhoffAverage ℝ T f n) μ :=
  (integrable_finsetSum (range n) fun k _ => (hT.iterate k).integrable_comp_of_integrable hf).const_mul _

theorem integral_orbitMean (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) {n : ℕ}
    (hn : n ≠ 0) : (∫ x, birkhoffAverage ℝ T f n x ∂μ) = ∫ x, f x ∂μ := by
  change (∫ x, (n : ℝ)⁻¹ * ∑ k ∈ range n, f (T^[k] x) ∂μ) = _
  rw [integral_const_mul, integral_finsetSum (f := fun k x => f (T^[k] x)) _ fun k _ => (hT.iterate k).integrable_comp_of_integrable hf]
  simp [fun k => integral_observation_comp (hT.iterate k) hf.aestronglyMeasurable, hn]

variable {p : ℝ≥0∞}

/-- The same orbit average, as an operator on equivalence classes. -/
noncomputable def lpOrbitMean (hT : MeasurePreserving T μ μ) (n : ℕ) (u : Lp ℝ p μ) : Lp ℝ p μ :=
  birkhoffAverage ℝ (Lp.compMeasurePreserving T hT) id n u

theorem coeFn_lpOrbitMean (hT : MeasurePreserving T μ μ) (n : ℕ) (u : Lp ℝ p μ) :
    ⇑(lpOrbitMean hT n u) =ᵐ[μ] birkhoffAverage ℝ T u n := by
  let U := Lp.compMeasurePreserving (E := ℝ) (p := p) T hT
  have hk (k : ℕ) : ⇑(U^[k] u) =ᵐ[μ] ⇑u ∘ T^[k] := by
    rw [show U^[k] = _ from Lp.compMeasurePreserving_iterate hT k]
    exact Lp.coeFn_compMeasurePreserving u (hT.iterate k)
  refine (Lp.coeFn_smul (n : ℝ)⁻¹ (∑ k ∈ range n, U^[k] u)).trans ?_
  apply EventuallyEq.const_smul _
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.2 hk] with x hx using sum_congr rfl fun k _ => hx k

theorem coeFn_lpOrbitMean_of_ae (hT : MeasurePreserving T μ μ) (n : ℕ) {u : Lp ℝ p μ}
    (hu : ⇑u =ᵐ[μ] f) : ⇑(lpOrbitMean hT n u) =ᵐ[μ] birkhoffAverage ℝ T f n :=
  (coeFn_lpOrbitMean hT n u).trans (hT.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hu n)

/-- Averaging is nonexpansive, uniformly in the side length. -/
theorem dist_lpOrbitMean_le [Fact (1 ≤ p)] (hT : MeasurePreserving T μ μ) (n : ℕ) (u v : Lp ℝ p μ) :
    dist (lpOrbitMean hT n u) (lpOrbitMean hT n v) ≤ dist u v := by
  refine (dist_birkhoffAverage_birkhoffAverage_le ℝ _ id n u v).trans ?_
  simp only [id_eq, Lp.compMeasurePreserving_iterate, (Lp.isometry_compMeasurePreserving _).dist_eq,
    sum_const, card_range, nsmul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, mul_div_cancel_left₀]

/-- Commuting base maps give commuting pullbacks (pullback reverses the order). -/
theorem commute_pullback (hS : MeasurePreserving S μ μ) (hT : MeasurePreserving T μ μ)
    (hST : Function.Commute S T) : Function.Commute (Lp.compMeasurePreserving (E := ℝ) (p := p) S hS)
      (Lp.compMeasurePreserving T hT) := by
  intro u
  rw [← Lp.compMeasurePreserving_comp_apply u hT hS, ← Lp.compMeasurePreserving_comp_apply u hS hT]
  have he : T ∘ S = S ∘ T := (funext hST).symm
  simp only [he]

/-- A pullback commuting with the generator passes through its finite average. -/
theorem pullback_lpOrbitMean (hS : MeasurePreserving S μ μ) (hT : MeasurePreserving T μ μ)
    (hST : Function.Commute S T) (n : ℕ) (u : Lp ℝ p μ) :
    Lp.compMeasurePreserving S hS (lpOrbitMean hT n u) =
      lpOrbitMean hT n (Lp.compMeasurePreserving S hS u) := by
  change Lp.compMeasurePreservingₗ ℝ S hS (_ • _) = _
  rw [map_smul, birkhoffSum, map_sum]
  exact congrArg ((n : ℝ)⁻¹ • ·) (sum_congr rfl fun k _ => ((commute_pullback hS hT hST).iterate_right k) u)

/-! ## The one-direction mean ergodic theorem in L¹ -/
open Set
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T t y : X → X} {f : X → ℝ}

private noncomputable def lower (u : Lp ℝ 2 μ) : Lp ℝ 1 μ :=
  ((Lp.memLp u).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp u

private theorem lower_ae (u : Lp ℝ 2 μ) : ⇑(lower u) =ᵐ[μ] u := MemLp.coeFn_toLp _

private theorem lower_lipschitz : LipschitzWith 1 (lower (μ := μ)) := by
  intro u v
  rw [ENNReal.coe_one, one_mul, lower, lower, Lp.edist_toLp_toLp, Lp.edist_def]
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)

private theorem lower_dense : DenseRange (lower (μ := μ)) := by
  apply (Lp.simpleFunc.dense (E := ℝ) (p := 1) (μ := μ) (by norm_num)).mono
  intro u hu
  let s : Lp.simpleFunc ℝ 1 μ := ⟨u, hu⟩
  let hs := (Lp.simpleFunc.toSimpleFunc s).memLp_of_isFiniteMeasure 2 μ
  exact ⟨hs.toLp _, Lp.ext ((lower_ae _).trans (hs.coeFn_toLp.trans (Lp.simpleFunc.toSimpleFunc_eq_toFun s)))⟩

private theorem lower_mean (hT : MeasurePreserving T μ μ) (n : ℕ) (v : Lp ℝ 2 μ) :
    lower (lpOrbitMean hT n v) = lpOrbitMean hT n (lower v) :=
  Lp.ext <| (lower_ae _).trans ((coeFn_lpOrbitMean hT n v).trans (coeFn_lpOrbitMean_of_ae hT n (lower_ae v)).symm)

/-- The only Hilbert-space step. -/
private theorem cauchy_mean_lower (hT : MeasurePreserving T μ μ) (v : Lp ℝ 2 μ) :
    CauchySeq (fun n => lpOrbitMean hT n (lower v)) := by
  let U := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ T hT
  have hv := U.toContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection U.norm_toContinuousLinearMap_le v
  have hl := lower_lipschitz.continuous.continuousAt.tendsto.comp hv
  change Tendsto (fun n => lower (lpOrbitMean hT n v)) atTop _ at hl
  simpa only [lower_mean] using hl.cauchySeq

private theorem cauchy_lpOrbitMean (hT : MeasurePreserving T μ μ) (u : Lp ℝ 1 μ) :
    CauchySeq (fun n => lpOrbitMean hT n u) := by
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨v, hv⟩ := lower_dense.exists_dist_lt u (show 0 < ε / 3 by linarith)
  let w := lower v
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (cauchy_mean_lower hT v) (ε / 3) (by linarith)
  refine ⟨N, fun m hm n hn => ?_⟩
  calc
    _ ≤ dist (lpOrbitMean hT m u) (lpOrbitMean hT m w) + dist (lpOrbitMean hT m w) (lpOrbitMean hT n w) +
        dist (lpOrbitMean hT n w) (lpOrbitMean hT n u) := dist_triangle4 ..
    _ ≤ dist u w + dist (lpOrbitMean hT m w) (lpOrbitMean hT n w) + dist w u := by
      gcongr <;> exact dist_lpOrbitMean_le ..
    _ < ε := by rw [dist_comm w u]; linarith [hN m hm n hn, show dist u w < ε / 3 from hv]

/-- The mean-ergodic projection of an integrable label for **one** generator.
In general this is not constant. -/
noncomputable def lpOrbitLimit (hT : MeasurePreserving T μ μ) (u : Lp ℝ 1 μ) : Lp ℝ 1 μ :=
  limUnder atTop (fun n => lpOrbitMean hT n u)

theorem tendsto_lpOrbitMean (hT : MeasurePreserving T μ μ) (u : Lp ℝ 1 μ) :
    Tendsto (fun n => lpOrbitMean hT n u) atTop (𝓝 (lpOrbitLimit hT u)) :=
  (cauchy_lpOrbitMean hT u).tendsto_limUnder

omit [IsProbabilityMeasure μ] in
/-- If the shift error vanishes in L¹, the limit is fixed by that shift. -/
theorem pullback_eq_of_tendsto_shift_error {ι : Type*} {l : Filter ι} [l.NeBot]
    (hT : MeasurePreserving T μ μ) {U : ι → Lp ℝ 1 μ} {u : Lp ℝ 1 μ} (hu : Tendsto U l (𝓝 u))
    (he : Tendsto (fun i => dist (Lp.compMeasurePreserving T hT (U i)) (U i)) l (𝓝 0)) :
    Lp.compMeasurePreserving T hT u = u := by
  apply dist_eq_zero.mp
  exact tendsto_nhds_unique (((Lp.isometry_compMeasurePreserving hT).continuous.continuousAt.tendsto.comp hu).dist hu) he

omit [IsProbabilityMeasure μ] in
/-- Endpoint cancellation in the averaging direction, with no boundedness of
individual observations. -/
theorem dist_pullback_lpOrbitMean_le (hT : MeasurePreserving T μ μ) (u : Lp ℝ 1 μ) (n : ℕ) :
    dist (Lp.compMeasurePreserving T hT (lpOrbitMean hT n u)) (lpOrbitMean hT n u) ≤ (2 * ‖u‖) / n := by
  rw [pullback_lpOrbitMean hT hT (Function.Commute.refl T)]
  unfold lpOrbitMean
  rw [dist_birkhoffAverage_apply_birkhoffAverage, Lp.compMeasurePreserving_iterate]
  gcongr
  simpa only [id_eq, Lp.norm_compMeasurePreserving, two_mul] using
    dist_le_norm_add_norm (Lp.compMeasurePreserving T^[n] (hT.iterate n) u) u

theorem pullback_lpOrbitLimit (hT : MeasurePreserving T μ μ) (u : Lp ℝ 1 μ) :
    Lp.compMeasurePreserving T hT (lpOrbitLimit hT u) = lpOrbitLimit hT u := by
  apply pullback_eq_of_tendsto_shift_error hT (tendsto_lpOrbitMean hT u)
  exact squeeze_zero (fun _ => dist_nonneg) (dist_pullback_lpOrbitMean_le hT u)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

theorem integral_lpOrbitLimit (hT : MeasurePreserving T μ μ) (u : Lp ℝ 1 μ) :
    (∫ x, lpOrbitLimit hT u x ∂μ) = ∫ x, u x ∂μ := by
  apply tendsto_nhds_unique (continuous_integral.continuousAt.tendsto.comp (tendsto_lpOrbitMean hT u))
  refine tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun n hn => ?_
  exact ((integral_congr_ae (coeFn_lpOrbitMean hT n u)).trans (integral_orbitMean hT (L1.integrable_coeFn u) hn)).symm

omit [IsProbabilityMeasure μ] in
theorem ae_comp_eq_of_pullback_eq (hT : MeasurePreserving T μ μ) {u : Lp ℝ 1 μ}
    (hu : Lp.compMeasurePreserving T hT u = u) : ⇑u ∘ T =ᵐ[μ] u :=
  (Lp.coeFn_compMeasurePreserving u hT).symm.trans (by rw [hu])

/-- Identification of a common fixed point in L¹ by **joint** ergodicity. -/
theorem PairErgodic.ae_eq_integral_of_pullbacks (h : PairErgodic t y μ) {u : Lp ℝ 1 μ}
    (ht : Lp.compMeasurePreserving t h.time u = u) (hy : Lp.compMeasurePreserving y h.space u = u) :
    ⇑u =ᵐ[μ] fun _ => ∫ x, u x ∂μ := by
  obtain ⟨c, hc⟩ := h.ae_eq_const (Lp.stronglyMeasurable u).measurable
    (ae_comp_eq_of_pullback_eq h.time ht) (ae_comp_eq_of_pullback_eq h.space hy)
  change ⇑u =ᵐ[μ] (fun _ => c) at hc
  have hm : (∫ x, u x ∂μ) = c := (integral_congr_ae hc).trans (by simp)
  rw [hm]
  exact hc

/-- A strip endpoint estimate need only make the horizontal shift error of the
vertical averages `o(1)` in L¹. The vertical invariant limit is then a.e. the
original mean. No horizontal invariance of the input label is required. -/
theorem PairErgodic.verticalLimit_ae_eq_of_shift (h : PairErgodic t y μ) (hf : Integrable f μ)
    (hs : Tendsto (fun n => ∫ x, |birkhoffAverage ℝ y f n (t x) - birkhoffAverage ℝ y f n x| ∂μ) atTop (𝓝 0)) :
    ⇑(lpOrbitLimit h.space (hf.toL1 f)) =ᵐ[μ] fun _ => ∫ x, f x ∂μ := by
  let u := hf.toL1 f
  have ha n := coeFn_lpOrbitMean_of_ae h.space n hf.coeFn_toL1
  have ht := pullback_eq_of_tendsto_shift_error h.time (tendsto_lpOrbitMean h.space u) (by
    simpa only [fun n => integral_abs_sub_eq_dist ((Lp.coeFn_compMeasurePreserving _ h.time).trans
      (h.time.quasiMeasurePreserving.tendsto_ae (ha n))) (ha n)] using hs)
  simpa only [integral_lpOrbitLimit, show (∫ x, u x ∂μ) = _ from integral_congr_ae hf.coeFn_toL1] using
    h.ae_eq_integral_of_pullbacks ht (pullback_lpOrbitLimit h.space u)

theorem PairErgodic.tendsto_verticalMean_of_shift (h : PairErgodic t y μ) (hf : Integrable f μ)
    (hs : Tendsto (fun n => ∫ x, |birkhoffAverage ℝ y f n (t x) - birkhoffAverage ℝ y f n x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |birkhoffAverage ℝ y f n x - (∫ z, f z ∂μ)| ∂μ) atTop (𝓝 0) :=
  (tendsto_L1_iff_integral_abs_sub (fun n => coeFn_lpOrbitMean_of_ae h.space n hf.coeFn_toL1)
    (h.verticalLimit_ae_eq_of_shift hf hs)).1 (tendsto_lpOrbitMean h.space _)

/-- Typical strip squeeze: the two endpoint charges may be unbounded and may
be evaluated at different heights. Stationarity pays their first moments
only, so after division by `n` the shift error vanishes. -/
theorem PairErgodic.tendsto_verticalMean_of_endpoints (h : PairErgodic t y μ) (hf : Integrable f μ)
    {b : X → ℝ} (hb : Integrable b μ)
    (he : ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂μ,
      |birkhoffAverage ℝ y f n (t x) - birkhoffAverage ℝ y f n x| ≤ (|b (y^[n] x)| + |b x|) / n) :
    Tendsto (fun n => ∫ x, |birkhoffAverage ℝ y f n x - (∫ z, f z ∂μ)| ∂μ) atTop (𝓝 0) := by
  apply h.tendsto_verticalMean_of_shift hf
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    ?_ (tendsto_natCast_atTop_atTop.const_div_atTop (2 * ∫ x, |b x| ∂μ))
  filter_upwards [he] with n hn
  have ha := integrable_orbitMean h.space hf n
  have hb' : Integrable (fun x => |b (y^[n] x)|) μ := (h.space.iterate n).integrable_comp_of_integrable hb.abs
  calc
    _ ≤ ∫ x, (|b (y^[n] x)| + |b x|) / n ∂μ := integral_mono_ae
      ((h.time.integrable_comp_of_integrable ha).sub ha).abs ((hb'.add hb.abs).div_const _) hn
    _ = _ := by
      rw [integral_div, integral_add hb' hb.abs,
        integral_observation_comp (f := fun x => |b x|) (h.space.iterate n) hb.abs.aestronglyMeasurable, two_mul]

/-! ## Rectangular observation averages -/

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {t y : X → X} {f : X → ℝ}

/-- Real observation on the half-open rectangle `[0,w) × [0,d)`, not an
`Lp` representative. The convention on an empty rectangle is zero. -/
noncomputable def boxMean (t y : X → X) (f : X → ℝ) (w d : ℕ) : X → ℝ :=
  birkhoffAverage ℝ t (birkhoffAverage ℝ y f d) w

omit [MeasurableSpace X] in
theorem boxMean_eq_sum (t y : X → X) (f : X → ℝ) (w d : ℕ) (x : X) :
    boxMean t y f w d x = ((w : ℝ) * d)⁻¹ *
      ∑ i ∈ range w, ∑ j ∈ range d, f (y^[j] (t^[i] x)) := by
  simp only [boxMean, birkhoffAverage, birkhoffSum, smul_eq_mul, ← mul_sum, mul_inv_rev]
  ring

theorem PairInvariant.integrable_boxMean (h : PairInvariant t y μ) (hf : Integrable f μ) (w d : ℕ) :
    Integrable (boxMean t y f w d) μ := integrable_orbitMean h.time (integrable_orbitMean h.space hf d) w

/-- Exact equality of errors, uniform in the choice of the start. `S` may
be chosen anew for each box; no bound on its displacement is needed. -/
theorem PairInvariant.integral_abs_boxMean_translate (h : PairInvariant t y μ) (hf : Integrable f μ)
    {S : X → X} (hS : MeasurePreserving S μ μ) (w d : ℕ) (c : ℝ) :
    (∫ x, |boxMean t y f w d (S x) - c| ∂μ) = ∫ x, |boxMean t y f w d x - c| ∂μ :=
  integral_observation_comp hS (((h.integrable_boxMean hf w d).aestronglyMeasurable.sub aestronglyMeasurable_const).norm)

variable [IsProbabilityMeasure μ] {l : Filter ι} {width height : ι → ℕ}

/-- Pullback by a commuting transformation also commutes with taking the L¹ limit. -/
theorem pullback_lpOrbitLimit_of_commute (ht : MeasurePreserving t μ μ) (hy : MeasurePreserving y μ μ)
    (hty : Function.Commute t y) (u : Lp ℝ 1 μ) :
    Lp.compMeasurePreserving t ht (lpOrbitLimit hy u) = lpOrbitLimit hy (Lp.compMeasurePreserving t ht u) := by
  have hlim := (Lp.isometry_compMeasurePreserving ht).continuous.continuousAt.tendsto.comp (tendsto_lpOrbitMean hy u)
  apply tendsto_nhds_unique hlim
  exact (tendsto_lpOrbitMean hy _).congr fun n => (pullback_lpOrbitMean ht hy hty n u).symm

/-- Iterated mean convergence itself needs neither ergodicity nor commutation. -/
theorem PairInvariant.tendsto_lpBoxMean (h : PairInvariant t y μ) (u : Lp ℝ 1 μ)
    (hw : Tendsto width l atTop) (hd : Tendsto height l atTop) :
    Tendsto (fun i => lpOrbitMean h.time (width i) (lpOrbitMean h.space (height i) u)) l
      (𝓝 (lpOrbitLimit h.time (lpOrbitLimit h.space u))) := by
  let v := lpOrbitLimit h.space u
  apply ((tendsto_lpOrbitMean h.time v).comp hw).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => dist_lpOrbitMean_le h.time (width i) v _) ?_
  simpa only [v, comp_apply, dist_self] using (tendsto_const_nhds (x := v)).dist ((tendsto_lpOrbitMean h.space u).comp hd)

theorem PairErgodic.iteratedLimit_ae_eq_integral (h : PairErgodic t y μ) (hty : Function.Commute t y)
    (u : Lp ℝ 1 μ) : ⇑(lpOrbitLimit h.time (lpOrbitLimit h.space u)) =ᵐ[μ] fun _ => ∫ x, u x ∂μ := by
  have hy : Lp.compMeasurePreserving y h.space (lpOrbitLimit h.time (lpOrbitLimit h.space u)) =
      lpOrbitLimit h.time (lpOrbitLimit h.space u) := by
    rw [pullback_lpOrbitLimit_of_commute h.space h.time hty.symm, pullback_lpOrbitLimit]
  simpa only [integral_lpOrbitLimit] using h.ae_eq_integral_of_pullbacks (pullback_lpOrbitLimit h.time _) hy

/-- Mean ergodic theorem for commuting jointly ergodic generators and arbitrary
diverging side lengths. The label may be signed and need not be in L². -/
theorem PairErgodic.tendsto_boxMean (h : PairErgodic t y μ) (hty : Function.Commute t y)
    (hf : Integrable f μ) (hw : Tendsto width l atTop) (hd : Tendsto height l atTop) :
    Tendsto (fun i => ∫ x, |boxMean t y f (width i) (height i) x - (∫ z, f z ∂μ)| ∂μ) l (𝓝 0) := by
  have hc := h.iteratedLimit_ae_eq_integral hty (hf.toL1 f)
  rw [integral_congr_ae hf.coeFn_toL1] at hc
  exact (tendsto_L1_iff_integral_abs_sub (fun i => coeFn_lpOrbitMean_of_ae h.time (width i)
    (coeFn_lpOrbitMean_of_ae h.space (height i) hf.coeFn_toL1)) hc).1 (h.toPairInvariant.tendsto_lpBoxMean _ hw hd)

/-! ## Lattice boxes, deterministic translates and rational windows -/

section Lattice
variable {X ι : Type*} [AddAction (ℤ × ℤ) X]

local notation "tx" => (((1, 0) : ℤ × ℤ) +ᵥ · : X → X)
local notation "ty" => (((0, 1) : ℤ × ℤ) +ᵥ · : X → X)

/-- Average after shifting to `s`, along the two positive axes. -/
noncomputable def latticeBoxMean (f : X → ℝ) (s : ℤ × ℤ) (w d : ℕ) (x : X) : ℝ :=
  boxMean tx ty f w d (s +ᵥ x)

theorem latticeBoxMean_eq_sum (f : X → ℝ) (s : ℤ × ℤ) (w d : ℕ) (x : X) :
    latticeBoxMean f s w d x = ((w : ℝ) * d)⁻¹ *
      ∑ i ∈ range w, ∑ j ∈ range d, f ((s + ((i : ℤ), (j : ℤ))) +ᵥ x) := by
  rw [latticeBoxMean, boxMean_eq_sum]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg f ?_
  simp only [vadd_iterate_apply, ← add_vadd]
  congr 1
  ext <;> simp [add_comm]

private theorem commute_axes : Function.Commute tx ty := by
  intro x
  simp only [← add_vadd, add_comm ((1, 0) : ℤ × ℤ)]

variable [MeasurableSpace X] [MeasurableConstVAdd (ℤ × ℤ) X] {μ : Measure X} {f : X → ℝ}

theorem PairInvariant.integrable_latticeBoxMean (h : PairInvariant tx ty μ) (hf : Integrable f μ)
    (s : ℤ × ℤ) (w d : ℕ) : Integrable (latticeBoxMean f s w d) μ := by
  exact (h.preserving s).integrable_comp_of_integrable (h.integrable_boxMean hf w d)

/-- The error is *equal*, not merely bounded, for every deterministic translate. -/
theorem PairInvariant.latticeBoxMean_error_eq (h : PairInvariant tx ty μ) (hf : Integrable f μ)
    (s : ℤ × ℤ) (w d : ℕ) (c : ℝ) :
    (∫ x, |latticeBoxMean f s w d x - c| ∂μ) = ∫ x, |boxMean tx ty f w d x - c| ∂μ := by
  exact h.integral_abs_boxMean_translate hf (h.preserving s) w d c

variable [IsProbabilityMeasure μ] {l : Filter ι} {width height : ι → ℕ}

/-- L¹ observation theorem for moving lattice boxes. The starts may move
faster than linearly; only the two side lengths must tend to infinity. -/
theorem PairErgodic.tendsto_latticeBoxMean (h : PairErgodic tx ty μ) (hf : Integrable f μ)
    (s : ι → ℤ × ℤ) (hw : Tendsto width l atTop) (hd : Tendsto height l atTop) :
    Tendsto (fun i => ∫ x, |latticeBoxMean f (s i) (width i) (height i) x - (∫ z, f z ∂μ)| ∂μ) l (𝓝 0) := by
  simp_rw [h.toPairInvariant.latticeBoxMean_error_eq hf]
  exact h.tendsto_boxMean commute_axes hf hw hd

open scoped ENNReal in
/-- Interface for extended nonnegative counts with finite first moment, as
obtained from stationary component selection. No pointwise upper bound. -/
theorem PairErgodic.tendsto_latticeBoxMean_count (h : PairErgodic tx ty μ) {C : X → ℝ≥0∞}
    (hm : AEMeasurable C μ) (hfin : (∫⁻ x, C x ∂μ) < ∞) (s : ι → ℤ × ℤ)
    (hw : Tendsto width l atTop) (hd : Tendsto height l atTop) :
    Tendsto (fun i => ∫ x, |latticeBoxMean (fun z => (C z).toReal) (s i) (width i) (height i) x -
      (∫⁻ z, C z ∂μ).toReal| ∂μ) l (𝓝 0) := by
  simpa only [integral_toReal hm (ae_lt_top' hm hfin.ne)] using
    h.tendsto_latticeBoxMean (integrable_toReal_of_lintegral_ne_top hm hfin.ne) s hw hd
end Lattice

/-! ## One pathwise subsequence for countably many L¹ observations -/

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem exists_subseq_ae_of_integral_abs {F : ℕ → X → ℝ} {g : X → ℝ}
    (hF : ∀ n, Integrable (F n) μ) (hg : Integrable g μ)
    (h : Tendsto (fun n => ∫ x, |F n x - g x| ∂μ) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, Tendsto (fun n => F (k n) x) atTop (𝓝 (g x)) := by
  have hL := (tendsto_L1_iff_integral_abs_sub (fun n => (hF n).coeFn_toL1) hg.coeFn_toL1).2 h
  exact ((tendstoInMeasure_of_tendsto_Lp hL).congr (fun n => (hF n).coeFn_toL1) hg.coeFn_toL1).exists_seq_tendsto_ae

/-- Extract simultaneously over an arbitrary countable family of integrable tests. -/
theorem exists_subseq_ae_countable_of_integral_abs {ι : Type*} [Countable ι]
    {F : ι → ℕ → X → ℝ} {g : ι → X → ℝ} (hF : ∀ i n, Integrable (F i n) μ) (hg : ∀ i, Integrable (g i) μ)
    (h : ∀ i, Tendsto (fun n => ∫ x, |F i n x - g i x| ∂μ) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ i, Tendsto (fun n => F i (k n) x) atTop (𝓝 (g i x)) := by
  let _ := Encodable.ofCountable ι
  let stages (k : ℕ) := (range k).preimage (Encodable.encode (α := ι)) Encodable.encode_injective.injOn
  let D (k n : ℕ) (x : X) := ∑ i ∈ stages k, |F i n x - g i x|
  have hI i n := ((hF i n).sub (hg i)).abs
  have hD k n : Integrable (D k n) μ := integrable_finsetSum _ fun i _ => hI i n
  have hpos k n x : 0 ≤ D k n x := sum_nonneg fun _ _ => abs_nonneg _
  have hsum k n : (∫ x, D k n x ∂μ) = ∑ i ∈ stages k, ∫ x, |F i n x - g i x| ∂μ :=
    integral_finsetSum _ fun i _ => hI i n
  have hlim k : Tendsto (fun n => ∫ x, D k n x ∂μ) atTop (𝓝 0) := by
    simp_rw [hsum]
    simpa only [sum_const_zero] using tendsto_finsetSum (stages k) (fun i _ => h i)
  obtain ⟨φ, hφ, hsmall⟩ := extraction_forall_of_eventually fun k =>
    (hlim k).eventually_lt_const (show 0 < 1 / ((k : ℝ) + 1) by positivity)
  have hdiag : Tendsto (fun k => ∫ x, |D k (φ k) x - 0| ∂μ) atTop (𝓝 0) := by
    simp only [sub_zero, abs_of_nonneg (hpos _ _ _)]
    exact squeeze_zero (fun k => integral_nonneg (hpos k (φ k))) (fun k => (hsmall k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ψ, hψ, hpath⟩ := exists_subseq_ae_of_integral_abs (fun k => hD k (φ k)) (integrable_zero X ℝ μ) hdiag
  refine ⟨φ ∘ ψ, hφ.comp hψ, hpath.mono fun x hx i => tendsto_iff_dist_tendsto_zero.2 ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hx
  filter_upwards [hψ.tendsto_atTop.eventually_gt_atTop (Encodable.encode i)] with n hn
  exact single_le_sum (s := stages (ψ n)) (fun j _ => abs_nonneg (F j (φ (ψ n)) x - g j x))
    (mem_preimage.mpr (mem_range.mpr hn))

/-! ## Mean ergodic observations of stationary lattice laws -/

/-- A single deterministic subsequence, pathwise for all tests and box
families in a countable list. Each test can have its own moving starts and
diverging side lengths. No uniform integrability across the list is needed. -/
theorem PairErgodic.exists_latticeBoxMean_subseq {X ι : Type*} [MeasurableSpace X] [Countable ι]
    [AddAction (ℤ × ℤ) X] [MeasurableConstVAdd (ℤ × ℤ) X] {μ : Measure X} [IsProbabilityMeasure μ]
    (h : PairErgodic (((1, 0) : ℤ × ℤ) +ᵥ ·) (((0, 1) : ℤ × ℤ) +ᵥ ·) μ)
    {f : ι → X → ℝ} (hf : ∀ i, Integrable (f i) μ) (s : ι → ℕ → ℤ × ℤ) {w d : ι → ℕ → ℕ}
    (hw : ∀ i, Tendsto (w i) atTop atTop) (hd : ∀ i, Tendsto (d i) atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ i,
      Tendsto (fun n => latticeBoxMean (f i) (s i (k n)) (w i (k n)) (d i (k n)) x) atTop (𝓝 (∫ z, f i z ∂μ)) :=
  exists_subseq_ae_countable_of_integral_abs
    (F := fun i n => latticeBoxMean (f i) (s i n) (w i n) (d i n)) (g := fun i _ => ∫ z, f i z ∂μ)
    (fun i n => h.toPairInvariant.integrable_latticeBoxMean (hf i) (s i n) (w i n) (d i n)) (fun _ => integrable_const _)
    (fun i => h.tendsto_latticeBoxMean (hf i) (s i) (hw i) (hd i))
end E101.Stationary
