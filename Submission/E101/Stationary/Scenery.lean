/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Stationary.BoxMean
public import Submission.E101.Stationary.Stable
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Topology.Instances.ENat
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Probability.Kernel.CompProdEqIff

@[expose] public noncomputable section

/-! # Rational area windows and stability under rounding and microscopic translates -/
namespace E101.Stationary.Scenery
open MeasureTheory ProbabilityTheory Set Filter Function Topology TopologicalSpace Finset
open scoped ENNReal ProbabilityTheory NNReal BoundedContinuousFunction
abbrev Plane := ℝ × ℝ
abbrev Site := ℤ × ℤ

/-- Positive-length half-open intervals, including intervals with negative endpoints. -/
abbrev Interval := {u : ℚ × ℚ // u.1 < u.2}
abbrev Window := Interval × Interval

def rect (a b c d : ℝ) : Set Plane := Ico a b ×ˢ Ico c d

def Window.region (W : Window) : Set Plane := rect W.1.1.1 W.1.1.2 W.2.1.1 W.2.1.2

/-- Ceiling at *both* ends implements the half-open convention at any real scale. -/
def startAt (a : ℚ) (R : ℝ) : ℤ := ⌈R * (a:ℝ)⌉
def sideAt (a b : ℚ) (R : ℝ) : ℕ := (startAt b R - startAt a R).toNat

theorem tendsto_sideAt (I : Interval) : Tendsto (sideAt I.1.1 I.1.2) atTop atTop := by
  have hab : (I.1.1:ℝ) < I.1.2 := by exact_mod_cast I.2
  have hg := (tendsto_id (α := ℝ) (x := atTop)).atTop_mul_const (sub_pos.mpr hab)
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [hg.eventually_ge_atTop ((k:ℝ)+1)] with R hR
  have hr : (k:ℝ) ≤ (startAt I.1.2 R : ℝ) - (startAt I.1.1 R : ℝ) := by
    dsimp only [id_eq] at hR; unfold startAt
    nlinarith [Int.le_ceil (R * (I.1.2:ℝ)), Int.ceil_lt_add_one (R * (I.1.1:ℝ))]
  have hz : (k:ℤ) ≤ startAt I.1.2 R - startAt I.1.1 R := by exact_mod_cast hr
  unfold sideAt; omega

def Window.start (W : Window) (R : ℝ) : Site := (startAt W.1.1.1 R, startAt W.2.1.1 R)
def Window.width (W : Window) (R : ℝ) := sideAt W.1.1.1 W.1.1.2 R
def Window.height (W : Window) (R : ℝ) := sideAt W.2.1.1 W.2.1.2 R

theorem measurableSet_rect (a b c d : ℝ) : MeasurableSet (rect a b c d) := measurableSet_Ico.prod measurableSet_Ico

theorem volume_rect (a b c d : ℝ) : volume (rect a b c d) = ENNReal.ofReal (b-a) * ENNReal.ofReal (d-c) := by
  rw [rect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]

theorem finite_rect (a b c d : ℝ) : volume (rect a b c d) < ∞ := by
  rw [volume_rect]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem real_rect (a b c d : ℝ) : volume.real (rect a b c d) = max (b-a) 0 * max (d-c) 0 := by
  rw [measureReal_def, volume_rect, ENNReal.toReal_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']

instance (W : Window) : IsFiniteMeasure ((volume : Measure Plane).restrict W.region) :=
  isFiniteMeasure_restrict.mpr (finite_rect ..).ne

theorem start_add_side (I : Interval) {R : ℝ} (hR : 0 ≤ R) : startAt I.1.1 R + (sideAt I.1.1 I.1.2 R : ℤ) = startAt I.1.2 R := by
  have h : startAt I.1.1 R ≤ startAt I.1.2 R := Int.ceil_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast I.2.le) hR)
  simp only [sideAt, Int.toNat_of_nonneg (sub_nonneg.mpr h), add_sub_cancel]

/-- The shifted cell edges, in macroscopic coordinates. -/
def edge (a : ℚ) (g : ℤ) (R : ℝ) : ℝ := ((startAt a R + g : ℤ) : ℝ) / R

def Window.rounded (W : Window) (g : Site) (R : ℝ) : Set Plane :=
  rect (edge W.1.1.1 g.1 R) (edge W.1.1.2 g.1 R) (edge W.2.1.1 g.2 R) (edge W.2.1.2 g.2 R)

theorem tendsto_edge (a : ℚ) (g : ℤ) : Tendsto (edge a g) atTop (𝓝 (a : ℝ)) := by
  have hu := tendsto_const_nhds.div_atTop (a := (g:ℝ)) (tendsto_id (x := atTop))
  have hv := tendsto_const_nhds.div_atTop (a := (g:ℝ)+1) (tendsto_id (x := atTop))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℝ => (a:ℝ) + g/n)
    (h := fun n : ℝ => (a:ℝ) + ((g:ℝ)+1)/n) (by simpa using tendsto_const_nhds.add hu)
    (by simpa using tendsto_const_nhds.add hv)
  all_goals filter_upwards [eventually_gt_atTop 0] with n hn
  · have h := Int.le_ceil (n*(a:ℝ)); dsimp [edge,startAt]; push_cast; field_simp; rw [mul_comm n (a:ℝ)] at h; linarith
  · have h := Int.ceil_lt_add_one (n*(a:ℝ)); dsimp [edge,startAt]; push_cast; field_simp; linarith

private theorem volume_lim {a b c d : ℝ → ℝ} {A B C D : ℝ} (ha : Tendsto a atTop (𝓝 A))
    (hb : Tendsto b atTop (𝓝 B)) (hc : Tendsto c atTop (𝓝 C)) (hd : Tendsto d atTop (𝓝 D)) :
    Tendsto (fun n => volume.real (rect (a n) (b n) (c n) (d n))) atTop (𝓝 (volume.real (rect A B C D))) := by
  simpa only [real_rect] using ((hb.sub ha).max tendsto_const_nhds).mul ((hd.sub hc).max tendsto_const_nhds)

theorem tendsto_real_rounded (W : Window) (g : Site) : Tendsto (fun n => volume.real (W.rounded g n)) atTop (𝓝 (volume.real W.region)) :=
  volume_lim (tendsto_edge ..) (tendsto_edge ..) (tendsto_edge ..) (tendsto_edge ..)

private theorem rect_inter (a b c d A B C D : ℝ) : rect a b c d ∩ rect A B C D =
    rect (max a A) (min b B) (max c C) (min d D) := by simp only [rect, prod_inter_prod, Set.Ico_inter_Ico]

private theorem tendsto_real_inter (W : Window) (g : Site) :
    Tendsto (fun n => volume.real (W.rounded g n ∩ W.region)) atTop (𝓝 (volume.real W.region)) := by
  simp only [Window.rounded, Window.region, rect_inter]
  simpa only [max_self, min_self] using volume_lim ((tendsto_edge W.1.1.1 g.1).max (tendsto_const_nhds (x := (W.1.1.1 : ℝ))))
    ((tendsto_edge W.1.1.2 g.1).min (tendsto_const_nhds (x := (W.1.1.2 : ℝ))))
    ((tendsto_edge W.2.1.1 g.2).max (tendsto_const_nhds (x := (W.2.1.1 : ℝ))))
    ((tendsto_edge W.2.1.2 g.2).min (tendsto_const_nhds (x := (W.2.1.2 : ℝ))))

/-- The integrand may vary arbitrarily with the scale. Only a common bound
is used to discard the thin boundary. Unbounded microscopic tests will instead
be approximated *on the actual empirical measures*. -/
theorem tendsto_rounded_defect (W : Window) (g : Site) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (u : ℕ → Plane → ℝ) (hu : ∀ n, Measurable (u n)) {M : ℝ} (hM : ∀ n q, ‖u n q‖ ≤ M) :
    Tendsto (fun n => (∫ q in W.rounded g (R n), u n q) - ∫ q in W.region, u n q) atTop (𝓝 0) := by
  let S n := W.rounded g (R n); let T := W.region
  have h₁ := (tendsto_real_rounded W g).comp hR
  have h₂ := (tendsto_real_inter W g).comp hR
  have lim : Tendsto (fun n => M * ((volume.real (S n) - volume.real (S n ∩ T)) +
      (volume.real T - volume.real (S n ∩ T)))) atTop (𝓝 0) := by
    simpa only [S,T,comp_apply,sub_self, add_zero, mul_zero] using ((h₁.sub h₂).add ((tendsto_const_nhds (x := volume.real W.region)).sub h₂)).const_mul M
  refine squeeze_zero_norm (fun n => ?_) lim
  have loss (A B : Set Plane) (hA : volume A < ∞) (hB : MeasurableSet B) :
      ‖(∫ q in A, u n q) - ∫ q in A ∩ B, u n q‖ ≤ M * (volume.real A - volume.real (A ∩ B)) := by
    have hi : IntegrableOn (u n) A volume := (integrableOn_const hA.ne).mono' (hu n).aestronglyMeasurable (ae_of_all _ (hM n))
    rw [← eq_sub_of_add_eq' (integral_inter_add_sdiff hB hi),
      ← eq_sub_of_add_eq' (measureReal_inter_add_sdiff (μ := volume) (s := A) hB hA.ne)]
    exact norm_setIntegral_le_of_norm_le_const ((measure_mono sdiff_subset).trans_lt hA) (fun q _ => hM n q)
  have right := loss T (S n) (finite_rect ..) (measurableSet_rect ..)
  rw [inter_comm T,norm_sub_rev] at right
  rw [mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ q in S n ∩ T, u n q) _).trans
    (add_le_add (loss (S n) T (finite_rect ..) (measurableSet_rect ..)) right)

/-! ## Strict microscopic transport of one frozen seed -/
section
variable {X K : Type*} [MeasurableSpace X] [AddAction Site X] [TopologicalSpace K]

/-- The identities are pointwise, not identities of versions modulo a
scale- or seed-dependent null set. No topology on the microscopic base. -/
structure Cocycle (X K : Type*) [MeasurableSpace X] [AddAction Site X] [TopologicalSpace K] [MeasurableSpace K] where
  transport : Site → X → C(K,K)
  meas : ∀ g c, Measurable fun x => transport g x c
  zero : ∀ x c, transport 0 x c = c
  add : ∀ g p x c, transport (g+p) x c = transport g (p +ᵥ x) (transport p x c)

variable [MeasurableSpace K] (T : Cocycle X K)

def Cocycle.shift (g : Site) := skewMap (fun x : X => g +ᵥ x) (T.transport g)

def Cocycle.frozen (x : X) (c : K) (p : Site) : X × K := (p +ᵥ x, T.transport p x c)

theorem Cocycle.shift_frozen (x : X) (c : K) (g p : Site) : T.shift g (T.frozen x c p) = T.frozen x c (g+p) := by
  exact Prod.ext (add_vadd g p x).symm (T.add g p x c).symm

theorem Cocycle.measurable_shift [MeasurableConstVAdd Site X] [CompactSpace K] [MetrizableSpace K] [BorelSpace K]
    (g : Site) : Measurable (T.shift g) := measurable_skewMap (measurable_const_vadd g) (T.meas g)

@[instance_reducible] def Cocycle.action : AddAction Site (X × K) where
  vadd := T.shift
  zero_vadd u := Prod.ext (zero_vadd _ u.1) (T.zero u.1 u.2)
  add_vadd g h u := Prod.ext (add_vadd g h u.1) (T.add g h u.1 u.2)

theorem Cocycle.measurable_action [MeasurableConstVAdd Site X] [CompactSpace K] [MetrizableSpace K] [BorelSpace K] :
    let _ := T.action; MeasurableConstVAdd Site (X × K) :=
  let _ := T.action; ⟨T.measurable_shift⟩
end

/-! ## The atomic lattice law, exactly a rounded-window cell interpolation -/
def cell (R : ℝ) (q : Plane) : Site := (⌊q.1 * R⌋, ⌊q.2 * R⌋)
@[fun_prop] theorem measurable_cell (R : ℝ) : Measurable (cell R) := by unfold cell; fun_prop

def Window.site (W : Window) (R : ℝ) (i j : ℕ) : Site := W.start R + ((i:ℤ),(j:ℤ))

/-- The actual macro-coordinate of an atom (not a random point of its cell). -/
def location (R : ℝ) (p : Site) : Plane := ((p.1:ℝ)/R,(p.2:ℝ)/R)

private theorem axis_index (I : Interval) {R : ℝ} (hR : 0 < R) (p : ℤ) : (p:ℝ)/R ∈ Set.Ico (I.1.1:ℝ) (I.1.2:ℝ) ↔
    ∃ i : ℕ, i < sideAt I.1.1 I.1.2 R ∧ startAt I.1.1 R + i = p := by
  simp only [Set.mem_Ico, le_div_iff₀ hR, div_lt_iff₀ hR, mul_comm _ R, ← Int.ceil_le, ← Int.lt_ceil]
  change startAt I.1.1 R ≤ p ∧ p < startAt I.1.2 R ↔ _
  have he := start_add_side I hR.le
  constructor
  · intro h; exact ⟨(p-startAt I.1.1 R).toNat, by omega, by omega⟩
  · rintro ⟨i,hi,he'⟩; omega

/-- No missing or extra boundary points at arbitrary positive real scales. -/
theorem location_mem_region_iff (W : Window) {R : ℝ} (hR : 0 < R) (p : Site) : location R p ∈ W.region ↔
    ∃ i < W.width R, ∃ j < W.height R, W.site R i j = p := by
  change _ ∈ Set.Ico _ _ ∧ _ ∈ Set.Ico _ _ ↔ _
  dsimp only [location]
  rw [axis_index W.1 hR p.1, axis_index W.2 hR p.2]
  constructor
  · rintro ⟨⟨i,hi,he⟩,j,hj,hf⟩; exact ⟨i,hi,j,hj,Prod.ext he hf⟩
  · rintro ⟨i,hi,j,hj,rfl⟩; exact ⟨⟨i,hi,rfl⟩,j,hj,rfl⟩

theorem Window.site_injective (W : Window) (R : ℝ) : Injective (fun ij : ℕ × ℕ => W.site R ij.1 ij.2) := by
  intro a b h
  have he := add_left_cancel (show W.start R + ((a.1:ℤ),(a.2:ℤ)) = W.start R + ((b.1:ℤ),(b.2:ℤ)) from h)
  exact Prod.ext (Int.ofNat_inj.mp (congrArg Prod.fst he)) (Int.ofNat_inj.mp (congrArg Prod.snd he))

def mass (R : ℝ) : ℝ≥0 := ⟨(R:ℝ)⁻¹ ^ 2, by positivity⟩

/-- Atoms are at the indicated sites in `[R a,R b) × [R c,R d)`, with
weight `1/R²`, not the reciprocal of the rounded cardinality. -/
def areaLaw {Y : Type*} [MeasurableSpace Y] (W : Window) (R : ℝ) (z : Site → Y) : Measure Y :=
  mass R • ∑ i ∈ range (W.width R), ∑ j ∈ range (W.height R), Measure.dirac (z (W.site R i j))

instance {Y : Type*} [MeasurableSpace Y] (W : Window) (R : ℝ) (z : Site → Y) : IsFiniteMeasure (areaLaw W R z) := by
  unfold areaLaw; infer_instance

theorem integrable_areaLaw {Y E : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [NormedAddCommGroup E]
    (W : Window) (R : ℝ) (z : Site → Y) (f : Y → E) : Integrable f (areaLaw W R z) := by
  unfold areaLaw
  apply Integrable.smul_measure_nnreal (ε := E)
  exact integrable_finsetSum_measure.mpr fun _ _ => integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by finiteness)

theorem map_areaLaw {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (W : Window) (R : ℝ) (z : Site → X)
    {f : X → Y} (hf : Measurable f) : (areaLaw W R z).map f = areaLaw W R (f ∘ z) := by
  unfold areaLaw; rw [Measure.map_smul _ hf.aemeasurable]
  simp only [← Measure.mapₗ_apply_of_measurable hf, map_sum]
  simp only [Measure.mapₗ_apply_of_measurable hf, Measure.map_dirac' hf, comp_apply]

theorem integral_areaLaw {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (W : Window) (R : ℝ) (z : Site → Y) (f : Y → ℝ) : ∫ y, f y ∂areaLaw W R z =
      (mass R : ℝ) * ∑ i ∈ range (W.width R), ∑ j ∈ range (W.height R), f (z (W.site R i j)) := by
  simp only [areaLaw, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  congr 1
  rw [integral_finsetSum_measure fun _ _ => integrable_finsetSum_measure.mpr fun _ _ => integrable_dirac (by finiteness)]
  apply sum_congr rfl; intro i _
  rw [integral_finsetSum_measure fun _ _ => integrable_dirac (by finiteness)]
  simp only [integral_dirac]

private def axis (s : ℤ) (w : ℕ) (R : ℝ) := Set.Ico ((s:ℝ)/R) (((s:ℝ)+w)/R)
private def axisLaw (s : ℤ) (w : ℕ) := ∑ i ∈ range w, Measure.dirac (s+(i:ℤ))
private theorem map_axis (s : ℤ) (w : ℕ) (R : ℝ) (hR : 0 < R) :
    (volume.restrict (axis s w R)).map (fun t => ⌊t*(R:ℝ)⌋) = ENNReal.ofReal (R:ℝ)⁻¹ • axisLaw s w := by
  have h : 0 < R := hR
  induction w with
  | zero => simp [axis, axisLaw]
  | succ w ih =>
    let a := ((s:ℝ)+w)/R
    let b := ((s:ℝ)+w+1)/R
    let U := Set.Ico a b
    have hu : axis s (w+1) R = axis s w R ∪ U := by
      dsimp [axis, U, a, b]; rw [Set.Ico_union_Ico_eq_Ico]
      · push_cast; rw [add_assoc]
      · apply div_le_div_of_nonneg_right _ h.le; linarith
      · apply div_le_div_of_nonneg_right _ h.le; linarith
    rw [hu, Measure.restrict_union (show Disjoint (axis s w R) U from Set.Ico_disjoint_Ico_same) (show MeasurableSet U from measurableSet_Ico), Measure.map_add _ _ (by fun_prop), ih]
    have he : (volume.restrict U).map (fun t => ⌊t*(R:ℝ)⌋) = (volume.restrict U).map (fun _ => s+(w:ℤ)) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet U from measurableSet_Ico)] with t ht
      apply Int.floor_eq_iff.mpr
      exact ⟨by simpa [a] using (div_le_iff₀ h).mp ht.1, by simpa [b] using (lt_div_iff₀ h).mp ht.2⟩
    rw [he, Measure.map_const, Measure.restrict_apply_univ, Real.volume_Ico]
    have hab : b-a = (R:ℝ)⁻¹ := by dsimp [a,b]; ring
    simp only [hab, axisLaw, sum_range_succ, smul_add]

private theorem prod_axisLaw (s t : ℤ) (w d : ℕ) : (axisLaw s w).prod (axisLaw t d) =
    ∑ i ∈ range w, ∑ j ∈ range d, Measure.dirac (s+(i:ℤ), t+(j:ℤ)) := by
  have (a : ℤ) : (Measure.dirac a).prod (axisLaw t d) = ∑ j ∈ range d, Measure.dirac (a,t+(j:ℤ)) := by
    rw [Measure.dirac_prod, axisLaw, ← Measure.mapₗ_apply_of_measurable measurable_prodMk_left, map_sum]
    simp only [Measure.mapₗ_apply_of_measurable measurable_prodMk_left, Measure.map_dirac' measurable_prodMk_left]
  have : IsFiniteMeasure (axisLaw t d) := by unfold axisLaw; infer_instance
  induction w with
  | zero => simp [axisLaw]
  | succ w ih =>
    have : IsFiniteMeasure (axisLaw s w) := by unfold axisLaw; infer_instance
    rw [show axisLaw s (w+1) = axisLaw s w + Measure.dirac (s+(w:ℤ)) from sum_range_succ .., Measure.add_prod, ih, sum_range_succ]; congr 1; apply_assumption

private theorem axis_rounded (I : Interval) (g : ℤ) (R : ℝ) (hR : 0 < R) : Set.Ico (edge I.1.1 g R) (edge I.1.2 g R) =
    axis (startAt I.1.1 R + g) (sideAt I.1.1 I.1.2 R) R := by
  unfold axis edge; congr 2; push_cast
  have h := congrArg (fun z : ℤ => (z:ℝ)) (start_add_side I hR.le); push_cast at h; linarith

/-- Exact identity of measures, including boundary lattice points. `g` is a
fixed microscopic shift of the summation indices. -/
theorem map_cell_rounded {Y : Type*} [MeasurableSpace Y] (W : Window) (g : Site) (R : ℝ) (hR : 0 < R) (z : Site → Y) :
    (volume.restrict (W.rounded g R)).map (z ∘ cell R) = areaLaw W R (fun p => z (g+p)) := by
  have hz : Measurable z := measurable_of_countable z
  rw [← Measure.map_map hz (measurable_cell _), Window.rounded, rect, axis_rounded _ _ _ hR, axis_rounded _ _ _ hR, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  change Measure.map z (Measure.map (Prod.map (fun t : ℝ => ⌊t*(R:ℝ)⌋) (fun t : ℝ => ⌊t*(R:ℝ)⌋)) _) = _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), map_axis _ _ _ hR, map_axis _ _ _ hR,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, prod_axisLaw]
  unfold areaLaw; rw [Measure.map_smul _ hz.aemeasurable]
  simp only [← Measure.mapₗ_apply_of_measurable hz, map_sum]
  simp only [Measure.mapₗ_apply_of_measurable hz, Measure.map_dirac' hz]
  rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (R:ℝ)⁻¹)]
  have hc : (mass R : ℝ≥0∞) = ENNReal.ofReal ((R:ℝ)⁻¹ * (R:ℝ)⁻¹) := by
    calc _ = ENNReal.ofReal (mass R : ℝ) := ENNReal.ofReal_coe_nnreal.symm
         _ = _ := congrArg ENNReal.ofReal (sq _)
  rw [← hc]; congr 1
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  congr 2; ext <;> simp [Window.site,Window.start] <;> abel

/-! ## A deterministic good scale subsequence for the microscopic base -/
section
/-- Total corner mass tends to the actual Lebesgue area, not to one. -/
theorem tendsto_mass_card (W : Window) :
    Tendsto (fun R => (mass R : ℝ) * ((W.width R : ℝ) * W.height R)) atTop (𝓝 (volume.real W.region)) := by
  refine (tendsto_real_rounded W 0).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  let z (_ : Site) := ()
  have he := map_cell_rounded W 0 R hR z
  have hi := congrArg (fun m : Measure Unit => ∫ _, (1:ℝ) ∂m) he
  change (∫ _, (1:ℝ) ∂(volume.restrict (W.rounded 0 R)).map (z ∘ cell R)) = _ at hi
  rw [integral_areaLaw, integral_map (show Measurable (z ∘ cell R) from measurable_const).aemeasurable
    (aestronglyMeasurable_const (b := (1:ℝ)))] at hi
  simpa only [setIntegral_const, smul_eq_mul, mul_one, sum_const, nsmul_eq_mul, card_range] using hi

variable {X I : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [AddAction Site X] [MeasurableConstVAdd Site X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Only countably many *specified* scalar base observations, in all rational
rectangles, on a single conull set. Any input sequence of diverging real
scales may be thinned. -/
theorem exists_good_base [Countable I] (h : PairErgodic (((1,0):Site) +ᵥ ·) (((0,1):Site) +ᵥ ·) μ)
    (D : I → X → ℝ) (hD : ∀ i, Integrable (D i) μ) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ (W : Window) i,
      Tendsto (fun n => ∫ y, D i y ∂areaLaw W (R (k n)) (· +ᵥ x)) atTop
        (𝓝 (volume.real W.region * ∫ y, D i y ∂μ)) := by
  let A (i : Window × I) n := latticeBoxMean (D i.2) (i.1.start (R n)) (i.1.width (R n)) (i.1.height (R n))
  have hi (i : Window × I) n := h.toPairInvariant.integrable_latticeBoxMean (hD i.2) (i.1.start (R n)) (i.1.width (R n)) (i.1.height (R n))
  have ht (i : Window × I) := h.tendsto_latticeBoxMean (hD i.2) (fun n => i.1.start (R n))
    ((tendsto_sideAt i.1.1).comp hR) ((tendsto_sideAt i.1.2).comp hR)
  obtain ⟨k,hk,he⟩ := exists_subseq_ae_countable_of_integral_abs (F := A) (g := fun i _ => ∫ y, D i.2 y ∂μ) hi (fun _ => integrable_const _) ht
  refine ⟨k,hk,he.mono fun x hx W i => ?_⟩
  have hn := hR.comp hk.tendsto_atTop
  have hw := (tendsto_sideAt W.1).comp hn
  have hd := (tendsto_sideAt W.2).comp hn
  apply (((tendsto_mass_card W).comp hn).mul (hx (W,i))).congr'
  filter_upwards [hw.eventually_gt_atTop 0, hd.eventually_gt_atTop 0] with n hw' hd'
  let r := R (k n)
  have ew : (W.width r : ℝ) ≠ 0 := by exact_mod_cast (show 0 < W.width r from hw').ne'
  have ed : (W.height r : ℝ) ≠ 0 := by exact_mod_cast (show 0 < W.height r from hd').ne'
  simp only [comp_apply, A, latticeBoxMean_eq_sum, integral_areaLaw, Window.site]
  change (mass r : ℝ) * (_ * _) * (((W.width r : ℝ) * W.height r)⁻¹ * _) = _
  field_simp; dsimp only [r]; ring
end

/-! ## Tools for compactness with an empirical microscopic marginal -/
section
private theorem presentation_of_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [BorelSpace Y] [CompactSpace Y] [MetrizableSpace Y] (e : X ≃ᵐ Y) :
    ∃ _ : TopologicalSpace X, BorelSpace X ∧ CompactSpace X ∧ MetrizableSpace X := by
  let : TopologicalSpace X := .induced e inferInstance
  have hi : IsInducing e := ⟨rfl⟩
  exact ⟨inferInstance, e.measurableEmbedding.borelSpace hi,
    (e.toEquiv.toHomeomorphOfIsInducing hi).symm.compactSpace, (show IsEmbedding e from ⟨hi, e.injective⟩).metrizableSpace⟩

/-- This does not assert that any given topology is compact. Countably infinite
bases use `ℕ∞`, uncountable ones use Cantor space. -/
theorem compactPresentation (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] :
    ∃ _ : TopologicalSpace X, BorelSpace X ∧ CompactSpace X ∧ MetrizableSpace X := by
  by_cases hc : Countable X
  · rcases finite_or_infinite X with h | h
    · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
      exact presentation_of_equiv (PolishSpace.Equiv.measurableEquiv e)
    · borelize ℕ∞
      exact presentation_of_equiv (PolishSpace.Equiv.measurableEquiv (nonempty_equiv_of_countable (α := X) (β := ℕ∞)).some)
  · exact presentation_of_equiv (PolishSpace.measurableEquivNatBoolOfNotCountable hc)

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- A fixed countable determining list (in a compact presentation), used for
marginal identification and, with its specified pullbacks, for stationarity. -/
theorem ext_dense_tests {p r : Measure Y} [IsFiniteMeasure p] [IsFiniteMeasure r]
    (h : ∀ i, ∫ y, denseSeq C(Y, ℝ) i y ∂p = ∫ y, denseSeq C(Y, ℝ) i y ∂r) : p = r := by
  have hc (m : Measure Y) [IsFiniteMeasure m] : Continuous (fun f : C(Y, ℝ) => ∫ y, f y ∂m) := by
    have ht := (continuous_integral (μ := m) (G := ℝ)).comp (ContinuousMap.toLp 1 m ℝ).continuous
    exact ht.congr fun f => integral_congr_ae (ContinuousMap.coeFn_toLp m f)
  have hh := (denseRange_denseSeq C(Y, ℝ)).equalizer (hc p) (hc r) (funext h)
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => congrFun hh f.toContinuousMap

/-- Compact marked graphs on an entire s-finite spatial base. One kernel and
one extraction work on all finite restrictions. This uses the RN derivative of
the restriction relative to an equivalent probability; it is not an extraction
performed separately in each window. -/
theorem exists_spatial_kernel_subseq {Q : Type*} [MeasurableSpace Q] [StandardBorelSpace Q]
    (dq : Measure Q) [SFinite dq] [NeZero dq] [Nonempty Y] (u : ℕ → Q → Y) (hu : ∀ n, Measurable (u n)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ κ : Kernel Q Y, IsMarkovKernel κ ∧
      ∀ (v : Measure Q) [IsFiniteMeasure v], v ≪ dq → ∀ F : Q → C(Y, ℝ), Integrable F v →
        Tendsto (fun n => ∫ q, F q (u (s n) q) ∂v) atTop (𝓝 (∫ q, ∫ y, F q y ∂κ q ∂v)) := by
  let k n := Kernel.deterministic (u n) (hu n)
  have (n : ℕ) : IsMarkovKernel (k n) := inferInstanceAs (IsMarkovKernel (Kernel.deterministic ..))
  obtain ⟨s, hs, κ, hκ, h⟩ := exists_stableLimit_kernel_subseq dq.toFinite k
  refine ⟨s, hs, κ, hκ, fun v _ hv F hF => ?_⟩
  have hv' := hv.trans (absolutelyContinuous_toFinite dq)
  have hi := (integrable_rnDeriv_smul_iff (f := F) hv').mpr hF
  have ht := h.tendsto_kernelIntegral (κ := fun n => k (s n)) hi
  simpa only [k, Kernel.deterministic_apply, integral_dirac, ContinuousMap.smul_apply,
    smul_eq_mul, integral_const_mul, integral_toReal_rnDeriv_mul hv'] using ht
end

/-! ## Reading conditionals from all rational rectangle mixtures -/
section
open MeasurableSpace

private def axisSets : Set (Set ℝ) := {S | ∃ i j : ℚ, (i:ℝ) < j ∧ Ico (i:ℝ) (j:ℝ) = S}
private theorem axis_gen : MeasurableSpace.generateFrom axisSets = (inferInstance : MeasurableSpace ℝ) := by
  have h := (Rat.denseRange_cast (𝕜 := ℝ)).borel_eq_generateFrom_Ico_mem
  simpa only [axisSets, exists_range_iff, Real.measurableSpace] using h.symm

private def axisSpan : (volume : Measure ℝ).FiniteSpanningSetsIn axisSets where
  set n := Ico (-(n:ℝ)-1) ((n:ℝ)+1)
  set_mem n := ⟨-(n:ℚ)-1, (n:ℚ)+1, by push_cast; linarith, by push_cast; rfl⟩
  finite n := by rw [Real.volume_Ico]; finiteness
  spanning := by
    apply Set.eq_univ_of_forall; intro x
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n, by constructor <;> linarith [le_abs_self x, neg_le_abs x]⟩

/-- Lebesgue-locally finite measures agreeing on the half-open rational
rectangles agree on the plane. Negative coordinates are included in the cover. -/
theorem ext_windows {m n : Measure Plane} (hm : ∀ W : Window, m W.region < ∞)
    (he : ∀ W : Window, m W.region = n W.region) : m = n := by
  let C := image2 (fun x y : Set ℝ => x ×ˢ y) axisSets axisSets
  have box {s : Set Plane} (hs : s ∈ C) : ∃ W : Window, W.region = s := by
    rcases hs with ⟨_, ⟨i,j,hij,rfl⟩, _, ⟨a,b,hab,rfl⟩, rfl⟩
    exact ⟨(⟨(i,j), by exact_mod_cast hij⟩,⟨(a,b), by exact_mod_cast hab⟩),rfl⟩
  let B := axisSpan.prod axisSpan
  let B' : m.FiniteSpanningSetsIn C := { set := B.set, set_mem := B.set_mem, spanning := B.spanning,
                                          finite := fun i => by obtain ⟨W,hW⟩ := box (B.set_mem i); rw [← hW]; exact hm W }
  exact B'.ext (generateFrom_eq_prod axis_gen axis_gen axisSpan.isCountablySpanning axisSpan.isCountablySpanning).symm
    ((isPiSystem_Ico ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)).prod (isPiSystem_Ico ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)))
    fun s hs => by obtain ⟨W,rfl⟩ := box hs; exact he W

/-- Rational rectangles determine a locally finite nonnegative density. -/
theorem ae_eq_of_window_lintegrals {f g : Plane → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (fin : ∀ W : Window, (∫⁻ q in W.region, f q) < ∞)
    (eq : ∀ W : Window, ∫⁻ q in W.region, f q = ∫⁻ q in W.region, g q) : f =ᵐ[volume] g := by
  apply (withDensity_eq_iff_of_sigmaFinite hf.aemeasurable hg.aemeasurable).mp
  apply ext_windows <;> intro W <;> simp only [withDensity_apply _ (show MeasurableSet W.region from measurableSet_rect ..)]
  · exact fin W
  · exact eq W

variable {Y : Type*} [MeasurableSpace Y]
/-- The micro-law integrated over a window, with **area** rather than
probability normalization. This is a restriction of one global spatial kernel. -/
def mixture (κ : Kernel Plane Y) (W : Window) : Measure Y := κ ∘ₘ volume.restrict W.region

instance (κ : Kernel Plane Y) [IsFiniteKernel κ] (W : Window) : IsFiniteMeasure (mixture κ W) := by
  unfold mixture; infer_instance

theorem integral_after {X : Type*} [MeasurableSpace X] (κ : Kernel X Y) (ν : Measure X)
    {f : Y → ℝ} (hf : Integrable f (κ ∘ₘ ν)) :
    ∫ y, f y ∂κ ∘ₘ ν = ∫ x, ∫ y, f y ∂κ x ∂ν := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  exact Kernel.integral_comp hf

theorem mixture_map {Z : Type*} [MeasurableSpace Z] (κ : Kernel Plane Y) {f : Y → Z} (hf : Measurable f) (W : Window) :
    mixture (κ.map f) W = (mixture κ W).map f := (Measure.map_comp _ _ hf).symm

theorem mixture_const (μ : Measure Y) (W : Window) : mixture (Kernel.const Plane μ) W = volume W.region • μ := by
  rw [mixture, Measure.const_comp, Measure.restrict_apply_univ]

/-- Equality of all rational window mixtures gives equality of the
conditional *measures*, off one spatial null set. -/
theorem ae_kernel_eq_of_mixtures [CountablyGenerated Y] {κ η : Kernel Plane Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : ∀ W : Window, mixture κ W = mixture η W) : κ =ᵐ[volume] η := by
  have hs (s : Set Y) (hs : MeasurableSet s) : (fun q => κ q s) =ᵐ[volume] fun q => η q s := by
    apply ae_eq_of_window_lintegrals (κ.measurable_coe hs) (η.measurable_coe hs)
    · intro W; rw [← Measure.bind_apply hs κ.aemeasurable]; exact measure_lt_top (mixture κ W) _
    · intro W; rw [← Measure.bind_apply hs κ.aemeasurable,← Measure.bind_apply hs η.aemeasurable]
      exact congrArg (fun m : Measure Y => m s) (h W)
  rw [← ae_toFinite (μ := (volume : Measure Plane))]
  apply Kernel.ae_eq_of_compProd_eq
  apply Measure.ext_prod; intro s t hs' ht
  rw [Measure.compProd_apply_prod hs' ht, Measure.compProd_apply_prod hs' ht]
  exact lintegral_congr_ae (ae_restrict_of_ae ((toFinite_absolutelyContinuous (volume : Measure Plane)).ae_le (hs t ht)))
end

/-! ## Whole-plane extraction for compact-valued lattice data -/
section
variable {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]

theorem tendsto_corner (q : Plane) : Tendsto (fun R => location R (cell R q)) atTop (𝓝 q) := by
  have h (x : ℝ) : Tendsto (fun R : ℝ => (⌊x*R⌋ : ℝ)/R) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun R : ℝ => x - 1/R) (h := fun _ => x)
      (by simpa using (tendsto_const_nhds (x := x)).sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_id (x := atTop)))) tendsto_const_nhds ?_ ?_
    all_goals filter_upwards [eventually_gt_atTop 0] with R hR
    all_goals have hr : 0 < R := hR
    · apply (le_div_iff₀ hr).mpr; rw [sub_mul, div_mul_cancel₀ _ hr.ne']; linarith [Int.lt_floor_add_one (x*R)]
    · exact (div_le_iff₀ hr).mpr (Int.floor_le _)
  exact (h q.1).prodMk_nhds (h q.2)

/-- Corner laws on the joint space. The sites of the window are translated
as a set by `g`; at `g = 0` this is exactly the original crop. -/
def jointLaw (W : Window) (R : ℝ) (g : Site) (z : Site → Y) : Measure (Plane × Y) :=
  areaLaw W R (fun p => (location R (g+p), z (g+p)))

instance (W : Window) (R : ℝ) (g : Site) (z : Site → Y) : IsFiniteMeasure (jointLaw W R g z) := by
  unfold jointLaw; infer_instance

/-- Weak convergence of the actual finite joint measures on all windows, not
just convergence of averages without the macroscopic coordinate. -/
theorem exists_joint_lattice_kernel {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (z : ℕ → Site → Y) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ κ : Kernel Plane Y, IsMarkovKernel κ ∧
      ∀ (W : Window) (g : Site) (f : (Plane × Y) →ᵇ ℝ),
        Tendsto (fun n => ∫ v, f v ∂jointLaw W (R (s n)) g (z (s n))) atTop
          (𝓝 (∫ v, f v ∂(volume.restrict W.region) ⊗ₘ κ)) := by
  let u n := z n ∘ cell (R n)
  have hu n : Measurable (u n) := (measurable_of_countable _).comp (measurable_cell _)
  obtain ⟨s,hs,κ,hκ,h⟩ := exists_spatial_kernel_subseq (volume : Measure Plane) u hu
  refine ⟨s,hs,κ,hκ,fun W g f => ?_⟩
  let v := (volume : Measure Plane).restrict W.region
  have : IsFiniteMeasure v := inferInstanceAs (IsFiniteMeasure (volume.restrict W.region))
  let F := f.toContinuousMap.curry
  have hF : Integrable F v := (integrable_const (μ := v) ‖f‖).mono' F.continuous.aestronglyMeasurable
    (ae_of_all _ fun q => ((F q).norm_le (norm_nonneg f)).mpr fun y => f.norm_coe_le_norm (q,y))
  have hlim := h v Measure.restrict_le_self.absolutelyContinuous F hF
  have hn := hR.comp hs.tendsto_atTop
  let c n q := location (R (s n)) (cell (R (s n)) q)
  have hc n : Measurable (c n) := (measurable_of_countable (location (R (s n)))).comp (measurable_cell _)
  let e n q := f (c n q, u (s n) q)
  let d n q := f (q, u (s n) q)
  have hme n : Measurable (e n) := f.measurable.comp ((hc n).prodMk (hu _))
  have hmd n : Measurable (d n) := f.measurable.comp (measurable_id.prodMk (hu _))
  have hi n : Integrable (e n) v := (integrable_const (μ := v) ‖f‖).mono' (hme n).aestronglyMeasurable (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have hj n : Integrable (d n) v := (integrable_const (μ := v) ‖f‖).mono' (hmd n).aestronglyMeasurable (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have he : Tendsto (fun n => ∫ q, e n q - d n q ∂v) atTop (𝓝 (∫ _ : Plane, (0:ℝ) ∂v)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖ + ‖f‖) (fun n => ((hme n).sub (hmd n)).aestronglyMeasurable) (integrable_const _)
    · exact fun _ => ae_of_all _ fun _ => (norm_sub_le ..).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
    · refine ae_of_all _ fun q => squeeze_zero_norm (a := fun n => ‖F (c n q) - F q‖) (fun n => (F (c n q) - F q).norm_coe_le_norm _) ?_
      have hh := F.continuous.continuousAt.tendsto.comp ((tendsto_corner q).comp hn)
      simpa only [c,comp_apply,sub_self, norm_zero] using (hh.sub (tendsto_const_nhds (x := F q))).norm
  simp only [integral_sub (hi _) (hj _), integral_zero] at he
  have hd := tendsto_rounded_defect W g hn e hme (fun _ _ => f.norm_coe_le_norm _)
  change Tendsto (fun n => ∫ q, d n q ∂v) atTop (𝓝 (∫ q in W.region, ∫ y, f (q,y) ∂κ q)) at hlim
  rw [Measure.integral_compProd (f.integrable _)]
  have hh := hd.add (he.add hlim)
  simp only [v, sub_add_cancel, zero_add, comp_apply] at hh
  apply hh.congr'
  filter_upwards [hn.eventually_gt_atTop 0] with n hn'
  let zz (p : Site) := (location (R (s n)) p, z (s n) p)
  change _ = ∫ v, f v ∂areaLaw W (R (s n)) (fun p => zz (g+p))
  rw [← map_cell_rounded W g (R (s n)) hn' zz]
  exact (integral_map ((measurable_of_countable zz).comp (measurable_cell _)).aemeasurable f.measurable.aestronglyMeasurable).symm
end

/-! ## Specified stable tests with varying first marginals -/
section
variable {X K J : Type*} [MeasurableSpace X] [TopologicalSpace K] [MetrizableSpace K] [CompactSpace K]

/-- Package an unbundled Carathéodory test with a possibly unbounded L¹ majorant. -/
theorem integrable_test_of_envelope [Nonempty K] {μ : Measure X} (F : X → C(K, ℝ))
    (hm : ∀ c, Measurable fun x => F x c) {b : X → ℝ} (hb : Integrable b μ)
    (hbd : ∀ᵐ x ∂μ, ∀ c, ‖F x c‖ ≤ b x) : Integrable F μ := by
  refine hb.mono (stronglyMeasurable_fiberMap hm).aestronglyMeasurable ?_
  filter_upwards [hbd] with x hx
  exact ((F x).norm_le (norm_nonneg _)).mpr fun c => (hx c).trans (le_abs_self _)
end

/-! ## Specified stable tests of the pathwise joint laws -/
section
variable {X Y A K J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace K] [MeasurableSpace K] [TopologicalSpace A] [MeasurableSpace A]

/-- All the finite windows come from restricting the spatial base of one
Markov kernel on the plane. -/
def localLaw (κ : Kernel Plane Y) (W : Window) : Measure (Plane × Y) := volume.restrict W.region ⊗ₘ κ
instance (κ : Kernel Plane Y) [IsFiniteKernel κ] (W : Window) : IsFiniteMeasure (localLaw κ W) := by unfold localLaw; infer_instance

/-- Genuine weak convergence including the spatial coordinate, for a chosen
topology on the microscopic state. -/
def JointConverges [TopologicalSpace Y] (R : ℕ → ℝ) (z : ℕ → Site → Y) (s : ℕ → ℕ) (κ : Kernel Plane Y) : Prop :=
  ∀ (W : Window) (g : Site) (f : (Plane × Y) →ᵇ ℝ),
    Tendsto (fun n => ∫ v, f v ∂jointLaw W (R (s n)) g (z (s n))) atTop (𝓝 (∫ v, f v ∂localLaw κ W))

/-- Forget `q` after restricting. The *same* kernel mixture works after each fixed micro shift. -/
theorem JointConverges.micro [TopologicalSpace Y] [BorelSpace Y] [MetrizableSpace Y] [CompactSpace Y]
    {R : ℕ → ℝ} {s : ℕ → ℕ} {z : ℕ → Site → Y} {κ : Kernel Plane Y} [IsMarkovKernel κ] (h : JointConverges R z s κ)
    (W : Window) (g : Site) (f : C(Y,ℝ)) : Tendsto (fun n => ∫ y, f y ∂areaLaw W (R (s n)) (fun p => z (s n) (g+p))) atTop
      (𝓝 (∫ y, f y ∂mixture κ W)) := by
  let b := BoundedContinuousFunction.mkOfCompact f
  have ht := h W g (b.compContinuous ⟨Prod.snd, continuous_snd⟩)
  have eq : ∫ v, f v.2 ∂localLaw κ W = ∫ y, f y ∂mixture κ W := by
    rw [mixture, ← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable f.measurable.aestronglyMeasurable]
    rfl
  simpa only [jointLaw, integral_areaLaw, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, b,
    BoundedContinuousFunction.mkOfCompact_apply, eq] using ht

/-- Scalar test with a compact macro tag and a compact transported mark. -/
def reading (a : Plane → A) (F : X → C(A × K,ℝ)) (v : Plane × (X × K)) : ℝ := F v.2.1 (a v.1, v.2.2)

def Passes (R : ℕ → ℝ) (z : ℕ → Site → X × K) (s : ℕ → ℕ) (κ : Kernel Plane (X × K)) (a : Plane → A)
    (F : J → X → C(A × K,ℝ)) : Prop := ∀ (W : Window) i,
      Tendsto (fun n => ∫ v, reading a (F i) v ∂jointLaw W (R (s n)) 0 (z (s n))) atTop
        (𝓝 (∫ v, reading a (F i) v ∂localLaw κ W))

variable [CompactSpace K] [MetrizableSpace K] [BorelSpace K] [Nonempty K]
  [CompactSpace A] [MetrizableSpace A] [BorelSpace A]
  [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X]
  [AddAction Site X] [MeasurableConstVAdd Site X]

/-- Before using covariance: marks may be an entirely arbitrary array chosen
*after* seeing the good base sample. -/
theorem exists_marked_array [Countable J] (μ : Measure X) [IsProbabilityMeasure μ]
    (h : PairErgodic (((1,0):Site) +ᵥ ·) (((0,1):Site) +ᵥ ·) μ)
    (a : C(Plane,A)) (F : J → X → C(A × K,ℝ)) (hF : ∀ i, Integrable (F i) μ)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∀ᵐ x ∂μ, ∀ u : ℕ → Site → K, ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ κ : Kernel Plane (X × K), IsMarkovKernel κ ∧
      (∀ᵐ q ∂volume, (κ q).fst = μ) ∧ JointConverges R (fun n p => (p +ᵥ x, u n p)) s κ ∧
      Passes R (fun n p => (p +ᵥ x, u n p)) s κ a F := by
  let := metrizableSpaceMetric X
  choose D hD pass using fun i => exists_goodBaseErrors (atTop : Filter ℕ) (hF i)
  let d := denseSeq C(X,ℝ)
  let L : ℕ ⊕ (J × ℕ) → X → ℝ := Sum.elim (fun i => d i) (fun j => D j.1 j.2)
  have hL (j) : Integrable (L j) μ := by
    cases j with
    | inl i => exact (BoundedContinuousFunction.mkOfCompact (d i)).integrable μ
    | inr j => exact hD j.1 j.2
  obtain ⟨k,hk,he⟩ := exists_good_base h L hL hR
  filter_upwards [he] with x hx u
  have : Nonempty X := ⟨x⟩
  let z n (p : Site) : X × K := (p +ᵥ x, u n p)
  obtain ⟨l,hl,κ,hκ,H⟩ := exists_joint_lattice_kernel (hR.comp hk.tendsto_atTop) (z ∘ k)
  let s := k ∘ l
  have H' : JointConverges R z s κ := H
  have base (W : Window) (j) := (hx W j).comp hl.tendsto_atTop
  have emp (W : Window) n : (areaLaw W (R (s n)) (z (s n))).fst = areaLaw W (R (s n)) (· +ᵥ x) :=
    map_areaLaw _ _ _ measurable_fst
  have fst (W : Window) : (mixture κ W).fst = volume W.region • μ := by
    have hv : volume W.region ≠ ∞ := (finite_rect ..).ne
    have : IsFiniteMeasure (volume W.region • μ) := ⟨by simp [hv.lt_top]⟩
    apply ext_dense_tests; intro i
    have hm := H'.micro W 0 (⟨fun z : X × K => d i z.1, (d i).continuous.comp continuous_fst⟩)
    simp only [zero_add, ContinuousMap.coe_mk] at hm
    have eq (n) : ∫ v, d i v.1 ∂areaLaw W (R (s n)) (z (s n)) = ∫ y, d i y ∂areaLaw W (R (s n)) (· +ᵥ x) := by
      rw [← emp, Measure.fst, integral_map measurable_fst.aemeasurable (d i).measurable.aestronglyMeasurable]
    simp_rw [eq] at hm
    rw [Measure.fst, integral_map measurable_fst.aemeasurable (d i).measurable.aestronglyMeasurable, integral_smul_measure, smul_eq_mul]
    exact tendsto_nhds_unique hm (base W (.inl i))
  have := Kernel.IsMarkovKernel.map κ measurable_fst
  have hbase : κ.map Prod.fst =ᵐ[volume] Kernel.const Plane μ := ae_kernel_eq_of_mixtures fun W => by
    rw [mixture_map _ measurable_fst, mixture_const]; exact fst W
  refine ⟨s,hk.comp hl,κ,hκ,?_,H',?_⟩
  · simpa only [Kernel.map_apply _ measurable_fst, Kernel.const_apply, Measure.fst, Filter.EventuallyEq] using hbase
  intro W
  let tag (v : Plane × (X × K)) := (v.2.1,a v.1,v.2.2)
  have hc : Continuous tag := by unfold tag; fun_prop
  let p n := (jointLaw W (R (s n)) 0 (z (s n))).map tag
  let r := (localLaw κ W).map tag
  have ep n : (p n).fst = areaLaw W (R (s n)) (· +ᵥ x) := by
    dsimp only [p,jointLaw]; rw [map_areaLaw _ _ _ hc.measurable, Measure.fst, map_areaLaw _ _ _ measurable_fst]
    simp only [comp_def, zero_add, tag, z]
  have er : r.fst = volume W.region • μ := by
    change ((localLaw κ W).map tag).map Prod.fst = _
    rw [Measure.map_map measurable_fst hc.measurable]
    change ((localLaw κ W).map (Prod.fst ∘ Prod.snd)) = _
    rw [← Measure.map_map measurable_fst measurable_snd]
    exact (congrArg (fun m : Measure (X × K) => m.fst) (Measure.snd_compProd _ κ)).trans (fst W)
  have hv : volume W.region ≠ ∞ := (finite_rect ..).ne
  have hp i n : Integrable (F i) (p n).fst := by rw [ep]; apply integrable_areaLaw
  have hr i : Integrable (F i) r.fst := by rw [er]; exact (hF i).smul_measure (ε := C(A × K,ℝ)) hv
  have hw (f : (X × (A × K)) →ᵇ ℝ) := H' W 0 (f.compContinuous ⟨tag,hc⟩)
  intro i
  have ht := pass i p r (volume W.region) hv er (fun f => by
      have em (m : Measure (Plane × (X × K))) : (∫ y, f y ∂m.map tag) = ∫ y, f (tag y) ∂m :=
        integral_map hc.measurable.aemeasurable f.measurable.aestronglyMeasurable
      simpa only [p,r,em,
        BoundedContinuousFunction.compContinuous_apply,ContinuousMap.coe_mk] using hw f) (hp i)
    (fun m => by simp_rw [ep]; exact base W (.inr (i,m)))
  have heval n := (integrable_eval_of_fst (hp i n) (p := p n) rfl).aestronglyMeasurable
  have heval' := (integrable_eval_of_fst (hr i) (p := r) rfl).aestronglyMeasurable
  simpa only [stableIntegral, p, r, integral_map hc.measurable.aemeasurable (heval _),
    integral_map hc.measurable.aemeasurable heval', tag, reading] using ht
end

/-! ## Exact rerooting invariance on spatial conditionals -/
section
variable {X A K J : Type*} [MeasurableSpace X] [AddAction Site X] [MeasurableConstVAdd Site X]
  [TopologicalSpace A] [MetrizableSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace K] [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Nonempty K]

/-- What is independent of macroscopic position is the *base marginal*, not
the mark. For a.e. `q` the whole joint conditional is invariant under every
lattice shift, on the same conull set. -/
def StationaryOver (κ : Kernel Plane (X × K)) (μ : Measure X) (T : Cocycle X K) : Prop :=
  ∀ᵐ q ∂volume, (κ q).fst = μ ∧ ∀ g : Site, MeasurePreserving (T.shift g) (κ q) (κ q)

variable [StandardBorelSpace X]

/-- Topology-free varying-marginal compactness. The conull set precedes the
entire sequence of seed choices, which need not be measurable in the sample. -/
theorem exists_frozen_scenery [Countable J] (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicVAdd Site X μ]
    (T : Cocycle X K) (a : C(Plane,A)) (F : J → X → C(A × K,ℝ)) (hF : ∀ i, Integrable (F i) μ)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) : ∀ᵐ x ∂μ, ∀ seed : ℕ → K,
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ κ : Kernel Plane (X × K), IsMarkovKernel κ ∧ StationaryOver κ μ T ∧
        Passes R (fun n => T.frozen x (seed n)) s κ a F := by
  obtain ⟨t,hb,hc,hm⟩ := compactPresentation X
  have h := (pairErgodic_iff_z2 μ).mpr (inferInstance : ErgodicVAdd Site X μ)
  let d := denseSeq C(X × K,ℝ)
  let pull (g : Site) (j : ℕ) (x : X) : C(A × K,ℝ) :=
    ⟨fun c => d j (T.shift g (x,c.2)), by change Continuous (fun c : A × K => d j (g +ᵥ x, T.transport g x c.2)); fun_prop⟩
  have : Nonempty A := ⟨a 0⟩
  have hp (g j) : Integrable (pull g j) μ := by
    refine integrable_test_of_envelope _ (fun c => (d j).measurable.comp ((T.measurable_shift g).comp (measurable_id.prodMk measurable_const)))
      (integrable_const ‖d j‖) (ae_of_all _ fun _ _ => (d j).norm_coe_le_norm _)
  let L : J ⊕ (Site × ℕ) → X → C(A × K,ℝ) := Sum.elim F (fun t => pull t.1 t.2)
  have hL j : Integrable (L j) μ := by cases j with | inl i => exact hF i | inr t => exact hp t.1 t.2
  filter_upwards [exists_marked_array μ h a L hL hR] with x hx seed
  let z n := T.frozen x (seed n)
  obtain ⟨s,hs,κ,hκ,hbase,H,pass⟩ := hx (fun n p => T.transport p x (seed n))
  have H' : JointConverges R z s κ := H
  have pass' : Passes R z s κ a L := pass
  refine ⟨s,hs,κ,hκ,?_,fun W i => pass' W (.inl i)⟩
  have inv (g : Site) : ∀ᵐ q ∂volume, MeasurePreserving (T.shift g) (κ q) (κ q) := by
    have hm := T.measurable_shift g
    have := Kernel.IsMarkovKernel.map κ hm
    have he : κ.map (T.shift g) =ᵐ[volume] κ := by
      apply ae_kernel_eq_of_mixtures; intro W; rw [mixture_map _ hm]
      apply ext_dense_tests; intro j
      let f (v : X × K) := d j (T.shift g v)
      have hf : Measurable f := (d j).measurable.comp hm
      have hr : (∫ v, reading a (L (.inr (g,j))) v ∂localLaw κ W) = ∫ v, f v ∂mixture κ W := by
        rw [mixture, ← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]; rfl
      have hp' : ∀ n, (∫ v, reading a (L (.inr (g,j))) v ∂jointLaw W (R (s n)) 0 (z (s n))) =
          ∫ v, d j v ∂areaLaw W (R (s n)) (fun p => z (s n) (g+p)) := by
        intro n; simp only [jointLaw, integral_areaLaw, reading, L, Sum.elim_inr, pull, ContinuousMap.coe_mk, zero_add, z, T.shift_frozen]
      have h₁ := pass' W (.inr (g,j))
      simp_rw [hr, hp'] at h₁
      rw [integral_map hm.aemeasurable (d j).measurable.aestronglyMeasurable]
      exact tendsto_nhds_unique h₁ (H'.micro W g (d j))
    filter_upwards [he] with q hq
    exact ⟨hm,(Kernel.map_apply κ hm q).symm.trans hq⟩
  filter_upwards [hbase, ae_all_iff.mpr inv] with q hq hg using ⟨hq,hg⟩
end

/-! ## The one-sided closed sublevel test used by a majority fit -/
/-- One on `(-∞,t]`, tending to zero to its right. -/
def closedProbe (t : ℝ) (m : ℕ) (y : ℝ) := max 0 (1 - (m:ℝ) * max 0 (y-t))

@[fun_prop] theorem continuous_closedProbe (t : ℝ) (m : ℕ) : Continuous (closedProbe t m) := by
  unfold closedProbe; fun_prop

theorem closedProbe_mem (t : ℝ) (m : ℕ) (y : ℝ) : closedProbe t m y ∈ Set.Icc 0 1 := by
  exact ⟨le_max_left .., max_le zero_le_one (sub_le_self _ (by positivity))⟩

/-- A lower bound (e.g. `3/4` on the unit window) survives for the **closed**
test. `ht` concerns only the named continuous cutoffs, not a moving equality
or even the indicator of this fixed sublevel set. -/
theorem closed_mass_of_probes {Z : Type*} [MeasurableSpace Z] (p : ℕ → Measure Z) [∀ n, IsFiniteMeasure (p n)]
    (r : Measure Z) [IsFiniteMeasure r] (u : Z → ℝ) (hu : Measurable u) (t : ℝ)
    (ht : ∀ m, Tendsto (fun n => ∫ z, closedProbe t m (u z) ∂p n) atTop (𝓝 (∫ z, closedProbe t m (u z) ∂r)))
    {a : ℝ} (ha : ∀ᶠ n in atTop, a ≤ (p n).real {z | u z ≤ t}) : a ≤ r.real {z | u z ≤ t} := by
  let S := {z | u z ≤ t}
  have hs : MeasurableSet S := measurableSet_le hu measurable_const
  let v m (z : Z) := closedProbe t m (u z)
  have hv m : Measurable (v m) := (continuous_closedProbe t m).measurable.comp hu
  have hb m z : ‖v m z‖ ≤ 1 := by rw [Real.norm_of_nonneg (closedProbe_mem ..).1]; exact (closedProbe_mem ..).2
  have hm m : a ≤ ∫ z, v m z ∂r := by
    apply ge_of_tendsto (ht m)
    filter_upwards [ha] with n hn
    apply hn.trans
    rw [← integral_indicator_one hs]
    apply integral_mono ((integrable_const (1:ℝ)).indicator hs) ((integrable_const (1:ℝ)).mono' (hv m).aestronglyMeasurable (ae_of_all _ (hb m)))
    intro z
    by_cases hz : z ∈ S
    · have h : u z - t ≤ 0 := sub_nonpos.mpr hz
      simp only [indicator_of_mem hz, v, closedProbe, max_eq_left h, mul_zero, sub_zero, max_eq_right zero_le_one, le_refl]
    · simpa only [indicator_of_notMem hz] using (closedProbe_mem t m (u z)).1
  have hlim : Tendsto (fun m => ∫ z, v m z ∂r) atTop (𝓝 (∫ z, S.indicator 1 z ∂r)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun m => (hv m).aestronglyMeasurable) (integrable_const _) (fun m => ae_of_all _ (hb m))
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ S
    · have h : u z - t ≤ 0 := sub_nonpos.mpr hz
      simp [indicator_of_mem hz,v,closedProbe,max_eq_left h]
    · have h : 0 < u z - t := sub_pos.mpr (lt_of_not_ge hz)
      have he := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const h
      rw [indicator_of_notMem hz]; apply tendsto_const_nhds.congr'
      filter_upwards [he.eventually_ge_atTop 1] with m hm
      exact (max_eq_left (show 1 - (m:ℝ) * max 0 (u z-t) ≤ 0 by rw [max_eq_right h.le]; linarith)).symm
  rw [integral_indicator_one hs] at hlim
  exact ge_of_tendsto' hlim hm

/-! ## Local restrictions of the global scenery law and their marginals -/

variable {Y X K : Type*} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace K]

/-- Projecting off the mark gives precisely `dq × μ`. This does *not* make
the mark independent of the base. The result also applies to every window. -/
theorem spatial_base_law (κ : Kernel Plane (X × K)) [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : ∀ᵐ q ∂volume, (κ q).fst = μ) (v : Measure Plane) [SFinite v] (hv : v ≪ volume) :
    (v ⊗ₘ κ).map (Prod.map id Prod.fst) = v.prod μ := by
  rw [← Measure.compProd_map measurable_fst, ← Measure.compProd_const]
  apply Measure.compProd_congr
  filter_upwards [hv.ae_le hm] with q hq
  exact (Kernel.map_apply κ measurable_fst q).trans hq

/-- An L¹ majorant on the microscopic base is also a genuine integrability
bound for readings in the limiting window law. -/
theorem integrable_local_reading (κ : Kernel Plane (X × K)) [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : ∀ᵐ q ∂volume, (κ q).fst = μ) (W : Window) {f : Plane × (X × K) → ℝ} (hf : Measurable f)
    {b : X → ℝ} (hb : Integrable b μ) (hbd : ∀ᵐ x ∂μ, ∀ q c, ‖f (q,x,c)‖ ≤ b x) :
    Integrable f (localLaw κ W) := by
  let v := (volume : Measure Plane).restrict W.region
  have : IsFiniteMeasure v := inferInstanceAs (IsFiniteMeasure (volume.restrict W.region))
  have hπ : MeasurePreserving (Prod.map id (@Prod.fst X K)) (localLaw κ W) (v.prod μ) :=
    ⟨measurable_id.prodMap measurable_fst, spatial_base_law κ μ hm v Measure.restrict_le_self.absolutelyContinuous⟩
  have h₂ : (v.prod μ).snd = volume W.region • μ := by
    ext s hs; rw [Measure.snd_apply hs, ← univ_prod, Measure.prod_prod, Measure.smul_apply, smul_eq_mul]; simp only [v, Measure.restrict_apply_univ]
  have hpr : MeasurePreserving (fun z : Plane × (X × K) => z.2.1) (localLaw κ W) (volume W.region • μ) :=
    (show MeasurePreserving Prod.snd (v.prod μ) (volume W.region • μ) from ⟨measurable_snd,h₂⟩).comp hπ
  have he : ∀ᵐ x ∂volume W.region • μ, ∀ q c, ‖f (q,x,c)‖ ≤ b x := Measure.ae_smul_measure hbd _
  apply (hpr.integrable_comp_of_integrable (hb.smul_measure (ε := ℝ) (finite_rect ..).ne)).mono' hf.aestronglyMeasurable
  filter_upwards [hpr.quasiMeasurePreserving.tendsto_ae he] with z hz using hz z.1 z.2.2
end E101.Stationary.Scenery
