/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Process.Wire
public import Submission.E101.Stationary.Scenery

@[expose] public section

/-!
# Uniformly rerooted keep bits

The shift reads `g + p` in the old lab. A finite choice need not itself be
stationary: `windowLaw` translates the base and the *same* choice together,
with one summand per origin (not per distinct marked sample).
-/

namespace E101.Stationary.Keep
open E101.Process MeasureTheory Finset Filter Function
open scoped Topology Pointwise

abbrev Bits := Cell → Bool

def shift (g : Cell) (b : Bits) : Bits := fun p => b (g + p)

@[simp] theorem shift_apply (g : Cell) (b : Bits) (p : Cell) : shift g b p = b (g + p) := rfl

@[fun_prop] theorem continuous_shift (g : Cell) : Continuous (shift g) :=
  continuous_pi fun p => continuous_apply (g + p)

instance : AddAction Cell Bits where
  vadd := shift
  zero_vadd b := by funext p; change b (0 + p) = b p; rw [zero_add]
  add_vadd g h b := by funext p; change b (g + h + p) = b (h + (g + p)); rw [add_assoc, add_left_comm]

@[simp] theorem vadd_bits_apply (g : Cell) (b : Bits) (p : Cell) : (g +ᵥ b) p = b (g + p) := rfl

instance : MeasurableConstVAdd Cell Bits := ⟨fun g => (continuous_shift g).measurable⟩

variable {Ω : Type*}

/-- The clopen event that every entry of a specified finite list is kept. -/
def cylinder (P : List Cell) : Set Bits := {b | ∀ p ∈ P, b p = true}

@[simp] theorem mem_cylinder {P : List Cell} {b : Bits} : b ∈ cylinder P ↔ ∀ p ∈ P, b p = true := Iff.rfl

theorem isClopen_cylinder (P : List Cell) : IsClopen (cylinder P) := by
  induction P with
  | nil => simpa [cylinder] using (isClopen_univ : IsClopen (Set.univ : Set Bits))
  | cons p P ih =>
    have h : cylinder (p :: P) = (fun b : Bits => b p) ⁻¹' {true} ∩ cylinder P := by ext b; simp
    rw [h]; exact ((isClopen_discrete _).preimage (continuous_apply p)).inter ih

/-- Real local score at the root. -/
def score (b : Bits) : ℝ := if b 0 = true then 1 else 0

@[fun_prop] theorem continuous_score : Continuous score :=
  (continuous_of_discreteTopology (f := fun t : Bool => if t = true then (1 : ℝ) else 0)).comp
    (continuous_apply (0 : Cell))

/-- Number of kept cells in the *actual* rooting window. No support condition outside `W`. -/
def count (W : Finset Cell) (b : Bits) : ℕ := (W.filter fun p => b p = true).card

/-- Samplewise double-count: each kept cell gives exactly one origin scoring one. -/
theorem sum_score_shift (W : Finset Cell) (b : Bits) :
    (∑ g ∈ W, score (shift g b)) = (count W b : ℝ) := by simp [score, count]

/-- Fraction retained in `W` (zero by convention for the empty window). -/
noncomputable def density (W : Finset Cell) (b : Bits) : ℝ := (count W b : ℝ) / W.card

variable [MeasurableSpace Ω] {μ : Measure Ω} {k : Ω → Bits}

theorem integrable_score [IsFiniteMeasure μ] (hk : Measurable k) : Integrable (fun ω => score (k ω)) μ :=
  (integrable_const (1 : ℝ)).mono' (continuous_score.measurable.comp hk).aestronglyMeasurable
    (.of_forall fun ω => by by_cases h : k ω 0 = true <;> simp [score, h])

/-- The score is literally the probability that the bit at zero is true. -/
theorem integral_score_eq_real (hk : Measurable k) :
    (∫ ω, score (k ω) ∂μ) = μ.real {ω | k ω 0 = true} := by
  have hm : MeasurableSet {ω | k ω 0 = true} :=
    measurableSet_eq_fun ((measurable_pi_apply (0 : Cell)).comp hk) measurable_const
  rw [← integral_indicator_one hm]; apply integral_congr_ae
  exact .of_forall fun ω => by by_cases h : k ω 0 = true <;> simp [score, Set.indicator, h]

variable [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]

instance : MeasurableConstVAdd Cell (Ω × Bits) where
  measurable_const_vadd g := ((measurable_const_vadd g).comp measurable_fst).prodMk
    ((continuous_shift g).measurable.comp measurable_snd)

/-- The translated source at one origin; neither the law nor the choice is conditioned on passing. -/
def sample (k : Ω → Bits) (g : Cell) (ω : Ω) : Ω × Bits := (g +ᵥ ω, shift g (k ω))

@[fun_prop] theorem measurable_sample (hk : Measurable k) (g : Cell) : Measurable (sample k g) :=
  (measurable_const_vadd g).prodMk ((continuous_shift g).measurable.comp hk)

noncomputable def windowLaw (μ : Measure Ω) (W : Finset Cell) (k : Ω → Bits) : Measure (Ω × Bits) :=
  finsetLawAverage W fun g => μ.map (sample k g)

omit [MeasurableConstVAdd Cell Ω] [AddAction Cell Ω] in
/-- The integral of a marked test averages its sample values, provided
the translated samples all have the same first marginal. -/
theorem marked_average {K : Type*} [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {s : Cell → Ω → Ω × K}
    (ms : ∀ g, Measurable (s g)) (base : ∀ g, MeasurePreserving (Prod.fst ∘ s g) μ μ)
    {F : Ω → C(K,ℝ)} (hF : Integrable F μ) :
    (∀ g, Integrable (fun z => F (s g z).1 (s g z).2) μ) ∧
    ∀ W : Finset Cell, stableIntegral (finsetLawAverage W (fun g => μ.map (s g))) F =
      (∑ g ∈ W, ∫ z, F (s g z).1 (s g z).2 ∂μ) / W.card := by
  have hi g : Integrable (fun u : Ω × K => F u.1 u.2) (μ.map (s g)) :=
    integrable_eval_of_fst hF (MeasurePreserving.map_of_comp (base g) measurable_fst (ms g)).map_eq
  refine ⟨fun g => (hi g).comp_measurable (ms g),fun W => ?_⟩
  rw [stableIntegral,integral_finsetLawAverage _ _ (fun g _ => hi g),div_eq_inv_mul]
  congr 1; apply sum_congr rfl; intro g _
  exact integral_map (ms g).aemeasurable (hi g).aestronglyMeasurable

/-- The expected root score is the expected number kept divided by window area. -/
theorem integral_score_windowLaw [IsFiniteMeasure μ]
    (erg : PairInvariant (((1,0) : Cell) +ᵥ ·) (((0,1) : Cell) +ᵥ ·) μ) (W : Finset Cell) (hk : Measurable k) :
    (∫ z, score z.2 ∂windowLaw μ W k) = ∫ ω, density W (k ω) ∂μ := by
  obtain ⟨hi,he⟩ := marked_average (measurable_sample hk) (fun g => erg.preserving g)
    (integrable_const (⟨score,continuous_score⟩ : C(Bits,ℝ)))
  refine (he W).trans ?_
  simp_rw [density, ← sum_score_shift]
  rw [integral_div]
  exact congrArg (· / (W.card : ℝ)) (integral_finsetSum W (fun g _ => hi g)).symm

/-- Actual average failure probability for the list implication. The predicate `A` is read
on the **translated base**, and the list is read on the translated bits. -/
noncomputable def defect (μ : Measure Ω) (W : Finset Cell) (k : Ω → Bits) (P : List Cell) (A : Set Ω) : ℝ :=
  (∑ g ∈ W, μ.real {ω | g +ᵥ ω ∉ A ∧ ∀ p ∈ P, k ω (g + p) = true}) / W.card

/-! ## Stable limits of the keep experiments -/

open scoped symmDiff
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A Borel base event times a clopen bit cylinder has convergent probability. -/
theorem tendsto_real_rectangle {ι : Type*} {l : Filter ι} {m : ι → Measure (Ω × Bits)}
    {q : Measure (Ω × Bits)} (h : StableLimit μ m l q) {A : Set Ω} (hA : MeasurableSet A)
    {C : Set Bits} (hC : IsClopen C) :
    Tendsto (fun n => (m n).real (A ×ˢ C)) l (𝓝 (q.real (A ×ˢ C))) := by
  classical
  let f := (BoundedContinuousFunction.indicator C hC).toContinuousMap
  let F := A.indicator (fun _ : Ω => f)
  have hF : Integrable F μ := (integrable_const f).indicator hA
  have he (v : Measure (Ω × Bits)) : stableIntegral v F = v.real (A ×ˢ C) := by
    rw [← integral_indicator_one (hA.prod hC.isOpen.measurableSet)]
    apply integral_congr_ae; apply Eventually.of_forall; intro z
    by_cases ha : z.1 ∈ A <;> by_cases hc : z.2 ∈ C <;>
      simp [F, f, Set.indicator, ha, hc]
  simpa only [he] using h.tendsto_integral F hF

variable [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]

/-- The same uniform translation of a measurable seed works for bit selections
and for continuous marks transported by a cocycle. -/
theorem exists_seed_limit {Ω K : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω]
    [MeasurableConstVAdd Cell Ω] [TopologicalSpace K] [TopologicalSpace.MetrizableSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [Nonempty K] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (erg : PairInvariant (((1,0) : Cell) +ᵥ ·) (((0,1) : Cell) +ᵥ ·) μ) (T : Scenery.Cocycle Ω K)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) (k : ℕ → Ω → K) (hk : ∀ n, Measurable (k n)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q : ProbabilityMeasure (Ω × K),
      StableLimit μ (fun n => finsetLawAverage (rootWindow (r (s n))) fun g =>
        μ.map (fun z => T.frozen z (k (s n) z) g)) atTop (q : Measure (Ω × K)) ∧
      ∀ g : Cell, MeasurePreserving (T.shift g) (q : Measure (Ω × K)) q := by
  let S n := rootWindow (r n)
  let f n g z := T.frozen z (k n z) g
  have hm n g : Measurable (f n g) := (T.measurable_shift g).comp (measurable_id.prodMk (hk n))
  let v n g := μ.map (f n g)
  have hv n g : (v n g).fst = μ :=
    (MeasurePreserving.map_of_comp (f := f n g) (g := Prod.fst) (erg.preserving g) measurable_fst (hm n g)).map_eq
  let A n := finsetLawAverage (S n) (v n)
  have hA (n : ℕ) : (A n).fst = μ := by
    dsimp only [A]; rw [Measure.fst, map_finsetLawAverage _ _ measurable_fst]
    change finsetLawAverage (S n) (fun g => (v n g).fst) = μ
    simp only [hv]; exact finsetLawAverage_const _ (rootWindow_nonempty _) _
  obtain ⟨s, hs, q, h⟩ := exists_stableLimit_subseq μ A hA
  refine ⟨s, hs, q, h, fun g => h.measurePreserving_of_tendsto_defect (erg.preserving g) (T.meas g) ?_⟩
  rintro F hmeas ⟨M, hM⟩
  have hF := (integrable_const (μ := μ) M).mono' hmeas.aestronglyMeasurable (ae_of_all _ hM)
  have transport n : (A n).map (T.shift g) = finsetLawAverage (S n) (fun j => v n (g+j)) := by
    dsimp only [A, v]; rw [map_finsetLawAverage _ _ (T.measurable_shift g)]
    congr 1; funext j; rw [Measure.map_map (T.measurable_shift g) (hm n j)]
    exact congrArg (fun e => μ.map e) (funext fun z => T.shift_frozen z (k n z) g j)
  refine squeeze_zero_norm' (a := fun n => ((((g +ᵥ S (s n)) ∆ S (s n)).card : ℝ) / (S (s n)).card) *
    ∫ x, ‖F x‖ ∂μ) (.of_forall fun n => ?_) ?_
  · change ‖stableIntegral ((A (s n)).map (T.shift g)) F - stableIntegral (A (s n)) F‖ ≤ _
    rw [transport]; exact norm_translateAverage_sub_le _ g (v (s n)) (hv (s n)) hF
  · simpa only [comp_apply, zero_mul] using
      ((tendsto_rootWindow_boundary g).comp (hr.comp hs.tendsto_atTop)).mul_const (∫ x, ‖F x‖ ∂μ)

/-- An implication between a finite bit pattern and a base event passes
to the stable limit whenever it holds at each sampled translation. -/
theorem ae_rule {k : ℕ → Ω → Bits} {W : ℕ → Finset Cell} {s : ℕ → ℕ}
    {q : Measure (Ω × Bits)} [IsFiniteMeasure q]
    (h : StableLimit μ (fun n => windowLaw μ (W (s n)) (k (s n))) atTop q)
    (hk : ∀ n, Measurable (k n)) (P : List Cell) {A : Set Ω} (hA : MeasurableSet A)
    (ok : ∀ n, ∀ g ∈ W n, ∀ᵐ z ∂μ, (∀ p ∈ P, k n z (g+p) = true) → g +ᵥ z ∈ A) :
    ∀ᵐ z ∂q, (∀ p ∈ P, z.2 p = true) → z.1 ∈ A := by
  have hz (n : ℕ) : windowLaw μ (W n) (k n) (Aᶜ ×ˢ cylinder P) = 0 := by
    simp only [windowLaw, finsetLawAverage, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    rw [sum_eq_zero, mul_zero]; intro g hg
    rw [Measure.map_apply (measurable_sample (hk n) g) (hA.compl.prod (isClopen_cylinder P).isOpen.measurableSet)]
    apply measure_mono_null _ (ae_iff.mp (ok n g hg))
    rintro z ⟨ha, hb⟩ e; exact ha (e hb)
  have hlim := tendsto_real_rectangle h hA.compl (isClopen_cylinder P)
  simp only [measureReal_def, hz, ENNReal.toReal_zero] at hlim
  have hn := (measureReal_eq_zero_iff (measure_ne_top q (Aᶜ ×ˢ cylinder P))).mp
    (tendsto_nhds_unique hlim tendsto_const_nhds)
  apply ae_iff.2; apply measure_mono_null _ hn
  intro z hz'; exact ⟨fun ha => hz' (fun _ => ha), (Classical.not_imp.mp hz').1⟩

/-! ## Relative ergodic extraction for keep bits -/

variable {Ω ι : Type*} [MeasurableSpace Ω] [AddAction Cell Ω]

/-- An ergodic marked law over the original base, keeping only live cells. A single
conull set works for the whole list of tests. Take `ι := List Cell`, `P := id` for
one base predicate per list; general indices allow multiple rules for the same list. -/
structure IsExtension (μ : Measure Ω) (ν : Measure (Ω × Bits)) (live : Ω → Bits)
    (P : ι → List Cell) (Good : ι → Set Ω) (a : ℝ) : Prop where
  projection : MeasurePreserving Prod.fst ν μ
  ergodic : PairErgodic (((1, 0) : Cell) +ᵥ ·) (((0, 1) : Cell) +ᵥ ·) ν
  retained : ∀ᵐ z ∂ν, ∀ p, z.2 p = true → live z.1 p = true
  good : ∀ᵐ z ∂ν, ∀ i, (∀ p ∈ P i, z.2 p = true) → z.1 ∈ Good i
  score_ge : a ≤ ∫ z, score z.2 ∂ν

variable {μ : Measure Ω} {ν : Measure (Ω × Bits)} {live : Ω → Bits}
    {P : ι → List Cell} {Good : ι → Set Ω} {a : ℝ}

theorem IsExtension.score_pos (h : IsExtension μ ν live P Good a) (ha : 0 < a) :
    0 < ∫ z, score z.2 ∂ν := ha.trans_le h.score_ge

/-- Quantitative retention, as an actual probability rather than an integral. -/
theorem IsExtension.retention_ge (h : IsExtension μ ν live P Good a) :
    a ≤ ν.real {z | z.2 0 = true} := h.score_ge.trans_eq (integral_score_eq_real measurable_snd)

/-! ## Finite crop inputs to the keep extension -/

/-- Bits of a finite selection, zero elsewhere. -/
def ofFinset (T : Finset Cell) : Bits := fun p => decide (p ∈ T)

@[simp] theorem ofFinset_apply {T : Finset Cell} {p : Cell} : ofFinset T p = true ↔ p ∈ T := by simp [ofFinset]

theorem count_ofFinset (W T : Finset Cell) : count W (ofFinset T) = (W ∩ T).card := by
  simp [count, ofFinset, filter_mem_eq_inter]

variable {Ω ι : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω]
    [MeasurableConstVAdd Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable ι]
    {gap : ℝ} {X : Ω → Code} (D : IsDrawing μ gap X)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {k : ℕ → Ω → Bits} (hk : ∀ n, Measurable (k n))
    (hsub : ∀ n, ∀ᵐ z ∂μ, ∀ p, k n z p = true → (X z).live p = true)
    {P : ι → List Cell} {Good : ι → Set Ω} (hm : ∀ i, MeasurableSet (Good i))
    (hg : ∀ i n, ∀ g ∈ rootWindow (r n), ∀ᵐ ω ∂μ,
      (∀ p ∈ P i, k n ω (g + p) = true) → g +ᵥ ω ∈ Good i)
include D hr hk hsub hm hg

/-- Pass any integrable observation to the invariant limit. A component of that
limit keeps the root score and all finite implications over the original base. -/
theorem observed_extension {F : Ω → C(Bits,ℝ)} (hF : Integrable F μ) {a : ℝ}
    (obs : ∀ᶠ n in atTop, a ≤ stableIntegral (windowLaw μ (rootWindow (r n)) (k n)) F) :
    ∃ q : ProbabilityMeasure (Ω × Bits), (∀ g : Cell, MeasurePreserving (g +ᵥ ·) (q : Measure (Ω × Bits)) q) ∧
      a ≤ stableIntegral q F ∧ ∃ ν : ProbabilityMeasure (Ω × Bits),
        IsExtension μ ν (fun z => (X z).live) P Good (∫ z, score z.2 ∂(q : Measure (Ω × Bits))) := by
  let T : Scenery.Cocycle Ω Bits := ⟨fun g _ => ⟨shift g, continuous_shift g⟩,
    fun _ _ => measurable_const, fun _ b => zero_vadd Cell b, fun g p _ b => add_vadd g p b⟩
  obtain ⟨s, hs, q, h, inv⟩ := exists_seed_limit D.erg.toPairInvariant T hr k hk
  let W n := rootWindow (r n)
  change StableLimit μ (fun n => windowLaw μ (W (s n)) (k (s n))) atTop (q : Measure (Ω × Bits)) at h
  refine ⟨q, inv, ge_of_tendsto (h.tendsto_integral F hF) (hs.tendsto_atTop.eventually obs), ?_⟩
  have H : PairInvariant (((1,0) : Cell) +ᵥ ·) (((0,1) : Cell) +ᵥ ·) (q : Measure (Ω × Bits)) := ⟨inv _, inv _⟩
  have retained : ∀ᵐ z ∂(q : Measure (Ω × Bits)), ∀ p, z.2 p = true → (X z.1).live p = true := by
    apply ae_all_iff.mpr; intro p
    have m : MeasurableSet {z | (X z).live p = true} :=
      measurableSet_eq_fun ((Code.continuous_live p).measurable.comp D.measurable) measurable_const
    suffices ∀ᵐ z ∂(q : Measure (Ω × Bits)), (∀ t ∈ [p], z.2 t = true) → (X z.1).live p = true by simpa using this
    apply ae_rule (W := W) h hk [p] m; intro n g _
    filter_upwards [D.equivariant g, hsub n] with z hx hl
    intro hb; rw [hx]; exact hl _ (hb p (by simp))
  have good := ae_all_iff.mpr fun i => ae_rule (W := W) h hk (P i) (hm i) (hg i)
  have hf := H.ae_component_factor D.erg ⟨measurable_fst, h.fst_limit⟩ .rfl .rfl
  obtain ⟨c, ⟨he, hproj, hret, hgood⟩, _, hscore⟩ := H.exists_component_ge_of_ae
    (integrable_score (μ := (q : Measure (Ω × Bits))) measurable_snd)
    (H.ae_component_ergodic.and (hf.and ((H.ae_component_of_ae retained).and (H.ae_component_of_ae good))))
  exact ⟨⟨H.componentKernel c, inferInstance⟩, hproj, he, hret, hgood, hscore⟩
end E101.Stationary.Keep
