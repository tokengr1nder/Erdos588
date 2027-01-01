/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Model.Probe
public import Submission.E101.Field.Gauge

@[expose] public noncomputable section

/-! # Exceptional directions for the finite tests

The blind budget is charged only on the sphere, and to the annihilator of a
*whole carrier*. An individual feature can have many more blind directions.
Purity removes those only a.e., with the direction fixed before the mark.
-/
namespace E101.Model
open MeasureTheory Measure ProbabilityTheory Radial Stationary Set Stationary.JetSample
section
variable {b : ℕ}

/-- Boundary coefficients invisible to a linear subspace of features. -/
def blindSet (W : Submodule ℝ (Coeff b)) : Set (Fiber (Coeff b)) :=
  {x | x ∉ finitePart ∧ ∀ z ∈ W, dotProduct z x.val = 0}

theorem measurableSet_blindSet (W : Submodule ℝ (Coeff b)) : MeasurableSet (blindSet W) := by
  have h : IsClosed (⋂ z : W, {x : Fiber (Coeff b) | dotProduct z.val x.val = 0}) :=
    isClosed_iInter fun z => isClosed_eq ((linearRead z.val).continuous_of_finiteDimensional.comp
      continuous_subtype_val) continuous_const
  change MeasurableSet (finitePartᶜ ∩ {x : Fiber (Coeff b) | ∀ z ∈ W, dotProduct z x.val = 0})
  exact measurableSet_finitePart.compl.inter (by simpa only [iInter_ofPred, Subtype.forall] using h.measurableSet)

theorem blindSet_outside (W : Submodule ℝ (Coeff b)) : blindSet W ⊆ finitePartᶜ := fun _ h => h.1

/-- The only common annihilator of two spanning carriers is zero, which
is not on the sphere. This includes the zero-dimensional chart. -/
theorem disjoint_blindSet {W U : Submodule ℝ (Coeff b)} (span : W ⊔ U = ⊤) :
    Disjoint (blindSet W) (blindSet U) := by
  refine disjoint_left.mpr fun x hx hy => hx.1 ?_
  have mem : x.val ∈ W ⊔ U := span ▸ Submodule.mem_top
  obtain ⟨v,hv,w,hw,e⟩ := Submodule.mem_sup.mp mem
  have orth : dotProduct x.val x.val = 0 := by
    calc dotProduct x.val x.val = dotProduct (v+w) x.val := by rw [e]
         _ = 0 := by rw [add_dotProduct,hx.2 v hv,hy.2 w hw,add_zero]
  have hz := dotProduct_self_eq_zero.mp orth
  change 0 < 1 - ‖x.val‖; simp [hz]

variable {R : Type*} [MeasurableSpace R] {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)]
  {S : FitLaw.RowLaw R A b}

/-- For a typical mark, sampled blindness agrees a.e. in the coefficient
law with whole-carrier blindness. No regularity of a choice of couplings is
needed: Fubini here uses only the prescribed coefficient marginal. -/
theorem PureCarriers.ae_blindSet (C : PureCarriers S) (i : Fin 4) [SFinite (S.μ i)]
    (k : Measure (Fiber (Coeff b))) [SFinite k] : ∀ᵐ a ∂S.μ i, ∀ᵐ x ∂k,
      (x ∉ finitePart ∧ dotProduct (S.feature i a) x.val = 0) ↔ x ∈ blindSet (C.carrier i) := by
  let W := C.carrier i
  have m : Measurable (fun u : A i × Fiber (Coeff b) => dotProduct (S.feature i u.1) u.2.val) :=
    (continuous_fst.dotProduct continuous_snd).measurable.comp
      (((S.mFeature i).comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd))
  apply (ae_ae_comm (p := fun a x => (x ∉ finitePart ∧ dotProduct (S.feature i a) x.val = 0) ↔ x ∈ blindSet W) ?_).mpr
  · apply ae_of_all; intro x
    rcases C.null_or_all i x.val with h | h
    · filter_upwards [C.mem_ae i] with a ha
      exact ⟨fun hx => ⟨hx.1,h⟩,fun hx => ⟨hx.1,h _ ha⟩⟩
    · filter_upwards [h,C.mem_ae i] with a hne ha
      exact ⟨fun hx => (hne hx.2).elim,fun hx => ⟨hx.1,hx.2 _ ha⟩⟩
  · exact ((measurable_snd measurableSet_finitePart.compl).inter (measurableSet_eq_fun m measurable_const)).iff
      (measurable_snd (measurableSet_blindSet W))

/-- Total readback for measurable tests; only its values on the open finite
part will be used to identify any coefficient. -/
@[fun_prop] theorem measurable_unscale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] : Measurable (unscale (V := V)) :=
  continuous_height.measurable.inv.smul measurable_subtype_coe

/-- A finite coefficient specifies the actual finite scalar tag. -/
theorem reads_of_mem_finitePart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V →ₗ[ℝ] ℝ} {x : Fiber V} {y : Scalar} (h : Reads T x y) (hx : x ∈ finitePart) :
    y = finite (T (unscale x)) := (reads_finite_iff T _ y).mp (by rwa [finite_unscale hx])

/-- Finiteness of a tag at infinity implies blindness, not conversely. -/
theorem finite_or_annihilates_of_reads {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V →ₗ[ℝ] ℝ} {x : Fiber V} {y : Scalar} (h : Reads T x y) (hy : y ∈ finitePart) :
    x ∈ finitePart ∨ T x.val = 0 := by
  by_cases hn : T x.val = 0
  · exact .inr hn
  · exact .inl ((h.finite_iff (add_pos_of_nonneg_of_pos (height_nonneg x) (abs_pos.mpr hn)).ne').mp hy)
end

/-! ## Finite product and boundary-budget tests from the common coupling -/
section
variable {b : ℕ}

/-- Test one coupling on the finite rectangle and its two coordinate strips.
At a finite coefficient both readings are finite. At infinity they cannot
both be finite, since the two charged sets are disjoint. No particular tag
is prescribed on the blind set. -/
theorem CoupledReadings.finite_tests {z w : Coeff b} {k : Measure (Fiber (Coeff b))}
    {m n : Measure Scalar} [IsProbabilityMeasure k] [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    (c : CoupledReadings z w k m n) {D E : Set (Fiber (Coeff b))} (mD : MeasurableSet D)
    (mE : MeasurableSet E) (disj : Disjoint D E)
    (hz : ∀ᵐ x ∂k, x ∉ finitePart ∧ dotProduct z x.val = 0 → x ∈ D)
    (hw : ∀ᵐ x ∂k, x ∉ finitePart ∧ dotProduct w x.val = 0 → x ∈ E) :
    m.real finitePart * n.real finitePart = k.real finitePart ∧
    m.real finitePart - k.real finitePart ≤ k.real D ∧ n.real finitePart - k.real finitePart ≤ k.real E := by
  obtain ⟨ξ,hk,hm,hr⟩ := c.exists_law
  rw [← hk] at hz hw
  have hz' := ae_of_ae_map measurable_fst.aemeasurable hz
  have hw' := ae_of_ae_map measurable_fst.aemeasurable hw
  have tests : ∀ᵐ t ∂ξ,
      (t.2 ∈ finitePart ×ˢ finitePart ↔ t.1 ∈ finitePart) ∧
      (t.2.1 ∈ finitePart → t.1 ∈ finitePart ∪ D) ∧ (t.2.2 ∈ finitePart → t.1 ∈ finitePart ∪ E) := by
    filter_upwards [hr,hz',hw'] with t ⟨r,s⟩ h₁ h₂
    by_cases h : t.1 ∈ finitePart
    · have tag {T : Coeff b →ₗ[ℝ] ℝ} {y : Scalar} (hy : Reads T t.1 y) : y ∈ finitePart :=
        reads_of_mem_finitePart hy h ▸ height_finite_pos _
      exact ⟨iff_of_true ⟨tag r,tag s⟩ h,fun _ => Or.inl h,fun _ => Or.inl h⟩
    · have left (hy : t.2.1 ∈ finitePart) := h₁ ⟨h,(finite_or_annihilates_of_reads r hy).resolve_left h⟩
      have right (hy : t.2.2 ∈ finitePart) := h₂ ⟨h,(finite_or_annihilates_of_reads s hy).resolve_left h⟩
      exact ⟨⟨fun hy => (disjoint_left.mp disj (left hy.1) (right hy.2)).elim,fun hx => (h hx).elim⟩,
        fun hy => Or.inr (left hy),fun hy => Or.inr (right hy)⟩
  have rect (U V : Set Scalar) (mU : MeasurableSet U) (mV : MeasurableSet V) :
      ξ (Prod.snd ⁻¹' (U ×ˢ V)) = m U * n V := by rw [← snd_apply (mU.prod mV),hm,prod_prod]
  have pair : ξ (Prod.snd ⁻¹' (finitePart ×ˢ finitePart)) = ξ (Prod.fst ⁻¹' finitePart) :=
    measure_congr (tests.mono fun _ ht => propext ht.1)
  rw [rect _ _ measurableSet_finitePart measurableSet_finitePart,← fst_apply measurableSet_finitePart,hk] at pair
  have strip (U V : Set Scalar) (mU : MeasurableSet U) (mV : MeasurableSet V)
      (B : Set (Fiber (Coeff b))) (mB : MeasurableSet B)
      (inc : ∀ᵐ t ∂ξ, t.2 ∈ U ×ˢ V → t.1 ∈ finitePart ∪ B) :
      (m U * n V).toReal - k.real finitePart ≤ k.real B := by
    have le : ξ (Prod.snd ⁻¹' (U ×ˢ V)) ≤ ξ (Prod.fst ⁻¹' (finitePart ∪ B)) := measure_mono_ae inc
    rw [rect _ _ mU mV,← fst_apply (measurableSet_finitePart.union mB),hk] at le
    exact sub_le_iff_le_add'.mpr ((ENNReal.toReal_mono (measure_ne_top k _) le).trans (measureReal_union_le _ _))
  refine ⟨by simpa only [measureReal_def,ENNReal.toReal_mul] using congrArg ENNReal.toReal pair,?_,?_⟩
  · simpa only [measure_univ,mul_one,measureReal_def] using strip finitePart univ measurableSet_finitePart
      .univ D mD (tests.mono fun _ ht hy => ht.2.1 hy.1)
  · simpa only [measure_univ,one_mul,measureReal_def] using strip univ finitePart .univ
      measurableSet_finitePart E mE (tests.mono fun _ ht hy => ht.2.2 hy.2)

variable {R : Type*} [MeasurableSpace R] {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)]
  {S : FitLaw.RowLaw R A b} {hs : ∀ i, Measurable (S.speed i)}
  {K : Kernel Plane (Fiber (Coeff b))} {L : ∀ i, Kernel (ℝ × A i) Jet}

/-- Forget the unused partner in an ordered pair test. Only nonzero role
laws are needed, not normalized mark laws or a coupling of all four roles. -/
theorem ae_unary_of_pair_tests {μ : ∀ i, Measure (A i)} [∀ i, SFinite (μ i)] [∀ i, NeZero (μ i)]
    {P : ∀ i, Plane → A i → Prop} (pairs : ∀ i j, i < j → ∀ᵐ q, ∀ᵐ ab ∂(μ i).prod (μ j),
      P i q ab.1 ∧ P j q ab.2) : ∀ i, ∀ᵐ q, ∀ᵐ a ∂μ i, P i q a := by
  intro i; by_cases e : i = 0
  · subst i; filter_upwards [pairs 0 1 (by decide)] with q h
    exact (ae_ae_of_ae_prod h).mono fun _ ha => ha.exists.choose_spec.1
  · filter_upwards [pairs 0 i (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm e))] with q h
    exact (FitLaw.freeze_right (P := fun a b => P 0 q a ∧ P i q b) h).mono fun _ ha => ha.exists.choose_spec.2

/-- The plane readout tested in `RowLaw.identify_fit`. -/
def scalarProb {B : Type*} [MeasurableSpace B] {v : B → ℝ} (hv : Measurable v)
    (N : Kernel (ℝ × B) Jet) : Plane × B → ℝ := FitLaw.eventMass (scalarAt hv N) finitePart

@[fun_prop] theorem measurable_scalarProb {B : Type*} [MeasurableSpace B] {v : B → ℝ} (hv : Measurable v)
    (N : Kernel (ℝ × B) Jet) : Measurable (scalarProb hv N) := FitLaw.measurable_eventMass _ measurableSet_finitePart

/-- Finiteness of the jet is read correctly at a.e. time, not necessarily
at a specified time of a boundary jet. -/
theorem scalarProb_line {B : Type*} [MeasurableSpace B] {v : B → ℝ} (hv : Measurable v)
    (N : Kernel (ℝ × B) Jet) [IsMarkovKernel N] (a : B) :
    ∃ f : ℝ → ℝ, Measurable f ∧ ∀ᵐ q, scalarProb hv N (q,a) = f (Ridge.normal (v a) q) := by
  let f (H : ℝ) := (finiteMass N (H,a)).toReal
  have mf : Measurable f := ((measurable_finiteMass N).comp measurable_prodMk_right).ennreal_toReal
  refine ⟨f,mf,(Ridge.ae_iff_ae_lines (v a) (measurableSet_eq_fun
    ((measurable_scalarProb hv N).comp measurable_prodMk_right) (mf.comp (by unfold Ridge.normal; fun_prop)))).mpr ?_⟩
  apply ae_of_all; intro H
  filter_upwards [ae_scalarAt_finite_on_line hv N H a] with t ht
  simpa only [Function.comp_apply,f,Ridge.normal,add_sub_cancel_right,scalarProb,FitLaw.eventMass,
    measureReal_def] using congrArg ENNReal.toReal ht

variable [∀ i, SFinite (S.μ i)] [∀ i, NeZero (S.μ i)] [IsMarkovKernel K] [∀ i, IsMarkovKernel (L i)]

/-- Both inputs to the mass test concern the specified kernel. In particular
the four blind charges do not depend on the selected crossing marks. -/
theorem PairCouplings.mass_tests (c : PairCouplings S hs K L) (C : PureCarriers S) :
    (∀ i j, i < j → ∀ᵐ u ∂(volume : Measure Plane).prod ((S.μ i).prod (S.μ j)),
      scalarProb (hs i) (L i) (u.1,u.2.1) * scalarProb (hs j) (L j) (u.1,u.2.2) = FitLaw.eventMass K finitePart u.1) ∧
    ∀ i, ∀ᵐ u ∂(volume : Measure Plane).prod (S.μ i), scalarProb (hs i) (L i) u ∈ Icc 0 1 ∧
      scalarProb (hs i) (L i) u - FitLaw.eventMass K finitePart u.1 ≤ FitLaw.eventMass K (blindSet (C.carrier i)) u.1 := by
  let p i := scalarProb (hs i) (L i)
  let m := FitLaw.eventMass K finitePart
  let d i := FitLaw.eventMass K (blindSet (C.carrier i))
  have allTests (i j : Fin 4) (hij : i < j) : ∀ᵐ q, ∀ᵐ ab ∂(S.μ i).prod (S.μ j),
      (p i (q,ab.1) * p j (q,ab.2) = m q) ∧
      p i (q,ab.1) - m q ≤ d i q ∧ p j (q,ab.2) - m q ≤ d j q := by
    filter_upwards [ae_ae_of_ae_prod (c i j hij)] with q hq
    filter_upwards [hq,quasiMeasurePreserving_fst.ae (C.ae_blindSet i (K q)),
      quasiMeasurePreserving_snd.ae (C.ae_blindSet j (K q))] with ab hc hi hj
    exact hc.finite_tests (measurableSet_blindSet _) (measurableSet_blindSet _) (disjoint_blindSet (C.pairs_span i j hij.ne))
      (hi.mono fun _ hx => hx.mp) (hj.mono fun _ hx => hx.mp)
  have mm := FitLaw.measurable_eventMass K measurableSet_finitePart
  constructor
  · intro i j hij
    apply (ae_prod_iff_ae_ae (measurableSet_eq_fun
      (((measurable_scalarProb _ _).comp (measurable_fst.prodMk measurable_snd.fst)).mul
       ((measurable_scalarProb _ _).comp (measurable_fst.prodMk measurable_snd.snd))) (mm.comp measurable_fst))).mpr
    exact (allTests i j hij).mono fun _ h => h.mono fun _ hab => hab.1
  · intro i
    have unary := ae_unary_of_pair_tests (μ := S.μ) (P := fun i q a => p i (q,a) - m q ≤ d i q)
      (fun i j hij => (allTests i j hij).mono fun _ h => h.mono fun _ hab => hab.2) i
    apply (ae_prod_iff_ae_ae _).mpr
    · exact unary.mono fun _ h => h.mono fun _ ha => ⟨⟨measureReal_nonneg,measureReal_le_one⟩,ha⟩
    · exact ((measurable_scalarProb _ _) measurableSet_Icc).inter (measurableSet_le
        ((measurable_scalarProb _ _).sub (mm.comp measurable_fst))
        ((FitLaw.measurable_eventMass _ (measurableSet_blindSet _)).comp measurable_fst))
end

/-! ## Identifying the original coefficient law -/
section
variable {b : ℕ}

private def compactRead (z : Coeff b) (x : Fiber (Coeff b)) : Scalar := finite (linearRead z (unscale x))

private theorem measurable_compactRead (z : Coeff b) : Measurable (compactRead z) :=
  continuous_finite.measurable.comp ((linearRead z).continuous_of_finiteDimensional.measurable.comp measurable_unscale)

variable {z w : Coeff b} {k : Measure (Fiber (Coeff b))} {m n : Measure Scalar}

private theorem CoupledReadings.map_pair (c : CoupledReadings z w k m n) (fin : ∀ᵐ x ∂k, x ∈ finitePart) :
    k.map (fun x => (compactRead z x,compactRead w x)) = m.prod n := by
  obtain ⟨ξ,hk,hm,hr⟩ := c.exists_law
  rw [← hk] at fin
  rw [← hk,fst,Measure.map_map ((measurable_compactRead z).prodMk (measurable_compactRead w)) measurable_fst,← hm,snd]
  apply Measure.map_congr
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable fin,hr] with t ht ⟨hl,hr⟩
  exact Prod.ext (reads_of_mem_finitePart hl ht).symm (reads_of_mem_finitePart hr ht).symm

/-- Independence of the *decoded real dot evaluations* under the original
law. This uses the product scalar marginal, not a product assumption about
the coefficient and either scalar. -/
theorem CoupledReadings.indep_of_finite [IsProbabilityMeasure k] [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    (c : CoupledReadings z w k m n) (mass : k.real finitePart = 1) :
    IndepFun (dotProduct z ∘ unscale) (dotProduct w ∘ unscale) k := by
  have fin := (mem_ae_iff_prob_eq_one (μ := k) measurableSet_finitePart).mpr ((ENNReal.toReal_eq_one_iff _).mp mass)
  have h : IndepFun (fun u : Scalar × Scalar => unscale u.1) (fun u => unscale u.2)
      (k.map fun x => (compactRead z x,compactRead w x)) := by
    rw [c.map_pair fin]; exact indepFun_prod measurable_unscale measurable_unscale
  have H := (FitLaw.indepFun_map_iff_comp ((measurable_compactRead z).prodMk (measurable_compactRead w))
    (measurable_unscale.comp measurable_fst) (measurable_unscale.comp measurable_snd)).mp h
  change IndepFun (fun x => linearRead z (unscale x)) (fun x => linearRead w (unscale x)) k
  simpa only [Function.comp_def,compactRead,unscale_finite] using H

/-- Once the coefficient law is a finite Dirac, the two prescribed
`scalarAt` marginals are exactly its corresponding readings. -/
theorem CoupledReadings.scalars_of_dirac [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    (h : CoupledReadings z w k m n) {c : Coeff b} (hk : k = dirac (finite c)) :
    m = dirac (finite (dotProduct z c)) ∧ n = dirac (finite (dotProduct w c)) := by
  subst k
  have fin : ∀ᵐ x ∂dirac (finite c), x ∈ finitePart := by
    rw [ae_dirac_eq,Filter.eventually_pure]; exact height_finite_pos c
  have e := (h.map_pair fin).symm
  rw [Measure.map_dirac] at e
  constructor
  · calc m = (m.prod n).fst := fst_prod.symm
         _ = _ := by rw [e,fst,Measure.map_dirac]; simp [compactRead,linearRead]
  · calc n = (m.prod n).snd := snd_prod.symm
         _ = _ := by rw [e,snd,Measure.map_dirac]; simp [compactRead,linearRead]

variable {R : Type*} [MeasurableSpace R] {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)]
  {S : FitLaw.RowLaw R A b} [∀ i, SFinite (S.μ i)] [∀ i, NeZero (S.μ i)]
  {hs : ∀ i, Measurable (S.speed i)} {K : Kernel Plane (Fiber (Coeff b))} [IsMarkovKernel K]
  {L : ∀ i, Kernel (ℝ × A i) Jet} [∀ i, IsMarkovKernel (L i)]

/-- Majority fit and independence identify one measurable field for `K`.
No scalar independence hypothesis needs to be supplied by the caller. -/
theorem PairCouplings.exists_dirac_field (c : PairCouplings S hs K L) (C : PureCarriers S)
    (fit : 3/4 ≤ ∫ q in FitLaw.unitSquare, FitLaw.eventMass K finitePart q) :
    ∃ F : Plane → Coeff b, Measurable F ∧ ∀ᵐ q, K q = dirac (finite (F q)) := by
  obtain ⟨pairs,bounds⟩ := c.mass_tests C
  refine (S.identify_fit K measurableSet_finitePart (fun i => measurableSet_blindSet (C.carrier i))
    (fun i => blindSet_outside _) (ae_of_all _ fun _ i j hij => (disjoint_blindSet (C.pairs_span i j hij)).aedisjoint)
    continuous_finite.measurable measurable_unscale (fun _ hx => finite_unscale hx)
    (p := fun i q a => scalarProb (hs i) (L i) (q,a))
    (fun i => ae_of_all _ (scalarProb_line (hs i) (L i))) pairs bounds fit ?_).2
  intro i j hij
  filter_upwards [ae_ae_of_ae_prod (c i j hij)] with q hq
  exact fun mass => hq.mono fun _ hc _ => hc.indep_of_finite mass
end

/-! ## Recovering a finite affine jet on a typical offset line -/
section
open JetSample (Jet scalarAt)

private theorem coeff_eq_of_two_evals {s t : ℝ} (ne : s ≠ t) {c d : JetSample.Coeff}
    (hs : c 0 + s*c 1 = d 0 + s*d 1) (ht : c 0 + t*c 1 = d 0 + t*d 1) : c = d := by
  have eqn : (s-t)*(c 1-d 1) = 0 := by linear_combination hs - ht
  have h₁ := sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left (sub_ne_zero.mpr ne))
  have h₀ : c 0 = d 0 := by rw [h₁] at hs; exact add_right_cancel hs
  apply PiLp.ext; intro i; fin_cases i <;> assumption

/-- At two typical times both readings are finite and the affine coefficients
are determined. The almost-everywhere good-time lemma handles boundary jets. -/
theorem jet_dirac_of_ae_evals {ν : Measure Jet} [IsProbabilityMeasure ν] {h : ℝ → ℝ}
    (laws : ∀ᵐ t : ℝ, ν.map (JetSample.eval t) = dirac (finite (h t))) : ∃ c : JetSample.Coeff, ν = dirac (finite c) := by
  have read : ∀ᵐ t : ℝ, ∀ᵐ j : Jet ∂ν, finite (unscale j) = j ∧
      (unscale j : JetSample.Coeff) 0 + t * (unscale j : JetSample.Coeff) 1 = h t := by
    filter_upwards [laws,ae_good_line ν] with t ht good
    have ht' : ∀ᵐ j ∂ν, JetSample.eval t j = finite (h t) := by
      apply ae_of_ae_map (measurable_eval_at t).aemeasurable (p := fun y => y = finite (h t))
      simp [ht]
    filter_upwards [good,ht'] with j hg hj
    have eq := finite_unscale ((finite_eval_iff t j hg).mp (hj ▸ height_finite_pos (h t)))
    exact ⟨eq,isOpenEmbedding_finite.injective (by rw [← eval_finite,eq,hj])⟩
  obtain ⟨s,hs⟩ := read.exists
  obtain ⟨t,ht,ne⟩ := (read.and (volume.ae_ne s)).exists
  obtain ⟨j,⟨_,cs⟩,_,ct⟩ := (hs.and ht).exists
  refine ⟨unscale j,FitLaw.ae_point_iff.mp ?_⟩
  filter_upwards [hs,ht] with x ⟨hx,ds⟩ ⟨_,dt⟩
  exact hx.symm.trans (congrArg finite (coeff_eq_of_two_evals ne.symm (ds.trans cs.symm) (dt.trans ct.symm)))

variable {B : Type*} [MeasurableSpace B] {v : B → ℝ} (hv : Measurable v) (N : Kernel (ℝ × B) Jet)

/-- A total measurable representative. Its value as an expectation is used
*after* proving the offset fiber is Dirac, not as a moment condition. -/
def jetCenter (u : ℝ × B) : JetSample.Coeff := ∫ j, unscale j ∂N u

@[fun_prop] theorem measurable_jetCenter : Measurable (jetCenter N) :=
  measurable_unscale.stronglyMeasurable.integral_kernel.measurable

variable [IsMarkovKernel N]

/-- Equality of these two scalar measures is a measurable test, including
when the static mark and the plane point both vary. -/
theorem measurableSet_scalarAt_dirac {T : Type*} [MeasurableSpace T] {p : T → Plane × B} (mp : Measurable p)
    {f : T → ℝ} (mf : Measurable f) : MeasurableSet {x | scalarAt hv N (p x) = dirac (finite (f x))} := by
  simp only [← FitLaw.ae_point_iff]
  exact measurableSet_ae_test ((scalarAt hv N).comap p mp) (P := fun x y => y = finite (f x))
    (measurableSet_eq_fun measurable_snd (continuous_finite.measurable.comp (mf.comp measurable_fst)))

/-- Fix a typical code *before* passing to `(H,t)` coordinates. The two
coordinates of `jetCenter` work simultaneously at a.e. time on a.e. line. -/
theorem jetCenter_on_offsets (a : B) {r : Plane → ℝ} (mr : Measurable r)
    (laws : ∀ᵐ q, scalarAt hv N (q,a) = dirac (finite (r q))) : ∀ᵐ H : ℝ,
    ∀ᵐ t : ℝ,
      r (t,H+v a*t) = jetCenter N (H,a) 0 + t*jetCenter N (H,a) 1 := by
  have lines := (Ridge.ae_iff_ae_lines (v a) (measurableSet_scalarAt_dirac hv N measurable_prodMk_right mr)).mp laws
  filter_upwards [lines] with H hH
  have times : ∀ᵐ t : ℝ, (N (H,a)).map (JetSample.eval t) = dirac (finite (r (t,H+v a*t))) := by
    simpa only [JetSample.scalarAt_apply,JetSample.siteOffset_on_line] using hH
  obtain ⟨c,hc⟩ := jet_dirac_of_ae_evals times
  rw [show jetCenter N (H,a) = c by simp [jetCenter,hc]]
  filter_upwards [times] with t ht
  rw [hc,Measure.map_dirac,JetSample.eval_finite,dirac_eq_dirac_iff] at ht
  exact isOpenEmbedding_finite.injective ht.symm
end

/-! ## From a Dirac coefficient field to its typical-code ridge identities -/
section
variable {R : Type*} [MeasurableSpace R] {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)] {b : ℕ}
  {S : FitLaw.RowLaw R A b} [∀ i, SFinite (S.μ i)] [∀ i, NeZero (S.μ i)]
  {hs : ∀ i, Measurable (S.speed i)} {K : Kernel Plane (Fiber (Coeff b))}
  {L : ∀ i, Kernel (ℝ × A i) JetSample.Jet} [∀ i, IsMarkovKernel (L i)]
  {F : Plane → Coeff b}

/-- In mark-first order, the *given* scalar kernel is the prescribed Dirac
for a.e. plane point. We forget a partner under its original product law,
not by testing an arbitrary pair on a designated row. -/
theorem PairCouplings.ae_scalar_dirac (c : PairCouplings S hs K L) (mF : Measurable F)
    (field : ∀ᵐ q, K q = dirac (finite (F q))) : ∀ i, ∀ᵐ a ∂S.μ i, ∀ᵐ q,
    JetSample.scalarAt (hs i) (L i) (q,a) = dirac (finite (S.read i a (F q))) := by
  let P i (q : Plane) (a : A i) := JetSample.scalarAt (hs i) (L i) (q,a) = dirac (finite (S.read i a (F q)))
  have unary := ae_unary_of_pair_tests (μ := S.μ) (P := P) (by
    intro i j hij
    filter_upwards [field,ae_ae_of_ae_prod (c i j hij)] with q hF hq
    exact hq.mono fun ab h => h.scalars_of_dirac hF)
  intro i
  apply (ae_ae_comm (p := fun q a => P i q a) ?_).mp (unary i)
  apply measurableSet_scalarAt_dirac (hs i) (L i) measurable_id
  exact (continuous_fst.dotProduct continuous_snd).measurable.comp
    (((S.mFeature i).comp measurable_snd).prodMk (mF.comp measurable_fst))

/-- Measurable slope and intercept representatives for the original `F`.
No claim is made about restricting a plane-a.e. identity to a specified line. -/
theorem PairCouplings.ridge_of_dirac (c : PairCouplings S hs K L) (mF : Measurable F)
    (field : ∀ᵐ q, K q = dirac (finite (F q))) : ∀ i, ∀ᵐ a ∂S.μ i, Gauge.HasRidge F (S.speed i a) (S.feature i a) := by
  intro i
  filter_upwards [c.ae_scalar_dirac mF field i] with a ha
  have m (j : Fin 2) : Measurable (fun H : ℝ => jetCenter (L i) (H,a) j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp ((measurable_jetCenter _).comp measurable_prodMk_right)
  exact Gauge.hasRidge_of_linewise mF (m 0).aemeasurable (m 1).aemeasurable
    (jetCenter_on_offsets (hs i) (L i) a ((linearRead (S.feature i a)).continuous_of_finiteDimensional.measurable.comp mF) ha)
end

/-! ## Polynomial-field identification from pair couplings -/
open Gauge
variable {R : Type*} [MeasurableSpace R] {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)] {b : ℕ}
  {S : FitLaw.RowLaw R A b}

/-- In a drawing each role law has positive mass by `StaticMarks.nonzero_rho`. -/
theorem PairCouplings.exists_qpoly [∀ i, SFinite (S.μ i)] [∀ i, NeZero (S.μ i)] {hs : ∀ i, Measurable (S.speed i)}
    {K : Kernel Plane (Fiber (Coeff b))} [IsMarkovKernel K]
    {L : ∀ i, Kernel (ℝ × A i) JetSample.Jet} [∀ i, IsMarkovKernel (L i)]
    (c : PairCouplings S hs K L) (C : PureCarriers S)
    (fit : 3/4 ≤ ∫ q in FitLaw.unitSquare, FitLaw.eventMass K JetSample.finitePart q) :
    ∃ P ∈ QPoly.symbolSpace (codeSupport S), ∀ᵐ q, K q = dirac (finite (P.eval q)) := by
  obtain ⟨F,mF,field⟩ := c.exists_dirac_field C fit
  obtain ⟨P,symbol,rep⟩ := exists_qpoly_on_support S hs (c.ridge_of_dirac mF field)
  exact ⟨P,symbol,field.mp (rep.mono fun _ h e => h ▸ e)⟩
end E101.Model
