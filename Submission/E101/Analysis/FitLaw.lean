/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Submission.E101.Analysis.Ridge

@[expose] public noncomputable section

/-! # Freezing pair experiments and transferring their null sets

The pair law of a designated tuple need only be absolutely continuous with
respect to the unmarked product. Neither the four designated marks nor the
four readings under a coefficient law are assumed jointly independent.
-/

namespace E101.FitLaw
open MeasureTheory Measure ProbabilityTheory Set Filter
open scoped ENNReal Topology Pointwise
section
/-- Fubini in the order needed to freeze marks *before* varying the macro root.
Joint-a.e. input even permits a predicate not known separately to be measurable. -/
theorem freeze_right {Q A : Type*} [MeasurableSpace Q] [MeasurableSpace A]
    {ρ : Measure Q} {μ : Measure A} [SFinite ρ] [SFinite μ] {P : Q → A → Prop}
    (h : ∀ᵐ u ∂ρ.prod μ, P u.1 u.2) : ∀ᵐ a ∂μ, ∀ᵐ q ∂ρ, P q a :=
  ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae h)

variable {I : Type*} [LinearOrder I] [Countable I] {A : I → Type*} [∀ i, MeasurableSpace (A i)]

/-- Pull back the null sets of **all** distinct-port pairs to a true row law.
The transferred statement can itself be an a.e. statement about a third space. -/
theorem ae_pairs_of_domination {R : Type*} [MeasurableSpace R] {σ : Measure R}
    {code : ∀ i, R → A i} (hc : ∀ i, Measurable (code i)) {μ : ∀ i, Measure (A i)}
    (dom : ∀ i j, i < j → σ.map (fun r ↦ (code i r,code j r)) ≪ (μ i).prod (μ j))
    {P : ∀ i j, A i × A j → Prop} (good : ∀ i j, i < j → ∀ᵐ ab ∂(μ i).prod (μ j), P i j ab) :
    ∀ᵐ r ∂σ, ∀ i j, i < j → P i j (code i r,code j r) := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun hij ↦ ?_
  exact ae_of_ae_map ((hc i).prodMk (hc j)).aemeasurable ((dom i j hij).ae_le (good i j hij))

end

/-! ## Measurable tests on coefficient kernels -/
section
open MeasurableSpace
variable {T E B C : Type*} [MeasurableSpace T] [MeasurableSpace E] [MeasurableSpace B] [MeasurableSpace C]

/-- Map a kernel by a jointly measurable reading which depends on the parameter. -/
def readKernel (K : Kernel T E) [IsSFiniteKernel K] (f : T × E → B) (hf : Measurable f) : Kernel T B where
  toFun x := (K x).map (fun c ↦ f (x,c))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s ms
    convert! Kernel.measurable_kernel_prodMk_left (κ := K) (hf ms) using 1
    funext x; exact Measure.map_apply (hf.comp measurable_prodMk_left) ms

instance (K : Kernel T E) [IsMarkovKernel K] (f : T × E → B) (hf : Measurable f) : IsMarkovKernel (readKernel K f hf) where
  isProbabilityMeasure _ := (MeasureTheory.Measure.isProbabilityMeasure_map_iff (hf.comp measurable_prodMk_left).aemeasurable).mpr inferInstance
end

/-! ## Three independent transverse readings of a finite planar vector -/
section
/-- Constancy under one probability law, with no integrability implicit. -/
def AEConstant {Ω E : Type*} [MeasurableSpace Ω] (X : Ω → E) (μ : Measure Ω) : Prop :=
  ∃ e, ∀ᵐ ω ∂μ, X ω = e

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem charFun_linear {X Y : Ω → ℝ} (mx : AEMeasurable X μ) (my : AEMeasurable Y μ)
    (ind : IndepFun X Y μ) (a b : ℝ) :
    charFun (μ.map fun ω ↦ a * X ω + b * Y ω) 1 = charFun (μ.map X) a * charFun (μ.map Y) b := by
  have h : IndepFun (fun ω ↦ a * X ω) (fun ω ↦ b * Y ω) μ :=
    ind.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  simpa only [Pi.mul_apply,charFun_map_mul_comp mx,charFun_map_mul_comp my,mul_one] using
    congrFun (h.charFun_map_fun_add_eq_mul (mx.const_mul _) (my.const_mul _)) 1

private theorem mul_char_global {φ : ℝ → ℂ} (h0 : φ 0 = 1)
    (near : ∀ᶠ l in 𝓝 0, ∀ k, φ (k+l) = φ k * φ l) (k l : ℝ) : φ (k+l) = φ k * φ l := by
  obtain ⟨n, hn, hstep⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat l).eventually near)).exists
  let d := l / n
  have steps (m : ℕ) (r : ℝ) : φ (r + m*d) = φ r * (φ d)^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,hstep,ih,pow_succ,mul_assoc]
  have he : (n:ℝ)*d = l := by dsimp [d]; field_simp [(Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0)]
  have powEq : φ l = (φ d)^n := by simpa [he,h0] using steps n 0
  simpa only [he,← powEq] using steps n k

/-- A probability whose characteristic function is multiplicative in additive
frequencies is concentrated on one point. -/
theorem aeConstant_id_of_charFun_mul (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hmul : ∀ k l, charFun ν (k+l) = charFun ν k * charFun ν l) : AEConstant id ν := by
  let D (p : ℝ × ℝ) := p.1 + (-1) * p.2
  have hi : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (fun p ↦ (-1) * p.2) (ν.prod ν) :=
    indepFun_prod measurable_id (measurable_const.mul measurable_id)
  have law : (ν.prod ν).map D = dirac 0 := by
    apply Measure.ext_of_charFun; funext t
    have h := congrFun (hi.charFun_map_fun_add_eq_mul (by fun_prop) (by fun_prop)) t
    change charFun ((ν.prod ν).map D) t = charFun ((ν.prod ν).map Prod.fst) t *
      charFun ((ν.prod ν).map (fun p ↦ (-1) * p.2)) t at h
    rw [charFun_map_mul_comp (f := Prod.snd) measurable_snd.aemeasurable, measurePreserving_fst.map_eq,
      measurePreserving_snd.map_eq,neg_one_mul] at h
    rw [h,← hmul]; simp
  have hz : ∀ᵐ z ∂(ν.prod ν).map D, z = 0 := by rw [law]; simp
  have hzero := ae_of_ae_map (show AEMeasurable D (ν.prod ν) by dsimp [D]; fun_prop) hz
  obtain ⟨x,hx⟩ := (ae_ae_of_ae_prod hzero).exists
  refine ⟨x, ?_⟩
  filter_upwards [hx] with y hy
  change x + (-1)*y = 0 at hy; change y = x; linarith

/-- One-sided cancellation. Independence of `X` both from `Y` and from
`X+Y` already makes `X` deterministic (but need not make `Y` so). -/
theorem aeConstant_of_indep_add {X Y : Ω → ℝ} (mx : AEMeasurable X μ) (my : AEMeasurable Y μ)
    (hxy : IndepFun X Y μ) (hxs : IndepFun X (fun ω ↦ X ω + Y ω) μ) : AEConstant X μ := by
  have := (MeasureTheory.Measure.isProbabilityMeasure_map_iff mx).mpr inferInstance
  have := (MeasureTheory.Measure.isProbabilityMeasure_map_iff my).mpr inferInstance
  let φ := charFun (μ.map X)
  let ψ := charFun (μ.map Y)
  have near : ∀ᶠ l in 𝓝 0, ψ l ≠ 0 := continuous_charFun.continuousAt.eventually_ne (by simp)
  have H (k l : ℝ) : φ (k+l) * ψ l = φ k * (φ l * ψ l) := by
    have eqn : (fun ω ↦ (k+l)*X ω + l*Y ω) = (fun ω ↦ k*X ω + l*(X ω + Y ω)) := by funext ω; ring
    rw [← charFun_linear mx my hxy (k+l) l, eqn, charFun_linear (Y := fun ω ↦ X ω + Y ω) mx (mx.add my) hxs,
      congrFun (hxy.charFun_map_fun_add_eq_mul mx my) l]
    rfl
  have mult : ∀ k l, φ (k+l) = φ k * φ l := by
    apply mul_char_global (by simp [φ])
    filter_upwards [near] with l hl k
    exact mul_right_cancel₀ hl ((H k l).trans (mul_assoc ..).symm)
  obtain ⟨a,ha⟩ := aeConstant_id_of_charFun_mul (μ.map X) mult
  exact ⟨a,ae_of_ae_map mx ha⟩

/-- **Scalar projection lemma.** `U,V` independent; a non-axis reading is
independent of *each*, not necessarily of their joint sigma-algebra. -/
theorem aeConstant_of_three_independent {U V : Ω → ℝ} {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (mU : AEMeasurable U μ) (mV : AEMeasurable V μ) (hUV : IndepFun U V μ)
    (hU : IndepFun U (fun ω ↦ s*U ω + t*V ω) μ) (hV : IndepFun V (fun ω ↦ s*U ω + t*V ω) μ) :
    AEConstant U μ ∧ AEConstant V μ := by
  let X := fun ω ↦ s*U ω
  let Y := fun ω ↦ t*V ω
  have mX : AEMeasurable X μ := mU.const_mul _
  have mY : AEMeasurable Y μ := mV.const_mul _
  have H : IndepFun X Y μ := hUV.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have H₁ : IndepFun X (fun ω ↦ X ω + Y ω) μ := hU.comp (measurable_const.mul measurable_id) measurable_id
  have H₂ : IndepFun Y (fun ω ↦ X ω + Y ω) μ := hV.comp (measurable_const.mul measurable_id) measurable_id
  obtain ⟨a,ha⟩ := aeConstant_of_indep_add mX mY H H₁
  obtain ⟨b,hb⟩ := aeConstant_of_indep_add mY mX H.symm (by simpa only [add_comm] using H₂)
  exact ⟨⟨a/s, ha.mono fun ω h ↦ (eq_div_iff hs).mpr ((mul_comm ..).trans h)⟩,
    ⟨b/t, hb.mono fun ω h ↦ (eq_div_iff ht).mpr ((mul_comm ..).trans h)⟩⟩

/-- True-row normal affinity: the four readings of the same coefficient
are `Y-vᵢX`. After fixing the row only the coefficient is random. -/
theorem aeConstant_of_row {Z : Fin 4 → Ω → ℝ} {v : Fin 4 → ℝ} (hv : Function.Injective v)
    (mZ : ∀ i, AEMeasurable (Z i) μ) {X Y : Ω → ℝ}
    (aff : ∀ i, ∀ᵐ ω ∂μ, Z i ω = Y ω - v i * X ω)
    (ind : ∀ i j, i < j → IndepFun (Z i) (Z j) μ) : ∀ i, AEConstant (Z i) μ := by
  let s i := (v 1-v i)/(v 1-v 0)
  let t i := (v i-v 0)/(v 1-v 0)
  have ne10 : v 1-v 0 ≠ 0 := sub_ne_zero.mpr (hv.ne (by decide))
  have rel (i : Fin 4) : ∀ᵐ ω ∂μ, Z i ω = s i * Z 0 ω + t i * Z 1 ω := by
    filter_upwards [aff i,aff 0,aff 1] with ω hi h₀ h₁
    rw [hi,h₀,h₁]; dsimp [s,t]; field_simp [ne10]; ring
  obtain ⟨⟨a,ha⟩,b,hb⟩ := aeConstant_of_three_independent (s := s 2) (t := t 2)
    (div_ne_zero (sub_ne_zero.mpr (hv.ne (by decide))) ne10)
    (div_ne_zero (sub_ne_zero.mpr (hv.ne (by decide))) ne10)
    (mZ 0) (mZ 1) (ind 0 1 (by decide))
    ((ind 0 2 (by decide)).congr .rfl (rel 2)) ((ind 1 2 (by decide)).congr .rfl (rel 2))
  intro i; exact ⟨s i*a+t i*b, by filter_upwards [rel i,ha,hb] with ω hi h₀ h₁; rwa [h₀,h₁] at hi⟩
end

/-! ## Typical spanning rows and promotion of scalar determinism -/
/-- No proper carrier contains the features of almost every mark in every role. -/
def EssentiallySpans {I V : Type*} {A : I → Type*} [∀ i, MeasurableSpace (A i)]
    [AddCommGroup V] [Module ℝ V] (μ : ∀ i, Measure (A i)) (z : ∀ i, A i → V) : Prop :=
  ∀ S : Submodule ℝ V, (∀ i, ∀ᵐ a ∂μ i, z i a ∈ S) → S = ⊤

/-- A probability law is a point mass exactly when its sample is constant. -/
theorem ae_point_iff {C : Type*} [MeasurableSpace C] [MeasurableSingletonClass C] {ν : Measure C}
    [IsProbabilityMeasure ν] {c : C} : (∀ᵐ x ∂ν, x = c) ↔ ν = dirac c := by
  constructor
  · intro h
    simpa only [Measure.map_id,Measure.map_const,measure_univ,one_smul] using
      (Measure.map_congr (show id =ᵐ[ν] fun _ => c from h))
  · rintro rfl; simp

/-- Once fibers are known Dirac, evaluating the integral of the identity
recovers a single measurable center. This does not assume a first moment:
the total Bochner integral is used only *after* proving concentration. -/
theorem measurable_dirac_center {T C : Type*} [MeasurableSpace T] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [CompleteSpace C] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C] (K : Kernel T C)
    {ρ : Measure T} (point : ∀ᵐ q ∂ρ, ∃ c, K q = dirac c) :
    ∃ F : T → C, Measurable F ∧ ∀ᵐ q ∂ρ, K q = dirac (F q) := by
  refine ⟨fun q ↦ ∫ c, c ∂K q, stronglyMeasurable_id.integral_kernel.measurable,?_⟩
  filter_upwards [point] with q ⟨c,hc⟩; simp [hc]

/-! ## From typical unmarked pair laws to a Dirac coefficient kernel -/
section
abbrev Coeff (b : ℕ) := Fin b → ℝ

/-- Static input after compression to the joint essential span. The four mark
spaces can differ; `R` can carry extra row variables. The direction of each
absolute-continuity hypothesis matters. -/
structure RowLaw (R : Type*) (A : Fin 4 → Type*) [MeasurableSpace R] [∀ i, MeasurableSpace (A i)] (b : ℕ) where
  σ : Measure R
  μ : ∀ i, Measure (A i)
  code : ∀ i, R → A i
  speed : ∀ i, A i → ℝ
  feature : ∀ i, A i → Coeff b
  mCode : ∀ i, Measurable (code i)
  mFeature : ∀ i, Measurable (feature i)
  pair_ac : ∀ i j, i < j → σ.map (fun r ↦ (code i r, code j r)) ≪ (μ i).prod (μ j)
  single_ac : ∀ i, μ i ≪ σ.map (code i)
  spans : EssentiallySpans μ feature
  transverse : ∀ i j, i < j → ∀ᵐ ab ∂(μ i).prod (μ j), speed i ab.1 ≠ speed j ab.2
  affine : ∀ᵐ r ∂σ, ∃ X Y : Coeff b, ∀ i, feature i (code i r) = Y - speed i (code i r) • X

variable {R Q : Type*} {A : Fin 4 → Type*} {b : ℕ} [MeasurableSpace R] [MeasurableSpace Q]
  [∀ i, MeasurableSpace (A i)]

/-- The random scalar for a **fixed** mark and random coefficient `c`. -/
def RowLaw.read (S : RowLaw R A b) (i : Fin 4) (a : A i) (c : Coeff b) : ℝ := dotProduct (S.feature i a) c

/-- Independence test only under the unmarked pair product, in the
conditional order of the sampler (`q` first). A guard permits cancellation of
a strictly positive transverse Jacobian. -/
def RowLaw.PairIndep (S : RowLaw R A b) (K : Kernel Q (Coeff b)) (ρ : Measure Q) : Prop :=
  ∀ i j, i < j → ∀ᵐ q ∂ρ, ∀ᵐ ab ∂(S.μ i).prod (S.μ j), S.speed i ab.1 ≠ S.speed j ab.2 →
    IndepFun (S.read i ab.1) (S.read j ab.2) (K q)

/-- Domination for pairs supplies the reverse transfer of single mark tests.
Every role has a partner among the other three. -/
theorem RowLaw.ae_singles (S : RowLaw R A b) [∀ i, SFinite (S.μ i)] {G : ∀ i, A i → Prop}
    (good : ∀ i, ∀ᵐ a ∂S.μ i, G i a) : ∀ᵐ r ∂S.σ, ∀ i, G i (S.code i r) := by
  have hp := ae_pairs_of_domination S.mCode S.pair_ac (P := fun i j ab => G i ab.1 ∧ G j ab.2)
    fun i j _ => (quasiMeasurePreserving_fst.ae (good i)).and (quasiMeasurePreserving_snd.ae (good j))
  filter_upwards [hp] with r hr i
  by_cases e : i = 0
  · subst i; exact (hr 0 1 (by decide)).1
  · exact (hr 0 i (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm e))).2

/-- To test an entire submodule it suffices to test the four features of
a typical affine row. -/
theorem RowLaw.full_of_rows (S : RowLaw R A b) (V : Submodule ℝ (Coeff b))
    {P : R → Prop} (good : ∀ᵐ r ∂S.σ, P r)
    (row : ∀ (r : R) (X Y : Coeff b), Function.Injective (fun i => S.speed i (S.code i r)) →
      (∀ i, S.feature i (S.code i r) = Y - S.speed i (S.code i r) • X) →
      P r → ∀ i, S.feature i (S.code i r) ∈ V) : V = ⊤ := by
  apply S.spans
  intro i; apply (S.single_ac i).ae_le
  apply (ae_map_iff (S.mCode i).aemeasurable (V.closed_of_finiteDimensional.measurableSet.preimage (S.mFeature i))).mpr
  have transRows := ae_pairs_of_domination S.mCode S.pair_ac (P := fun i j ab => S.speed i ab.1 ≠ S.speed j ab.2) S.transverse
  filter_upwards [transRows,S.affine,good] with r hs ⟨X,Y,aff⟩ hr
  refine row r X Y ?_ aff hr i
  intro j k e
  exact le_antisymm (le_of_not_gt fun h => hs k j h e.symm) (le_of_not_gt fun h => hs j k h e)

/-- Fix the site first. A constant reading in every coordinate determines the law. -/
theorem RowLaw.ae_dirac (S : RowLaw R A b) {K : Kernel Q (Coeff b)}
    [IsMarkovKernel K] {ρ : Measure Q} (h : S.PairIndep K ρ) :
    ∃ F : Q → Coeff b, Measurable F ∧ ∀ᵐ q ∂ρ, K q = dirac (F q) := by
  apply measurable_dirac_center
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (h i j)] with q hq
  let V : Submodule ℝ (Coeff b) := {
    carrier := {z | AEConstant (dotProduct z) (K q)}
    zero_mem' := ⟨0,by simp⟩
    add_mem' := by
      rintro z w ⟨x,hx⟩ ⟨y,hy⟩
      exact ⟨x+y,(hx.and hy).mono fun c hc => by rw [add_dotProduct,hc.1,hc.2]⟩
    smul_mem' := by
      rintro a z ⟨x,hx⟩
      exact ⟨a*x,hx.mono fun c hc => by rw [smul_dotProduct,smul_eq_mul,hc]⟩ }
  have pairs := ae_pairs_of_domination S.mCode S.pair_ac
    (P := fun i j ab => IndepFun (S.read i ab.1) (S.read j ab.2) (K q))
    fun i j hij => ((hq i j hij).and (S.transverse i j hij)).mono fun _ h => h.1 h.2
  have top := S.full_of_rows V pairs (by
      intro r X Y inj aff ind
      refine aeConstant_of_row (Z := fun i => S.read i (S.code i r)) (v := fun i => S.speed i (S.code i r))
        inj ?_ (X := dotProduct X) (Y := dotProduct Y) ?_ ind
      · intro i; apply Measurable.aemeasurable; unfold RowLaw.read dotProduct; fun_prop
      · intro i; apply ae_of_all; intro c; simp only [RowLaw.read,aff i,sub_dotProduct,smul_dotProduct,smul_eq_mul])
  have coord (j : Fin b) : AEConstant (fun c : Coeff b => c j) (K q) := by
    have mem : AEConstant (dotProduct (Pi.single j (1:ℝ))) (K q) := (show Pi.single j (1:ℝ) ∈ V by rw [top]; trivial)
    simpa only [AEConstant,single_dotProduct,one_mul] using mem
  choose c hc using coord
  exact ⟨c,ae_point_iff.mp ((ae_all_iff.mpr hc).mono fun _ h => funext h)⟩
end

/-! ## A whole-plane zero-one law for three transverse strips -/
section
open E101.Ridge (normal normalChart aeShift)

abbrev Plane := E101.Ridge.Plane

/-- Periods of a set modulo Lebesgue-null sets. The exceptional set can
change with the period. -/
def aePeriods (B : Set ℝ) : AddSubgroup ℝ where
  carrier := {d | ∀ᵐ y, y + d ∈ B ↔ y ∈ B}
  zero_mem' := by simp
  add_mem' := by
    intro d e hd he
    change ∀ᵐ y, y + d ∈ B ↔ y ∈ B at hd
    change ∀ᵐ y, y + e ∈ B ↔ y ∈ B at he
    change ∀ᵐ y, y + (d+e) ∈ B ↔ y ∈ B
    filter_upwards [aeShift he d, hd] with y h₁ h₂
    simpa only [← add_assoc] using h₁.trans h₂
  neg_mem' := by
    intro d hd
    change ∀ᵐ y, y + d ∈ B ↔ y ∈ B at hd
    change ∀ᵐ y, y + -d ∈ B ↔ y ∈ B
    filter_upwards [aeShift hd (-d)] with y hy
    simpa only [neg_add_cancel_right] using hy.symm

/-- A measurable non-null set preserved mod null by every translation is conull. -/
theorem conull_of_all_aePeriods {B : Set ℝ} (mB : MeasurableSet B) (pos : volume B ≠ 0)
    (per : ∀ d, d ∈ aePeriods B) : ∀ᵐ y, y ∈ B := by
  have H : ∀ᵐ d : ℝ, ∀ᵐ y : ℝ, y+d ∈ B ↔ y ∈ B := ae_of_all _ per
  have hm : MeasurableSet {p : Plane | p.2+p.1 ∈ B ↔ p.2 ∈ B} :=
    (mB.preimage (by fun_prop)).iff (mB.preimage measurable_snd)
  obtain ⟨y, hy, h⟩ := ((frequently_ae_mem_iff.mpr pos).and_eventually ((ae_ae_comm hm).mp H)).exists
  filter_upwards [aeShift h (-y)] with z hz
  simpa only [add_neg_cancel_comm_assoc] using hz.mpr hy

/-- Coordinate form: the strips have offset coordinates `x`, `y`, `x+y`.
This is a statement about the *entire* additive group, not a rectangle. -/
theorem conull_of_pair_strips_add {E : Set Plane} {A B C : Set ℝ}
    (mA : MeasurableSet A) (mB : MeasurableSet B) (pos : volume E ≠ 0)
    (ab : ∀ᵐ p, p ∈ E ↔ p.1 ∈ A ∧ p.2 ∈ B)
    (ac : ∀ᵐ p, p ∈ E ↔ p.1 ∈ A ∧ p.1 + p.2 ∈ C)
    (bc : ∀ᵐ p, p ∈ E ↔ p.2 ∈ B ∧ p.1 + p.2 ∈ C) : ∀ᵐ p, p ∈ E := by
  have posA : ∃ᵐ x, x ∈ A := by
    intro h
    apply pos; apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ab, quasiMeasurePreserving_fst.ae h] with p hp hn using fun he ↦ hn (hp.mp he).1
  have posB : ∃ᵐ y, y ∈ B := by
    intro h
    apply pos; apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ab, quasiMeasurePreserving_snd.ae h] with p hp hn using fun he ↦ hn (hp.mp he).2
  let good (x : ℝ) := ∀ᵐ y, y ∈ B ↔ x+y ∈ C
  have slices : ∀ᵐ x : ℝ, x ∈ A → good x := by
    filter_upwards [ae_ae_of_ae_prod (ab.and ac)] with x hx ha
    filter_upwards [hx] with y ⟨h₁,h₂⟩
    simpa only [ha, true_and] using h₁.symm.trans h₂
  obtain ⟨N, hN, mN, zN⟩ := exists_measurable_superset_of_null (ae_iff.mp slices)
  let D := A \ N
  have hD {x} (hx : x ∈ D) : good x := by grind
  have posD : volume D ≠ 0 := frequently_ae_mem_iff.mp
    (posA.and_eventually (measure_eq_zero_iff_ae_notMem.mp zN))
  have hsub : D - D ⊆ aePeriods B := by
    intro d hd
    obtain ⟨x,hx,z,hz,rfl⟩ := Set.mem_sub.mp hd
    filter_upwards [hD hx, aeShift (hD hz) (x-z)] with y h₁ h₂
    rw [show z+(y+(x-z)) = x+y by ring] at h₂
    exact h₂.trans h₁.symm
  have op := (aePeriods B).isOpen_of_mem_nhds
    (mem_of_superset (sub_mem_nhds_zero_of_addHaar_pos volume D (mA.diff mN) (pos_iff_ne_zero.mpr posD)) hsub)
  have full := IsClopen.eq_univ ⟨(aePeriods B).isClosed_of_isOpen op, op⟩ ⟨0, (aePeriods B).zero_mem⟩
  have allB := conull_of_all_aePeriods mB (frequently_ae_mem_iff.mp posB)
    (fun d ↦ show d ∈ (aePeriods B : Set ℝ) by rw [full]; trivial)
  obtain ⟨x,hx⟩ := (frequently_ae_mem_iff.mpr posD).exists
  have allC : ∀ᵐ z, z ∈ C := by
    have hc : ∀ᵐ y, x+y ∈ C := by filter_upwards [allB,hD hx] with y hy hh using hh.mp hy
    simpa only [add_neg_cancel_comm_assoc] using aeShift hc (-x)
  have sumQMP : QuasiMeasurePreserving (fun p : Plane ↦ p.1+p.2) volume volume := by fun_prop
  filter_upwards [bc, quasiMeasurePreserving_snd.ae allB, sumQMP.ae allC] with p hp hb hc using hp.mpr ⟨hb,hc⟩

private theorem linearQMP (T : Plane ≃ₗ[ℝ] Plane) : QuasiMeasurePreserving T volume volume :=
  by
    have : (volume : Measure Plane).IsAddHaarMeasure := by
      change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
      infer_instance
    exact Measure.LinearMap.quasiMeasurePreserving volume T.toLinearMap T.isUnit_det'.ne_zero

/-- **Transverse strip rigidity.** For distinct speeds, a set of positive area
which agrees a.e. with *each* two-strip intersection is conull in the plane. -/
theorem conull_of_pair_strips {v w k : ℝ} (hwv : w ≠ v) (hkw : k ≠ w) (hkv : k ≠ v)
    {E : Set Plane} {A B C : Set ℝ} (mA : MeasurableSet A) (mB : MeasurableSet B)
    (pos : volume E ≠ 0)
    (ab : ∀ᵐ q, q ∈ E ↔ normal v q ∈ A ∧ normal w q ∈ B)
    (ac : ∀ᵐ q, q ∈ E ↔ normal v q ∈ A ∧ normal k q ∈ C)
    (bc : ∀ᵐ q, q ∈ E ↔ normal w q ∈ B ∧ normal k q ∈ C) : ∀ᵐ q, q ∈ E := by
  let u := (w-k)/(w-v)
  let s := (k-v)/(w-v)
  let U := LinearEquiv.smulOfNeZero ℝ ℝ u (div_ne_zero (sub_ne_zero.mpr hkw.symm) (sub_ne_zero.mpr hwv))
  let S := LinearEquiv.smulOfNeZero ℝ ℝ s (div_ne_zero (sub_ne_zero.mpr hkv) (sub_ne_zero.mpr hwv))
  let T := (normalChart v w hwv).trans (U.prodCongr S)
  have xeq (p : Plane) : U.symm p.1 = normal v (T.symm p) := by
    apply U.injective; rw [U.apply_symm_apply]; exact (congrArg Prod.fst (T.apply_symm_apply p)).symm
  have yeq (p : Plane) : S.symm p.2 = normal w (T.symm p) := by
    apply S.injective; rw [S.apply_symm_apply]; exact (congrArg Prod.snd (T.apply_symm_apply p)).symm
  have sumEq (q : Plane) : (T q).1 + (T q).2 = normal k q := by
    change u * normal v q + s * normal w q = normal k q
    dsimp [u,s,normal]; field_simp [sub_ne_zero.mpr hwv]; ring
  have zeq (p : Plane) : p.1 + p.2 = normal k (T.symm p) := by simpa using sumEq (T.symm p)
  have pos' : volume (T.symm ⁻¹' E) ≠ 0 := by
    intro h; apply pos; apply measure_eq_zero_iff_ae_notMem.mpr
    simpa using (linearQMP T).ae (measure_eq_zero_iff_ae_notMem.mp h)
  have h := conull_of_pair_strips_add (A := U.symm ⁻¹' A) (B := S.symm ⁻¹' B) (C := C)
    (mA.preimage U.symm.toLinearMap.continuous_of_finiteDimensional.measurable)
    (mB.preimage S.symm.toLinearMap.continuous_of_finiteDimensional.measurable) pos'
    (by simpa only [mem_preimage,xeq,yeq] using (linearQMP T.symm).ae ab)
    (by simpa only [mem_preimage,xeq,zeq] using (linearQMP T.symm).ae ac)
    (by simpa only [mem_preimage,yeq,zeq] using (linearQMP T.symm).ae bc)
  simpa using (linearQMP T).ae h
end

/-! ## Identifying the finite mass of the limiting fit law -/
section
open E101.Ridge (normal)

/-- Probabilities of the finite and blind events can both be read this way. -/
def eventMass {Q X : Type*} [MeasurableSpace Q] [MeasurableSpace X] (K : Kernel Q X)
    (D : Set X) (q : Q) : ℝ := (K q).real D

@[fun_prop] theorem measurable_eventMass {Q X : Type*} [MeasurableSpace Q] [MeasurableSpace X]
    (K : Kernel Q X) {D : Set X} (h : MeasurableSet D) : Measurable (eventMass K D) :=
  (K.measurable_coe h).ennreal_toReal

/-- The blind masses are charged to the **boundary**, not just to the
whole probability space. Pairwise a.e. disjointness suffices. -/
theorem blind_budget {X I : Type*} [MeasurableSpace X] [Fintype I] (ν : Measure X) [IsProbabilityMeasure ν]
    {F : Set X} (mF : MeasurableSet F) {D : I → Set X} (mD : ∀ i, MeasurableSet (D i))
    (disj : Pairwise fun i j ↦ AEDisjoint ν (D i) (D j)) (outside : ∀ i, D i ⊆ Fᶜ) :
    ∑ i, ν.real (D i) ≤ 1 - ν.real F := by
  have eqn := measureReal_biUnion_finset₀ (s := Finset.univ) (f := D)
    (μ := ν) (fun i _ j _ hij ↦ disj hij) (fun i _ ↦ (mD i).nullMeasurableSet)
  simp only [Finset.mem_univ, iUnion_true] at eqn
  rw [← eqn, ← probReal_compl_eq_one_sub mF]
  exact measureReal_mono (iUnion_subset outside)

/-- One disjoint pairing suffices. If the finite mass lies strictly between
`1/9` and `1`, both pairs exceed half the total allowed sum. -/
theorem mass_gap {p blind : Fin 4 → ℝ} {m : ℝ} (hp : ∀ i, p i ∈ Icc 0 1)
    (pairs : ∀ i j, i < j → p i * p j = m) (bound : ∀ i, p i - m ≤ blind i)
    (budget : ∑ i, blind i ≤ 1-m) : m = 1 ∨ m ≤ 1/9 := by
  by_contra! h
  have small : m < 1 := lt_of_le_of_ne ((pairs 0 1 (by decide)).symm.le.trans
    ((mul_le_of_le_one_right (hp 0).1 (hp 1).2).trans (hp 0).2)) h.1
  have pair (i j : Fin 4) (ij : i < j) : 1 + 3*m < 2*(p i + p j) := by
    by_contra! low
    have sq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (add_nonneg (hp i).1 (hp j).1)) low 2
    nlinarith only [sq,sq_nonneg (p i - p j),pairs i j ij,mul_pos (sub_pos.mpr small) (sub_pos.mpr h.2)]
  rw [Fin.sum_univ_four] at budget
  linarith only [budget,bound 0,bound 1,bound 2,bound 3,pair 0 1 (by decide),pair 2 3 (by decide)]

/-- The only bounded window in the identification is the fit test. -/
def unitSquare : Set Plane := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1

@[simp] theorem volume_unitSquare : volume unitSquare = 1 := by
  simp [unitSquare,volume_eq_prod,prod_prod,Real.volume_Ioo]

@[simp] theorem volumeReal_unitSquare : volume.real unitSquare = 1 := by simp [Measure.real_def]

/-- Only the *positivity* argument is local. A nonzero integral already
implies Bochner integrability on the test window. -/
theorem positive_one_level {m : Plane → ℝ} (gap : ∀ᵐ q, m q = 1 ∨ m q ≤ 1/9)
    (fit : 3/4 ≤ ∫ q in unitSquare, m q) : volume {q | m q = 1} ≠ 0 := by
  intro hz
  have hlow : ∀ᵐ q, m q ≤ 1/9 := by
    filter_upwards [gap,measure_eq_zero_iff_ae_notMem.mp hz] with q hg hn using hg.resolve_left hn
  have hi : IntegrableOn m unitSquare := by
    by_contra hn
    rw [integral_undef hn] at fit; norm_num at fit
  have h := setIntegral_mono_ae hi (integrableOn_const (C := (1:ℝ)/9) (by simp)) hlow
  rw [setIntegral_const,volumeReal_unitSquare,one_smul] at h
  linarith

private theorem pair_one_iff {a b m : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (e : a*b=m) :
    m = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    have h₁ := mul_le_of_le_one_right ha.1 hb.2
    have h₂ := mul_le_of_le_one_left hb.1 ha.2
    exact ⟨le_antisymm ha.2 (by linarith),le_antisymm hb.2 (by linarith)⟩
  · rintro ⟨rfl,rfl⟩; simpa using e.symm

variable {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)]

/-- **Mass identification.** Each role has a nonzero offset intensity. At a.e.
mark its finite probability is a measurable function of a *single offset*.
The hypotheses on pairs and on bounds need only hold jointly almost everywhere.
The result is on the entire Lebesgue macro plane. -/
theorem RowLaw.ae_one_of_pair_laws {R : Type*} [MeasurableSpace R] {b : ℕ} (S : RowLaw R A b)
    [∀ i, SFinite (S.μ i)] [∀ i, NeZero (S.μ i)]
    {p : ∀ i, Plane → A i → ℝ} {m : Plane → ℝ} {blind : Plane → Fin 4 → ℝ}
    (line : ∀ i, ∀ᵐ a ∂S.μ i, ∃ f : ℝ → ℝ, Measurable f ∧ ∀ᵐ q, p i q a = f (normal (S.speed i a) q))
    (pairs : ∀ i j, i < j → ∀ᵐ u ∂volume.prod ((S.μ i).prod (S.μ j)), p i u.1 u.2.1 * p j u.1 u.2.2 = m u.1)
    (bounds : ∀ i, ∀ᵐ u ∂volume.prod (S.μ i), p i u.1 u.2 ∈ Icc 0 1 ∧ p i u.1 u.2 - m u.1 ≤ blind u.1 i)
    (budget : ∀ᵐ q, ∑ i, blind q i ≤ 1 - m q) (fit : 3/4 ≤ ∫ q in unitSquare, m q) :
    ∀ᵐ q, m q = 1 := by
  have nz : NeZero S.σ := ⟨fun e => NeZero.ne (S.μ 0) (absolutelyContinuous_zero_iff.mp (by simpa [e] using S.single_ac 0))⟩
  have unary := S.ae_singles (G := fun i a => (∃ f : ℝ → ℝ, Measurable f ∧ ∀ᵐ q, p i q a = f (normal (S.speed i a) q)) ∧
    ∀ᵐ q, p i q a ∈ Icc 0 1 ∧ p i q a - m q ≤ blind q i) fun i => (line i).and (freeze_right (P := fun q a => p i q a ∈ Icc 0 1 ∧ p i q a - m q ≤ blind q i) (bounds i))
  have both := ae_pairs_of_domination S.mCode S.pair_ac (P := fun i j ab => S.speed i ab.1 ≠ S.speed j ab.2 ∧
    ∀ᵐ q, p i q ab.1 * p j q ab.2 = m q) fun i j hij => (S.transverse i j hij).and
      (freeze_right (P := fun q (ab : A i × A j) => p i q ab.1 * p j q ab.2 = m q) (pairs i j hij))
  obtain ⟨r,ha,hab⟩ := (unary.and both).exists
  choose f mf hf using fun i ↦ (ha i).1
  have allB := ae_all_iff.mpr fun i ↦ (ha i).2
  have allP : ∀ᵐ q, ∀ i j, i < j → p i q (S.code i r) * p j q (S.code j r) = m q :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun hij ↦ (hab i j hij).2
  have pos := positive_one_level (m := m) (by
    filter_upwards [budget,allB,allP] with q h₁ h₂ h₃
    exact mass_gap (fun i ↦ (h₂ i).1) h₃ (fun i ↦ (h₂ i).2) h₁) fit
  let D (i : Fin 4) := (f i) ⁻¹' ({1} : Set ℝ)
  have hD (i j : Fin 4) (hij : i < j) : ∀ᵐ q, q ∈ {q | m q = 1} ↔
      normal (S.speed i (S.code i r)) q ∈ D i ∧ normal (S.speed j (S.code j r)) q ∈ D j := by
    filter_upwards [allB,allP,hf i,hf j] with q h₁ h₂ e₁ e₂
    simpa only [D,mem_preimage,mem_singleton_iff,mem_ofPred_eq,← e₁,← e₂] using
      pair_one_iff (h₁ i).1 (h₁ j).1 (h₂ i j hij)
  exact conull_of_pair_strips (hab 0 1 (by decide)).1.symm (hab 1 2 (by decide)).1.symm
    (hab 0 2 (by decide)).1.symm ((mf 0) (measurableSet_singleton _)) ((mf 1) (measurableSet_singleton _))
    pos (hD 0 1 (by decide)) (hD 0 2 (by decide)) (hD 1 2 (by decide))
end

/-! ## Probabilistic identification in the majority-fit argument -/

/-- Independence of fixed readings under a pushforward is independence of
their compositions under the original law. -/
theorem indepFun_map_iff_comp {X Y U V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V] {μ : Measure X} {f : X → Y} {u : Y → U} {v : Y → V}
    (mf : Measurable f) (mu : Measurable u) (mv : Measurable v) :
    IndepFun u v (μ.map f) ↔ IndepFun (u ∘ f) (v ∘ f) μ := by
  simp only [indepFun_iff_measure_inter_preimage_eq_mul]
  apply forall_congr' fun s ↦ forall_congr' fun t ↦ forall_congr' fun ms ↦ forall_congr' fun mt ↦ ?_
  rw [Measure.map_apply mf ((mu ms).inter (mv mt)),Measure.map_apply mf (mu ms),Measure.map_apply mf (mv mt)]
  rfl

/-- Restore the ambient fiber after identifying a decoded law. The decoding
can have arbitrary junk values off the finite event. -/
theorem recover_dirac {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {ν : Measure X}
    [IsProbabilityMeasure ν] {finite : Set X} (ms : MeasurableSet finite) (mass : ν.real finite = 1)
    {encode : C → X} {decode : X → C} (me : Measurable encode) (md : Measurable decode)
    (inverseOn : ∀ x ∈ finite, encode (decode x) = x) {c : C} (h : ν.map decode = dirac c) :
    ν = dirac (encode c) := by
  have H : ∀ᵐ x ∂ν, x ∈ finite := (mem_ae_iff_prob_eq_one ms).mpr ((ENNReal.toReal_eq_one_iff _).mp mass)
  calc ν = ν.map id := Measure.map_id.symm
       _ = ν.map (encode ∘ decode) := Measure.map_congr (H.mono fun x hx ↦ (inverseOn x hx).symm)
       _ = (ν.map decode).map encode := (Measure.map_map me md).symm
       _ = dirac (encode c) := by rw [h,Measure.map_dirac' me]

/-- **Fit-law identification on the macro plane.** The finite and blind masses
are read from one probability kernel. The scalar pair identities and bounds
are product-a.e.; the offset representatives need only exist at typical
marks. Only after the finite event is known to have full mass is independence
of the decoded evaluations requested. `inverseOn` is only on the finite part;
neither non-escape nor concentration is built into the model. -/
theorem RowLaw.identify_fit {R X : Type*} [MeasurableSpace R] [MeasurableSpace X]
    {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)] {b : ℕ} (S : RowLaw R A b)
    [∀ i, SFinite (S.μ i)] [∀ i, NeZero (S.μ i)] (K : Kernel Plane X) [IsMarkovKernel K]
    {finite : Set X} (mF : MeasurableSet finite) {D : Fin 4 → Set X} (mD : ∀ i, MeasurableSet (D i))
    (outside : ∀ i, D i ⊆ finiteᶜ) (disj : ∀ᵐ q, Pairwise fun i j ↦ AEDisjoint (K q) (D i) (D j))
    {encode : Coeff b → X} {decode : X → Coeff b} (me : Measurable encode) (md : Measurable decode)
    (inverseOn : ∀ x ∈ finite, encode (decode x) = x)
    {p : ∀ i, Plane → A i → ℝ}
    (line : ∀ i, ∀ᵐ a ∂S.μ i, ∃ f : ℝ → ℝ, Measurable f ∧ ∀ᵐ q, p i q a = f (Ridge.normal (S.speed i a) q))
    (pairs : ∀ i j, i < j → ∀ᵐ u ∂volume.prod ((S.μ i).prod (S.μ j)),
      p i u.1 u.2.1 * p j u.1 u.2.2 = eventMass K finite u.1)
    (bounds : ∀ i, ∀ᵐ u ∂volume.prod (S.μ i), p i u.1 u.2 ∈ Icc 0 1 ∧
      p i u.1 u.2 - eventMass K finite u.1 ≤ eventMass K (D i) u.1)
    (fit : 3/4 ≤ ∫ q in unitSquare, eventMass K finite q)
    (ind : ∀ i j, i < j → ∀ᵐ q, eventMass K finite q = 1 → ∀ᵐ ab ∂(S.μ i).prod (S.μ j),
      S.speed i ab.1 ≠ S.speed j ab.2 → IndepFun (S.read i ab.1 ∘ decode) (S.read j ab.2 ∘ decode) (K q)) :
    (∀ᵐ q, eventMass K finite q = 1) ∧
      ∃ F : Plane → Coeff b, Measurable F ∧ ∀ᵐ q, K q = dirac (encode (F q)) := by
  have mass := S.ae_one_of_pair_laws (blind := fun q i ↦ eventMass K (D i) q) line pairs bounds
    (disj.mono fun q hq ↦ blind_budget (K q) mF mD hq outside) fit
  have := Kernel.IsMarkovKernel.map K md
  have hi : S.PairIndep (K.map decode) volume := by
    intro i j hij
    filter_upwards [mass,ind i j hij] with q hq h
    filter_upwards [h hq] with ab hab hne
    rw [Kernel.map_apply K md]
    apply (indepFun_map_iff_comp md _ _).mpr (hab hne)
    all_goals unfold RowLaw.read dotProduct; fun_prop
  obtain ⟨F,mField,hF⟩ := S.ae_dirac hi
  refine ⟨mass,F,mField,?_⟩
  filter_upwards [mass,hF] with q hq hd
  rw [Kernel.map_apply K md] at hd
  exact recover_dirac mF hq me md inverseOn hd
end E101.FitLaw
