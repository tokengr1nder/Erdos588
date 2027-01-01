/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Analysis.FitLaw
public import Submission.E101.Linear.Bundle

@[expose] public noncomputable section

/-!
# Quadratic gauges in lab coordinates

The coefficient chart is the finite product ordered `1,t,y,t²,ty,y²` (no
factorials). In particular its topology, Borel structure and vector space
structure are the ordinary coefficientwise ones. No type of wires is fixed.
-/

namespace E101.Gauge
open MeasureTheory Matrix

abbrev Vec (b : ℕ) := Fin b → ℝ
abbrev Plane := ℝ × ℝ
abbrev QPoly (b : ℕ) := Fin 6 → Vec b

namespace QPoly
variable {b : ℕ}

/-- The six vector coefficients in lab order. -/
def mk (c t y tt ty yy : Vec b) : QPoly b := ![c,t,y,tt,ty,yy]

/-- Homogeneous quadratic part; `P 4` multiplies `ty`, not `2ty`. -/
def quad (P : QPoly b) (q : Plane) : Vec b := q.1^2 • P 3 + (q.1*q.2) • P 4 + q.2^2 • P 5

def eval (P : QPoly b) (q : Plane) : Vec b := P 0 + q.1 • P 1 + q.2 • P 2 + P.quad q

@[fun_prop] theorem continuous_eval : Continuous (fun u : QPoly b × Plane => u.1.eval u.2) := by
  unfold eval quad; fun_prop

/-- Half the second directional derivative after applying the named feature. -/
def symbol (P : QPoly b) (v : ℝ) (z : Vec b) : ℝ := z ⬝ᵥ P 3 + v*(z ⬝ᵥ P 4) + v^2*(z ⬝ᵥ P 5)

@[fun_prop] theorem continuous_symbol :
    Continuous (fun u : QPoly b × (ℝ × Vec b) => u.1.symbol u.2.1 u.2.2) := by
  unfold symbol dotProduct; fun_prop

theorem isClosed_symbol (P : QPoly b) : IsClosed {c : ℝ × Vec b | P.symbol c.1 c.2 = 0} :=
  isClosed_eq (continuous_symbol.comp (continuous_const.prodMk continuous_id)) continuous_const

/-- A deterministic coefficient space, testing every code in `C`, possibly uncountably many. -/
def symbolSpace (C : Set (ℝ × Vec b)) : Submodule ℝ (QPoly b) where
  carrier := {P | ∀ c ∈ C, P.symbol c.1 c.2 = 0}
  zero_mem' := by simp [symbol]
  add_mem' := by
    intro P Q hP hQ c hc
    calc
      _ = P.symbol c.1 c.2 + Q.symbol c.1 c.2 := by simp [symbol,dotProduct_add]; ring
      _ = _ := by rw [hP c hc,hQ c hc,add_zero]
  smul_mem' := by
    intro a P hP c hc
    calc
      _ = a * P.symbol c.1 c.2 := by simp [symbol,dotProduct_smul]; ring
      _ = _ := by rw [hP c hc,mul_zero]

/-- The a.e. test at a fixed polynomial is exactly the support test, not an
assertion about an uncountable intersection of probability-one events. -/
theorem symbol_support_iff (P : QPoly b) (μ : Measure (ℝ × Vec b)) :
    P ∈ symbolSpace μ.support ↔ ∀ᵐ c ∂μ, P.symbol c.1 c.2 = 0 :=
  ⟨fun h => (show ∀ᵐ x ∂μ, x ∈ μ.support from μ.support_mem_ae).mono fun c hc => h c hc,
    Measure.support_subset_of_isClosed P.isClosed_symbol⟩

/-- Pull back by `q ↦ g+q` (the sign convention for moving the lab origin). -/
def translate (P : QPoly b) (g : Plane) : QPoly b := mk (P.eval g)
  (P 1 + (2*g.1) • P 3 + g.2 • P 4) (P 2 + g.1 • P 4 + (2*g.2) • P 5) (P 3) (P 4) (P 5)

def dilate (P : QPoly b) (r : ℝ) : QPoly b :=
  mk (P 0) (r • P 1) (r • P 2) (r^2 • P 3) (r^2 • P 4) (r^2 • P 5)

@[simp] theorem eval_translate (P : QPoly b) (g q : Plane) : (P.translate g).eval q = P.eval (g+q) := by
  funext i
  dsimp [translate,mk,eval,quad]; ring

@[simp] theorem symbol_dilate (P : QPoly b) (r v : ℝ) (z : Vec b) :
    (P.dilate r).symbol v z = r^2 * P.symbol v z := by
  change z ⬝ᵥ (r^2 • P 3) + v*(z ⬝ᵥ (r^2 • P 4)) + v^2*(z ⬝ᵥ (r^2 • P 5)) = _
  simp only [symbol,dotProduct_smul,smul_eq_mul]; ring

/-- Canonical covector on a wire. On a fourfold row this is the shared row
covector. Reading it from the coefficients avoids choosing an incident site. -/
def wireL (P : QPoly b) (v : ℝ) (z : Vec b) : Plane := (z ⬝ᵥ P 4 + v*(z ⬝ᵥ P 5), z ⬝ᵥ P 5)

def offset (P : QPoly b) (h : ℝ) (z : Vec b) : ℝ := z ⬝ᵥ P 0 + h*(z ⬝ᵥ P 2) + h^2*(z ⬝ᵥ P 5)

def slope (P : QPoly b) (h v : ℝ) (z : Vec b) : ℝ :=
  z ⬝ᵥ P 1 + v*(z ⬝ᵥ P 2) + h*((P.wireL v z).1 + v*(P.wireL v z).2)

/-- Actual restriction of the polynomial, not just values at the marks. -/
theorem eval_wire (P : QPoly b) (h v : ℝ) (z : Vec b) (t : ℝ) :
    z ⬝ᵥ P.eval (t,h+v*t) = P.offset h z + t*P.slope h v z + t^2*P.symbol v z := by
  simp only [eval,quad,dotProduct_add,dotProduct_smul,smul_eq_mul,offset,slope,wireL,symbol]; ring

theorem affine_on_wire (P : QPoly b) (h v : ℝ) (z : Vec b) (hs : P.symbol v z = 0) (t : ℝ) :
    z ⬝ᵥ P.eval (t,h+v*t) = P.offset h z + t*P.slope h v z := by simp [P.eval_wire,hs]

end QPoly
end E101.Gauge

/-! ## The six lab coefficients are exactly bivariate polynomials of total degree ≤ 2 -/
namespace E101.Gauge.QPoly
open MvPolynomial Matrix

variable {b : ℕ}
abbrev Bivariate := MvPolynomial (Fin 2) ℝ

def powers : Fin 6 → ℕ × ℕ := ![(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]
def exponent (k : Fin 6) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![(powers k).1,(powers k).2]
private theorem exponent_injective : Function.Injective exponent := by
  intro i j h
  have hp : powers i = powers j := Prod.ext (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
  exact (show Function.Injective powers by decide) hp

/-- Assemble a vector of ordinary `MvPolynomial`s. -/
def toMv (P : QPoly b) (j : Fin b) : Bivariate := ∑ k, monomial (exponent k) (P k j)

/-- Read the six coefficients (discarding higher-degree terms if any). -/
def ofMv (f : Fin b → Bivariate) : QPoly b := fun k j => (f j).coeff (exponent k)

private theorem expSum (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]

@[simp] theorem ofMv_toMv (P : QPoly b) : ofMv (toMv P) = P := by
  funext k j; simp [ofMv,toMv,coeff_monomial,exponent_injective.eq_iff]

private theorem exponent_cases (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 ≤ 2) : ∃ k, exponent k = m := by
  have H (k : Fin 6) (h : powers k = (m 0,m 1)) : exponent k = m := by
    ext i; fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  suffices ∃ k, powers k = (m 0,m 1) by exact this.imp H
  generalize ha : m 0 = a at hm ⊢; generalize hb : m 1 = d at hm ⊢
  have : a ≤ 2 := by omega
  have : d ≤ 2 := by omega
  interval_cases a <;> interval_cases d <;> first | decide | omega

@[simp] theorem toMv_ofMv {f : Fin b → Bivariate} (hf : ∀ j, (f j).totalDegree ≤ 2) :
    toMv (ofMv f) = f := by
  funext j; apply MvPolynomial.ext; intro m
  by_cases hm : m 0 + m 1 ≤ 2
  · obtain ⟨k,rfl⟩ := exponent_cases m hm
    exact congrFun (congrFun (ofMv_toMv (ofMv f)) k) j
  · have hout : m ∉ (f j).support := fun h => hm ((expSum m) ▸ ((le_totalDegree h).trans (hf j)))
    have he (k : Fin 6) : exponent k ≠ m := by
      rintro rfl; apply hm; change (powers k).1 + (powers k).2 ≤ 2; fin_cases k <;> decide
    simp [toMv, coeff_monomial, he, notMem_support_iff.mp hout]

/-- The variable order for Ridge is `[time,height]`. -/
@[simp] theorem eval_toMv (P : QPoly b) (q : Plane) (j : Fin b) :
    MvPolynomial.eval ![q.1,q.2] (toMv P j) = P.eval q j := by
  simp only [toMv,map_add,eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two,Fin.sum_univ_six]
  change P 0 j * (q.1^0 * q.2^0) + P 1 j * (q.1^1 * q.2^0) + P 2 j * (q.1^0 * q.2^1) +
    P 3 j * (q.1^2 * q.2^0) + P 4 j * (q.1^1 * q.2^1) + P 5 j * (q.1^0 * q.2^2) = _
  dsimp [eval,quad]; ring

theorem eval_ofMv {f : Fin b → Bivariate} (hf : ∀ j, (f j).totalDegree ≤ 2) (q : Plane) (j : Fin b) :
    (ofMv f).eval q j = MvPolynomial.eval ![q.1,q.2] (f j) := by rw [← eval_toMv,toMv_ofMv hf]

end E101.Gauge.QPoly

/-! ## Reconstructing a vector polynomial from fixed four-code tuples -/
namespace E101.Gauge
section
open MeasureTheory Measure Matrix
variable {b : ℕ} {F : Plane → Vec b}

/-- A fixed code has two finite offset functions. Neither a joint choice
of these functions across codes nor any moments are required. -/
def HasRidge (F : Plane → Vec b) (v : ℝ) (z : Vec b) : Prop :=
  ∃ f g : ℝ → ℝ, AEMeasurable f volume ∧ AEMeasurable g volume ∧
    ∀ᵐ q : Plane, z ⬝ᵥ F q = f (Ridge.normal v q) + q.1*g (Ridge.normal v q)

private theorem ridge_eq_nullMeasurable {v : ℝ} {z : Vec b} (mF : Measurable F) {f g : ℝ → ℝ}
    (mf : AEMeasurable f volume) (mg : AEMeasurable g volume) :
    NullMeasurableSet {q : Plane | z ⬝ᵥ F q = f (Ridge.normal v q) + q.1*g (Ridge.normal v q)} volume := by
  have m : Measurable (fun q => z ⬝ᵥ F q) := by unfold dotProduct; fun_prop
  have n := Ridge.quasiMeasurePreserving_normal v
  exact nullMeasurableSet_eq_fun m.aemeasurable
    ((mf.comp_quasiMeasurePreserving n).add (measurable_fst.aemeasurable.mul (mg.comp_quasiMeasurePreserving n)))

/-- Fubini interface for a measurable field: a.e. time on a.e. offset. -/
theorem hasRidge_of_linewise (mF : Measurable F) {v : ℝ} {z : Vec b} {f g : ℝ → ℝ}
    (mf : AEMeasurable f volume) (mg : AEMeasurable g volume)
    (h : ∀ᵐ x : ℝ, ∀ᵐ t : ℝ, z ⬝ᵥ F (t,x+v*t) = f x + t*g x) : HasRidge F v z := by
  refine ⟨f,g,mf,mg,(Ridge.ae_iff_ae_lines₀ v (ridge_eq_nullMeasurable mF mf mg)).mpr ?_⟩
  simpa [Ridge.normal] using h

/-- The second coefficient of the polynomial on a typical parallel line
vanishes, so (being independent of offset) it vanishes **universally**. -/
theorem HasRidge.symbol_eq_zero {P : QPoly b} {z : Vec b} {v : ℝ} (h : HasRidge F v z)
    (rep : F =ᵐ[volume] P.eval) : P.symbol v z = 0 := by
  obtain ⟨f,g,mf,mg,h⟩ := h
  have mP : Measurable P.eval := (QPoly.continuous_eval.comp (continuous_const.prodMk continuous_id)).measurable
  have hp : ∀ᵐ q, z ⬝ᵥ P.eval q = f (Ridge.normal v q) + q.1*g (Ridge.normal v q) := by
    filter_upwards [h,rep] with q eqn e using e ▸ eqn
  obtain ⟨x,hx⟩ := ((Ridge.ae_iff_ae_lines₀ v (ridge_eq_nullMeasurable mP mf mg)).mp hp).exists
  have ht : (fun t : ℝ => P.offset x z + t*P.slope x v z + t^2*P.symbol v z) =ᵐ[volume] fun t => f x+t*g x := by
    change ∀ᵐ t : ℝ, P.offset x z + t*P.slope x v z + t^2*P.symbol v z = f x+t*g x
    simpa [Ridge.normal,P.eval_wire] using hx
  have eqn := Measure.eq_of_ae_eq ht (by fun_prop) (by fun_prop)
  have H (t : ℝ) := congrFun eqn t
  linear_combination (H 1 + H (-1) - 2*H 0)/2

/-- Features whose reading against the field is a scalar bivariate polynomial
of total degree at most two, modulo plane null sets. -/
def polynomialReadings (F : Plane → Vec b) : Submodule ℝ (Vec b) where
  carrier := {z | ∃ p : QPoly.Bivariate, p.totalDegree ≤ 2 ∧
    ∀ᵐ q : Plane, z ⬝ᵥ F q = MvPolynomial.eval ![q.1,q.2] p}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro z w ⟨p,hp,ep⟩ ⟨r,hr,er⟩
    refine ⟨p+r,(MvPolynomial.totalDegree_add ..).trans (max_le hp hr),?_⟩
    filter_upwards [ep,er] with q eqp eqr; simp [add_dotProduct,eqp,eqr]
  smul_mem' := by
    rintro a z ⟨p,hp,ep⟩
    refine ⟨MvPolynomial.C a * p,(MvPolynomial.totalDegree_mul ..).trans (by simpa using hp),?_⟩
    filter_upwards [ep] with q eqn; simp [smul_dotProduct,eqn]

/-- Apply Ridge to one *fixed* tuple. The witnesses `A,B` need not form a
basis or come from the same choice of witnesses as any other tuple. -/
theorem polynomialReadings_of_row {v : Fin 4 → ℝ} {z : Fin 4 → Vec b} {A B : Vec b}
    (hv : Function.Injective v) (aff : ∀ i, z i = B-v i • A) (ridge : ∀ i, HasRidge F (v i) (z i)) :
    ∀ i, z i ∈ polynomialReadings F := by
  choose f g mf mg h using ridge
  let Z (q : Plane) : Plane := (A ⬝ᵥ F q, B ⬝ᵥ F q)
  have eqn (i : Fin 4) : ∀ᵐ q, Ridge.normal (v i) (Z q) = f i (Ridge.normal (v i) q) + q.1*g i (Ridge.normal (v i) q) := by
    simpa only [Z,Ridge.normal,aff i,sub_dotProduct,smul_dotProduct,smul_eq_mul] using h i
  obtain ⟨u,w,hu,hw,he⟩ := Ridge.ae_eq_polynomial_of_four_slopes hv mf mg eqn
  have hA : A ∈ polynomialReadings F := ⟨u,hu,he.mono fun q hq => congrArg Prod.fst hq⟩
  have hB : B ∈ polynomialReadings F := ⟨w,hw,he.mono fun q hq => congrArg Prod.snd hq⟩
  intro i; rw [aff i]; exact sub_mem hB ((polynomialReadings F).smul_mem _ hA)

end

/-! ## The row-law handoff after the measurable field has been identified -/
section
open MeasureTheory Measure FitLaw Set
variable {R : Type*} [MeasurableSpace R] {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)]
  {b : ℕ} (S : RowLaw R A b) {F : Plane → Vec b}

/-- The same row test that forces scalar determinism now forces polynomial readings. -/
theorem exists_qpoly_of_rowLaw [∀ i, SFinite (S.μ i)] (ridge : ∀ i, ∀ᵐ a ∂S.μ i, HasRidge F (S.speed i a) (S.feature i a)) :
    ∃ P : QPoly b, F =ᵐ[volume] P.eval ∧ ∀ i, ∀ᵐ a ∂S.μ i, P.symbol (S.speed i a) (S.feature i a) = 0 := by
  have top := S.full_of_rows (polynomialReadings F)
    (S.ae_singles (G := fun i a => HasRidge F (S.speed i a) (S.feature i a)) ridge)
    (fun _ _ _ inj aff h => polynomialReadings_of_row inj aff h)
  have coord (j : Fin b) : Pi.single j 1 ∈ polynomialReadings F := by rw [top]; trivial
  choose p hp he using coord
  have rep : F =ᵐ[volume] (QPoly.ofMv p).eval := by
    filter_upwards [ae_all_iff.mpr he] with q hq
    funext j; simpa only [single_dotProduct,one_mul,QPoly.eval_ofMv hp] using! hq j
  exact ⟨_,rep,fun i => (ridge i).mono fun _ h => h.symbol_eq_zero rep⟩

/-- The physical code support, not the support of the feature alone. -/
def codeSupport : Set (ℝ × Vec b) := ⋃ i, ((S.μ i).map fun a => (S.speed i a,S.feature i a)).support

/-- **Universal symbol on the code supports.** No measurability or continuity
of a choice of polynomial in a varying field/tuple is assumed. `RowLaw` does
not include measurability of `speed`, so we request it for this pushforward. -/
theorem exists_qpoly_on_support [∀ i, SFinite (S.μ i)] (ms : ∀ i, Measurable (S.speed i))
    (ridge : ∀ i, ∀ᵐ a ∂S.μ i, HasRidge F (S.speed i a) (S.feature i a)) :
    ∃ P ∈ QPoly.symbolSpace (codeSupport S), F =ᵐ[volume] P.eval := by
  obtain ⟨P,rep,sym⟩ := exists_qpoly_of_rowLaw S ridge
  refine ⟨P,fun c hc => ?_,rep⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc
  apply (P.symbol_support_iff _).mpr _ c hi
  exact (ae_map_iff ((ms i).prodMk (S.mFeature i)).aemeasurable P.isClosed_symbol.measurableSet).mpr (sym i)

end

/-! ## The gauge image is a measurable profile membership test -/
section
open MeasureTheory Matrix Set Submodule

variable {b : ℕ} {W : Type*}

/-- Constant and time coefficient on every wire; use on the symbol space for
actual affine profiles. A zero feature pads both slots with zero. -/
def profileMap (h v : W → ℝ) (z : W → Vec b) : QPoly b →ₗ[ℝ] (W × Fin 2 → ℝ) where
  toFun P lc := if lc.2 = 0 then P.offset (h lc.1) (z lc.1) else P.slope (h lc.1) (v lc.1) (z lc.1)
  map_add' P Q := by
    funext ⟨l,c⟩; fin_cases c <;> simp [QPoly.offset,QPoly.slope,QPoly.wireL,dotProduct_add] <;> ring
  map_smul' r P := by
    funext ⟨l,c⟩; fin_cases c <;> simp [QPoly.offset,QPoly.slope,QPoly.wireL,dotProduct_smul] <;> ring

@[simp] theorem profileMap_k (h v : W → ℝ) (z : W → Vec b) (P : QPoly b) (l : W) :
    profileMap h v z P (l,0) = P.offset (h l) (z l) := rfl
@[simp] theorem profileMap_a (h v : W → ℝ) (z : W → Vec b) (P : QPoly b) (l : W) :
    profileMap h v z P (l,1) = P.slope (h l) (v l) (z l) := rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite Borel generators, indexed by a basis of the public test space `S`
(e.g. `QPoly.symbolSpace C` on the joint code supports). -/
def generators (S : Submodule ℝ (QPoly b)) (h v : Ω → W → ℝ) (z : Ω → W → Vec b)
    (mh : ∀ l, Measurable (h · l)) (mv : ∀ l, Measurable (v · l)) (mz : ∀ l, Measurable (z · l)) :
    Bundle.Generators Ω (Fin (Module.finrank ℝ S)) (W × Fin 2) where
  col x j := profileMap (h x) (v x) (z x) (Module.finBasis ℝ S j).val
  meas j := by
    rintro ⟨l,c⟩; by_cases hc : c = 0 <;> simp [profileMap,hc,QPoly.offset,QPoly.slope,QPoly.wireL,dotProduct] <;> fun_prop

theorem generators_space (S : Submodule ℝ (QPoly b)) (h v : Ω → W → ℝ) (z : Ω → W → Vec b)
    (mh mv mz) (x : Ω) : (generators S h v z mh mv mz).space x = S.map (profileMap (h x) (v x) (z x)) := by
  let f := (profileMap (h x) (v x) (z x)).domRestrict S
  change span ℝ (range (f ∘ Module.finBasis ℝ S)) = _
  rw [Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, LinearMap.range_domRestrict]

end

/-! ## Used wires of a true labelled drawing and restrictions of full profiles -/
open Matrix Critical

/-- A pathwise drawing; no finiteness, measure, global concurrency cap or
independence assumption. Only the four designated incidences at a row matter. -/
structure Drawing (W S : Type*) where
  wire : S → Fin 4 ↪ W
  h : W → ℝ
  v : W → ℝ
  pos : S → Plane
  inc : ∀ p i, (pos p).2 = h (wire p i) + v (wire p i)*(pos p).1
  transverse : ∀ p, Function.Injective fun i => v (wire p i)

namespace Drawing
variable {W S : Type*} {b : ℕ} (D : Drawing W S)

/-- Restrict the rows, not the meaning of the wire labels. -/
def restrict (keep : Set S) : Drawing W keep where
  wire p := D.wire p
  h := D.h
  v := D.v
  pos p := D.pos p
  inc p := D.inc p
  transverse p := D.transverse p

/-- Features are named by wire but need only interpolate on marked rows. -/
def AffineRows (z : W → Vec b) : Prop := ∀ p, ∃ A B, ∀ i, z (D.wire p i) = B - D.v (D.wire p i) • A

def Symbols (z : W → Vec b) (P : QPoly b) : Prop :=
  ∀ p i, P.symbol (D.v (D.wire p i)) (z (D.wire p i)) = 0

/-- All times on each used wire, not only the value at the row. -/
def Represents (z : W → Vec b) (P : QPoly b) (w : W × Fin 2 → ℝ) : Prop :=
  ∀ p i t, w (D.wire p i,0) + t*w (D.wire p i,1) =
    z (D.wire p i) ⬝ᵥ P.eval (t,D.h (D.wire p i) + D.v (D.wire p i)*t)

abbrev Compatible := ProfileCompatible D.wire D.v (fun p => (D.pos p).1)

theorem represents_iff {z : W → Vec b} {P : QPoly b} (hs : D.Symbols z P) (w : W × Fin 2 → ℝ) :
    D.Represents z P w ↔ ∀ p i c, w (D.wire p i,c) = profileMap D.h D.v z P (D.wire p i,c) := by
  constructor
  · intro H p i
    have e (t : ℝ) := (H p i t).trans (P.affine_on_wire _ _ _ (hs p i) t)
    have k : w (D.wire p i,0) = P.offset (D.h (D.wire p i)) (z (D.wire p i)) := by simpa using e 0
    have a := e 1
    intro c; fin_cases c
    · exact k
    · change w (D.wire p i,1) = P.slope _ _ _
      linarith only [k,a]
  · intro H p i t
    rw [P.affine_on_wire _ _ _ (hs p i),H p i 0,H p i 1,profileMap_k,profileMap_a]

/-- Each oriented edge, including the closing edge, has a genuine marked
third witness. Reversing an edge uses the same test with `i,j` exchanged. -/
def CycleOn {n : ℕ} (c : ComparisonCycle W n) : Prop := ∀ e, ∃ (p : S) (i j k : Fin 4),
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ D.wire p i = c.wire e ∧ D.wire p j = c.target e ∧ D.wire p k = c.third e

theorem regular_of_cycleOn {n : ℕ} {c : ComparisonCycle W n} (hc : D.CycleOn c) : c.Regular D.v := by
  intro e; obtain ⟨p,i,j,k,_,hi,hj,ei,ej,ek⟩ := hc e
  rw [← ei,← ej,← ek]
  exact ⟨(D.transverse p).ne hi,(D.transverse p).ne hj⟩

end Drawing
end E101.Gauge

/-! ## From four symbols on one pencil to a common quadratic factor -/
namespace E101.Gauge.QPoly
open Matrix Polynomial
variable {b : ℕ} {P : QPoly b} {A B : Vec b}

private theorem cubic_four {v : Fin 4 → ℝ} (hv : Function.Injective v) {a b c d : ℝ}
    (h : ∀ i, a + b*v i + c*(v i)^2 + d*(v i)^3 = 0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  let f : ℝ[X] := C a + C b*X + C c*X^2 + C d*X^3
  have hf : f = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero f hv (fun i => by simpa [f] using h i) (by
    change f.natDegree < 4
    apply Nat.lt_succ_of_le
    dsimp only [f]; compute_degree)
  have H (n : ℕ) := congrArg (fun p : ℝ[X] => p.coeff n) hf
  exact ⟨by simpa [f,coeff_C_mul_X_pow] using H 0, by simpa [f,coeff_C_mul_X_pow] using H 1,
    by simpa [f,coeff_C_mul_X_pow] using H 2, by simpa [f,coeff_C_mul_X_pow] using H 3⟩

/-- The homogeneous coefficient tests for `(A·F,B·F)` to be projective. -/
structure RowCoeffs (P : QPoly b) (A B : Vec b) : Prop where
  zero_tt : B ⬝ᵥ P 3 = 0
  mixed_t : B ⬝ᵥ P 4 = A ⬝ᵥ P 3
  mixed_y : A ⬝ᵥ P 4 = B ⬝ᵥ P 5
  zero_yy : A ⬝ᵥ P 5 = 0

theorem rowCoeffs_of_four {v : Fin 4 → ℝ} (hv : Function.Injective v) {z : Fin 4 → Vec b}
    (aff : ∀ i, z i = B - v i • A) (sym : ∀ i, P.symbol (v i) (z i) = 0) : RowCoeffs P A B := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := cubic_four (a := B ⬝ᵥ P 3) (b := B ⬝ᵥ P 4 - A ⬝ᵥ P 3)
    (c := B ⬝ᵥ P 5 - A ⬝ᵥ P 4) (d := -(A ⬝ᵥ P 5)) hv (fun i => by
      have h := sym i
      rw [aff i] at h
      simp only [symbol,sub_dotProduct,smul_dotProduct,smul_eq_mul] at h
      linear_combination h)
  exact ⟨h₀,sub_eq_zero.mp h₁,(sub_eq_zero.mp h₂).symm,neg_eq_zero.mp h₃⟩

def siteL (P : QPoly b) (A B : Vec b) : Plane := (A ⬝ᵥ P 3, B ⬝ᵥ P 5)

/-- Coefficient form of cancelling `y-vt`. In particular different row
witnesses at either end of a wire cannot change its second factor. -/
theorem RowCoeffs.wireL_eq (H : RowCoeffs P A B) {z : Vec b} {v : ℝ} (aff : z = B-v • A) :
    P.wireL v z = P.siteL A B := by
  rw [aff]; apply Prod.ext <;>
    simp [wireL,siteL,sub_dotProduct,smul_dotProduct,H.zero_yy,H.mixed_t,H.mixed_y]

/-- The quadratic coefficient of the row's *angular* motion polynomial. -/
def siteC (P : QPoly b) (A B : Vec b) (t : ℝ) : ℝ := -(A ⬝ᵥ P 2) - t*(P.siteL A B).2

/-- A scalar per wire, not per flag or ordered comparison. -/
def wireS (P : QPoly b) (h v : ℝ) (z : Vec b) : ℝ := -(z ⬝ᵥ P 2) - h*(P.wireL v z).2

/-- At a true incidence, **one** quadratic in the velocity gives the slopes
on this row. The row coefficients do not depend on the role. -/
theorem RowCoeffs.slope_eq (H : RowCoeffs P A B) {h v : ℝ} {z : Vec b} {p : Plane}
    (aff : z = B-v • A) (inc : p.2 = h+v*p.1) :
    P.slope h v z = (B ⬝ᵥ P 1 + p.2*(P.siteL A B).1) +
      (B ⬝ᵥ P 2 - A ⬝ᵥ P 1 + p.2*(P.siteL A B).2 - p.1*(P.siteL A B).1)*v + P.siteC A B p.1*v^2 := by
  rw [slope,H.wireL_eq aff,aff,inc]; simp only [siteC,sub_dotProduct,smul_dotProduct,smul_eq_mul]; ring

theorem RowCoeffs.wireS_eq (H : RowCoeffs P A B) {h v : ℝ} {z : Vec b} {p : Plane}
    (aff : z = B-v • A) (inc : p.2 = h+v*p.1) :
    P.wireS h v z = -(B ⬝ᵥ P 2) - p.2*(P.siteL A B).2 - P.siteC A B p.1*v := by
  rw [wireS,H.wireL_eq aff,aff,inc]; simp only [siteC,sub_dotProduct,smul_dotProduct,smul_eq_mul]; ring

private theorem secant (k d c x y : ℝ) (ne : x ≠ y) :
    ((k+d*x+c*x^2)-(k+d*y+c*y^2))/(x-y) = d+c*(x+y) := by field_simp [sub_ne_zero.mpr ne]; ring

/-- Difference of divided differences, with the sign of the *oriented*
comparison `i→j;k` of `Critical.ComparisonCycle`. -/
theorem RowCoeffs.comparison (H : RowCoeffs P A B) {p : Plane} {h v : Fin 4 → ℝ} {z : Fin 4 → Vec b}
    (aff : ∀ i, z i = B-v i • A) (inc : ∀ i, p.2 = h i+v i*p.1) (i j k : Fin 4)
    (hi : v i ≠ v k) (hj : v j ≠ v k) :
    let a := fun o => P.slope (h o) (v o) (z o)
    let s := fun o => P.wireS (h o) (v o) (z o)
    ((a i-a k)/(v i-v k) - (a j-a k)/(v j-v k) = P.siteC A B p.1*(v i-v j)) ∧
      s j-s i = P.siteC A B p.1*(v i-v j) := by
  dsimp only
  constructor
  · simp_rw [fun o => H.slope_eq (aff o) (inc o)]
    rw [secant _ _ _ _ _ hi,secant _ _ _ _ _ hj]; ring
  · rw [H.wireS_eq (aff j) (inc j), H.wireS_eq (aff i) (inc i)]; ring

end E101.Gauge.QPoly

/-! ## The actual wire potential and algebraicity on retained closed walks -/
namespace E101.Gauge.Drawing
open Matrix Critical QPoly
variable {W S : Type*} {b n : ℕ} (D : Drawing W S) {z : W → Vec b} {P : QPoly b}

/-- Projective coefficient relations at a row of the drawing. -/
theorem rowCoeffs (hs : D.Symbols z P) (p : S) {A B : Vec b}
    (aff : ∀ i, z (D.wire p i) = B - D.v (D.wire p i) • A) : P.RowCoeffs A B :=
  rowCoeffs_of_four (D.transverse p) aff (hs p)

/-- The *same* potential works for all marked comparisons, including two
different choices of third witness for the same ordered pair. -/
theorem edgeLog_eq (hs : D.Symbols z P) (aff : D.AffineRows z) {w : W × Fin 2 → ℝ}
    (rep : D.Represents z P w) {c : ComparisonCycle W n} (hc : D.CycleOn c) (e : Fin n) :
    c.edgeLog D.v (fun l => w (l,1)) e = P.wireS (D.h (c.target e)) (D.v (c.target e)) (z (c.target e)) -
      P.wireS (D.h (c.wire e)) (D.v (c.wire e)) (z (c.wire e)) := by
  obtain ⟨p,i,j,k,_,hi,hj,ei,ej,ek⟩ := hc e
  obtain ⟨A,B,hab⟩ := aff p
  have H := (D.rowCoeffs hs p hab).comparison hab (D.inc p) i j k ((D.transverse p).ne hi) ((D.transverse p).ne hj)
  have eqn := (D.represents_iff hs w).mp rep p
  simpa only [ComparisonCycle.edgeLog, ← ei, ← ej, ← ek, eqn, profileMap_a] using! H.1.trans H.2.symm

theorem hasWirePotential (hs : D.Symbols z P) (aff : D.AffineRows z) {w : W × Fin 2 → ℝ}
    (rep : D.Represents z P w) {c : ComparisonCycle W n} (hc : D.CycleOn c) :
    c.HasWirePotential D.v (fun l => w (l,1)) :=
  ⟨fun l => P.wireS (D.h l) (D.v l) (z l), D.edgeLog_eq hs aff rep hc⟩

/-- **Algebraic handoff.** For each motion extending on the entire parent
`D`, one polynomial represents its full profiles *on the output*. It need
not represent the motion elsewhere. Only walks surviving the cut are tested.
No polynomial selection across motions or measurable motion basis is used. -/
theorem isAlgebraic_retained_period (keep : Set S) (aff : (D.restrict keep).AffineRows z)
    (extendsOnOutput : ∀ w, D.Compatible w → ∃ P : QPoly b,
      (D.restrict keep).Symbols z P ∧ (D.restrict keep).Represents z P w)
    {c : ComparisonCycle W n} (hc : (D.restrict keep).CycleOn c) : IsAlgebraic ℚ (c.period D.v) := by
  apply Critical.isAlgebraic_period_of_profile_potential D.wire D.h D.v (fun p => (D.pos p).1)
    (fun p => (D.pos p).2) D.inc c ((D.restrict keep).regular_of_cycleOn hc)
  intro w hw
  obtain ⟨P,hs,rep⟩ := extendsOnOutput w hw
  exact (D.restrict keep).hasWirePotential hs aff rep hc

end E101.Gauge.Drawing

/-! ## A flagRows client of the retained-period theorem -/
namespace E101.Gauge.CodeLab
open Process Critical Motion Matrix
variable {x : Code} {gap : ℝ} (V : Valid gap x) (hg : 0 < gap)

abbrev Live (x : Code) := {p : Cell // x.live p = true}
include V in
theorem names : NameLaw x := ⟨V.refl_iff,V.symm,@V.trans,@V.same_data⟩

/-- The name of a flag is read only with evidence that the flag is live. -/
def name (i : Flag) (hl : x.live i.1 = true) : Rep x := ⟨repOf x i,(names V).isRep_repOf hl⟩

@[simp] theorem vel_name (i : Flag) (hl : x.live i.1 = true) : x.vel (name V i hl) = x.vel i :=
  (V.same_data ((names V).same_repOf hl)).2.2.1.symm
@[simp] theorem off_name (i : Flag) (hl : x.live i.1 = true) : x.off (name V i hl) = x.off i :=
  (V.same_data ((names V).same_repOf hl)).2.2.2.symm

include V hg in
theorem vel_inj (p : Live x) : Function.Injective fun i : Role => x.vel (p.val,i) :=
  fun _ _ e => V.role_of_vel_eq hg p.property p.property e

/-- True rows with one lab slot pair per **distinct parent wire**. -/
def drawing : Drawing (Rep x) (Live x) where
  wire p := ⟨fun i => name V (p.val,i) p.property, fun i j e => (V.same_at_live _ p.property i j).mp
    (((names V).same_iff_repOf_eq p.property p.property).mpr (congrArg Subtype.val e))⟩
  h l := x.off l
  v l := x.vel l
  pos p := x.pos p
  inc p i := by
    change _ = x.off (name V (p.val,i) p.property) + x.vel (name V (p.val,i) p.property)*_
    rw [off_name,vel_name]; simp [Code.off]
  transverse p := by
    intro i j e; apply vel_inj V hg p
    change x.vel (name V (p.val,i) p.property) = x.vel (name V (p.val,j) p.property) at e
    simpa only [vel_name] using e

/-- Padded pullback of a motion indexed by names. -/
def flags (w : Rep x × Fin 2 → ℝ) (s : FlagSlot) : ℝ :=
  if hl : x.live s.1.1 = true then w (name V s.1 hl,s.2) else 0

theorem flags_mem_full {w : Rep x × Fin 2 → ℝ} (hw : (drawing V hg).Compatible w) :
    flags V w ∈ full (flagRows x) := by
  apply (mem_full_flagRows_iff x _ (fun p hp => (vel_inj V hg ⟨p,hp⟩).ne (by decide))).mpr
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨B,A,h⟩ := hw ⟨p,hp⟩
    change ∀ i : Role, w (name V (p,i) hp,0) + (x.pos p).1*w (name V (p,i) hp,1) =
      B + A*x.vel (name V (p,i) hp) at h
    exact ⟨B,A,fun i => by simpa [flags,hp] using h i⟩
  · intro i j e c
    obtain ⟨hi,hj,_⟩ := V.same_data e
    have eqn : name V i hi = name V j hj := Subtype.ext ((names V).repOf_eq_of_same e)
    simp [flags,hi,hj,eqn]
  · intro i hi c; simp [flags,hi]

/-- Algebraicity from representations of all `Motion.full (flagRows x)`
profiles. Both the hypothesis on the gauge and the walk use just retained
rows; the quantified flag motion satisfies *every parent equation*. -/
theorem isAlgebraic_period {b n : ℕ} (keep : Set (Live x)) (z : Rep x → Vec b)
    (aff : ((drawing V hg).restrict keep).AffineRows z)
    (model : ∀ w ∈ full (flagRows x), ∃ P : QPoly b, ((drawing V hg).restrict keep).Symbols z P ∧
      ∀ p ∈ keep, ∀ i t, w ((p.val,i),0) + t*w ((p.val,i),1) =
        z (name V (p.val,i) p.property) ⬝ᵥ P.eval (t,x.off (p.val,i) + x.vel (p.val,i)*t))
    {c : ComparisonCycle (Rep x) n} (hc : ((drawing V hg).restrict keep).CycleOn c) :
    IsAlgebraic ℚ (c.period fun l => x.vel l) := by
  apply (drawing V hg).isAlgebraic_retained_period keep aff _ hc
  intro u hu
  obtain ⟨P,hs,h⟩ := model (flags V u) (flags_mem_full V hg hu)
  refine ⟨P,hs,?_⟩
  intro p i t
  let l := name V (p.val.val,i) p.val.property
  change u (l,0) + t*u (l,1) = z l ⬝ᵥ P.eval (t,x.off l + x.vel l*t)
  simpa [l,flags,p.val.property] using h p.val p.property i t

end E101.Gauge.CodeLab
