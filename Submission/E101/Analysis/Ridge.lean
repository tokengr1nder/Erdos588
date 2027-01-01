/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.Tactic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Dynamics.Ergodic.Extreme

@[expose] public noncomputable section

/-!
# Measurable functions with polynomial first differences

All differences are taken modulo Lebesgue null sets, separately for each **fixed**
step. No integrability of the original function is assumed. Subtract a polynomial
primitive for the unit difference. The residual is 1-periodic a.e., so each of its
polynomial differences, being periodic, is constant. These constants form a
measurable additive homomorphism (integrate the *difference* on a unit interval).
-/

namespace E101.Ridge
open MeasureTheory Measure Filter Function
section
open Polynomial
section
open Set

/-- Equality to the evaluation of an ordinary real polynomial, modulo null sets. -/
def AEPoly (f : ℝ → ℝ) : Prop := ∃ p : ℝ[X], f =ᵐ[volume] fun x ↦ p.eval x

theorem aeShift {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    {μ : Measure G} [μ.IsAddRightInvariant] {p : G → Prop} (h : ∀ᵐ x ∂μ, p x) (a : G) :
    ∀ᵐ x ∂μ, p (x + a) := (measurePreserving_add_right μ a).quasiMeasurePreserving.ae h

theorem AEPoly.shift {f : ℝ → ℝ} (hf : AEPoly f) (h : ℝ) : AEPoly (fun x ↦ f (x+h)) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨p.comp (X + C h), ?_⟩
  filter_upwards [aeShift hp h] with x hx
  simpa using hx

theorem AEPoly.sub {f g : ℝ → ℝ} (hf : AEPoly f) (hg : AEPoly g) : AEPoly (fun x ↦ f x - g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q, by filter_upwards [hp,hq] with x hx hy; simp [hx,hy]⟩

theorem AEPoly.const_mul {f : ℝ → ℝ} (hf : AEPoly f) (a : ℝ) : AEPoly (fun x ↦ a * f x) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨C a * p, by filter_upwards [hp] with x hx; simp [hx]⟩

private theorem unit_primitive (p : ℝ[X]) :
    ∃ q : ℝ[X], ∀ x : ℝ, q.eval (x+1) - q.eval x = p.eval x := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨Q,hQ⟩ := jh
    exact ⟨P+Q, fun x ↦ by simp only [eval_add]; linarith [hP x, hQ x]⟩
  | monomial n a =>
    let B := (Polynomial.bernoulli (n+1)).map (algebraMap ℚ ℝ)
    have hb : B.comp (1+X) = B + (n+1) • X^n := by
      simpa [B, Polynomial.map_comp, nsmul_eq_mul] using
        congrArg (Polynomial.map (algebraMap ℚ ℝ)) (Polynomial.bernoulli_comp_one_add_X (n+1))
    refine ⟨C (a / (n+1)) * B, fun x ↦ ?_⟩
    have h := congrArg (Polynomial.eval x) hb
    simp [nsmul_eq_mul] at h
    rw [add_comm 1 x] at h
    simp only [eval_mul, eval_C, eval_monomial, h]
    field_simp
    ring

private theorem eq_const_of_periodic_poly (p : ℝ[X]) (hp : Periodic (fun x ↦ p.eval x) 1) :
    ∀ x : ℝ, p.eval x = p.eval 0 := by
  have he : p = C (p.eval 0) := by
    apply p.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n,rfl⟩
    simpa using hp.nat_mul n 0
  intro x
  conv_lhs => rw [he, eval_C]

private theorem aePoly_of_const_differences {r : ℝ → ℝ} (hr : Measurable r)
    (hd : ∀ h : ℝ, ∃ b : ℝ, ∀ᵐ x, r (x+h) - r x = b) : AEPoly r := by
  let c (h : ℝ) := ∫ x in Ioc (0:ℝ) 1, r (x+h) - r x
  have hc (h : ℝ) : ∀ᵐ x, r (x+h) - r x = c h := by
    obtain ⟨b,hb⟩ := hd h
    have e : c h = b := by
      change (∫ x in Ioc (0:ℝ) 1, r (x+h) - r x) = b
      rw [integral_congr_ae (g := fun _ ↦ b) (ae_restrict_of_ae hb), setIntegral_const,
        Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]
    rwa [e]
  have hadd (h k : ℝ) : c (h+k) = c h + c k := by
    obtain ⟨x,hx,hy,hz⟩ := ((hc (h+k)).and ((hc h).and (aeShift (hc k) h))).exists
    rw [← add_assoc] at hx
    linarith
  let C₀ : ℝ →+ ℝ := { toFun := c, map_zero' := by have := hadd 0 0; simp_all,
                        map_add' := hadd }
  have hm : Measurable C₀ := by
    have hm' : Measurable (fun z : ℝ × ℝ ↦ r (z.2+z.1) - r z.2) := by fun_prop
    exact (hm'.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) 1))).measurable
  let L := C₀.toRealLinearMap (Measure.AddMonoidHom.continuous_of_measurable C₀ hm)
  have hlin (h : ℝ) : c h = h * c 1 := by simpa [L, C₀] using L.map_smul h (1:ℝ)
  have hall : ∀ᵐ h : ℝ, ∀ᵐ x : ℝ, r (x+h) - r x = c h := ae_of_all _ hc
  have hs : MeasurableSet {z : ℝ × ℝ | r (z.2+z.1) - r z.2 = c z.1} :=
    measurableSet_eq_fun (by fun_prop) ((show Measurable c from hm).comp measurable_fst)
  obtain ⟨z,hz⟩ := ((ae_ae_comm hs).mp hall).exists
  refine ⟨C (r z - z*c 1) + X * C (c 1), ?_⟩
  filter_upwards [aeShift hz (-z)] with x hx
  rw [show z+(x+ -z) = x by ring, hlin] at hx
  simp only [eval_add, eval_mul, eval_C, eval_X]
  linarith

/-- If every real first difference of a finite measurable function is a.e. a
polynomial, so is the function. There is no uniform degree hypothesis. -/
theorem aePoly_of_differences {f : ℝ → ℝ} (hf : Measurable f)
    (hd : ∀ h : ℝ, AEPoly (fun x ↦ f (x+h) - f x)) : AEPoly f := by
  obtain ⟨p,hp⟩ := hd 1
  obtain ⟨q,hq⟩ := unit_primitive p
  let r (x : ℝ) := f x - q.eval x
  have hper : ∀ᵐ x, r (x+1) = r x := by
    filter_upwards [hp] with x hx
    dsimp [r] at *
    linarith [hq x]
  have hr (h : ℝ) : ∃ b : ℝ, ∀ᵐ x, r (x+h) - r x = b := by
    obtain ⟨s,hs⟩ := hd h
    let P := s - q.comp (X + C h) + q
    have hP : ∀ᵐ x, r (x+h) - r x = P.eval x := by
      filter_upwards [hs] with x hx
      simp [P,r] at *
      linarith
    have per : Periodic (fun x ↦ P.eval x) 1 := by
      apply congrFun (Measure.eq_of_ae_eq (μ := volume) (f := fun x ↦ P.eval (x+1))
        (g := fun x ↦ P.eval x) ?_ (P.continuous.comp (continuous_id.add continuous_const)) P.continuous)
      filter_upwards [aeShift hP 1, hP, aeShift hper h, hper] with x a b c d
      rw [add_right_comm x 1 h, c, d] at a
      exact a.symm.trans b
    exact ⟨P.eval 0, hP.mono fun x hx ↦ hx.trans (eq_const_of_periodic_poly P per x)⟩
  obtain ⟨s,hs⟩ := aePoly_of_const_differences (hr := hf.sub q.continuous.measurable) hr
  refine ⟨s+q, ?_⟩
  filter_upwards [hs] with x hx
  change f x - q.eval x = s.eval x at hx
  simp only [eval_add]
  linarith
end

/-! ## Elimination of transverse measurable ridges -/
abbrev Plane := ℝ × ℝ

/-- Both the transverse coordinate and the normal reading use this covector. -/
def normal (v : ℝ) (q : Plane) : ℝ := q.2 - v*q.1

/-- Pullbacks of offset-null sets are plane-null (including for completed
Lebesgue measurability). This is Fubini with a translation on each time slice. -/
theorem quasiMeasurePreserving_normal (v : ℝ) : QuasiMeasurePreserving (normal v) volume volume := by
  apply QuasiMeasurePreserving.prod_of_right (by unfold normal; fun_prop)
  apply ae_of_all
  intro t
  simpa only [normal, sub_eq_add_neg] using (measurePreserving_add_right volume (-(v*t))).quasiMeasurePreserving

/-- Finite measurable intercept and slope as functions of the offset. -/
@[ext] structure Profile where
  f : ℝ → ℝ
  g : ℝ → ℝ
  mf : Measurable f
  mg : Measurable g

namespace Profile
def value (P : Profile) (v : ℝ) (q : Plane) : ℝ := P.f (normal v q) + q.1 * P.g (normal v q)

def Regular (P : Profile) : Prop := AEPoly P.f ∧ AEPoly P.g

private def nil : Profile := ⟨fun _ ↦ 0, fun _ ↦ 0, measurable_const, measurable_const⟩

/-- Coefficient pair after a translation by `s*(1,w)` minus the original pair. -/
def diff (P : Profile) (v w s : ℝ) : Profile where
  f x := P.f (x+(w-v)*s) - P.f x + s * P.g (x+(w-v)*s)
  g x := P.g (x+(w-v)*s) - P.g x
  mf := by have := P.mf; have := P.mg; fun_prop
  mg := by have := P.mg; fun_prop

private theorem value_diff (P : Profile) (v w s : ℝ) (q : Plane) :
    (P.diff v w s).value v q = P.value v (q+(s,w*s)) - P.value v q := by
  have ht : normal v (q+(s,w*s)) = normal v q+(w-v)*s := by simp [normal]; ring
  simp only [value, diff, ht, Prod.fst_add]
  ring

private theorem diff_nil (v w s : ℝ) : nil.diff v w s = nil := by ext x <;> simp [diff,nil]

private theorem diff_twice (P : Profile) (v a b : ℝ) : (P.diff v v a).diff v v b = nil := by
  ext x <;> simp [diff,nil]

/-- Both coefficients are determined modulo null sets by the plane profile. -/
private theorem regular_of_zero {P : Profile} {v : ℝ} (hz : ∀ᵐ q, P.value v q = 0) : P.Regular := by
  have hh : ∀ᵐ t : ℝ, ∀ᵐ x : ℝ, P.f x + t*P.g x = 0 := by
    filter_upwards [ae_ae_of_ae_prod hz] with t ht
    filter_upwards [aeShift ht (v*t)] with x hx
    simpa [value,normal] using hx
  obtain ⟨a,ha⟩ := hh.exists
  obtain ⟨b,hb,hab⟩ := (hh.and (ae_ne volume a)).exists
  have H : ∀ᵐ x, P.f x = 0 ∧ P.g x = 0 := by
    filter_upwards [ha,hb] with x h1 h2
    have e : (b-a)*P.g x = 0 := by linear_combination h2-h1
    have eg := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hab)
    exact ⟨by simpa [eg] using h1,eg⟩
  exact ⟨⟨0, H.mono fun _ h ↦ by simpa using h.1⟩, ⟨0,H.mono fun _ h ↦ by simpa using h.2⟩⟩

private theorem regular_of_diffs {P : Profile} {v w : ℝ} (h : w ≠ v)
    (hd : ∀ s, (P.diff v w s).Regular) : P.Regular := by
  have eqStep (k : ℝ) : (w-v)*(k/(w-v)) = k := by field_simp [sub_ne_zero.mpr h]
  have hg : AEPoly P.g := by
    apply aePoly_of_differences P.mg
    intro k
    simpa only [diff,eqStep] using (hd (k/(w-v))).2
  refine ⟨aePoly_of_differences P.mf (fun k ↦ ?_), hg⟩
  have h₁ := (hd (k/(w-v))).1
  simp only [diff,eqStep] at h₁
  simpa only [add_sub_cancel_right] using h₁.sub ((hg.shift k).const_mul (k/(w-v)))

private def Rel (P Q R : Profile) (v w u a b : ℝ) : Prop :=
  ∀ᵐ q, P.value v q = a * Q.value w q + b * R.value u q

private theorem Rel.diff {P Q R : Profile} {v w u a b : ℝ} (H : Rel P Q R v w u a b) (k s : ℝ) :
    Rel (P.diff v k s) (Q.diff w k s) (R.diff u k s) v w u a b := by
  have : (volume : Measure Plane).IsAddRightInvariant := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddRightInvariant
    infer_instance
  filter_upwards [H,aeShift H (s,k*s)] with q hq hq'
  simp only [value_diff, hq', hq]
  ring

/-- In a linear relation of three ridges, a profile transverse to both other
profiles has polynomial coefficients a.e. -/
theorem regular_of_relation {P Q R : Profile} {v w u a b : ℝ} (hw : w ≠ v) (hu : u ≠ v)
    (h : ∀ᵐ q, P.value v q = a * Q.value w q + b * R.value u q) : P.Regular := by
  apply regular_of_diffs hw; intro s
  apply regular_of_diffs hw; intro t
  apply regular_of_diffs hu; intro j
  apply regular_of_diffs hu; intro k
  apply regular_of_zero (v := v)
  have H : Rel P Q R v w u a b := h
  have H' := (((H.diff w s).diff w t).diff u j).diff u k
  simp only [diff_twice, diff_nil] at H'
  simpa only [Rel, value, nil, mul_zero, add_zero] using H'

/-- A pair of transverse tests on the very same field supplies the scalar relation. -/
theorem regular_of_three {P Q R : Profile} {Z : Plane → Plane} {v w u : ℝ}
    (hw : w ≠ v) (hu : u ≠ v) (huw : u ≠ w)
    (hvZ : ∀ᵐ q, normal v (Z q) = P.value v q)
    (hwZ : ∀ᵐ q, normal w (Z q) = Q.value w q)
    (huZ : ∀ᵐ q, normal u (Z q) = R.value u q) : P.Regular := by
  apply regular_of_relation (Q := Q) (R := R) (a := (u-v)/(u-w)) (b := (v-w)/(u-w)) hw hu
  filter_upwards [hvZ,hwZ,huZ] with q h1 h2 h3
  rw [← h1, ← h2, ← h3]
  unfold normal
  field_simp [sub_ne_zero.mpr huw]
  ring

theorem Regular.polynomial_value {P : Profile} (h : P.Regular) (v : ℝ) :
    ∃ a b : ℝ[X], ∀ᵐ q, P.value v q = a.eval (normal v q) + q.1 * b.eval (normal v q) := by
  obtain ⟨⟨a,ha⟩,b,hb⟩ := h
  refine ⟨a,b,?_⟩
  filter_upwards [(quasiMeasurePreserving_normal v).ae ha, (quasiMeasurePreserving_normal v).ae hb] with q h1 h2
  simp [value,h1,h2]
end Profile

/-! ## The four-direction symbol in a transverse chart -/
/-- Coefficients of an infinitesimal projective field, in a common linear chart
for the base and value planes. -/
structure ProjectiveField where
  e : Plane
  M : Plane →ₗ[ℝ] Plane
  L : Plane →ₗ[ℝ] ℝ

def ProjectiveField.eval (J : ProjectiveField) (q : Plane) : Plane := J.e + J.M q + J.L q • q

/-- Pull back argument and value together. In particular the shared linear
factor of the quadratic term transforms as a covector. -/
def ProjectiveField.pullback (J : ProjectiveField) (T : Plane ≃ₗ[ℝ] Plane) : ProjectiveField where
  e := T.symm J.e
  M := T.symm.toLinearMap.comp (J.M.comp T.toLinearMap)
  L := J.L.comp T.toLinearMap

theorem ProjectiveField.eval_pullback (J : ProjectiveField) (T : Plane ≃ₗ[ℝ] Plane) (q : Plane) :
    (J.pullback T).eval q = T.symm (J.eval (T q)) := by simp [eval,pullback]

def separated (A B K D : ℝ[X]) (q : Plane) : Plane :=
  (A.eval q.1 + q.2*B.eval q.1, K.eval q.2 + q.1*D.eval q.2)

/-- Ordinary, pointwise affine-normal test, with no choice of unit vector. -/
def ObliqueTest (F : Plane → Plane) (u v : ℝ) : Prop := ∀ q : Plane, ∃ a b : ℝ, ∀ s : ℝ,
  u * (F (q+(s*u,s*v))).2 - v * (F (q+(s*u,s*v))).1 = a+s*b

private theorem cancel_factor {d x : ℝ} (hd : d ≠ 0) (h : d*x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left hd

private theorem symbol {A B K D : ℝ[X]} {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ObliqueTest (separated A B K D) u v) (x y : ℝ) :
    v*(K.derivative.derivative.eval y + x*D.derivative.derivative.eval y - 2*B.derivative.eval x) +
    u*(2*D.derivative.eval y - A.derivative.derivative.eval x - y*B.derivative.derivative.eval x) = 0 := by
  obtain ⟨a,b,hab⟩ := h (x,y)
  let Xs : ℝ[X] := C x + X * C u
  let Ys : ℝ[X] := C y + X * C v
  have e : C u*(K.comp Ys + Xs*D.comp Ys) - C v*(A.comp Xs + Ys*B.comp Xs) = C a + X*C b := by
    apply Polynomial.funext
    intro t
    simpa only [Xs,Ys,separated,eval_sub,eval_mul,eval_add,eval_comp,eval_C,eval_X,
      Prod.fst_add,Prod.snd_add] using hab t
  have de := congrArg (fun p : ℝ[X] ↦ p.derivative.derivative.eval 0) e
  simp [derivative_comp, Xs,Ys] at de
  apply cancel_factor (mul_ne_zero hu hv)
  linear_combination de

private theorem slope_eq {a b : ℝ} {P : ℝ[X]} (h : ∀ t : ℝ, a+t*b = 2*P.eval t) (t : ℝ) :
    b = 2*P.derivative.eval t := by
  have e : C a + X*C b = C 2 * P := Polynomial.funext fun t ↦ by simpa only [eval_add, eval_mul, eval_C, eval_X] using h t
  simpa using congrArg (fun p : ℝ[X] ↦ p.derivative.eval t) e

private theorem eval_of_derivative_eq {P Q : ℝ[X]} (h : ∀ x, P.derivative.eval x = Q.derivative.eval x)
    (x : ℝ) : P.eval x = P.eval 0 + (Q.eval x - Q.eval 0) := by
  have e : (P-Q).derivative = 0 := Polynomial.funext fun t ↦ by simp [h]
  have he := eq_C_of_derivative_eq_zero e
  have h₀ := congrArg (Polynomial.eval 0) he
  have hx := congrArg (Polynomial.eval x) he
  simp only [eval_sub,eval_C] at h₀ hx
  linarith

private theorem affine_of_d {P : ℝ[X]} {m : ℝ} (h : ∀ x, P.derivative.eval x = m) (x : ℝ) :
    P.eval x = P.eval 0 + x*m := by
  have e := eval_of_derivative_eq (P := P) (Q := X*C m) (fun t ↦ by simpa using h t) x
  simpa only [eval_mul, eval_X, eval_C, zero_mul, sub_zero] using e

private theorem quadratic_of_dd {P : ℝ[X]} {m : ℝ} (h : ∀ x, P.derivative.derivative.eval x = 2*m) (x : ℝ) :
    P.eval x = P.eval 0 + x*P.derivative.eval 0 + x^2*m := by
  let Q := X * C (P.derivative.eval 0) + X^2 * C m
  have e (t : ℝ) : P.derivative.eval t = Q.derivative.eval t := by
    rw [affine_of_d h t]
    simp [Q]
    ring
  have H := eval_of_derivative_eq e x
  simp [Q] at H
  linarith

private def form (a b : ℝ) : Plane →ₗ[ℝ] ℝ := a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ

/-- Four actual directions suffice: the chart axes and **any** two mutually
transverse oblique directions. No prescription of their cross ratio. -/
theorem separated_projective (A B K D : ℝ[X]) {u v w z : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0) (hdet : u*z-w*v ≠ 0)
    (h₁ : ObliqueTest (separated A B K D) u v) (h₂ : ObliqueTest (separated A B K D) w z) :
    ∃ J : ProjectiveField, separated A B K D = J.eval := by
  have hess (x y : ℝ) :
      A.derivative.derivative.eval x + y*B.derivative.derivative.eval x = 2*D.derivative.eval y ∧
      K.derivative.derivative.eval y + x*D.derivative.derivative.eval y = 2*B.derivative.eval x := by
    have e := symbol hu hv h₁ x y
    have f := symbol hw hz h₂ x y
    constructor <;> apply sub_eq_zero.mp <;>
      apply cancel_factor hdet
    · linear_combination v*f-z*e
    · linear_combination u*f-w*e
  have zeroes (x y : ℝ) : B.derivative.derivative.eval x = 0 ∧ D.derivative.derivative.eval y = 0 := by
    have h := slope_eq (fun t ↦ (hess x t).1) y
    have k := slope_eq (fun t ↦ (hess t y).2) x
    constructor <;> linarith
  have hB (x : ℝ) : B.derivative.eval x = B.derivative.eval 0 := by
    simpa using affine_of_d (fun t ↦ (zeroes t 0).1) x
  have hD (y : ℝ) : D.derivative.eval y = D.derivative.eval 0 := by
    simpa using affine_of_d (fun t ↦ (zeroes 0 t).2) y
  have hA (x : ℝ) : A.derivative.derivative.eval x = 2*D.derivative.eval 0 := by simpa using (hess x 0).1
  have hK (y : ℝ) : K.derivative.derivative.eval y = 2*B.derivative.eval 0 := by simpa using (hess 0 y).2
  refine ⟨⟨(A.eval 0, K.eval 0), (form (A.derivative.eval 0) (B.eval 0)).prod
    (form (D.eval 0) (K.derivative.eval 0)), form (D.derivative.eval 0) (B.derivative.eval 0)⟩,?_⟩
  funext ⟨x,y⟩
  apply Prod.ext
  · change A.eval x + y*B.eval x = A.eval 0 + (A.derivative.eval 0*x+B.eval 0*y) +
      (D.derivative.eval 0*x+B.derivative.eval 0*y)*x
    rw [quadratic_of_dd hA x, affine_of_d hB x]; ring
  · change K.eval y + x*D.eval y = K.eval 0 + (D.eval 0*x+K.derivative.eval 0*y) +
      (D.derivative.eval 0*x+B.derivative.eval 0*y)*y
    rw [quadratic_of_dd hK y, affine_of_d hD y]; ring

/-! ## Four-slope analytic rigidity -/
/-- Expansion on the lab time and height axes, for either components or covectors. -/
theorem linear_coordinates {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Plane →ₗ[ℝ] E) (q : Plane) : A q = q.1 • A (1,0) + q.2 • A (0,1) := by
  have h : q = q.1 • ((1,0) : Plane) + q.2 • ((0,1) : Plane) := by ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]

/-- Two transverse normals as a linear chart, for positions and vectors alike. -/
def normalChart (v w : ℝ) (h : w ≠ v) : Plane ≃ₗ[ℝ] Plane where
  toFun q := (normal v q, normal w q)
  invFun p := ((p.1-p.2)/(w-v), p.1 + v*((p.1-p.2)/(w-v)))
  left_inv q := by apply Prod.ext <;> dsimp [normal] <;> field_simp [sub_ne_zero.mpr h] <;> ring
  right_inv p := by apply Prod.ext <;> dsimp [normal] <;> field_simp [sub_ne_zero.mpr h] <;> ring
  map_add' p q := by apply Prod.ext <;> simp [normal] <;> ring
  map_smul' a q := by apply Prod.ext <;> simp [normal] <;> ring

private theorem normalChart_shift (v w : ℝ) (h : w ≠ v) (q : Plane) (k s : ℝ) :
    normalChart v w h (q+(s,s*k)) = normalChart v w h q + (s*(k-v),s*(k-w)) := by
  apply Prod.ext <;> simp [normalChart, normal] <;> ring

private def reading (v : ℝ) (a b : ℝ[X]) (q : Plane) := a.eval (normal v q) + q.1*b.eval (normal v q)

private theorem continuous_reading (v : ℝ) (a b : ℝ[X]) : Continuous (reading v a b) := by
  unfold reading normal
  fun_prop

private theorem polynomial_readings {v : Fin 4 → ℝ} (hv : Function.Injective v)
    {Z : Plane → Plane} {P : Fin 4 → Profile} (h : ∀ i, ∀ᵐ q, normal (v i) (Z q) = (P i).value (v i) q) :
    ∃ a b : Fin 4 → ℝ[X], ∀ i, ∀ᵐ q, normal (v i) (Z q) = reading (v i) (a i) (b i) q := by
  have step (i j k : Fin 4) (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) :=
    Profile.regular_of_three (hv.ne hji) (hv.ne hki) (hv.ne hkj) (h i) (h j) (h k)
  have H (i : Fin 4) : (P i).Regular := by
    fin_cases i
    · exact step 0 1 2 (by decide) (by decide) (by decide)
    · exact step 1 0 2 (by decide) (by decide) (by decide)
    · exact step 2 0 1 (by decide) (by decide) (by decide)
    · exact step 3 0 1 (by decide) (by decide) (by decide)
  choose a b hab using fun i ↦ (H i).polynomial_value (v i)
  refine ⟨a,b,fun i ↦ ?_⟩
  filter_upwards [h i,hab i] with q hq hq' using hq.trans hq'

/-- Bundled-profile interface. Projective coefficients are returned in the
original lab chart, not in coordinates depending on the velocities. -/
theorem projective_of_profiles {v : Fin 4 → ℝ} (hv : Function.Injective v)
    {Z : Plane → Plane} {P : Fin 4 → Profile}
    (h : ∀ i, ∀ᵐ q, normal (v i) (Z q) = (P i).value (v i) q) :
    ∃ J : ProjectiveField, Z =ᵐ[volume] J.eval := by
  obtain ⟨a,b,H⟩ := polynomial_readings hv h
  let r (i : Fin 4) := reading (v i) (a i) (b i)
  have hr (i : Fin 4) : Continuous (r i) := continuous_reading ..
  have compat (i : Fin 4) (q : Plane) :
      (v i-v 0)*r 1 q - (v i-v 1)*r 0 q = (v 1-v 0)*r i q := by
    apply congrFun (Measure.eq_of_ae_eq (μ := volume) (f := fun q ↦ (v i-v 0)*r 1 q - (v i-v 1)*r 0 q)
      (g := fun q ↦ (v 1-v 0)*r i q) ?_ (by fun_prop) (by fun_prop)) q
    filter_upwards [H 0,H 1,H i] with p h0 h1 hi
    dsimp only [r]
    rw [← h0, ← h1, ← hi]
    unfold normal; ring
  have h10 : v 1 ≠ v 0 := hv.ne (by decide)
  let T := normalChart (v 0) (v 1) h10
  let m := (v 1-v 0)⁻¹
  let A := a 0 + X * C m * b 0
  let B := -(C m * b 0)
  let K := a 1 - X * C m * b 1
  let D := C m * b 1
  let F := separated A B K D
  have ht (q : Plane) : (normal (v 0) q - normal (v 1) q)*m = q.1 := by
    dsimp [normal,m]; field_simp [sub_ne_zero.mpr h10]; ring
  have hF (q : Plane) : F (T q) = (r 0 q,r 1 q) := by
    apply Prod.ext
    · change A.eval (normal (v 0) q) + normal (v 1) q*B.eval (normal (v 0) q) = r 0 q
      simp only [A,B,r,reading,eval_add,eval_neg,eval_mul,eval_X,eval_C]
      linear_combination (b 0).eval (normal (v 0) q) * ht q
    · change K.eval (normal (v 1) q) + normal (v 0) q*D.eval (normal (v 1) q) = r 1 q
      simp only [K,D,r,reading,eval_sub,eval_mul,eval_X,eval_C]
      linear_combination (b 1).eval (normal (v 1) q) * ht q
  have test (i : Fin 4) : ObliqueTest F (v i-v 0) (v i-v 1) := by
    intro z
    let q := T.symm z
    refine ⟨(v 1-v 0)*r i q,(v 1-v 0)*(b i).eval (normal (v i) q),fun s ↦ ?_⟩
    have hz : T q = z := T.apply_symm_apply _
    have e : T (q+(s,s*v i)) = z+(s*(v i-v 0),s*(v i-v 1)) := (normalChart_shift _ _ h10 q (v i) s).trans (by rw [← hz])
    rw [← e,hF,compat]
    have off : normal (v i) (q+(s,s*v i)) = normal (v i) q := by simp [normal]; ring
    simp only [r,reading,off,Prod.fst_add]; ring
  have det : (v 2-v 0)*(v 3-v 1) - (v 3-v 0)*(v 2-v 1) ≠ 0 := by
    convert! mul_ne_zero (sub_ne_zero.mpr h10) (sub_ne_zero.mpr (hv.ne (by decide : (3:Fin 4) ≠ 2))) using 1; ring
  obtain ⟨J,hJ⟩ := separated_projective A B K D (sub_ne_zero.mpr (hv.ne (by decide)))
    (sub_ne_zero.mpr (hv.ne (by decide))) (sub_ne_zero.mpr (hv.ne (by decide)))
    (sub_ne_zero.mpr (hv.ne (by decide))) det (test 2) (test 3)
  change F = J.eval at hJ
  refine ⟨J.pullback T, ?_⟩
  filter_upwards [H 0,H 1] with q h0 h1
  rw [J.eval_pullback]
  apply T.injective
  rw [T.apply_symm_apply, ← hJ, hF]
  exact Prod.ext h0 h1

/-- **Four-slope rigidity.** Finite a.e.-measurable ridge data give one global
infinitesimal projective field, up to plane Lebesgue-null sets. Measurability
of `Z` need not be supplied: two of its normal readings already determine it a.e. -/
theorem ae_eq_projective_of_four_slopes {v : Fin 4 → ℝ} (hv : Function.Injective v)
    {Z : Plane → Plane} {f g : Fin 4 → ℝ → ℝ}
    (hf : ∀ i, AEMeasurable (f i) volume) (hg : ∀ i, AEMeasurable (g i) volume)
    (h : ∀ i, ∀ᵐ q : Plane, normal (v i) (Z q) = f i (normal (v i) q) + q.1*g i (normal (v i) q)) :
    ∃ (e : Plane) (M : Plane →ₗ[ℝ] Plane) (L : Plane →ₗ[ℝ] ℝ),
      Z =ᵐ[volume] fun q ↦ e + M q + L q • q := by
  let P (i : Fin 4) : Profile := ⟨(hf i).mk _,(hg i).mk _,(hf i).measurable_mk,(hg i).measurable_mk⟩
  have H (i : Fin 4) : ∀ᵐ q, normal (v i) (Z q) = (P i).value (v i) q := by
    filter_upwards [h i, (quasiMeasurePreserving_normal (v i)).ae (hf i).ae_eq_mk,
      (quasiMeasurePreserving_normal (v i)).ae (hg i).ae_eq_mk] with q hq h1 h2
    simpa only [P,Profile.value,← h1,← h2] using hq
  obtain ⟨J,hJ⟩ := projective_of_profiles hv H
  exact ⟨J.e,J.M,J.L,hJ⟩

/-- Fubini in physical line coordinates `(offset,time)` for a measurable plane test. -/
theorem ae_iff_ae_lines (v : ℝ) {p : Plane → Prop} (hm : MeasurableSet {q | p q}) :
    (∀ᵐ q, p q) ↔ ∀ᵐ x : ℝ, ∀ᵐ t : ℝ, p (t,x+v*t) := by
  have hs : MeasurableSet {q : Plane | p (q.1, q.2+v*q.1)} := hm.preimage (by fun_prop)
  rw [← ae_ae_comm (p := fun t x : ℝ ↦ p (t,x+v*t)) hs]
  constructor
  · intro h
    filter_upwards [ae_ae_of_ae_prod h] with t ht using aeShift ht (v*t)
  · intro h
    apply (ae_prod_iff_ae_ae hm).mpr
    filter_upwards [h] with t ht
    simpa using aeShift ht (-(v*t))

/-- Completed-measure variant, obtained by measurable inner and outer
representatives. No evaluation on a prescribed exceptional line. -/
theorem ae_iff_ae_lines₀ (v : ℝ) {p : Plane → Prop} (hm : NullMeasurableSet {q | p q} volume) :
    (∀ᵐ q, p q) ↔ ∀ᵐ x : ℝ, ∀ᵐ t : ℝ, p (t,x+v*t) := by
  constructor
  · intro H
    obtain ⟨s,sub,ms,he⟩ := hm.exists_measurable_subset_ae_eq
    have hs : ∀ᵐ q, q ∈ s := by filter_upwards [H,he.mem_iff] with q h e using e.mpr h
    exact ((ae_iff_ae_lines (p := fun q ↦ q ∈ s) v ms).mp hs).mono fun _ hx ↦ hx.mono fun _ ht ↦ sub ht
  · intro H
    obtain ⟨s,sub,ms,he⟩ := hm.exists_measurable_superset_ae_eq
    have hs := (ae_iff_ae_lines (p := fun q ↦ q ∈ s) v ms).mpr
      (H.mono fun _ hx ↦ hx.mono fun _ ht ↦ sub ht)
    filter_upwards [hs,he.mem_iff] with q h e using e.mp h

end

/-! ## Ordinary bivariate polynomials for the projective normal form -/
open MvPolynomial

def formPoly (A : Plane →ₗ[ℝ] ℝ) : MvPolynomial (Fin 2) ℝ := X 0 * C (A (1,0)) + X 1 * C (A (0,1))

private theorem formPoly_eval (A : Plane →ₗ[ℝ] ℝ) (q : Plane) :
    eval ![q.1,q.2] (formPoly A) = A q := by rw [linear_coordinates A q]; simp [formPoly]

private theorem formPoly_degree (A : Plane →ₗ[ℝ] ℝ) : (formPoly A).totalDegree ≤ 1 := by
  apply (totalDegree_add ..).trans (max_le ?_ ?_)
  all_goals apply (totalDegree_mul ..).trans; simp

/-- Polynomial representing any scalar linear reading of the field. -/
def ProjectiveField.scalarPolynomial (J : ProjectiveField) (N : Plane →ₗ[ℝ] ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (N J.e) + formPoly (N.comp J.M) + formPoly J.L * formPoly N

theorem ProjectiveField.scalarPolynomial_eval (J : ProjectiveField) (N : Plane →ₗ[ℝ] ℝ) (q : Plane) :
    MvPolynomial.eval ![q.1,q.2] (J.scalarPolynomial N) = N (J.eval q) := by
  simp [scalarPolynomial, formPoly_eval, ProjectiveField.eval]

theorem ProjectiveField.scalarPolynomial_degree (J : ProjectiveField) (N : Plane →ₗ[ℝ] ℝ) :
    (J.scalarPolynomial N).totalDegree ≤ 2 := by
  apply (totalDegree_add ..).trans (max_le ?_ ?_)
  · apply (totalDegree_add ..).trans (max_le ?_ (le_trans (formPoly_degree _) (by decide)))
    simp
  · exact (totalDegree_mul ..).trans (add_le_add (formPoly_degree _) (formPoly_degree _))

/-- Total degree, not merely separate degree in each variable. -/
theorem ae_eq_polynomial_of_four_slopes {v : Fin 4 → ℝ} (hv : Function.Injective v)
    {Z : Plane → Plane} {f g : Fin 4 → ℝ → ℝ}
    (hf : ∀ i, AEMeasurable (f i) volume) (hg : ∀ i, AEMeasurable (g i) volume)
    (h : ∀ i, ∀ᵐ q : Plane, normal (v i) (Z q) = f i (normal (v i) q) + q.1*g i (normal (v i) q)) :
    ∃ p r : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ 2 ∧ r.totalDegree ≤ 2 ∧
      Z =ᵐ[volume] fun q ↦ (MvPolynomial.eval ![q.1,q.2] p, MvPolynomial.eval ![q.1,q.2] r) := by
  obtain ⟨e,M,L,hJ⟩ := ae_eq_projective_of_four_slopes hv hf hg h
  let J : ProjectiveField := ⟨e,M,L⟩
  refine ⟨J.scalarPolynomial (LinearMap.fst ℝ ℝ ℝ), J.scalarPolynomial (LinearMap.snd ℝ ℝ ℝ),
    J.scalarPolynomial_degree _, J.scalarPolynomial_degree _, ?_⟩
  filter_upwards [hJ] with q hq
  simpa only [J.scalarPolynomial_eval, LinearMap.fst_apply, LinearMap.snd_apply] using! hq
end E101.Ridge
