/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.FieldTheory.Differential.Basic
public import Submission.E101.Linear.Gram

@[expose] public noncomputable section

/-!
# Detecting a transcendental value by a derivation

The derivations here are algebraic, with no continuity assumption. In a
characteristic-zero field extension `K/k`, a transcendental `y` can be included
in a transcendence basis. Differentiate in that one variable and extend from
the polynomial subalgebra to `K`: localization followed by a separable
algebraic extension is formally étale. Kähler base change gives the extension
even when neither the basis nor the algebraic extension is finite.
-/

namespace E101.Critical
open MvPolynomial

/-- Kähler base change extends an `R`-derivation with values in `T` across a
formally étale extension `T/S`, without changing its values on `S`. -/
theorem exists_derivation_of_formallyEtale {R S T : Type*}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [Algebra.FormallyEtale S T] (d : Derivation R S T) :
    ∃ D : Derivation R T T, ∀ s, D (algebraMap S T s) = d s := by
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T
  let f := (d.liftKaehlerDifferential.liftBaseChange T).comp e.symm.toLinearMap
  refine ⟨f.compDer (KaehlerDifferential.D R T), fun s => ?_⟩
  change d.liftKaehlerDifferential.liftBaseChange T
    (e.symm (KaehlerDifferential.D R T (algebraMap S T s))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_one_tmul, Derivation.liftKaehlerDifferential_comp_D]

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero k]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- A single basis direction, extended to the entire ambient field. -/
theorem exists_derivation_of_transcendental {y : K} (hy : Transcendental k y) :
    ∃ D : Derivation k K K, D y = 1 := by
  classical
  have hsingle : AlgebraicIndepOn k id {y} :=
    (algebraicIndependent_singleton_iff (i := (⟨y, rfl⟩ : ({y} : Set K)))).mpr hy
  obtain ⟨s, hys, hs⟩ := exists_isTranscendenceBasis_superset hsingle
  let i : s := ⟨y, hys rfl⟩
  let A := Algebra.adjoin k (Set.range ((↑) : s → K))
  let B := IntermediateField.adjoin k (Set.range ((↑) : s → K))
  have : Algebra.IsAlgebraic B K := hs.isAlgebraic_field
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap k B).injective
  have : Algebra.FormallyEtale A B := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyEtale B K := .of_isSeparable B K
  have : Algebra.FormallyEtale A K := .comp A B K
  let e := hs.1.aevalEquiv
  let d : Derivation k A A := Derivation.liftOfSurjective (f := e) e.surjective
    (d := pderiv i) (by intro p hp; simp [e.injective (hp.trans (map_zero e).symm)])
  obtain ⟨D, hD⟩ := exists_derivation_of_formallyEtale ((Algebra.linearMap A K).compDer d)
  refine ⟨D, ?_⟩
  have he : algebraMap A K (e (X i)) = y := (hs.1.algebraMap_aevalEquiv _).trans (aeval_X _ _)
  rw [← he, hD]
  change algebraMap A K (d (e (X i))) = 1
  simp [d]

/-- The common kernel of the `k`-derivations of `K` is the relative algebraic
closure of `k` in `K`. The reverse implication is the critical-value test. -/
theorem isAlgebraic_iff_forall_derivation_eq_zero (y : K) :
    IsAlgebraic k y ↔ ∀ D : Derivation k K K, D y = 0 := by
  constructor
  · intro hy D
    have h := D.map_aeval (minpoly k y) y
    rw [minpoly.aeval, map_zero, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      ((minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval k y))
  · intro h
    by_contra hy
    obtain ⟨D, hD⟩ := exists_derivation_of_transcendental hy
    exact zero_ne_one ((h D).symm.trans hD)

/-! ## Signed comparison periods -/
/-- A finite closed comparison walk, including its closing edge. -/
structure ComparisonCycle (W : Type*) (n : ℕ) where
  wire : Fin n → W
  third : Fin n → W

namespace ComparisonCycle
variable {W k K ι ρ : Type*} {n : ℕ} [Field K]
variable (c : ComparisonCycle W n)

/-- Target wire of the oriented comparison at `e`. -/
def target (e : Fin n) : W := c.wire (finRotate n e)

/-- Both differences are units: in particular reversed comparisons are legal. -/
def Regular (v : W → K) : Prop := ∀ e,
  v (c.wire e) ≠ v (c.third e) ∧ v (c.target e) ≠ v (c.third e)

/-- The actual signed affine comparison `(vᵢ-vₖ)/(vⱼ-vₖ)`. -/
def gain (v : W → K) (e : Fin n) : K := (v (c.wire e) - v (c.third e)) / (v (c.target e) - v (c.third e))

/-- Signed product around the closed output walk. -/
def period (v : W → K) : K := ∏ e, c.gain v e

/-- Edge logarithmic derivative in angular motion `a` (not an analytic log). -/
def edgeLog (v a : W → K) (e : Fin n) : K :=
  (a (c.wire e) - a (c.third e)) / (v (c.wire e) - v (c.third e)) -
    (a (c.target e) - a (c.third e)) / (v (c.target e) - v (c.third e))

/-- One scalar per wire for this motion, not independent scalars per flag. -/
def HasWirePotential (v a : W → K) : Prop :=
  ∃ s : W → K, ∀ e, c.edgeLog v a e = s (c.target e) - s (c.wire e)

theorem gain_ne_zero {v : W → K} (hr : c.Regular v) (e : Fin n) : c.gain v e ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (hr e).1) (sub_ne_zero.mpr (hr e).2)

theorem period_ne_zero {v : W → K} (hr : c.Regular v) : c.period v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun e _ => c.gain_ne_zero hr e

theorem sum_edgeLog_eq_zero {v a : W → K} (hs : c.HasWirePotential v a) :
    ∑ e, c.edgeLog v a e = 0 := by
  obtain ⟨s, hs⟩ := hs
  simp_rw [hs, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (finRotate n) (s ∘ c.wire))

variable [Field k] [Algebra k K]

theorem derivation_gain_div_gain (D : Derivation k K K) {v : W → K} (hr : c.Regular v)
    (e : Fin n) : D (c.gain v e) / c.gain v e = c.edgeLog v (D ∘ v) e := by
  let : Differential K := ⟨D.restrictScalars ℤ⟩
  simpa [Differential.logDeriv, gain, edgeLog, Function.comp_def] using!
    Differential.logDeriv_div _ _ (sub_ne_zero.mpr (hr e).1) (sub_ne_zero.mpr (hr e).2)

/-- The logarithmic derivative of the *actual period* is the sum of the edge
readings; no formal expression for a product derivative is assumed. -/
theorem derivation_period_div_period (D : Derivation k K K) {v : W → K} (hr : c.Regular v) :
    D (c.period v) / c.period v = ∑ e, c.edgeLog v (D ∘ v) e := by
  let : Differential K := ⟨D.restrictScalars ℤ⟩
  calc
    _ = ∑ e, D (c.gain v e) / c.gain v e :=
      Differential.logDeriv_prod _ _ _ fun e _ => c.gain_ne_zero hr e
    _ = _ := Finset.sum_congr rfl fun e _ => c.derivation_gain_div_gain D hr e

/-- Every detecting derivation would give a nonzero period derivative,
whereas a wire potential makes the edge sum telescope. -/
theorem isAlgebraic_period_of_derivation_potential [CharZero k] {v : W → K} (hr : c.Regular v)
    (hs : ∀ D : Derivation k K K, c.HasWirePotential v (D ∘ v)) : IsAlgebraic k (c.period v) := by
  apply (isAlgebraic_iff_forall_derivation_eq_zero _).mpr
  intro D
  exact (div_eq_zero_iff.mp ((c.derivation_period_div_period D hr).trans
    (c.sum_edgeLog_eq_zero (hs D)))).resolve_right (c.period_ne_zero hr)
end ComparisonCycle

/-! ## Critical readings of time/offset incidence profiles -/

variable {ι σ : Type*}

/-- Lab tuple in the column order of `Gram.fourJacobian`. -/
def labCoords (h v : ι → ℝ) (ij : ι × Fin 2) : ℝ := ![h ij.1, v ij.1] ij.2

/-- All extendible profiles of this parent (arbitrarily many wires and sites).
The two site coefficients need not be stationary or chosen canonically. -/
def ProfileCompatible (L : σ → Fin 4 ↪ ι) (v : ι → ℝ) (t : σ → ℝ)
    (w : ι × Fin 2 → ℝ) : Prop := ∀ s, ∃ b a : ℝ, ∀ j,
  w (L s j,0) + t s * w (L s j,1) = b + a * v (L s j)

variable (L : σ → Fin 4 ↪ ι) (h v : ι → ℝ) (t y : σ → ℝ)
variable (hinc : ∀ s j, y s = h (L s j) + v (L s j) * t s)
include hinc

/-- A single derivation gives one simultaneous motion on the entire lab. -/
theorem derivation_profileCompatible (D : Derivation ℚ ℝ ℝ) :
    ProfileCompatible L v t (D ∘ labCoords h v) := by
  intro s
  refine ⟨D (y s), -D (t s), fun j => ?_⟩
  have he := congrArg D (hinc s j)
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at he
  change D (h (L s j)) + t s * D (v (L s j)) = D (y s) + -D (t s) * v (L s j)
  rw [he]
  ring

/-- The model-audit closed-product step: the walk is finite, the parent need
not be. Its wire potential may depend on the tested parent motion. -/
theorem isAlgebraic_period_of_profile_potential {n : ℕ} (c : ComparisonCycle ι n)
    (hr : c.Regular v) (hs : ∀ w, ProfileCompatible L v t w →
      c.HasWirePotential v (fun i => w (i,1))) : IsAlgebraic ℚ (c.period v) :=
  c.isAlgebraic_period_of_derivation_potential hr fun D =>
    hs _ (derivation_profileCompatible L h v t y hinc D)
end E101.Critical
