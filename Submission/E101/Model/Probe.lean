/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Stationary.JetSample
public import Submission.E101.Process.Marked

@[expose] public noncomputable section

/-! # Shared conditional law at one unmarked two-port crossing

After forgetting the microscopic base, keep one compact coefficient state
and its two actual (compact) scalar readouts. The coupling need not be
unique at a blind direction, and no measurable choice of these pointwise
couplings is required for the identification test. The two marginals,
unlike the joint coupling, are specified in advance by kernels.
-/
namespace E101.Model
open MeasureTheory ProbabilityTheory Set Radial Stationary
abbrev Coeff := FitLaw.Coeff
abbrev Plane := ℝ × ℝ

/-- Dot a fixed feature vector with a coefficient. -/
def linearRead {b : ℕ} (z : Coeff b) : Coeff b →ₗ[ℝ] ℝ where
  toFun c := dotProduct z c
  map_add' _ _ := dotProduct_add ..
  map_smul' _ _ := dotProduct_smul ..

/-- Scalar marginals are independent when the two *whole lists* are
multiplied. The coefficient need not be independent of its readouts. -/
structure CoupledReadings {b : ℕ} (z z' : Coeff b) (K : Measure (Fiber (Coeff b)))
    (m m' : Measure JetSample.Scalar) : Prop where
  exists_law : ∃ ξ : Measure (PairState (Coeff b)), ξ.fst = K ∧ ξ.snd = m.prod m' ∧
    ∀ᵐ t ∂ξ, PairReads (linearRead z) (linearRead z') t

section
variable {R : Type*} [MeasurableSpace R] {A : Fin 4 → Type*} [∀ i, MeasurableSpace (A i)] {b : ℕ}

/-- All pair statements refer to the full product of *static mark* laws,
not to a sampling from the four witnesses of a single designated point. -/
def PairCouplings (S : FitLaw.RowLaw R A b) (hs : ∀ i, Measurable (S.speed i))
    (K : Kernel Plane (Fiber (Coeff b))) (L : ∀ i, Kernel (ℝ × A i) JetSample.Jet) : Prop :=
  ∀ i j, i < j → ∀ᵐ u ∂(volume : Measure Plane).prod ((S.μ i).prod (S.μ j)),
    CoupledReadings (S.feature i u.2.1) (S.feature j u.2.2) (K u.1)
      (JetSample.scalarAt (hs i) (L i) (u.1,u.2.1)) (JetSample.scalarAt (hs j) (L j) (u.1,u.2.2))

/-- Conditional carrier hypothesis after a whole-row thinning. The
feature on a port has no mass on any proper linear subspace of *its*
carrier, not necessarily on proper subspaces of the entire feature space. -/
structure PureCarriers (S : FitLaw.RowLaw R A b) where
  carrier : Fin 4 → Submodule ℝ (Coeff b)
  mem_ae : ∀ i, ∀ᵐ a ∂S.μ i, S.feature i a ∈ carrier i
  null_or_all : ∀ i (e : Coeff b), (∀ a ∈ carrier i, dotProduct a e = 0) ∨
      ∀ᵐ a ∂S.μ i, dotProduct (S.feature i a) e ≠ 0
  pairs_span : ∀ i j, i ≠ j → carrier i ⊔ carrier j = ⊤
end

/-! # Simultaneous probes of all actual two-wire intersections

Append to the moving coefficient one compact array of scalar pairs. At its
finite source the array is filled from one frozen motion by evaluating both
wires at the exact time of their crossing. At any origin change the readings
move by *reindexing*: they are not evaluations at the new origin. Appending
this compact fiber avoids any continuity claim at a blind scalar projection.
-/
open Process Scenery E101.Bundle
abbrev PairTags := (Flag × Flag) → JetSample.Scalar × JetSample.Scalar
abbrev Probed (r : ℕ) := Fiber (Coeff r) × PairTags

def tagShift (g : Cell) (a : PairTags) : PairTags := fun ij => a (Code.moveFlag g ij.1,Code.moveFlag g ij.2)

@[fun_prop] theorem continuous_tagShift (g : Cell) : Continuous (tagShift g) :=
  continuous_pi fun ij => continuous_apply (Code.moveFlag g ij.1,Code.moveFlag g ij.2)

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {r b : ℕ}

def probedCocycle (F : ProfileFrame Ω r) : Cocycle Ω (Probed r) where
  transport g z := ⟨fun a => (F.radialCocycle.transport g z a.1,tagShift g a.2),
    ((F.radialCocycle.transport g z).continuous.comp continuous_fst).prodMk ((continuous_tagShift g).comp continuous_snd)⟩
  zero z a := Prod.ext (F.radialCocycle.zero z a.1) (funext fun ij => by simp [tagShift])
  add g h z a := Prod.ext (F.radialCocycle.add g h z a.1) (funext fun ij => by
    change tagShift (g+h) a.2 ij = tagShift g (tagShift h a.2) ij
    simp only [tagShift,Code.moveFlag_add])
  meas g a := (F.radialCocycle.meas g a.1).prodMk measurable_const

/-- Linear reading in the *local* profile coordinates. -/
def atTimeRead (F : ProfileFrame Ω r) (z : Ω) (i : Flag) (t : ℝ) : Coeff r →ₗ[ℝ] ℝ :=
  ((LinearMap.proj (R := ℝ) (i,0)).comp (F.synth z)) + t • ((LinearMap.proj (R := ℝ) (i,1)).comp (F.synth z))

@[simp] theorem atTimeRead_apply (F : ProfileFrame Ω r) (z : Ω) (i : Flag) (t : ℝ) (c : Coeff r) :
    atTimeRead F z i t c = F.atTime z c i t := rfl

variable {μ : Measure Ω} {X : Ω → Code} {A : Role → Type*} [∀ i, MeasurableSpace (A i)]

/-- A compact presentation of the constant part of the polynomial gauge.
The domain is a fixed coefficient chart (the same for all four roles).
Both finite data and the possibly blind boundary are compared. -/
structure ConstantChart (M : StaticMarks μ X A) (φ : ∀ k, A k → Coeff b) (F : ProfileFrame Ω r) where
  put : Ω → C(Fiber (Coeff b),Fiber (Coeff r))
  meas : ∀ c, Measurable fun z => put z c
  take : Ω → Fiber (Coeff r) → Fiber (Coeff b)
  mTake : Measurable (Function.uncurry take)
  leftInv : ∀ᵐ z ∂μ, Function.LeftInverse (take z) (put z)
  reads : ∀ᵐ z ∂μ, ∀ (i : Flag), (X z).live i.1 = true → ∀ (t : ℝ) (c : Fiber (Coeff b)) (y : JetSample.Scalar),
    Reads (atTimeRead F z i t) (put z c) y ↔ Reads (linearRead (φ i.2 (M.mark z i.1 i.2))) c y
  finite_height : ∀ᵐ z ∂μ, ∀ c, 0 < height (put z c) ↔ 0 < height c

/-- Tested only on the coefficient marginal of the enlarged scenery law;
no independence of the auxiliary pair readings is being assumed. -/
def HasConstantMarginal {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b} {F : ProfileFrame Ω r}
    (C : ConstantChart M φ F) (κ : Kernel Plane (Ω × Probed r)) (K : Kernel Plane (Fiber (Coeff b))) : Prop :=
  ∀ᵐ q ∂volume, (κ q).map (fun u => (u.1,u.2.1)) = (μ.prod (K q)).map (fun t => (t.1,C.put t.1 t.2))

end E101.Model
