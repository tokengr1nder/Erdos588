/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.Tactic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Dynamics.Ergodic.Extreme
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public noncomputable section

/-!
# A finite Gram bound over the reals

The nullity is that of ordinary matrix-vector multiplication, but the singular
value hypothesis uses the Euclidean (not the sup) norm. Bessel's inequality
applied to each error row pays for an entire orthonormal family at once.
-/

namespace E101.Gram
open Finset Matrix
open WithLp
section
variable {ρ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ordinary real kernel dimension. -/
abbrev nullity (J : Matrix ρ ι ℝ) := Module.finrank ℝ (LinearMap.ker J.mulVecLin)

private lemma nullity_eq_euclidean (J : Matrix ρ ι ℝ) :
    nullity J = Module.finrank ℝ (LinearMap.ker J.toEuclideanLin) := by
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  apply (e.ofSubmodules _ _ ?_).finrank_eq
  ext x
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
  change J *ᵥ ofLp x = 0 ↔ toLp 2 (J *ᵥ ofLp x) = 0
  simp

/-- A quadratic-form lower bound implies a lower singular-value bound. The input
is written in ordinary coordinates so that block estimates can simply be summed. -/
theorem coercive_of_quadratic (D : Matrix ι ι ℝ) {c : ℝ}
    (h : ∀ x : ι → ℝ, c * (∑ j, x j ^ 2) ≤ x ⬝ᵥ (D *ᵥ x))
    (x : EuclideanSpace ℝ ι) : c * ‖x‖ ≤ ‖D.toEuclideanLin x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h' := h (ofLp x)
  change c * (∑ j, x j ^ 2) ≤ _ at h'
  rw [← EuclideanSpace.real_norm_sq_eq] at h'
  have hinner : inner ℝ (D.toEuclideanLin x) x = ofLp x ⬝ᵥ (D *ᵥ ofLp x) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLin'_apply]
  rw [← hinner] at h'
  have hx' := h'.trans (real_inner_le_norm (D.toEuclideanLin x) x)
  rw [sq, ← mul_assoc] at hx'
  exact le_of_mul_le_mul_right hx' (norm_pos_iff.mpr hx)

variable [Fintype ρ]

/-- Frobenius-squared budget for the real kernel. No invertibility, symmetry of
`D`, or sign assumption on the entries of `E` is needed. -/
theorem nullity_mul_sq_le_frobenius (J : Matrix ρ ι ℝ) (D E : Matrix ι ι ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hGram : Jᵀ * J = D + E)
    (hD : ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ≤ ‖D.toEuclideanLin x‖) :
    (nullity J : ℝ) * c ^ 2 ≤ ∑ i, ∑ j, E i j ^ 2 := by
  classical
  let K := LinearMap.ker J.toEuclideanLin
  let b := stdOrthonormalBasis ℝ K
  let v : Fin (Module.finrank ℝ K) → EuclideanSpace ℝ ι := fun a => b a
  have hv : Orthonormal ℝ v := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hunit (a) : c ^ 2 ≤ ‖E.toEuclideanLin (v a)‖ ^ 2 := by
    have hker : J.toEuclideanLin (v a) = 0 := (b a).property
    have heq := congrArg (fun A : Matrix ι ι ℝ => toLpLin 2 2 A (v a)) hGram
    simp only [toLpLin_mul_same, LinearMap.comp_apply, hker, map_zero, map_add,
      LinearMap.add_apply] at heq
    have hneg : D.toEuclideanLin (v a) = - E.toEuclideanLin (v a) := eq_neg_of_add_eq_zero_left heq.symm
    have h := hD (v a)
    rw [hv.norm_eq_one, mul_one, hneg, norm_neg] at h
    exact pow_le_pow_left₀ hc h 2
  have hrow (i : ι) : (∑ a, (E.toEuclideanLin (v a) i) ^ 2) ≤ ∑ j, E i j ^ 2 := by
    let row : EuclideanSpace ℝ ι := toLp 2 (E i)
    have hinner (a) : inner ℝ (v a) row = E.toEuclideanLin (v a) i := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, row, toLpLin_apply, mulVec]
    simpa only [hinner, Real.norm_eq_abs, sq_abs, EuclideanSpace.real_norm_sq_eq] using
      hv.sum_inner_products_le (s := univ) row
  rw [nullity_eq_euclidean]
  calc
    _ = ∑ _a : Fin (Module.finrank ℝ K), c ^ 2 := by simp [K]
    _ ≤ ∑ a, ‖E.toEuclideanLin (v a)‖ ^ 2 := sum_le_sum fun a _ => hunit a
    _ = ∑ i, ∑ a, (E.toEuclideanLin (v a) i) ^ 2 := by simp_rw [EuclideanSpace.real_norm_sq_eq]; rw [sum_comm]
    _ ≤ _ := sum_le_sum fun i _ => hrow i

/-- Entrywise version, with the square of the number of *scalar* coordinates. -/
theorem nullity_mul_sq_le_entries (J : Matrix ρ ι ℝ) (D E : Matrix ι ι ℝ)
    {c M : ℝ} (hc : 0 ≤ c) (hGram : Jᵀ * J = D + E)
    (hD : ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ≤ ‖D.toEuclideanLin x‖)
    (hE : ∀ i j, |E i j| ≤ M) :
    (nullity J : ℝ) * c ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 * M ^ 2 := by
  apply (nullity_mul_sq_le_frobenius J D E hc hGram hD).trans
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, M ^ 2 := sum_le_sum fun i _ => sum_le_sum fun j _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hE i j) 2
    _ = _ := by simp [sq, mul_assoc]
end

/-! ## Assembly of affine-profile rows -/

section
variable {ρ ι : Type*}

/-- Expand each wire into its two scalar profile coordinates. -/
def affineRows (w : Matrix ρ ι ℝ) (u : ρ → ℝ) : Matrix ρ (ι × Fin 2) ℝ :=
  fun r it => w r it.1 * ![1, u r] it.2

theorem affineRows_mulVec [Fintype ι] (w : Matrix ρ ι ℝ) (u : ρ → ℝ)
    (x : ι × Fin 2 → ℝ) (r : ρ) :
    (affineRows w u *ᵥ x) r = ∑ i, w r i * (x (i,0) + u r * x (i,1)) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, affineRows, Matrix.cons_val]
  exact sum_congr rfl fun i _ => by ring

/-- The diagonal blocks pay the lower energy and the other blocks are bounded by
pair overlap. The latter counts scalar rows, not the number of Jacobian columns. -/
theorem nullity_affineRows [Fintype ρ] [Fintype ι] (w : Matrix ρ ι ℝ) (u : ρ → ℝ)
    {c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) (hu : ∀ r, |u r| ≤ 1)
    (hdiag : ∀ i p q, c * (p ^ 2 + q ^ 2) ≤ ∑ r, (w r i * (p + u r * q)) ^ 2)
    (hpair : ∀ i j, i ≠ j → (∑ r, |w r i * w r j|) ≤ M) :
    (nullity (affineRows w u) : ℝ) * c ^ 2 ≤ (2 * Fintype.card ι : ℝ) ^ 2 * M ^ 2 := by
  classical
  let J := affineRows w u
  let A (i : ι) : Matrix ρ (Fin 2) ℝ := fun r t => J r (i,t)
  let D : Matrix (ι × Fin 2) (ι × Fin 2) ℝ := fun it js =>
    if js.1 = it.1 then ((A it.1)ᵀ * A it.1) it.2 js.2 else 0
  let E := Jᵀ * J - D
  have hs : Jᵀ * J = D + E := by dsimp [E]; abel
  have hD (x : ι × Fin 2 → ℝ) : c * (∑ j, x j ^ 2) ≤ x ⬝ᵥ (D *ᵥ x) := by
    let z (i : ι) (s : Fin 2) := x (i,s)
    have hcoord (i t) : (D *ᵥ x) (i,t) = (((A i)ᵀ * A i) *ᵥ z i) t := by
      change (∑ js, D (i,t) js * x js) = _
      rw [Fintype.sum_prod_type, sum_eq_single i]
      · simp [D, z, mulVec, dotProduct]
      · intro j _ hj; simp [D, hj]
      · simp
    have hblock (i) : z i ⬝ᵥ (((A i)ᵀ * A i) *ᵥ z i) =
        ∑ r, (w r i * (z i 0 + u r * z i 1)) ^ 2 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      apply sum_congr rfl
      intro r _
      simp [mulVec, dotProduct, Fin.sum_univ_two, A, J, affineRows]; ring
    calc
      _ = ∑ i, c * (z i 0 ^ 2 + z i 1 ^ 2) := by
        rw [Fintype.sum_prod_type, mul_sum]; simp only [Fin.sum_univ_two, z]
      _ ≤ ∑ i, ∑ r, (w r i * (z i 0 + u r * z i 1)) ^ 2 := sum_le_sum fun i _ => hdiag i _ _
      _ = ∑ i, z i ⬝ᵥ (((A i)ᵀ * A i) *ᵥ z i) := by simp_rw [hblock]
      _ = _ := by simp only [dotProduct, Fintype.sum_prod_type, hcoord, z]
  have hE (it js : ι × Fin 2) : |E it js| ≤ M := by
    obtain ⟨i,t⟩ := it
    obtain ⟨j,s⟩ := js
    change |(Jᵀ * J) (i,t) (j,s) - D (i,t) (j,s)| ≤ M
    by_cases hji : j = i
    · subst j
      have h : (Jᵀ * J) (i,t) (i,s) = ((A i)ᵀ * A i) t s := rfl
      simpa [D, h] using hM
    · simp only [D, hji, ite_false, sub_zero, mul_apply, transpose_apply]
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (hpair i j (Ne.symm hji))
      apply sum_le_sum
      intro r _
      have hb (a : Fin 2) : |![1, u r] a| ≤ 1 := by fin_cases a <;> simp [hu r]
      have he (l a) : |J r (l,a)| ≤ |w r l| := by
        simpa [J, affineRows, abs_mul] using
          mul_le_mul_of_nonneg_left (hb a) (abs_nonneg (w r l))
      simp only [abs_mul]
      exact mul_le_mul (he i t) (he j s) (abs_nonneg _) (abs_nonneg _)
  simpa [Fintype.card_prod, mul_comm (Fintype.card ι : ℝ) 2] using
    nullity_mul_sq_le_entries J D E hc hs (coercive_of_quadratic D hD) hE
end

/-! ## Four triple equations at a labelled affine incidence -/

section
/-- Cofactors of the height column of the four triples `(1,v,h)`. -/
def tripleWeights (v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, v 3 - v 2, v 1 - v 3, v 2 - v 1;
     v 3 - v 2, 0, v 0 - v 3, v 2 - v 0;
     v 3 - v 1, v 0 - v 3, 0, v 1 - v 0;
     v 2 - v 1, v 0 - v 2, v 1 - v 0, 0]

private lemma weights_kill_affine (v : Fin 4 → ℝ) (b a : ℝ) :
    tripleWeights v *ᵥ (fun j => b + a * v j) = 0 := by
  funext o; fin_cases o <;> simp [tripleWeights, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Two distinct base velocities suffice for the interpolation interpretation. -/
theorem tripleWeights_kernel_iff (v m : Fin 4 → ℝ) (hv : v 0 ≠ v 1) :
    tripleWeights v *ᵥ m = 0 ↔ ∃ b a : ℝ, ∀ j, m j = b + a * v j := by
  constructor
  · intro hm
    let a := (m 1 - m 0) / (v 1 - v 0)
    let b := m 0 - a * v 0
    let z := fun j => b + a * v j
    have ha : a * (v 1 - v 0) = m 1 - m 0 := div_mul_cancel₀ _ (sub_ne_zero.mpr hv.symm)
    have h0 : (m - z) 0 = 0 := by change m 0 - (m 0 - a * v 0 + a * v 0) = 0; ring
    have h1 : (m - z) 1 = 0 := by change m 1 - (m 0 - a * v 0 + a * v 1) = 0; linarith only [ha]
    have hz : tripleWeights v *ᵥ (m - z) = 0 := by rw [mulVec_sub, hm, weights_kill_affine, sub_self]
    have h2 := congrFun hz 3
    have h3 := congrFun hz 2
    change m 0 - z 0 = 0 at h0
    change m 1 - z 1 = 0 at h1
    simp [mulVec, dotProduct, Fin.sum_univ_four, tripleWeights, h0, h1] at h2 h3
    have h2' := h2.resolve_left (sub_ne_zero.mpr hv.symm)
    have h3' := h3.resolve_left (sub_ne_zero.mpr hv.symm)
    refine ⟨b, a, fun j => sub_eq_zero.mp ?_⟩
    change (m - z) j = 0
    fin_cases j <;> assumption
  · rintro ⟨b, a, h⟩; rw [funext h, weights_kill_affine]

variable {σ ι : Type*} (L : σ → Fin 4 ↪ ι) (v : ι → ℝ)

/-- Put the signed coefficients in the columns for the four labels, zero elsewhere. -/
def siteWeights : Matrix (σ × Fin 4) ι ℝ := fun so =>
  Function.extend (L so.1) (tripleWeights (v ∘ L so.1) so.2) (fun _ => 0)

@[simp] theorem siteWeights_on (s : σ) (o a : Fin 4) :
    siteWeights L v (s,o) (L s a) = tripleWeights (v ∘ L s) o a := (L s).injective.extend_apply _ _ _

theorem siteWeights_off (s : σ) (o : Fin 4) {i : ι} (hi : i ∉ Set.range (L s)) :
    siteWeights L v (s,o) i = 0 := Function.extend_apply' _ _ _ hi

/-- The full labelled Jacobian: four scalar rows per site, two columns per wire. -/
def fourJacobian (u : σ → ℝ) : Matrix (σ × Fin 4) (ι × Fin 2) ℝ :=
  affineRows (siteWeights L v) fun so => u so.1

variable [Fintype ι] (u : σ → ℝ) (x : ι × Fin 2 → ℝ)

/-- Action of one row on the normal motions `xᵢ₀ + uₛ xᵢ₁`. -/
theorem fourJacobian_mulVec (s : σ) (o : Fin 4) :
    (fourJacobian L v u *ᵥ x) (s,o) = (tripleWeights (v ∘ L s) *ᵥ
      (fun j => x (L s j,0) + u s * x (L s j,1))) o := by
  classical
  rw [fourJacobian, affineRows_mulVec]
  let f i := siteWeights L v (s,o) i * (x (i,0) + u s * x (i,1))
  calc
    _ = ∑ i ∈ univ.map (L s), f i := by
      apply (sum_subset (subset_univ _) ?_).symm
      intro i _ hi
      have h : i ∉ Set.range (L s) := fun ⟨a, ha⟩ => hi (mem_map.mpr ⟨a, mem_univ _, ha⟩)
      simp [siteWeights_off L v s o h]
    _ = _ := by simp [f, sum_map, mulVec, dotProduct]

/-- The kernel computed by the bound consists exactly of the simultaneous
extendible profiles on this table. Do not recompute it on individual fans. -/
theorem mem_ker_fourJacobian_iff (hv : ∀ s, v (L s 0) ≠ v (L s 1)) :
    x ∈ LinearMap.ker (fourJacobian L v u).mulVecLin ↔ ∀ s, ∃ b a : ℝ, ∀ j,
      x (L s j,0) + u s * x (L s j,1) = b + a * v (L s j) := by
  change fourJacobian L v u *ᵥ x = 0 ↔ _
  constructor
  · intro h s
    apply (tripleWeights_kernel_iff _ _ (hv s)).mp
    funext o
    exact (fourJacobian_mulVec L v u x s o).symm.trans (congrFun h (s,o))
  · intro h
    funext ⟨s,o⟩
    exact (fourJacobian_mulVec L v u x s o).trans
      (congrFun ((tripleWeights_kernel_iff _ _ (hv s)).mpr (h s)) o)
end

/-! ## The time Gram block of a single wire -/

/-- Sum a nonnegative function on just the image of an embedding. -/
lemma sum_embedding_le {α β : Type*} [Fintype α] [Fintype β] (e : α ↪ β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) : (∑ a, f (e a)) ≤ ∑ b, f b := by
  simpa only [sum_map] using sum_le_univ_sum_of_nonneg (s := univ.map e) hf

/-- Sum of the outer products of `(1,uᵢ)`. -/
def timeGram {α : Type*} [Fintype α] (u : α → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(Fintype.card α : ℝ), ∑ i, u i; ∑ i, u i, ∑ i, u i ^ 2]

private lemma energy_expand {α : Type*} [Fintype α] (u : α → ℝ) (p q : ℝ) :
    (∑ i, (p + u i * q) ^ 2) = Fintype.card α * p ^ 2 +
      2 * p * q * (∑ i, u i) + (∑ i, u i ^ 2) * q ^ 2 := by
  calc
    _ = ∑ i, (p ^ 2 + 2 * p * q * u i + u i ^ 2 * q ^ 2) := sum_congr rfl fun i _ => by ring
    _ = _ := by simp [sum_add_distrib, ← mul_sum, ← sum_mul]

private def gapTerm {k : ℕ} (u : Fin k → ℝ) (i j : Fin k) := if i < j then (u j - u i) ^ 2 else 0

private lemma gapTerm_nonneg {k : ℕ} (u : Fin k → ℝ) (i j : Fin k) :
    0 ≤ gapTerm u i j := by unfold gapTerm; split <;> positivity

/-- No ordering on the readings is needed for the determinant identity. -/
theorem timeGram_det {k : ℕ} (u : Fin k → ℝ) :
    (timeGram u).det = ∑ i, ∑ j, if i < j then (u j - u i) ^ 2 else 0 := by
  have hdouble : (∑ i, ∑ j, (u j - u i) ^ 2) = 2 * (timeGram u).det := by
    have h (i) : (∑ j, (u j - u i) ^ 2) = (∑ j, u j ^ 2) -
        u i * (2 * ∑ j, u j) + u i ^ 2 * k := by
      calc
        _ = ∑ j, (u j ^ 2 - (u i * 2) * u j + u i ^ 2) := sum_congr rfl fun j _ => by ring
        _ = _ := by simp [sum_sub_distrib, sum_add_distrib, ← mul_sum]; ring
    simp_rw [h]
    simp [sum_add_distrib, sum_sub_distrib, ← sum_mul, timeGram, det_fin_two]; ring
  have hs (i j) : (u j - u i) ^ 2 = gapTerm u i j + gapTerm u j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [gapTerm, hij, hij.not_gt]
    · simp [gapTerm]
    · simp [gapTerm, hji, hji.not_gt]; ring
  simp_rw [hs, sum_add_distrib] at hdouble
  rw [sum_comm (f := fun i j => gapTerm u j i)] at hdouble
  change (timeGram u).det = ∑ i, ∑ j, gapTerm u i j
  linarith only [hdouble]

private lemma spacing_all {k : ℕ} (u : Fin k → ℝ) {d : ℝ}
    (h : ∀ i j : Fin k, j.val = i.val + 1 → d ≤ u j - u i) {i j} (hij : i ≤ j) :
    ((j.val : ℝ) - i.val) * d ≤ u j - u i := by
  cases k with
  | zero => exact i.elim0
  | succ k =>
    have hm : Monotone (fun i : Fin (k+1) => u i - i.val * d) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro a
      have ha := h a.castSucc a.succ rfl
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add_one]
      linarith only [ha]
    linarith only [hm hij]

/-- At least `⌊k/4⌋²` pairs have gap at least `k d / 2`. This is the
corresponding contribution to the determinant, rounding down to `k/8`. -/
theorem quarter_det_lower {k : ℕ} (hk : 8 ≤ k) (u : Fin k → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hgap : ∀ i j : Fin k, j.val = i.val + 1 → d ≤ u j - u i) :
    ((k : ℝ) / 8) ^ 2 * (k / 2 * d) ^ 2 ≤ (timeGram u).det := by
  let q := k / 4
  let lo : Fin q ↪ Fin k := Fin.castLEEmb (by dsimp [q]; omega)
  let hi : Fin q ↪ Fin k :=
    ⟨fun a => ⟨k - q + a.val, by have := a.isLt; dsimp [q] at *; omega⟩,
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hpair (a b : Fin q) : (k / 2 * d) ^ 2 ≤ gapTerm u (lo a) (hi b) := by
    have hab : lo a < hi b := by
      change a.val < k - q + b.val
      have := a.isLt; dsimp [q] at *; omega
    have hdist : k + 2 * (lo a).val ≤ 2 * (hi b).val := by
      change k + 2 * a.val ≤ 2 * (k - q + b.val)
      have := a.isLt; dsimp [q] at *; omega
    have hreal : (k : ℝ) + 2 * (lo a).val ≤ 2 * (hi b).val := by exact_mod_cast hdist
    rw [gapTerm, ite_eq_left hab]
    apply pow_le_pow_left₀ (by positivity)
    exact (mul_le_mul_of_nonneg_right (by linarith only [hreal]) hd).trans
      (spacing_all u hgap hab.le)
  have hq : (k : ℝ) ≤ 8 * (q : ℝ) := by exact_mod_cast (show k ≤ 8 * q by dsimp [q]; omega)
  rw [timeGram_det]
  change _ ≤ ∑ i, ∑ j, gapTerm u i j
  calc
    _ ≤ (q : ℝ) ^ 2 * (k / 2 * d) ^ 2 := by gcongr; linarith only [hq]
    _ = ∑ _a : Fin q, ∑ _b : Fin q, (k / 2 * d) ^ 2 := by simp; ring
    _ ≤ ∑ a, ∑ b, gapTerm u (lo a) (hi b) := sum_le_sum fun a _ => sum_le_sum fun b _ => hpair a b
    _ ≤ ∑ a, ∑ j, gapTerm u (lo a) j := sum_le_sum fun a _ =>
      sum_embedding_le hi _ (gapTerm_nonneg u (lo a))
    _ ≤ _ := sum_embedding_le lo _ fun i => sum_nonneg fun j _ => gapTerm_nonneg u i j

/-- Coercivity of the time block in quadratic-form coordinates. -/
theorem time_energy_lower {k : ℕ} (hk : 8 ≤ k) (u : Fin k → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hu : ∀ i, |u i| ≤ 1) (hgap : ∀ i j : Fin k, j.val = i.val + 1 → d ≤ u j - u i)
    (p q : ℝ) : (k : ℝ) ^ 3 * d ^ 2 / 512 * (p ^ 2 + q ^ 2) ≤ ∑ i, (p + u i * q) ^ 2 := by
  have hdet := quarter_det_lower hk u hd hgap
  have htr : (k : ℝ) + (∑ i, u i ^ 2) ≤ 2 * k := by
    have h := sum_le_sum (s := univ) fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
    simp only [sq_abs, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    linarith
  have hform : (timeGram u).det * (p ^ 2 + q ^ 2) ≤
      ((k : ℝ) + ∑ i, u i ^ 2) * ∑ i, (p + u i * q) ^ 2 := by
    simp [timeGram, det_fin_two, energy_expand]
    nlinarith only [sq_nonneg ((k : ℝ) * p + (∑ i, u i) * q),
      sq_nonneg ((∑ i, u i) * p + (∑ i, u i ^ 2) * q)]
  have hcalc := (mul_le_mul_of_nonneg_right hdet (by positivity : 0 ≤ p ^ 2 + q ^ 2)).trans
    (hform.trans (mul_le_mul_of_nonneg_right htr (sum_nonneg fun i _ => sq_nonneg _)))
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  apply le_of_mul_le_mul_left (a := 2 * (k : ℝ)) _ (by positivity)
  linarith only [hcalc]

/-- An unordered finite set of labelled marks. Only pairwise separation on this
wire is required, not separation of all times in the crop. -/
theorem time_energy_lower_finset {α : Type*} (s : Finset α) (u : α → ℝ)
    (hk : 8 ≤ s.card) {d : ℝ} (hd : 0 ≤ d) (hu : ∀ i ∈ s, |u i| ≤ 1)
    (hgap : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ |u j - u i|) (p q : ℝ) :
    (s.card : ℝ) ^ 3 * d ^ 2 / 512 * (p ^ 2 + q ^ 2) ≤ ∑ i ∈ s, (p + u i * q) ^ 2 := by
  classical
  let base : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let e := (Tuple.sort (fun i => u (base i))).trans base
  have hm : Monotone (fun i => u (e i)) := Tuple.monotone_sort (fun i => u (base i))
  have hg (i j : Fin s.card) (hij : j.val = i.val + 1) : d ≤ u (e j) - u (e i) := by
    have hlt : i < j := by change i.val < j.val; omega
    have hne : (e i : α) ≠ e j := fun h => hlt.ne (e.injective (Subtype.ext h))
    simpa only [abs_of_nonneg (sub_nonneg.mpr (hm hlt.le))] using
      hgap _ (e i).property _ (e j).property hne
  apply (time_energy_lower hk (fun i => u (e i)) hd (fun i => hu _ (e i).property) hg p q).trans_eq
  exact (e.sum_comp (fun a : s => (p + u a * q) ^ 2)).trans (by simpa using sum_attach s (fun a => (p + u a * q) ^ 2))

/-! ## Nullity of the finite visible core -/

section
private lemma tripleWeights_diag (v : Fin 4 → ℝ) (a : Fin 4) : tripleWeights v a a = 0 := by
  fin_cases a <;> rfl

private lemma tripleWeights_abs_le (v : Fin 4 → ℝ) {V : ℝ} (hV : 0 ≤ V)
    (hv : ∀ i, |v i| ≤ V) (a b : Fin 4) : |tripleWeights v a b| ≤ 2 * V := by
  have h (i j) : |v i - v j| ≤ 2 * V := abs_le.mpr (by
    have := abs_le.mp (hv i); have := abs_le.mp (hv j); constructor <;> linarith)
  fin_cases a <;> fin_cases b <;> first | exact h _ _ | simpa [tripleWeights] using hV

private lemma tripleWeights_abs_ge (v : Fin 4 → ℝ) {Δ : ℝ}
    (hv : ∀ a b, a ≠ b → Δ ≤ |v a - v b|) {a b : Fin 4} (hab : a ≠ b) :
    Δ ≤ |tripleWeights v a b| := by
  fin_cases a <;> fin_cases b <;> first | contradiction | exact hv _ _ (by decide)

private lemma triple_overlap (v : Fin 4 → ℝ) {V : ℝ} (hV : 0 ≤ V)
    (hv : ∀ i, |v i| ≤ V) {i j : Fin 4} (hij : i ≠ j) :
    (∑ o, |tripleWeights v o i * tripleWeights v o j|) ≤ 2 * (2 * V) ^ 2 := by
  let f o := |tripleWeights v o i * tripleWeights v o j|
  let t := (univ.erase i).erase j
  have hj : j ∈ univ.erase i := by simp [hij.symm]
  have hcard : t.card = 2 := by simp [t, card_erase_of_mem hj]
  calc
    _ = ∑ o ∈ t, f o := by
      apply (sum_subset (subset_univ _) ?_).symm
      intro o _ ho
      by_cases hi : o = i
      · subst o; simp [tripleWeights_diag]
      by_cases hj : o = j
      · subst o; simp [tripleWeights_diag]
      exact (ho (by simp [t, hi, hj])).elim
    _ ≤ ∑ _o ∈ t, (2 * V) ^ 2 := sum_le_sum fun o _ => by
      dsimp only [f]
      rw [abs_mul, sq]
      exact mul_le_mul (tripleWeights_abs_le v hV hv o i) (tripleWeights_abs_le v hV hv o j)
        (abs_nonneg _) (by positivity)
    _ = _ := by simp [hcard]

variable {σ ι : Type*} (L : σ → Fin 4 ↪ ι) (v : ι → ℝ)

/-- Marks using a given wire, counted by *site labels*. -/
def marks [Fintype σ] (i : ι) : Finset σ := by classical exact univ.filter fun s => i ∈ Set.range (L s)

@[simp] theorem mem_marks [Fintype σ] {s : σ} {i : ι} : s ∈ marks L i ↔ i ∈ Set.range (L s) := by
  classical simp [marks]

/-- Pair overlap is controlled by actual shared sites, not by the degrees. -/
theorem site_overlap_le [Fintype σ] [DecidableEq σ] {V : ℝ} (hV : 0 ≤ V) (hv : ∀ i, |v i| ≤ V)
    {i j : ι} (hij : i ≠ j) : (∑ r, |siteWeights L v r i * siteWeights L v r j|) ≤
    ((marks L i ∩ marks L j).card : ℝ) * (2 * (2 * V) ^ 2) := by
  classical
  let t := marks L i ∩ marks L j
  let f s := ∑ o, |siteWeights L v (s,o) i * siteWeights L v (s,o) j|
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ s ∈ t, f s := by
      apply (sum_subset (subset_univ _) ?_).symm
      intro s _ hs
      by_cases hi : i ∈ Set.range (L s)
      · have hj : j ∉ Set.range (L s) := fun h => hs (by simp [t, hi, h])
        simp [siteWeights_off L v s _ hj]
      · simp [siteWeights_off L v s _ hi]
    _ ≤ ∑ _s ∈ t, 2 * (2 * V) ^ 2 := by
      apply sum_le_sum
      intro s hs
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (show i ∈ Set.range (L s) ∧ j ∈ Set.range (L s) by
        simpa [t] using hs)
      have hab : a ≠ b := fun e => hij (ha.symm.trans ((congrArg (L s) e).trans hb))
      simp only [f, ← ha, ← hb, siteWeights_on]
      exact triple_overlap (v ∘ L s) hV (fun k => hv _) hab
    _ = _ := by simp [t]

private lemma mark_charge {Δ : ℝ} (hΔ : 0 ≤ Δ) (s : σ)
    (hv : ∀ a b, a ≠ b → Δ ≤ |v (L s a) - v (L s b)|) {i : ι}
    (hi : i ∈ Set.range (L s)) (z : ℝ) : Δ ^ 2 * z ^ 2 ≤ ∑ o, (siteWeights L v (s,o) i * z) ^ 2 := by
  obtain ⟨a, rfl⟩ := hi
  obtain ⟨o, ho⟩ := exists_ne a
  have h := pow_le_pow_left₀ hΔ (tripleWeights_abs_ge (v ∘ L s) hv ho) 2
  calc
    _ ≤ (siteWeights L v (s,o) (L s a) * z) ^ 2 := by
      simpa only [mul_pow, siteWeights_on, sq_abs] using mul_le_mul_of_nonneg_right h (sq_nonneg z)
    _ ≤ _ := single_le_sum (fun o _ => sq_nonneg (siteWeights L v (s,o) (L s a) * z)) (mem_univ o)

/-- Coercivity of an actual diagonal wire block with degree `|(marks L i)|`. -/
theorem site_energy_lower [Fintype σ] (u : σ → ℝ) {d Δ : ℝ} (hd : 0 ≤ d) (hΔ : 0 ≤ Δ)
    (hu : ∀ s, |u s| ≤ 1) (hv : ∀ s a b, a ≠ b → Δ ≤ |v (L s a) - v (L s b)|)
    (i : ι) (h8 : 8 ≤ (marks L i).card)
    (hs : ∀ p ∈ marks L i, ∀ q ∈ marks L i, p ≠ q → d ≤ |u q - u p|) (a b : ℝ) :
    Δ ^ 2 * ((marks L i).card : ℝ) ^ 3 * d ^ 2 / 512 * (a ^ 2 + b ^ 2) ≤
      ∑ r : σ × Fin 4, (siteWeights L v r i * (a + u r.1 * b)) ^ 2 := by
  let S := marks L i
  have h := time_energy_lower_finset S u h8 hd (fun p _ => hu p) hs a b
  rw [Fintype.sum_prod_type]
  calc
    _ = Δ ^ 2 * ((S.card : ℝ) ^ 3 * d ^ 2 / 512 * (a ^ 2 + b ^ 2)) := by dsimp [S]; ring
    _ ≤ Δ ^ 2 * ∑ s ∈ S, (a + u s * b) ^ 2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = ∑ s ∈ S, Δ ^ 2 * (a + u s * b) ^ 2 := mul_sum ..
    _ ≤ ∑ s ∈ S, ∑ o, (siteWeights L v (s,o) i * (a + u s * b)) ^ 2 :=
      sum_le_sum fun s hs => mark_charge L v hΔ s (hv s) ((mem_marks L).mp hs) _
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun s => sum_nonneg fun o _ => sq_nonneg _

/-- A finite table with minimum degree `K ≥ 8` and at most `μ` shared sites
per distinct pair of labels. No rank, block energy or off-diagonal bound is assumed. -/
theorem fourJacobian_nullity_bound [Fintype σ] [DecidableEq σ] [Fintype ι] (u : σ → ℝ)
    {K d Δ V : ℝ} {μ : ℕ} (hK : 8 ≤ K) (hd : 0 ≤ d) (hΔ : 0 ≤ Δ) (hV : 0 ≤ V)
    (hu : ∀ s, |u s| ≤ 1) (hv : ∀ i, |v i| ≤ V)
    (hport : ∀ s a b, a ≠ b → Δ ≤ |v (L s a) - v (L s b)|)
    (hdeg : ∀ i, K ≤ ((marks L i).card : ℝ))
    (hsep : ∀ i, ∀ p ∈ marks L i, ∀ q ∈ marks L i, p ≠ q → d ≤ |u q - u p|)
    (hpair : ∀ i j, i ≠ j → (marks L i ∩ marks L j).card ≤ μ) :
    (nullity (fourJacobian L v u) : ℝ) * (Δ ^ 2 * K ^ 3 * d ^ 2 / 512) ^ 2 ≤
      (2 * Fintype.card ι : ℝ) ^ 2 * (2 * μ * (2 * V) ^ 2) ^ 2 := by
  have hK' : 0 ≤ K := by linarith
  apply nullity_affineRows (siteWeights L v) (fun r => u r.1) (by positivity) (by positivity)
    (fun r => hu r.1)
  · intro i a b
    have h8 : (8 : ℝ) ≤ (marks L i).card := hK.trans (hdeg i)
    apply le_trans _ (site_energy_lower L v u hd hΔ hu hport i (by exact_mod_cast h8) (hsep i) a b)
    gcongr; exact hdeg i
  · intro i j hij
    apply (site_overlap_le L v hV hv hij).trans
    have hcard : ((marks L i ∩ marks L j).card : ℝ) ≤ μ := by exact_mod_cast hpair i j hij
    apply (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2 * (2 * V) ^ 2)).trans_eq
    ring

/-- Single-crop core pass: pair-unique, minimum degree `θ R ≥ 8`, normalized
time spacing `g / R` along each wire. The real bound has **no** `R` in it. -/
theorem visible_core_nullity [Fintype σ] [DecidableEq σ] [Fintype ι] (u : σ → ℝ)
    {B θ R g Δ V : ℝ} (hR : 0 < R) (h8 : 8 ≤ θ * R) (hg : 0 < g) (hΔ : 0 < Δ) (hV : 0 ≤ V)
    (hn : (Fintype.card ι : ℝ) ≤ B * R) (hu : ∀ s, |u s| ≤ 1) (hv : ∀ i, |v i| ≤ V)
    (hport : ∀ s a b, a ≠ b → Δ ≤ |v (L s a) - v (L s b)|)
    (hdeg : ∀ i, θ * R ≤ ((marks L i).card : ℝ))
    (hsep : ∀ i, ∀ p ∈ marks L i, ∀ q ∈ marks L i, p ≠ q → g / R ≤ |u q - u p|)
    (hpair : ∀ i j, i ≠ j → (marks L i ∩ marks L j).card ≤ 1) :
    (nullity (fourJacobian L v u) : ℝ) ≤
      (2 * B * (2 * (2 * V) ^ 2) / (Δ ^ 2 * θ ^ 3 * g ^ 2 / 512)) ^ 2 := by
  let c := Δ ^ 2 * θ ^ 3 * g ^ 2 / 512
  have hθ : 0 < θ := pos_of_mul_pos_left (by linarith : 0 < θ * R) hR.le
  have hc : 0 < c := by dsimp [c]; positivity
  have h := fourJacobian_nullity_bound L v u h8 (div_nonneg hg.le hR.le) hΔ.le hV hu hv hport hdeg hsep hpair
  have he : Δ ^ 2 * (θ * R) ^ 3 * (g / R) ^ 2 / 512 = c * R := by dsimp [c]; field_simp
  rw [he] at h
  change _ ≤ (_ / c) ^ 2
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hc)]
  apply le_of_mul_le_mul_right (a := R ^ 2) _ (sq_pos_of_pos hR)
  calc
    _ = (nullity (fourJacobian L v u) : ℝ) * (c * R) ^ 2 := by ring
    _ ≤ (2 * Fintype.card ι : ℝ) ^ 2 * (2 * (2 * V) ^ 2) ^ 2 := by simpa using h
    _ ≤ (2 * (B * R)) ^ 2 * (2 * (2 * V) ^ 2) ^ 2 := by gcongr
    _ = _ := by ring
end

/-! ## The visible core bound in physical lab coordinates -/

variable {σ ι : Type*}

/-- `(k,a) ↦ (k+t₀ a, R a)` on every wire. -/
def profileChange (ι : Type*) (t₀ R : ℝ) (hR : R ≠ 0) :
    (ι × Fin 2 → ℝ) ≃ₗ[ℝ] (ι × Fin 2 → ℝ) where
  toFun x it := ![x (it.1,0) + t₀ * x (it.1,1), R * x (it.1,1)] it.2
  invFun y it := ![y (it.1,0) - t₀ * (y (it.1,1) / R), y (it.1,1) / R] it.2
  left_inv x := by funext ⟨i,j⟩; fin_cases j <;> simp [hR]
  right_inv y := by funext ⟨i,j⟩; fin_cases j <;> simp [mul_div_cancel₀ _ hR]
  map_add' x y := by funext ⟨i,j⟩; fin_cases j <;> simp <;> ring
  map_smul' r x := by funext ⟨i,j⟩; fin_cases j <;> simp <;> ring

/-- Recenter and rescale *all* row times simultaneously without changing nullity. -/
theorem nullity_recenter [Fintype ι] (w : Matrix σ ι ℝ) (t : σ → ℝ) (t₀ R : ℝ) (hR : R ≠ 0) :
    nullity (affineRows w t) = nullity (affineRows w (fun s => (t s - t₀) / R)) := by
  let e := profileChange ι t₀ R hR
  let u s := (t s - t₀) / R
  have h (x) : affineRows w u *ᵥ (e x) = affineRows w t *ᵥ x := by
    funext s; rw [affineRows_mulVec, affineRows_mulVec]
    apply sum_congr rfl
    intro i _
    congr 1
    change (x (i,0) + t₀ * x (i,1)) + (t s - t₀) / R * (R * x (i,1)) = _
    field_simp; ring
  apply (e.ofSubmodules _ _ ?_).finrank_eq
  ext x
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
  change affineRows w t *ᵥ e.symm x = 0 ↔ affineRows w u *ᵥ x = 0
  rw [← h, e.apply_symm_apply]

/-- Euclidean separation along a line of bounded speed supplies the time gap. -/
theorem normalized_gap_of_site_separation {t₁ t₂ y₁ y₂ v V s₀ t₀ R : ℝ}
    (hs : 0 ≤ s₀) (hR : 0 < R) (hv : |v| ≤ V) (hwire : y₂ - y₁ = v * (t₂ - t₁))
    (hsep : s₀ ^ 2 ≤ (t₂ - t₁) ^ 2 + (y₂ - y₁) ^ 2) :
    s₀ / Real.sqrt (1 + V ^ 2) / R ≤ |(t₂ - t₀) / R - (t₁ - t₀) / R| := by
  have hsq : v ^ 2 ≤ V ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2
  have h : s₀ ≤ |t₂ - t₁| * Real.sqrt (1 + V ^ 2) := by
    apply (sq_le_sq₀ hs (by positivity)).mp
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ (t₂ - t₁) ^ 2 + (y₂ - y₁) ^ 2 := hsep
      _ = (t₂ - t₁) ^ 2 * (1 + v ^ 2) := by rw [hwire]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hsq 1) (sq_nonneg _)
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hR]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr h) hR.le

/-- **Physical-coordinate core pass.** Times lie within `R` of `t₀`, distinct
sites have squared Euclidean distance at least `s₀²`, and each of the four
*witnessing* wires actually passes through the reported site. Cross-role
velocity gaps are only tested within marked rows. The output is for the
ordinary, unscaled lab Jacobian on the whole peeled parent. -/
theorem visible_lab_nullity [Fintype σ] [Fintype ι] (L : σ → Fin 4 ↪ ι)
    (v h : ι → ℝ) (t y : σ → ℝ) {B θ R s₀ Δ V t₀ : ℝ}
    (hR : 0 < R) (h8 : 8 ≤ θ * R) (hs₀ : 0 < s₀) (hΔ : 0 < Δ) (hV : 0 ≤ V)
    (hn : (Fintype.card ι : ℝ) ≤ B * R) (ht : ∀ s, |t s - t₀| ≤ R) (hv : ∀ i, |v i| ≤ V)
    (hinc : ∀ s a, y s = h (L s a) + v (L s a) * t s)
    (hport : ∀ s a b, a ≠ b → Δ ≤ |v (L s a) - v (L s b)|)
    (hdeg : ∀ i, θ * R ≤ ((marks L i).card : ℝ))
    (hsites : ∀ p q, p ≠ q → s₀ ^ 2 ≤ (t q - t p) ^ 2 + (y q - y p) ^ 2) :
    (nullity (fourJacobian L v t) : ℝ) ≤
      (2 * B * (2 * (2 * V) ^ 2) / (Δ ^ 2 * θ ^ 3 * (s₀ / Real.sqrt (1 + V ^ 2)) ^ 2 / 512)) ^ 2 := by
  classical
  let u s := (t s - t₀) / R
  let g := s₀ / Real.sqrt (1 + V ^ 2)
  have hg : 0 < g := by dsimp [g]; positivity
  have hline (i s) (hs : s ∈ marks L i) : y s = h i + v i * t s := by
    obtain ⟨a, rfl⟩ := (mem_marks L).mp hs
    exact hinc s a
  have hwire (i p q) (hp : p ∈ marks L i) (hq : q ∈ marks L i) :
      y q - y p = v i * (t q - t p) := by rw [hline i q hq, hline i p hp]; ring
  have hsep (i p) (hp : p ∈ marks L i) (q) (hq : q ∈ marks L i) (hne : p ≠ q) :
      g / R ≤ |u q - u p| :=
    normalized_gap_of_site_separation hs₀.le hR (hv i) (hwire i p q hp hq) (hsites p q hne)
  have hpair (i j : ι) (hij : i ≠ j) : (marks L i ∩ marks L j).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hpi, hpj⟩ := mem_inter.mp hp
    obtain ⟨hqi, hqj⟩ := mem_inter.mp hq
    by_contra hpq
    have htne : t q - t p ≠ 0 := by
      intro htp
      have hs := hsep i p hpi q hqi hpq
      simp [u, sub_eq_zero.mp htp] at hs
      exact (div_pos hg hR).not_ge hs
    have heq : (v i - v j) * (t q - t p) = 0 := by
      rw [sub_mul, ← hwire i p q hpi hqi, ← hwire j p q hpj hqj, sub_self]
    have hvij := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right htne)
    obtain ⟨a, rfl⟩ := (mem_marks L).mp hpi
    obtain ⟨b, rfl⟩ := (mem_marks L).mp hpj
    have hab : a ≠ b := fun e => hij (congrArg (L p) e)
    have hbad := hport p a b hab
    rw [hvij, sub_self, abs_zero] at hbad
    exact hΔ.not_ge hbad
  have hchange : nullity (fourJacobian L v t) = nullity (fourJacobian L v u) :=
    nullity_recenter (siteWeights L v) (fun r => t r.1) t₀ R hR.ne'
  rw [hchange]
  apply visible_core_nullity L v u hR h8 hg hΔ hV hn _ hv hport hdeg hsep hpair
  intro s
  dsimp only [u]
  rw [abs_div, abs_of_pos hR]
  exact (div_le_one hR).mpr (ht s)
end E101.Gram
