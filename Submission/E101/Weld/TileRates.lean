/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Linear.Motion
public import Submission.E101.Weld.TileLocal
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

@[expose] public noncomputable section

/-! # Extract a literal nonsingular submatrix from an over-cap sublist -/
namespace E101.Weld
open Finset Matrix Function Local Submodule Module Filter
open scoped Classical
section
variable {K I : Type*} [Field K] {m e : ℕ} {L : Finset I} {x : I → Fin m → K}

/-- Indices (wire slots), not a deduplicated empirical ray distribution. -/
theorem spanning_basis {U : Set I} (hspan : span K (x '' U) = ⊤) :
    ∃ b : Fin m → I, (∀ j, b j ∈ U) ∧ LinearIndependent K (x ∘ b) := by
  rw [Set.image_eq_range] at hspan
  obtain ⟨b,ind,_⟩ := (Motion.basis_criterion K (fun i : U => x i) m).mp
    ⟨inferInstance,by rw [hspan,finrank_top,finrank_fin_fun]⟩
  exact ⟨fun j => b j,fun j => (b j).property,ind⟩

/-- A test that fails on some slot of each basis succeeds on at most the cap. -/
theorem Residue.HyperplaneCap.test (cap : Residue.HyperplaneCap K L x e) {P : I → Prop} [DecidablePred P]
    (check : ∀ b : Fin m → I, (∀ j, b j ∈ L) → LinearIndependent K (x ∘ b) → ∃ j, ¬ P (b j)) :
    (L.filter P).card ≤ e := by
  by_contra! big
  have full : span K (x '' ↑(L.filter P)) = ⊤ := by
    by_contra ne
    exact big.not_ge (cap.proper_slice _ ne (filter_subset ..) fun i hi => subset_span ⟨i,hi,rfl⟩)
  obtain ⟨b,hb,ind⟩ := spanning_basis full
  obtain ⟨j,hj⟩ := check b (fun j => (mem_filter.mp (hb j)).1) ind
  exact hj (mem_filter.mp (hb j)).2

theorem Residue.HyperplaneCap.transfer {k : Type*} [Field k] (cap : Residue.HyperplaneCap K L x e) {y : I → Vec m k}
    (send : ∀ b : Fin m → I, (∀ j, b j ∈ L) → LinearIndependent K (x ∘ b) → LinearIndependent k (y ∘ b)) :
    Residue.HyperplaneCap k L y e := by
  intro f hf; apply cap.test; intro b hb ind; by_contra! every
  have full := (send b hb ind).span_eq_top_of_card_eq_finrank' (by simp)
  apply hf; apply LinearMap.ker_eq_top.mp; apply top_unique; rw [← full,span_le]
  rintro _ ⟨j,rfl⟩; exact every j
end

/-! ## One exceptional set for a finite menu, before the crop grows -/
section
variable {K Γ I : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {m e : ℕ}

structure Clean (v : Valuation K Γ) (L : Finset I) (x : I → Vec m K) : Prop where
  entries : ∀ i ∈ L, ∀ j, x i j ≠ 0 → v (x i j) = 1
  minors : ∀ b : Fin m → L, (Matrix.of fun i j => x (b j).val i).det ≠ 0 →
    v (Matrix.of fun i j => x (b j).val i).det = 1

variable {v : Valuation K Γ} {L : Finset I} {x : I → Vec m K}

theorem Clean.integral (h : Clean v L x) {i} (hi : i ∈ L) (j) : v (x i j) ≤ 1 := by
  by_cases eqn : x i j = 0
  · simp [eqn]
  · exact (h.entries i hi j eqn).le

theorem Clean.primitive (h : Clean v L x) {i} (hi : i ∈ L) (nz : x i ≠ 0) : reduce v ∘ x i ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  apply Function.ne_iff.mpr; refine ⟨j,red_ne_zero v ?_⟩
  rw [coe_liftInt v (h.integral hi j)]; exact h.entries i hi j hj

/-- Characteristic-zero breadth is sufficient. A large residual slice would
contain the reductions of a full basis from the same source sublist. -/
theorem Clean.cap (h : Clean v L x) (bound : Residue.HyperplaneCap K L x e) :
    Residue.HyperplaneCap (F v) L (fun i => reduce v ∘ x i) e := by
  apply bound.transfer; intro b hb lin
  let B : Mat m K := of fun i j => x (b j) i
  let B₀ : Mat m (O v) := B.map (liftInt v)
  have eu := (Matrix.isUnit_iff_isUnit_det B).mp (linearIndependent_cols_iff_isUnit.mp (show LinearIndependent K B.col from lin))
  have unit : v B.det = 1 := h.minors (fun i => ⟨b i,hb i⟩) eu.ne_zero
  have eqn : B₀.map (inc v) = B := Matrix.ext fun i j => coe_liftInt v (h.integral (hb j) i)
  have det : inc v B₀.det = B.det := by rw [RingHom.map_det]; exact congrArg Matrix.det eqn
  have nz : (B₀.map (red v)).det ≠ 0 := by rw [← RingHom.mapMatrix_apply,← RingHom.map_det]; apply red_ne_zero v; change v (inc v B₀.det) = 1; rw [det,unit]
  exact (linearIndependent_cols_iff_isUnit (A := B₀.map (red v))).mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))

/-- Divisor support interface for any collection of valuations. The next
lemma discharges it at the finite places of a number field. -/
theorem menu_clean {π τ : Type*} (v : π → Valuation K Γ)
    (finite_unit : ∀ a : K, a ≠ 0 → ∀ᶠ p in cofinite, v p a = 1)
    (menu : Finset τ) (slots : τ → Finset I) (col : τ → I → Vec m K) :
    ∃ S : Finset π, ∀ p ∉ S, ∀ t ∈ menu, Clean (v p) (slots t) (col t) := by
  suffices ev : ∀ᶠ p in cofinite, ∀ t ∈ menu, Clean (v p) (slots t) (col t) by
    obtain ⟨S,hS⟩ := (eventually_cofinite.mp ev).exists_finset
    exact ⟨S, fun p hp => Classical.not_not.mp (fun h => hp ((hS p).mpr h))⟩
  apply menu.eventually_all.mpr; intro t _
  have ev (a : K) : ∀ᶠ p in cofinite, a ≠ 0 → v p a = 1 := by
    by_cases ha : a = 0
    · simp [ha]
    · simpa [ha] using finite_unit a ha
  filter_upwards [(slots t).eventually_all.mpr (fun i _ => eventually_all.mpr (fun j => ev (col t i j))),
    eventually_all.mpr (fun b : Fin m → slots t => ev (Matrix.of fun i j => col t (b j).val i).det)]
    with p entries minors using ⟨entries,minors⟩

open IsDedekindDomain
/-- Only finite divisors of a scalar of the *ordinary* field of fractions
are used. `D = 𝓞 K` gives all nonarchimedean primes of a number field. -/
theorem cofinite_unit (D : Type*) [CommRing D] [IsDedekindDomain D] [Algebra D K] [IsFractionRing D K]
    (a : K) (ha : a ≠ 0) : ∀ᶠ p : HeightOneSpectrum D in cofinite, p.valuation K a = 1 := by
  have le (b : K) : ∀ᶠ p : HeightOneSpectrum D in cofinite, p.valuation K b ≤ 1 :=
    eventually_cofinite.mpr (by simpa only [not_le, HeightOneSpectrum.Support] using HeightOneSpectrum.Support.finite D b)
  filter_upwards [le a,le a⁻¹] with p hp hi
  have nz := ((p.valuation K).ne_zero_iff).mpr ha
  rw [map_inv₀,inv_le_one₀ (zero_lt_iff.mpr nz)] at hi
  exact le_antisymm hp hi
end

/-! ## Ordered template placements on a common finite crop -/
section
variable {K L I τ W P : Type*} [Field K] [Field L] {m : ℕ}

structure Catalogue (τ I K : Type*) (m : ℕ) where
  menu : Finset τ
  slots : τ → Finset I
  col : τ → I → Vec m K

def Catalogue.Broad (C : Catalogue τ I K m) (e : ℕ) : Prop :=
  ∀ t ∈ C.menu, Residue.HyperplaneCap K (C.slots t) (C.col t) e

/-- This works for sublists of ordered templates as well; injectivity of
the slot index on actual wires is essential. -/
structure Labeling (D : Patch W P) (A : ℝ) (s : ℕ) (G : Tile → Bool) (C : Catalogue τ I K m) where
  key : Tile → τ
  num : Tile → W → I
  member : ∀ u, G u = true → key u ∈ C.menu
  maps : ∀ u, G u = true → Set.MapsTo (num u) (D.wires A s u) (C.slots (key u))
  inj : ∀ u, G u = true → Set.InjOn (num u) (D.wires A s u)

variable {D : Patch W P} {A : ℝ} {s : ℕ} {G : Tile → Bool} {C : Catalogue τ I K m}

def Labeling.x (J : Labeling D A s G C) (u : Tile) (i : W) := C.col (J.key u) (J.num u i)

omit [Field K] in
theorem Labeling.pull_cap {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (J : Labeling D A s G C)
    {u} (hu : G u = true) (x : I → V) {e : ℕ} (h : Residue.HyperplaneCap k (C.slots (J.key u)) x e) :
    Residue.HyperplaneCap k (D.wires A s u) (x ∘ J.num u) e := by
  exact h.pull (J.num u) (J.maps u hu) (J.inj u hu) LinearMap.id Function.surjective_id
    (fun i _ => ⟨1,(one_smul k (x (J.num u i))).symm⟩)

structure Atlas (D : Patch W P) (A : ℝ) (s : ℕ) (G : Tile → Bool) (C : Catalogue τ I K m)
    (φ : K →+* L) extends Labeling D A s G C where
  changeTo : Tile → Tile → (Mat m L)ˣ  -- target first
  refl : ∀ w, changeTo w w = 1
  read : Tile → W → Vec m L
  nonzero : ∀ w, G w = true → ∀ i ∈ D.bank, read w i ≠ 0
  placed : ∀ w, G w = true → ∀ u, G u = true → ∀ i ∈ D.wires A s u,
    ∃ a : L, a ≠ 0 ∧ read w i = a • (changeTo w u : Mat m L).mulVec (φ ∘ toLabeling.x u i)

def Atlas.ofFrames (φ : K →+* L) (J : Labeling D A s G C) (B : Tile → (Mat m L)ˣ) (q : W → Vec m L)
    (hq : ∀ i ∈ D.bank, q i ≠ 0) (place : ∀ u, G u = true → ∀ i ∈ D.wires A s u,
      ∃ a : L, a ≠ 0 ∧ q i = a • (B u : Mat m L).mulVec (φ ∘ J.x u i)) : Atlas D A s G C φ where
  toLabeling := J
  changeTo w u := (B w)⁻¹ * B u
  refl w := inv_mul_cancel _
  read w i := (↑((B w)⁻¹) : Mat m L).mulVec (q i)
  nonzero w _ i hi e := hq i hi (mulVec_injective_of_isUnit ((B w)⁻¹).isUnit (e.trans (mulVec_zero _).symm))
  placed w _ u hu i hi := by obtain ⟨a,ha,eqn⟩ := place u hu i hi; exact ⟨a,ha,by rw [eqn,mulVec_smul,mulVec_mulVec]; rfl⟩
end

/-! ## A foreign field form cuts out at most `m` proper hyperplanes -/
namespace SubfieldTest
variable {K L : Type*} [Field K] [Field L] (φ : K →+* L) {m : ℕ}

/-- The cone over the standard subform, allowing zero for convenience. -/
def Rational (q : Vec m L) : Prop := ∃ c : L, c ≠ 0 ∧ ∃ y : Vec m K, q = c • (φ ∘ y)

def Descends (M : Mat m L) : Prop := ∃ c : L, c ≠ 0 ∧ ∃ U : (Mat m K)ˣ, M = c • (↑U : Mat m K).map φ

theorem rational_smul {q : Vec m L} {c : L} (hc : c ≠ 0) : Rational φ (c • q) ↔ Rational φ q := by
  constructor
  · rintro ⟨a,ha,y,e⟩; exact ⟨c⁻¹*a,mul_ne_zero (inv_ne_zero hc) ha,y,by rw [mul_smul,← e,inv_smul_smul₀ hc]⟩
  · rintro ⟨a,ha,y,rfl⟩; exact ⟨c*a,mul_ne_zero hc ha,y,(mul_smul ..).symm⟩

theorem rational_map {U : Mat m K} {q : Vec m L} (hq : Rational φ q) : Rational φ ((U.map φ).mulVec q) := by
  obtain ⟨c,hc,y,rfl⟩ := hq
  refine ⟨c,hc,U.mulVec y,?_⟩; rw [mulVec_smul]; congr 1; exact funext fun i => (φ.map_mulVec U y i).symm

theorem unit_of_map {U : Mat m K} (h : IsUnit (U.map φ)) : IsUnit U := by
  have hd := ((isUnit_iff_isUnit_det _).mp h).ne_zero
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det] at hd
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun e => hd (e ▸ map_zero φ))

/-- The frame calculation; `B` consists of common basis rays and `q` is
the last common ray in `B` coordinates. -/
theorem frame_descent (M : (Mat m L)ˣ) (B : (Mat m K)ˣ)
    (basis : ∀ j, Rational φ ((M:Mat m L).mulVec (φ ∘ (B:Mat m K).col j)))
    (q : Vec m K) (all : ∀ j, q j ≠ 0)
    (extra : Rational φ ((M:Mat m L).mulVec (φ ∘ (B:Mat m K).mulVec q))) : Descends φ (M:Mat m L) := by
  choose a ha y hy using basis
  let Y : Mat m K := of fun i j => y j i
  let A := (M:Mat m L) * φ.mapMatrix (B:Mat m K)
  have splitA : A = φ.mapMatrix Y * diagonal a := by
    ext i j
    rw [mul_diagonal]; have e := congrFun (hy j) i
    change _ = φ (y j i)*a j; rw [mul_comm]; exact e
  have unitA : IsUnit A := M.isUnit.mul (B.isUnit.map φ.mapMatrix)
  have yu : IsUnit Y := by
    apply unit_of_map φ
    have e := (isUnit_iff_isUnit_det _).mp unitA
    rw [splitA,det_mul] at e; exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul e.ne_zero))
  let Y' := yu.unit
  let Yinv : Mat m K := ↑(Y'⁻¹)
  have cancel : φ.mapMatrix Yinv * φ.mapMatrix Y = 1 := by
    rw [← map_mul]; change φ.mapMatrix ((↑(Y'⁻¹) : Mat m K) * (↑Y' : Mat m K)) = 1; simp
  have ext' : Rational φ (A.mulVec (φ ∘ q)) := by
    have mapB : (φ.mapMatrix (B:Mat m K)).mulVec (φ ∘ q) = φ ∘ (B:Mat m K).mulVec q := funext fun i => (φ.map_mulVec _ _ i).symm
    unfold A; rw [← mulVec_mulVec,mapB]; exact extra
  have diag : Rational φ ((diagonal a).mulVec (φ ∘ q)) := by
    have h := rational_map φ (U := Yinv) ext'; rw [splitA,mulVec_mulVec,← Matrix.mul_assoc] at h
    change Rational φ (((φ.mapMatrix Yinv * φ.mapMatrix Y) * diagonal a).mulVec (φ ∘ q)) at h
    simpa only [cancel,one_mul] using h
  obtain ⟨c,hc,w,hw⟩ := diag
  let d j := w j/q j
  have rel : ∀ j, a j = c * φ (d j) := by
    intro j; have ee := congrFun hw j
    rw [mulVec_diagonal] at ee; change a j * φ (q j) = c * φ (w j) at ee
    rw [show φ (d j) = φ (w j)/φ (q j) by simp [d],← mul_div_assoc]
    exact (eq_div_iff ((map_ne_zero φ).mpr (all j))).2 ee
  have eqdiag : diagonal a = c • φ.mapMatrix (diagonal d) := by
    ext i j; by_cases h : i = j
    · subst j; simp [rel]
    · simp [h]
  let B' : Mat m K := ↑(B⁻¹)
  let U := Y * diagonal d * B'
  have eqn : (M:Mat m L) = c • φ.mapMatrix U := calc
    _ = A * φ.mapMatrix B' := by dsimp only [A,B']; rw [mul_assoc,← map_mul]; simp
    _ = _ := by rw [splitA,eqdiag,Matrix.mul_smul,Matrix.smul_mul]; simp only [U,map_mul]
  have uu : IsUnit U := by
    apply unit_of_map φ; apply (isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr; intro h
    have hd := ((isUnit_iff_isUnit_det _).mp M.isUnit).ne_zero
    rw [eqn,det_smul] at hd; exact hd (by simp [RingHom.mapMatrix_apply,h])
  exact ⟨c,hc,uu.unit,eqn⟩

/-- Either the relative matrix is rational up to scalar, or the full trace
of the intersection on the source form lies in ≤ `m` proper hyperplanes. -/
theorem all_or_cover [NeZero m] (M : (Mat m L)ˣ) : Descends φ (M:Mat m L) ∨
    ∃ f : Fin m → Vec m K →ₗ[K] K, (∀ j, f j ≠ 0) ∧
      ∀ x, Rational φ ((M:Mat m L).mulVec (φ ∘ x)) → ∃ j, f j x = 0 := by
  let S := {x : Vec m K | Rational φ ((M:Mat m L).mulVec (φ ∘ x))}
  by_cases hs : span K S = ⊤
  · obtain ⟨b,hb,ind⟩ := spanning_basis (K := K) (m := m) (x := id) (U := S) (by simpa using hs)
    let B₀ : Mat m K := of fun i j => b j i
    have bu : IsUnit B₀ := linearIndependent_cols_iff_isUnit.mp ind
    let B := bu.unit
    let Bi : Mat m K := ↑(B⁻¹)
    have cancel (x : Vec m K) : (B:Mat m K).mulVec (Bi.mulVec x) = x := by rw [mulVec_mulVec]; simp [Bi]
    by_cases frame : ∃ x ∈ S, ∀ j, Bi.mulVec x j ≠ 0
    · obtain ⟨x,hx,full⟩ := frame
      exact Or.inl (frame_descent φ M B hb _ full (by rw [cancel]; exact hx))
    · right
      let f (j : Fin m) := (LinearMap.proj (R := K) (φ := fun _ : Fin m => K) j).comp Bi.mulVecLin
      refine ⟨f,fun j e => ?_,fun x hx => by by_contra! h; exact frame ⟨x,hx,h⟩⟩
      obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (B⁻¹).isUnit (fun _ => (1:K))
      have bad := LinearMap.congr_fun e x
      change Bi.mulVec x j = 0 at bad; rw [show Bi.mulVec x = _ from hx] at bad; exact one_ne_zero bad
  · obtain ⟨f,hf,le⟩ := (span K S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hs)
    exact Or.inr ⟨fun _ => f,fun _ => hf,fun x hx => ⟨0,le (subset_span (show x ∈ S from hx))⟩⟩

/-! ## Choose rational coordinates only in the target field form -/
def part (q : Vec m L) : Vec m K := if h : Rational φ q then h.choose_spec.2.choose else 0

theorem part_spec {q : Vec m L} (h : Rational φ q) : ∃ c : L, c ≠ 0 ∧ q = c • (φ ∘ part φ q) :=
  ⟨h.choose,h.choose_spec.1,by simpa only [part,dite_eq_left h] using h.choose_spec.2.choose_spec⟩

theorem part_ne_zero {q : Vec m L} (h : Rational φ q) (nz : q ≠ 0) : part φ q ≠ 0 := by
  obtain ⟨c,_,eqn⟩ := part_spec φ h
  intro e; apply nz; rw [eqn,e]; funext j; simp

def matrixPart (M : (Mat m L)ˣ) : (Mat m K)ˣ :=
  if M = 1 then 1 else if h : Descends φ (M:Mat m L) then h.choose_spec.2.choose else 1

@[simp] theorem matrixPart_one : matrixPart φ (1 : (Mat m L)ˣ) = 1 := by simp [matrixPart]

theorem matrixPart_spec {M : (Mat m L)ˣ} (h : Descends φ (M:Mat m L)) :
    ∃ c : L, (M:Mat m L) = c • ((matrixPart φ M : Mat m K).map φ) := by
  by_cases eqn : M = 1
  · subst M; exact ⟨1,by simp⟩
  · exact ⟨h.choose,by simpa only [matrixPart,ite_eq_right eqn,dite_eq_left h] using h.choose_spec.2.choose_spec⟩

/-- Projectively proportional scalar extensions of two rational vectors
are already projectively proportional over the base field. -/
theorem scalar_down {x y : Vec m K} (hy : y ≠ 0) {c : L} (h : φ ∘ y = c • (φ ∘ x)) :
    ∃ a : K, a ≠ 0 ∧ y = a • x := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  have eqn (i) : φ (y i) = c * φ (x i) := congrFun h i
  have hx : x j ≠ 0 := by intro e; apply (map_ne_zero φ).2 hj; simp [eqn,e]
  refine ⟨y j/x j,div_ne_zero hj hx,?_⟩
  have val : c = φ (y j/x j) := by rw [map_div₀]; exact (eq_div_iff ((map_ne_zero φ).2 hx)).mpr (eqn j).symm
  funext i; apply φ.injective; rw [eqn i,val,Pi.smul_apply,smul_eq_mul,map_mul]

theorem rational_comparison {M : (Mat m L)ˣ} {x : Vec m K} {q : Vec m L} (nz : q ≠ 0)
    (h : Descends φ (M:Mat m L)) (hq : Rational φ q) {a : L} (place : q = a • (M:Mat m L).mulVec (φ ∘ x)) :
    ∃ b : K, b ≠ 0 ∧ part φ q = b • (matrixPart φ M : Mat m K).mulVec x := by
  obtain ⟨d,hd,dy⟩ := part_spec φ hq
  obtain ⟨c,mc⟩ := matrixPart_spec φ h
  apply scalar_down φ (part_ne_zero φ hq nz) (c := d⁻¹*(a*c))
  have mv : ((matrixPart φ M : Mat m K).map φ).mulVec (φ ∘ x) = φ ∘ (matrixPart φ M : Mat m K).mulVec x :=
    funext fun i => (φ.map_mulVec _ _ i).symm
  have eqn := place; rw [dy,mc,smul_mulVec,mv,← mul_smul] at eqn
  rw [mul_smul,← eqn,inv_smul_smul₀ hd]
end SubfieldTest

/-! ## Trim first, then generate one number field from the catalogue -/
open MeasureTheory
open scoped Topology
section

/-- Trimming a countable ordered-list mark at fixed side with an integrable
bill. Apply, for example, to `1 + J/s²` (or its passing-event restriction).
No condition on the mark-space topology or uniform-in-side tail estimate. -/
theorem trim_catalogue {Ω τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Countable τ]
    (mark : Ω → τ) (hm : ∀ t, MeasurableSet {x | mark x = t}) {f : Ω → ℝ} (hi : Integrable f μ)
    {ε : ℝ} (he : 0 < ε) : ∃ menu : Finset τ, ∫ x in {x | mark x ∉ menu}, f x ∂μ < ε := by
  let S (s : Finset τ) := {x | mark x ∉ s}
  have meas (s : Finset τ) : MeasurableSet (S s) := by
    apply MeasurableSet.compl (s := {x | mark x ∈ s})
    have eqn : {x | mark x ∈ s} = ⋃ t ∈ s, {x | mark x = t} := by ext x; simp
    rw [eqn]; exact s.finite_toSet.measurableSet_biUnion (fun t _ => hm t)
  have cut : ⋂ s, S s = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr; intro x hx
    exact Set.mem_iInter.mp hx {mark x} (mem_singleton_self _)
  have anti : Antitone S := by
    intro a b hab x hn; change mark x ∉ a; exact fun hx => hn (Finset.mem_of_subset hab hx)
  have tend := tendsto_setIntegral_of_antitone meas anti ⟨∅,hi.integrableOn⟩
  rw [cut,setIntegral_empty] at tend
  exact (tend.eventually_lt_const he).exists

variable {K L I τ : Type*} [Field K] [Field L] {m b : ℕ}

/-- Breadth descends to the field of definition, with multiplicities.
Only nonzero full minors are needed for this direction. -/
theorem cap_down (φ : K →+* L) (U : Finset I) {x : I → Vec m K} {X : I → Vec m L}
    (eqn : ∀ i ∈ U, φ ∘ x i = X i) (broad : Residue.HyperplaneCap L U X b) : Residue.HyperplaneCap K U x b := by
  apply broad.transfer; intro a ha ind
  let B : Mat m K := of fun j k => x (a k) j
  have col : (B.map φ).col = X ∘ a := funext fun j => eqn _ (ha j)
  exact (linearIndependent_cols_iff_isUnit (A := B)).mpr (SubfieldTest.unit_of_map φ (U := B) (linearIndependent_cols_iff_isUnit.mp (col ▸ ind)))

/-- One number field for the entire finite menu over an algebraic ambient
field. The same keys, slots and literal columns are certified, and *every*
characteristic-zero cap transfers. -/
theorem Catalogue.number_field [CharZero L] [Algebra.IsAlgebraic ℚ L] (C : Catalogue τ I L m) :
    ∃ K : IntermediateField ℚ L, NumberField K ∧ ∃ C' : Catalogue τ I K m,
      C'.menu = C.menu ∧ C'.slots = C.slots ∧
      (∀ t ∈ C.menu, ∀ i ∈ C.slots t, (K.val : K → L) ∘ C'.col t i = C.col t i) ∧
      ∀ n, C.Broad n → C'.Broad n := by
  let S := C.menu.biUnion fun t => (C.slots t).biUnion fun i => univ.image (C.col t i)
  let K := IntermediateField.adjoin ℚ (S : Set L)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (S := (S : Set L))
    fun x _ => Algebra.IsIntegral.isIntegral x
  let pull (x : L) : K := if h : x ∈ K then ⟨x,h⟩ else 0
  let C' : Catalogue τ I K m := ⟨C.menu,C.slots,fun t i j => pull (C.col t i j)⟩
  have eqn (t) (ht : t ∈ C.menu) (i) (hi : i ∈ C.slots t) : (K.val : K → L) ∘ C'.col t i = C.col t i := by
    funext j; have mem : C.col t i j ∈ K := IntermediateField.subset_adjoin ℚ (S : Set L)
      (mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ (mem_univ j)⟩⟩)
    change ((pull _ : K):L) = _; simp [pull,mem]
  exact ⟨K,⟨⟩,C',rfl,rfl,eqn,fun _ h t ht => cap_down K.val.toRingHom _ (eqn t ht) (h t ht)⟩
end

/-! ## Welding the field form on the same physical seed set -/
section
open SubfieldTest
variable {K L I τ W P : Type*} [Field K] [Field L] {m : ℕ} {φ : K →+* L}
variable {D : Patch W P} {A η : ℝ} {s r N e b d R : ℕ} {G : Tile → Bool} {C : Catalogue τ I K m}
variable (J : Atlas D A s G C φ)

abbrev Atlas.Native (w u : Tile) := Descends φ (J.changeTo w u : Mat m L)

theorem Atlas.at_self (w : Tile) : J.Native w w := by
  rw [Atlas.Native,J.refl]; exact ⟨1,one_ne_zero,1,by simp⟩

theorem Atlas.trace {w u : Tile} (hw : G w = true) (hu : G u = true) {i : W} (hi : i ∈ D.wires A s u) :
    Rational φ (J.read w i) ↔ Rational φ ((J.changeTo w u : Mat m L).mulVec (φ ∘ J.x u i)) := by
  obtain ⟨c,hc,h⟩ := J.placed w hw u hu i hi; rw [h]; exact rational_smul φ hc

theorem Atlas.inside {w u : Tile} (hw : G w = true) (hu : G u = true) (h : J.Native w u)
    {i : W} (hi : i ∈ D.wires A s u) : Rational φ (J.read w i) := by
  apply (J.trace hw hu hi).mpr; obtain ⟨c,hc,U,e⟩ := h
  rw [e,smul_mulVec]; apply (rational_smul φ hc).mpr
  exact rational_map φ ⟨1,one_ne_zero,_,(one_smul ..).symm⟩

variable [NeZero m]

theorem Atlas.foreign (broad : C.Broad b) {w u : Tile} (hw : G w = true) (hu : G u = true)
    (foreign : ¬ J.Native w u) : ((D.wires A s u).filter fun i => Rational φ (J.read w i)).card ≤ m*b := by
  obtain ⟨f,hf,cover⟩ := (all_or_cover φ (J.changeTo w u)).resolve_left foreign
  let F (j : Fin m) := (D.wires A s u).filter fun i => f j (J.x u i) = 0
  have incl : ((D.wires A s u).filter fun i => Rational φ (J.read w i)) ⊆ univ.biUnion F := by
    intro i hi; obtain ⟨hl,hr⟩ := mem_filter.mp hi
    obtain ⟨j,hj⟩ := cover _ ((J.trace hw hu hl).mp hr)
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hl,hj⟩⟩
  apply (card_le_card incl).trans
  simpa only [card_univ,Fintype.card_fin] using card_biUnion_le_card_mul univ F b
    (fun j _ => J.pull_cap hu _ (broad _ (J.member u hu)) (f j) (hf j))

/-- Extend a test on native tiles by giving all foreign tiles sign false.
Only rational wires can then count against the foreign-tile bound. -/
theorem Atlas.seed_sign (H : D.Run A s G r N e d R η) (broad : C.Broad b) (cost : m*b ≤ e)
    {o w z : Tile} (hw : w ∈ D.kept s G o R d η) (hz : z ∈ D.kept s G o R d η)
    (E : W → Bool) (sign : Tile → Bool)
    (few : ∀ u, G u = true → J.Native w u → ((D.wires A s u).filter fun i => E i ≠ sign u).card ≤ e) :
    (if J.Native w z then sign z else false) = sign w := by
  let T : D.Test A s G e := {
    E := fun i => if Rational φ (J.read w i) then E i else false
    sign := fun u => if J.Native w u then sign u else false
    few := by
      intro u hu; by_cases h : J.Native w u
      · apply le_trans _ (few u hu h)
        apply card_le_card; intro i hi; obtain ⟨hi,exc⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hi,by simpa [J.inside (H.good hw) hu h hi,h] using exc⟩
      · apply le_trans _ ((J.foreign broad (H.good hw) hu h).trans cost)
        apply card_le_card; intro i hi; obtain ⟨hi,exc⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hi,by by_contra hq; simp [h,hq] at exc⟩ }
  simpa only [T,ite_eq_left (J.at_self w)] using H.same_sign T hz hw

theorem Atlas.seed_native (H : D.Run A s G r N e d R η) (broad : C.Broad b) (cost : m*b ≤ e)
    {o w z : Tile} (hw : w ∈ D.kept s G o R d η) (hz : z ∈ D.kept s G o R d η) : J.Native w z := by
  simpa using J.seed_sign H broad cost hw hz (fun _ => true) (fun _ => true) (by simp)

/-! ## Finite prime weld, including foreign good tiles in the crop -/
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

/-- Rational lift of the relative seed transition, independent of the prime.
It is used only after descent is established. -/
def Atlas.relative (w u : Tile) := matrixPart φ (J.changeTo w u)

omit [NeZero m] in
@[simp] theorem Atlas.relative_self (w : Tile) : J.relative w w = 1 := by simp [Atlas.relative,J.refl]

variable (clean : ∀ t ∈ C.menu, Clean v (C.slots t) (C.col t)) (broad : C.Broad b)
include clean

omit [NeZero m] in
include broad in
theorem Atlas.res_cap {u : Tile} (hu : G u = true) :
    Residue.HyperplaneCap (F v) (D.wires A s u) (fun i => reduce v ∘ J.x u i) b :=
  J.pull_cap hu _ ((clean _ (J.member u hu)).cap (broad _ (J.member u hu)))

/-- Simultaneous, actual target reduction of the whole wire: the scalar in
the compatibility claim is allowed to depend on the wire. -/
theorem Atlas.res_parallel {w u : Tile} (hw : G w = true) (hu : G u = true) (native : J.Native w u)
    {i : W} (hi : i ∈ D.wires A s u)
    (surv : (normalGL v (J.relative w u)).T (reduce v ∘ J.x u i) ≠ 0) :
    ∃ a : F v, a ≠ 0 ∧ project v (part φ (J.read w i)) = a • (normalGL v (J.relative w u)).T (reduce v ∘ J.x u i) := by
  have nz := J.nonzero w hw i (mem_filter.mp hi).1
  have hq := J.inside hw hu native hi
  have hyn := part_ne_zero φ hq nz
  obtain ⟨_,_,place⟩ := J.placed w hw u hu i hi
  obtain ⟨c,_,eqn⟩ := rational_comparison φ nz native hq place
  let x := liftInt v ∘ J.x u i
  have integral : inc v ∘ x = J.x u i := funext fun k => coe_liftInt v
    ((clean _ (J.member _ hu)).integral (J.maps _ hu hi) k)
  rw [project,dite_eq_right hyn]
  exact (normalGL v (J.relative w u)).parallel (x := x) (normalize v hyn) (a := c) (by rw [integral]; exact eqn) surv

include broad in
/-- No assumed comparison with an adelic chart. A discrepant prime between
these two seeds supplies opposite signs for *this one* test. -/
theorem Atlas.seed_match (H : D.Run A s G r N e d R η) (cost : m*b ≤ e) {o w z : Tile}
    (hw : w ∈ D.kept s G o R d η) (hz : z ∈ D.kept s G o R d η) :
    Match v (J.relative w z : Mat m K) := by
  let M u := (normalGL v (J.relative w u)).T
  have ww : Surjective (M w) := by dsimp only [M]; rw [J.relative_self,normalGL_one]; exact identity_surj v
  apply (normalGL v (J.relative w z)).match_of_surj
  by_contra bad
  obtain ⟨f,plus,minus⟩ := Residue.exists_opposite_hyperplane (M z) (M w) bad ww
  let y i := project v (part φ (J.read w i))
  have eqn := J.seed_sign H broad cost hw hz (fun i => decide (y i ∈ f.ker))
    (fun u => Residue.sign (M u) f.ker) (by
      intro u hu h
      apply le_trans _ ((Nat.le_mul_of_pos_left b (NeZero.pos m)).trans cost)
      apply Residue.all_few (J.res_cap clean broad hu) (M u) (normalGL v (J.relative w u)).nonzero f.ker
      intro i hi survive
      obtain ⟨a,ha,eqa⟩ := J.res_parallel clean (H.good hw) hu h hi survive
      change y i = a • M u _ at eqa
      simp only [decide_eq_true_eq,eqa,Submodule.smul_mem_iff _ ha])
  simp [J.seed_native H broad cost hw hz,plus,minus] at eqn
end

/-! ## Arithmetic client: one finite prime set works for every finite crop -/
open ProbabilityTheory SubfieldTest
open scoped NumberField
section
open IsDedekindDomain NumberField
variable {K L I τ W P : Type*} [Field K] [NumberField K] [Field L] {m : ℕ}

theorem Catalogue.clean_exists (C : Catalogue τ I K m) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ p ∉ S, ∀ t ∈ C.menu, Clean (p.valuation K) (C.slots t) (C.col t) :=
  menu_clean (fun p : HeightOneSpectrum (𝓞 K) => p.valuation K) (cofinite_unit (𝓞 K)) _ _ _

/-- Construct once, before even specifying the ambient overfield, placement,
physical wire names, good tiles, or crop radius. Enlarge later if desired. -/
def Catalogue.exceptions (C : Catalogue τ I K m) : Finset (HeightOneSpectrum (𝓞 K)) := C.clean_exists.choose

theorem Catalogue.clean_off (C : Catalogue τ I K m) {p} (hp : p ∉ C.exceptions) {t} (ht : t ∈ C.menu) :
    Clean (p.valuation K) (C.slots t) (C.col t) := C.clean_exists.choose_spec p hp t ht

/-- If the template menu carries finitely many triple coefficients as
well, invert their supports *now*, not after the crop is selected. -/
theorem Catalogue.with_coefficients (C : Catalogue τ I K m) (coeff : Finset K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), C.exceptions ⊆ S ∧
      ∀ p ∉ S, ∀ a ∈ coeff, a ≠ 0 → p.valuation K a = 1 := by
  have ev : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite, ∀ a ∈ coeff, a ≠ 0 → p.valuation K a = 1 := by
    apply coeff.eventually_all.mpr; intro a _; by_cases h : a = 0
    · simp [h]
    · simpa [h] using cofinite_unit (𝓞 K) a h
  obtain ⟨T,hT⟩ := (eventually_cofinite.mp ev).exists_finset
  refine ⟨C.exceptions ∪ T,Finset.subset_union_left,fun p hp => ?_⟩
  by_contra h; exact hp (Finset.mem_union_right _ ((hT p).mpr h))
end

/-! ## Direct entry from a broad algebraic-field menu and its placements -/
section
variable {L I τ W P : Type*} [Field L] [CharZero L] {m : ℕ}

structure Descent (C : Catalogue τ I L m) where
  K : IntermediateField ℚ L
  nf : NumberField K
  cat : Catalogue τ I K m
  keys : cat.menu = C.menu
  indices : cat.slots = C.slots
  literal : ∀ t ∈ C.menu, ∀ i ∈ C.slots t, (K.val : K → L) ∘ cat.col t i = C.col t i
  broad : ∀ n, C.Broad n → cat.Broad n

instance {C : Catalogue τ I L m} (F : Descent C) : NumberField F.K := F.nf

def Catalogue.descend [Algebra.IsAlgebraic ℚ L] (C : Catalogue τ I L m) : Descent C := by
  apply Classical.choice
  obtain ⟨K,nf,T,keys,indices,lit,broad⟩ := C.number_field
  exact ⟨⟨K,nf,T,keys,indices,lit,broad⟩⟩

variable {C : Catalogue τ I L m} (F : Descent C) {D : Patch W P} {A η loss : ℝ}
  {s r N e b d R : ℕ} {G : Tile → Bool} {o : Tile}

def Descent.atlas (J : Atlas D A s G C (RingHom.id L)) : Atlas D A s G F.cat F.K.val.toRingHom where
  key := J.key
  num := J.num
  member u hu := F.keys ▸ J.member u hu
  maps u hu := F.indices ▸ J.maps u hu
  inj := J.inj
  changeTo := J.changeTo
  refl := J.refl
  read := J.read
  nonzero := J.nonzero
  placed w hw u hu i hi := by
    have eqn := F.literal _ (J.member u hu) _ (J.maps u hu hi)
    obtain ⟨a,ha,h⟩ := J.placed w hw u hu i hi
    exact ⟨a,ha,by change J.read w i = a • (J.changeTo w u : Mat m L).mulVec ((F.K.val : F.K → L) ∘ F.cat.col _ _); rw [eqn]; exact h⟩
end

/-! ## Paying a bad tile with the available first moment -/
section
open Set Stationary
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Uniform in the failure event, even one testing an adaptive chart. -/
theorem bad_mass_le {J : Ω → ℝ} (hJ : Integrable J μ) (rate : ℝ) (bad : Set Ω) :
    ∫ x in bad, 1 + J x ∂μ ≤ (1+rate)*μ.real bad + ∫ x, |J x-rate| ∂μ := by
  have hi := (hJ.sub (integrable_const rate)).abs
  calc _ ≤ ∫ x in bad, (1+rate) + |J x-rate| ∂μ := by
          apply integral_mono ((integrable_const _).add hJ.integrableOn) ((integrable_const _).add hi.integrableOn)
          intro x; change 1 + J x ≤ (1+rate) + |J x - rate|; linarith only [le_abs_self (J x-rate)]
       _ = _ := integral_add (integrable_const _) hi.integrableOn
       _ ≤ _ := by
          rw [setIntegral_const,smul_eq_mul,mul_comm (μ.real bad)]
          exact add_le_add le_rfl (setIntegral_le_integral hi (ae_of_all _ (fun _ => abs_nonneg _)))

/-- A concrete producer bound at fixed tile side. First make the L¹ error
small at large `s`, then trim the finite menu to make the remaining bad
event small at that same side. No independence conditions. -/
theorem eventually_bad_crossing_bill {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [AddAction (ℤ × ℤ) Ω] [MeasurableConstVAdd (ℤ × ℤ) Ω]
    {ν : Kernel Ω (ℝ × A)} {κ : Kernel Ω (ℝ × B)} {v : A → ℝ} {w : B → ℝ}
    (K : IsStripKernel μ ν v) (L : IsStripKernel μ κ w) (sep : Transverse v w)
    (erg : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ bad : Set Ω,
      ∫ x in bad, 1 + ((n:ℝ)*n)⁻¹ * (crossing v w (ν x) (κ x)).real (crossSquare n ×ˢ univ) ∂μ ≤
        (1 + (crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)).real univ)*μ.real bad + ε := by
  filter_upwards [(K.tendsto_crossCount L sep erg MeasurableSet.univ).eventually_le_const hε] with n hn bad
  have hi := K.integrable_local_crossings L sep erg ((measurableSet_crossSquare (n:ℝ)).prod (MeasurableSet.univ (α := A × B)))
    (D := 2*(n:ℝ)) (fun p hp => by
      obtain ⟨⟨⟨a,b⟩,c,d⟩,_⟩ := hp
      rw [abs_of_nonneg a,abs_of_nonneg c]; linarith)
  exact (bad_mass_le (hi.const_mul _) ((crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)).real univ) bad).trans (add_le_add le_rfl hn)
end

/-! ## Physical sizes handed to the arithmetic client -/
namespace Patch
variable {W P : Type*} (D : Patch W P)

def used (S : Finset P) := S.biUnion fun p => univ.image (D.slot p)

theorem used_subset_strip {Z : Finset Tile} {o : Tile} {R s : ℕ} (hs : 0 < s) (sub : Z ⊆ square o R) :
    D.used (Z.biUnion (D.rows s)) ⊆ D.wires (2*(2*(R:ℝ)+1)) s o := by
  intro i hi; obtain ⟨p,hp,hr⟩ := mem_biUnion.mp hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hr
  obtain ⟨u,hu,hp⟩ := mem_biUnion.mp hp
  obtain ⟨h,e⟩ := mem_filter.mp hp
  have bound := D.offset_bound hs (z := o) (n := R) ((e.symm ▸ sub hu) : addr s (D.pos p) ∈ square o R) (D.live p h j) (D.onWire p h j)
  exact mem_filter.mpr ⟨D.live p h j,by simpa [side,mul_assoc] using bound⟩

/-- Contains exactly the later client's O(L)-arity input, independently of
local list count bounds on constitutive tiles. -/
theorem used_le_of_strip {Z : Finset Tile} {o : Tile} {R s : ℕ} (hs : 0 < s) (sub : Z ⊆ square o R)
    {B : ℝ} (strip : ((D.wires (2*(2*(R:ℝ)+1)) s o).card : ℝ) ≤ B*side s R) :
    ((D.used (Z.biUnion (D.rows s))).card : ℝ) ≤ B*side s R :=
  (Nat.cast_le.mpr (card_le_card (D.used_subset_strip hs sub))).trans strip
end Patch

/-! ## Local arithmetic handoff after the weld -/
namespace Local
variable {K Γ J : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {m : ℕ}

private theorem unit_entry {x : Vec m (O v)} (surv : red v ∘ x ≠ 0) : ∃ i, v (x i:K) = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp surv
  change red v (x i) ≠ 0 at hi
  rw [ne_eq,IsLocalRing.residue_eq_zero_iff,v.mem_maximalIdeal_iff] at hi
  exact ⟨i,le_antisymm (x i).property (le_of_not_gt hi)⟩

theorem primitive_multiplier {x y : Vec m (O v)} (hx : red v ∘ x ≠ 0) (hy : red v ∘ y ≠ 0)
    {d : K} (h : ∀ i, (y i:K) = d*(x i:K)) : v d = 1 := by
  obtain ⟨i,hi⟩ := unit_entry hx; obtain ⟨j,hj⟩ := unit_entry hy
  have lo := (y i).property; change v (y i:K) ≤ 1 at lo; rw [h i,map_mul,hi,mul_one] at lo
  rw [h j,map_mul] at hj
  exact le_antisymm lo (hj ▸ ((mul_le_mul_of_nonneg_left (show v (x j:K) ≤ 1 from (x j).property) zero_le).trans_eq (mul_one _)))

/-- `d_i` is the scalar between the reference primitive representative and
`M u_i`, with `u_i` a primitive template column. No assumption that `M` is
integral, has determinant one, or maps primitives to primitives as written. -/
theorem Match.unit_ratios {M : Mat m K} (hm : Match v M) (x y : J → Vec m (O v)) (d : J → K)
    (hx : ∀ i, red v ∘ x i ≠ 0) (hy : ∀ i, red v ∘ y i ≠ 0)
    (place : ∀ i, inc v ∘ y i = d i • M.mulVec (inc v ∘ x i)) (i j : J) : v (d i / d j) = 1 := by
  obtain ⟨c,hc,U,hu,hU⟩ := hm
  have eq (k : J) : v (d k) = v c := by
    let X := U.mulVec (x k)
    have eX : inc v ∘ X = c • M.mulVec (inc v ∘ x k) := by
      rw [← smul_mulVec,← hU]; exact funext fun l => (inc v).map_mulVec _ _ l
    have ex : red v ∘ X ≠ 0 := by
      have uu : IsUnit (U.map (red v)) := hu.map (red v).mapMatrix
      intro e; apply hx k; apply Matrix.mulVec_injective_of_isUnit uu
      rw [mulVec_zero,← e]; exact funext fun l => ((red v).map_mulVec _ _ l).symm
    have he := primitive_multiplier ex (hy k) (d := d k/c) (fun l => by
      have a := congrFun (place k) l; have b := congrFun eX l
      change (y k l:K) = d k * _ at a; change (X l:K) = c * _ at b
      rw [a,b]; field_simp [hc])
    simpa [map_div₀,div_eq_one_iff_eq ((v.ne_zero_iff).2 hc)] using he
  rw [map_div₀,eq,eq,div_self ((v.ne_zero_iff).2 hc)]
end Local

/-! ## Rates for the stationary producer -/
namespace Patch

theorem slack_of_rates {s r N e d : ℕ} {a B ε η : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hη : η ≤ 1) (rows : a*(s:ℝ)^2 ≤ r) (size : (N:ℝ) ≤ B*s) (few : (e:ℝ) ≤ ε*s)
    (gap : (areaFactor d:ℝ)*(B*ε+η) < a^2*((1-η)/64)) : Slack s r N e d η := by
  have hp : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have hB : 0 ≤ B*s := (Nat.cast_nonneg _).trans size
  have ec := mul_le_mul size few (Nat.cast_nonneg _) hB
  have rc := mul_self_le_mul_self (mul_nonneg ha (sq_nonneg (s:ℝ))) rows
  unfold Slack
  calc _ ≤ (s:ℝ)^4*((areaFactor d:ℝ)*(B*ε+η)) := by
          linarith only [mul_le_mul_of_nonneg_left ec (mul_nonneg (sq_nonneg (s:ℝ)) (Nat.cast_nonneg (areaFactor d)))]
       _ < (s:ℝ)^4*(a^2*((1-η)/64)) := mul_lt_mul_of_pos_left gap (pow_pos hp 4)
       _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right rc (by linarith : 0 ≤ (1-η)/64)]

/-- A simultaneous choice of positive slice and bad-bill tolerances. Rates
`a,B` and geometry precede this choice; no catalogue or `S` occurs in it. -/
theorem exists_slack_rates {a B : ℝ} (ha : 0 < a) (d : ℕ) :
    ∃ ε > (0:ℝ), ∃ η > (0:ℝ), η ≤ 1/32 ∧ (areaFactor d:ℝ)*(B*ε+η) < a^2*((1-η)/64) := by
  obtain ⟨u,hu,h⟩ := exists_pos_mul_lt (by positivity : 0 < a^2/128) ((areaFactor d:ℝ)*(B+1))
  let η := min u (1/32:ℝ)
  have ep : 0 < η := lt_min hu (by norm_num)
  have e1 : η ≤ u := min_le_left ..; have e2 : η ≤ 1/32 := min_le_right ..
  refine ⟨u,hu,η,ep,e2,?_⟩
  linarith only [mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg (areaFactor d)),h,
    mul_le_mul_of_nonneg_left e2 (sq_nonneg a),sq_nonneg a]

def haloFactor (d : ℕ) := (1+9*(d+2))^2

theorem halo_area (o : Tile) (R d : ℕ) : (square o (R+halo d R)).card ≤ haloFactor d * (square o R).card := by
  simp only [card_square,haloFactor,← mul_pow,halo]; apply Nat.pow_le_pow_left; nlinarith
end Patch
end E101.Weld
