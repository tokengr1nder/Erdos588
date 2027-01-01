/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Weld.TileRates
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public noncomputable section

/-! # Countable ordered marks at fixed rank and their finite menus

A chart mark is a finite **ordered list** of literal columns, not the set
of distinct projective points on the block. For a countable ambient field
no bound on the list length is needed for countability. Apply the weighted
trim on the broad-list event (or on a base already restricted to it). -/
namespace E101.Weld.Arithmetic
open Finset Local Function Matrix Real Filter MeasureTheory SubfieldTest Module NumberField
open scoped Classical NumberField
section
variable {L Ω : Type*} [Field L] {m : ℕ}

abbrev ListMark (L : Type*) (m : ℕ) := Σ n : ℕ, Fin n → Vec m L

def entry (t : ListMark L m) (i : ℕ) : Vec m L := if h : i < t.1 then t.2 ⟨i,h⟩ else 0

theorem entry_at (t : ListMark L m) (i : Fin t.1) : entry t i = t.2 i := dite_eq_left i.isLt

def listCatalogue (menu : Finset (ListMark L m)) : Catalogue (ListMark L m) ℕ L m :=
  ⟨menu,fun t => range t.1,entry⟩
end

/-! ## Change of field in the marked linear calculations -/
section
variable {K L : Type*} [Field K] [Field L] (φ : K →+* L) {m n : ℕ}

private theorem map_comb (x : Fin n → Vec m K) (a : Fin n → K) :
    φ ∘ (∑ j, a j • x j) = ∑ j, φ (a j) • (φ ∘ x j) := by
  funext i; simp [Finset.sum_apply,Function.comp_apply]

/-- A `K`-linear retraction of the *scalar* embedding first gives some
`K`-coefficients; independence then identifies the given ambient ones. -/
theorem descend_combination {x : Fin n → Vec m K} {y : Vec m K} {c : Fin n → Lˣ}
    (ind : LinearIndependent L (fun i => φ ∘ x i))
    (eqn : φ ∘ y = ∑ i, (c i : L) • (φ ∘ x i)) :
    LinearIndependent K x ∧ ∃ a : Fin n → Kˣ, (∀ i, φ (a i : K) = (c i : L)) ∧ y = ∑ i, (a i : K) • x i := by
  let := φ.toAlgebra
  let f := Algebra.linearMap K L
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr φ.injective)
  have fix (a : K) : g (φ a) = a := LinearMap.congr_fun hg a
  let A (i) := g (c i : L)
  have rel : y = ∑ i, A i • x i := by
    funext k; have e := congrArg g (congrFun eqn k)
    change g (φ (y k)) = _ at e; rw [fix,Finset.sum_apply,map_sum] at e
    rw [Finset.sum_apply]; refine e.trans (sum_congr rfl ?_); intro i _
    change g ((c i : L) * φ (x i k)) = A i * x i k
    rw [mul_comm,← show (x i k) • (c i : L) = φ (x i k) * (c i : L) from Algebra.smul_def ..,map_smul]; exact mul_comm ..
  have compat := ind.fintypeLinearCombination_injective (show Fintype.linearCombination L (fun i => φ ∘ x i) (φ ∘ A) =
    Fintype.linearCombination L (fun i => φ ∘ x i) (fun i => (c i : L)) from ((map_comb φ x A).symm.trans ((congrArg (φ ∘ ·) rel.symm).trans eqn)))
  have eqc (i) : φ (A i) = (c i : L) := congrFun compat i
  refine ⟨Fintype.linearIndependent_iff.mpr (fun a h i => φ.injective ?_),fun i => Units.mk0 (A i) (fun e => (c i).ne_zero (by rw [← eqc,e,map_zero])),eqc,rel⟩
  have hz : ∑ j, φ (a j) • (φ ∘ x j) = 0 := by rw [← map_comb,h]; funext l; exact map_zero φ
  exact (Fintype.linearIndependent_iff.mp ind (φ ∘ a) hz i).trans (map_zero φ).symm
end

/-! ## One global primitive representative per wire -/
section
open IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors
variable (K : Type*) [Field K] [NumberField K]

abbrev Prime := HeightOneSpectrum (𝓞 K)

/-- A nonzero residue, with all entries in the valuation ring as written. -/
def PrimitiveAt {K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    (x : ι → K) := (∀ i, v (x i) ≤ 1) ∧ ∃ i, v (x i) = 1

def repIdeal (c : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ := (ClassGroup.mk0_surjective c).choose

private theorem rep_class (c : ClassGroup (𝓞 K)) : ClassGroup.mk0 (repIdeal K c) = c :=
  (ClassGroup.mk0_surjective c).choose_spec

theorem rep_good : ∃ S : Finset (Prime K), ∀ p ∉ S, ∀ c, ¬ (repIdeal K c : Ideal (𝓞 K)) ≤ p.asIdeal := by
  have ev : ∀ᶠ p : Prime K in cofinite, ∀ c, ¬ (repIdeal K c : Ideal (𝓞 K)) ≤ p.asIdeal := by
    apply eventually_all.mpr; intro c
    obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (nonZeroDivisors.coe_ne_zero (repIdeal K c))
    filter_upwards [cofinite_unit (𝓞 K) (a : K) (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hne)] with p hp
    exact fun sub => (p.valuation_eq_one_iff_notMem.mp hp) (sub ha)
  obtain ⟨S,hS⟩ := (eventually_cofinite.mp ev).exists_finset
  exact ⟨S,fun p hp => not_not.mp (fun h => hp ((hS p).mpr h))⟩

/-- Depends only on `K`, not even the number of coordinates. -/
def classExceptions : Finset (Prime K) := (rep_good K).choose

/-- Every nonzero column admits one simultaneous scalar; no class-number-one
assumption on `𝓞 K`. This works on arbitrary wire banks by choice *per wire*. -/
theorem primitive_section {ι : Type*} [Fintype ι] (x : ι → K) (hx : x ≠ 0) :
    ∃ d : Kˣ, ∀ p ∉ classExceptions K, PrimitiveAt (p.valuation K) ((d : K) • x) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  let I := spanFinset (𝓞 K) univ x
  let U := Units.mk0 I (spanFinset_ne_zero.mpr ⟨j,mem_univ _,hj⟩)
  let c := (ClassGroup.equiv K).symm (QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) K).range U)
  let J := repIdeal K c
  have eqc : QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) K).range U = QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) K).range (FractionalIdeal.mk0 K J) := by
    rw [← ClassGroup.equiv_mk0]; dsimp only [J]; rw [rep_class, MulEquiv.apply_symm_apply]
  obtain ⟨_,⟨d,rfl⟩,h⟩ := (QuotientGroup.mk'_eq_mk' _).mp eqc
  have eqI : spanSingleton (𝓞 K)⁰ (d : K) * I = (J : Ideal (𝓞 K)) := by
    rw [mul_comm]; simpa only [U,Units.val_mul,coe_toPrincipalIdeal,Units.val_mk0,FractionalIdeal.coe_mk0] using
      congrArg Units.val h
  have memI (i : ι) : x i ∈ I := Submodule.subset_span (Set.mem_image_of_mem x (mem_univ i))
  have memJ (i : ι) : (d : K)*x i ∈ ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
    spanSingleton_mul_le_iff.mp eqI.le _ (memI i)
  choose a ha he using fun i => (mem_coeIdeal (𝓞 K)⁰).mp (memJ i)
  refine ⟨d,?_⟩
  intro p hp
  constructor
  · intro i; change p.valuation K ((d:K)*x i) ≤ 1; rw [← he i]; exact p.valuation_le_one _
  · by_contra! bad
    have inP (i : ι) : (d:K)*x i ∈ (p.asIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
      apply (mem_coeIdeal _).mpr; refine ⟨a i,?_,he i⟩
      apply not_not.mp; intro hn; apply bad i
      change p.valuation K ((d:K)*x i) = 1; rw [← he i]; exact p.valuation_eq_one_iff_notMem.mpr hn
    apply (rep_good K).choose_spec p hp c
    apply (coeIdeal_le_coeIdeal K).mp; rw [← show J = repIdeal K c from rfl,← eqI]
    apply spanSingleton_mul_le_iff.mpr; intro z hz
    refine Submodule.span_induction (p := fun y _ => (d:K)*y ∈ (p.asIdeal : FractionalIdeal (𝓞 K)⁰ K)) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i,_,rfl⟩; exact inP i
    · simp
    · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
    · intro a b _ hb; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
end

/-! ## Actual homogeneous rows on named wires in a common number-field frame -/
section
variable {K W P τ I : Type*} [Field K] {m : ℕ}

structure Table (K W P : Type*) [Field K] (m : ℕ) where
  q : W → Vec m K
  nz : ∀ w, q w ≠ 0
  input : P → Fin 2 → W
  output : P → Fin 2 → W
  raw : P → Fin 2 → Fin 2 → Kˣ
  independent : ∀ p, LinearIndependent K (q ∘ input p)
  relation : ∀ p k, q (output p k) = ∑ j, (raw p k j : K) • q (input p j)

/-- One common placement and one scalar per named wire on that block. -/
structure Block (C : Catalogue τ I K m) (q : W → Vec m K) where
  key : ↥C.menu
  wires : Finset W
  slot : W → I
  maps : Set.MapsTo slot wires (C.slots key)
  inj : Set.InjOn slot wires
  matrix : (Mat m K)ˣ
  scale : W → Kˣ
  placed : ∀ w ∈ wires, q w = (scale w : K) • (matrix : Mat m K).mulVec (C.col key (slot w))

variable (R : Table K W P m) {C : Catalogue τ I K m}

def Table.On (p : P) (w : W) := (∃ j, R.input p j = w) ∨ ∃ k, R.output p k = w

def Block.Covers (B : Block C R.q) (p : P) := ∀ w, R.On p w → w ∈ B.wires

/-- Orientation convention: the output multiplier goes in the numerator. -/
def Table.weight (s : W → Kˣ) (p : P) (k j : Fin 2) : Kˣ := R.raw p k j * s (R.output p k) / s (R.input p j)

theorem Table.rescaled (s : W → Kˣ) (p : P) (k : Fin 2) :
    (s (R.output p k) : K) • R.q (R.output p k) =
      ∑ j, (R.weight s p k j : K) • ((s (R.input p j) : K) • R.q (R.input p j)) := by
  rw [R.relation,smul_sum]; apply sum_congr rfl; intro j _
  rw [smul_smul,smul_smul]; congr 1; simp only [Table.weight,Units.val_div_eq_div_val,Units.val_mul]; field_simp

def interpolate (x : Fin 2 → Vec m K) (y : Vec m K) : Fin 2 → K :=
  if h : ∃ a : Fin 2 → K, y = ∑ j, a j • x j then h.choose else 0

private theorem interpolate_unique {x : Fin 2 → Vec m K} {y : Vec m K} {a : Fin 2 → K}
    (ind : LinearIndependent K x) (h : y = ∑ j, a j • x j) : interpolate x y = a := by
  have ex : ∃ f : Fin 2 → K, y = ∑ j, f j • x j := ⟨a,h⟩
  rw [interpolate,dite_eq_left ex]; exact funext (Fintype.linearIndependent_iffₛ.mp ind _ _ (ex.choose_spec.symm.trans h))

/-- Computed purely from template triples (with ordered input pair). -/
def literals (C : Catalogue τ I K m) : Finset K :=
  C.menu.biUnion fun t => univ.biUnion fun i : Fin 2 → C.slots t => (C.slots t).biUnion fun k =>
    univ.image (interpolate (fun j => C.col t (i j)) (C.col t k))

/-- Any genuinely interpolated ordered triple contributes its actual two
coefficients to the catalogue menu, irrespective of the eventual chart. -/
theorem literal_mem (C : Catalogue τ I K m) {t : τ} (ht : t ∈ C.menu) {i : Fin 2 → I}
    (hi : ∀ j, i j ∈ C.slots t) {k : I} (hk : k ∈ C.slots t) {a : Fin 2 → K}
    (ind : LinearIndependent K (C.col t ∘ i)) (rel : C.col t k = ∑ j, a j • C.col t (i j)) (j : Fin 2) :
    a j ∈ literals C :=
  mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr ⟨fun j => ⟨i j,hi j⟩,mem_univ _,mem_biUnion.mpr
    ⟨k,hk,mem_image.mpr ⟨j,mem_univ _,congrFun (interpolate_unique ind rel) j⟩⟩⟩⟩

variable {R} (B : Block C R.q)

abbrev Block.x (w : W) := C.col B.key (B.slot w)

/-- Convert the raw coefficients into template coordinates, preserving signs. -/
theorem Block.literal {p : P} (cover : B.Covers R p) (k j : Fin 2) :
    (R.weight (fun w => (B.scale w)⁻¹) p k j : K) ∈ literals C := by
  let x := B.x ∘ R.input p
  let a (i : Fin 2) := (R.weight (fun w => (B.scale w)⁻¹) p k i : K)
  have hi (i : Fin 2) := cover _ (Or.inl ⟨i,rfl⟩)
  have hk := cover _ (Or.inr ⟨k,rfl⟩)
  have pulled (w) (hw : w ∈ B.wires) : ((B.scale w)⁻¹ : Kˣ).val • R.q w = (B.matrix : Mat m K).mulVec (B.x w) := by
    rw [B.placed w hw,Units.val_inv_eq_inv_val,inv_smul_smul₀ (B.scale w).ne_zero]
  have ind : LinearIndependent K x := by
    apply LinearIndependent.of_comp (B.matrix : Mat m K).mulVecLin
    have e : (B.matrix : Mat m K).mulVecLin ∘ x = fun i => ((B.scale (R.input p i))⁻¹ : Kˣ) • R.q (R.input p i) :=
      funext fun i => (pulled _ (hi i)).symm
    rw [e]; exact (R.independent p).units_smul _
  have rel : B.x (R.output p k) = ∑ i, a i • x i := by
    apply Matrix.mulVec_injective_of_isUnit B.matrix.isUnit
    rw [Matrix.mulVec_sum,← pulled _ hk,R.rescaled (fun w => (B.scale w)⁻¹) p k]; apply sum_congr rfl; intro i _
    rw [Matrix.mulVec_smul, pulled _ (hi i)]; rfl
  exact literal_mem C B.key.property (fun i => B.maps (hi i)) (B.maps hk) ind rel j

variable [NumberField K]

/-- The one exceptional set, before any crop or any second pass. -/
def badPrimes (C : Catalogue τ I K m) : Finset (Prime K) := classExceptions K ∪ (C.with_coefficients (literals C)).choose

theorem exceptions_sub (C : Catalogue τ I K m) : C.exceptions ⊆ badPrimes C :=
  (C.with_coefficients (literals C)).choose_spec.1.trans subset_union_right

theorem literal_unit {a : K} (ha : a ∈ literals C) (nz : a ≠ 0) {p : Prime K} (hp : p ∉ badPrimes C) : p.valuation K a = 1 :=
  (C.with_coefficients (literals C)).choose_spec.2 _ (fun h => hp (mem_union_right _ h)) _ ha nz

theorem Table.has_primitives (C : Catalogue τ I K m) (R : Table K W P m) :
    ∃ s : W → Kˣ, ∀ w, ∀ p ∉ badPrimes C, PrimitiveAt (p.valuation K) ((s w : K) • R.q w) := by
  choose s hs using fun w => primitive_section K _ (R.nz w)
  exact ⟨s,fun w p hp => hs w p (fun h => hp (mem_union_left _ h))⟩

omit [NumberField K] in
theorem PrimitiveAt.survives {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
    {x : Vec m K} (prim : PrimitiveAt v x) : reduce v ∘ x ≠ 0 := by
  obtain ⟨j,hj⟩ := prim.2
  exact Function.ne_iff.mpr ⟨j,red_ne_zero v (by rw [coe_liftInt v (prim.1 j)]; exact hj)⟩

/-- Lattice-class equality gives the `S`-unit comparison on *every* row
of a matched block. One reference multiplier `s w` per whole wire. -/
theorem Block.unit_weight_off {S : Finset (Prime K)} (larger : badPrimes C ⊆ S) {s : W → Kˣ}
    (prim : ∀ w, ∀ p ∉ S, PrimitiveAt (p.valuation K) ((s w : K) • R.q w))
    (matched : ∀ p ∉ S, Match (p.valuation K) (B.matrix : Mat m K))
    {r : P} (cover : B.Covers R r) (k j : Fin 2) : R.weight s r k j ∈ (S : Set (Prime K)).unit K := by
  intro p hp
  have clean_prime : p ∉ badPrimes C := fun h => hp (larger h)
  let v := p.valuation K
  have clean := C.clean_off (fun h => clean_prime (exceptions_sub C h)) B.key.property
  let X (w : B.wires) := liftInt v ∘ B.x w
  let q' (w : W) := (s w : K) • R.q w
  let Y (w : B.wires) := liftInt v ∘ q' w
  let d (w : B.wires) := (s w * B.scale w : Kˣ).val
  have incX (w : B.wires) : inc v ∘ X w = B.x w := funext fun l => coe_liftInt v (clean.integral (B.maps w.property) l)
  have incY (w : B.wires) : inc v ∘ Y w = q' w := funext fun l => coe_liftInt v ((prim w p hp).1 l)
  have nzX (w : B.wires) : B.x w ≠ 0 := by
    intro e; apply R.nz w; rw [B.placed w w.property]; change (B.scale w : K) • (B.matrix : Mat m K).mulVec (B.x w) = 0
    rw [e,mulVec_zero,smul_zero]
  let o : B.wires := ⟨R.output r k, cover _ (Or.inr ⟨k,rfl⟩)⟩
  let i : B.wires := ⟨R.input r j, cover _ (Or.inl ⟨j,rfl⟩)⟩
  have ratio := (matched p hp).unit_ratios X Y d (fun w => clean.primitive (B.maps w.property) (nzX w))
    (fun w => (prim w p hp).survives) (fun w => by rw [incX,incY]; dsimp only [q']; rw [B.placed w w.property,smul_smul]; rfl) o i
  let a := R.weight (fun w => (B.scale w)⁻¹) r k j
  have eqn : (R.weight s r k j : K) = (a:K) * (d o / d i) := by
    simp only [a,Table.weight,d,Units.val_mul,Units.val_inv_eq_inv_val,Units.val_div_eq_div_val,o,i]; field_simp
  rw [eqn,map_mul,literal_unit (B.literal cover k j) a.ne_zero clean_prime,ratio,one_mul]
end

/-! ## Bounded gauge correction in the real span of a log group -/
section
open Submodule
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- One correction function on readings. For an edge from output reading
`X` to input reading `Y`, `L a + Y - X` is intrinsic, while `a + r X - r Y`
is the corrected coefficient (written in additive group notation). -/
theorem round_hom (L : G →+ V) : ∃ r : V → G, ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ X Y a,
    ‖L (a + r X - r Y)‖ ≤ A * ‖L a + Y - X‖ + 2*C := by
  classical
  obtain ⟨v,hv,hs,ind⟩ := exists_fun_fin_finrank_span_eq ℝ (Set.range L)
  let E := span ℝ (Set.range v)
  let B := Basis.span ind
  obtain ⟨F,hF⟩ := E.exists_isCompl
  let P : V →L[ℝ] E := LinearMap.toContinuousLinearMap (E.projectionOnto F hF)
  have mem (a : G) : L a ∈ E := by rw [show E = _ from hs]; exact subset_span (Set.mem_range_self a)
  have fix (a : G) : P (L a) = ⟨L a, mem a⟩ := projectionOnto_apply_of_mem_left hF (mem a)
  have lift : span ℤ (Set.range B) ≤ L.range.toIntSubmodule.comap (E.subtype.restrictScalars ℤ) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩; change ((B i : E) : V) ∈ Set.range L; simpa only [B,Basis.coe_span_apply] using hv i
  have step (X : V) : ∃ g : G, ‖P X + P (L g)‖ ≤ ∑ i, ‖B i‖ := by
    let k := ZSpan.floor B (P X)
    obtain ⟨g,hg⟩ : (k.val : V) ∈ L.range := lift k.property
    refine ⟨-g,?_⟩
    have e : P (L g) = k.val := Subtype.ext (by rw [fix]; exact hg)
    simpa only [map_neg,e,← sub_eq_add_neg,ZSpan.fract_apply,k] using (ZSpan.norm_fract_le B (P X))
  choose r hr using step
  refine ⟨r,‖P‖,∑ i, ‖B i‖,P.opNorm_nonneg,Finset.sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
  intro X Y a
  let a' := a + r X - r Y
  calc ‖L a'‖ = ‖P (L a')‖ := by rw [fix]; rfl
       _ = ‖P (L a + Y - X) + (P X + P (L (r X))) - (P Y + P (L (r Y)))‖ := by
         congr 1; simp only [a',map_sub,map_add]; abel
       _ ≤ (‖P (L a + Y - X)‖ + ‖P X + P (L (r X))‖) + ‖P Y + P (L (r Y))‖ :=
         (norm_sub_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
       _ ≤ _ := by linarith only [P.le_opNorm (L a + Y - X),hr X,hr Y]
end

/-! ## Northcott for the actual scalars in a bounded `S`-unit log box -/
section
variable {K : Type*} [Field K] [NumberField K] (S : Finset (Prime K))

abbrev Places := InfinitePlace K ⊕ ↥S
abbrev LogSpace := Places S → ℝ
abbrev UnitGroup := (S : Set (Prime K)).unit K

/-- The normalized finite absolute values, not an enumeration of rational
primes which would omit some of the places above a split prime. -/
def abv : Places S → AbsoluteValue K ℝ
  | .inl v => v.val
  | .inr p => (FinitePlace.equivHeightOneSpectrum.symm p.val).val

def logs (x : K) : LogSpace S := fun t => log (abv S t x)

theorem logs_mul {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : logs S (a*b) = logs S a + logs S b := by
  funext t; exact (congrArg log (map_mul (abv S t) a b)).trans (log_mul ((abv S t).pos ha).ne' ((abv S t).pos hb).ne')

def unitLog : Additive (UnitGroup S) →+ LogSpace S where
  toFun u := logs S (u.toMul.val : K)
  map_zero' := by ext t; simp [logs]
  map_add' u z := logs_mul S u.toMul.val.ne_zero z.toMul.val.ne_zero

private theorem abs_off (u : UnitGroup S) {p : Prime K} (hp : p ∉ S) :
    (FinitePlace.equivHeightOneSpectrum.symm p) (u.val : K) = 1 := by
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply,FinitePlace.norm_embedding,
    NumberField.HeightOneSpectrum.adicAbv_def,u.property p hp,map_one,NNReal.coe_one]

/-- Fixed log bounds bound a true height in the *one* number field. This
counts signs and torsion as well as the free abelian part. -/
theorem height_bound (u : UnitGroup S) {B : ℝ} (h : ‖logs S (u.val : K)‖ ≤ B) :
    Height.logHeight₁ (u.val : K) ≤ (∑ w : InfinitePlace K, w.mult * B) + S.card * B := by
  have pos (t : Places S) : log⁺ (abv S t (u.val : K)) ≤ B :=
    max_le ((norm_nonneg _).trans h) ((le_abs_self _).trans ((norm_le_pi_norm (logs S (u.val : K)) t).trans h))
  rw [NumberField.logHeight₁_eq,← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  have sub : support (fun p : Prime K => log⁺ ((FinitePlace.equivHeightOneSpectrum.symm p) (u.val : K))) ⊆ S := by
    intro p hp; by_contra hn; apply hp; change log⁺ ((FinitePlace.equivHeightOneSpectrum.symm p) (u.val : K)) = 0; rw [abs_off S u hn,posLog_one]
  rw [finsum_eq_sum_of_support_subset _ sub]
  apply add_le_add (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (pos (.inl w)) (Nat.cast_nonneg _))
  calc _ ≤ ∑ _p ∈ S, B := sum_le_sum fun p hp => pos (.inr ⟨p,hp⟩)
       _ = _ := by simp

/-- The menu is fixed before the wire bank, and has no zero. -/
def logMenu (B : ℝ) : Finset K := ((NumberField.finite_setOfPred_logHeight₁_le K
  ((∑ w : InfinitePlace K, w.mult * B) + S.card * B)).toFinset).erase 0

theorem mem_logMenu (u : UnitGroup S) {B : ℝ} (h : ‖logs S (u.val : K)‖ ≤ B) :
    (u.val : K) ∈ logMenu S B := by
  apply mem_erase.mpr; exact ⟨u.val.ne_zero,by simpa only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using height_bound S u h⟩

theorem nonzero_of_mem_logMenu {a : K} {B : ℝ} (h : a ∈ logMenu S B) : a ≠ 0 := (mem_erase.mp h).1

/-! ## Calibration in the finite set of exceptional and infinite places -/
theorem calibration (M : ℝ) : ∃ menu : Finset K, 0 ∉ menu ∧ ∃ correct : LogSpace S → UnitGroup S,
    ∀ (X Y : LogSpace S) (a : UnitGroup S), ‖logs S (a.val : K) + Y - X‖ ≤ M →
      ((a * correct X / correct Y).val : K) ∈ menu := by
  obtain ⟨r,A,C,hA,_,bound⟩ := round_hom (unitLog S)
  refine ⟨logMenu S (A*M+2*C),fun h => nonzero_of_mem_logMenu S h rfl,fun X => (r X).toMul,?_⟩
  intro X Y a h
  apply mem_logMenu
  exact (bound X Y (Additive.ofMul a)).trans (add_le_add (mul_le_mul_of_nonneg_left h hA) le_rfl)

/-- Log comparisons are invariant under independent wire multipliers.
The two readings are unrestricted elements of the finite real vector space. -/
theorem intrinsic_rescale (a s t : Kˣ) (X Y : LogSpace S) :
    logs S ((a*s/t : Kˣ) : K) + (Y + logs S (t : K)) - (X + logs S (s : K)) = logs S (a:K) + Y - X := by
  have inv : logs S (t⁻¹ : Kˣ).val = -logs S (t : K) := by
    rw [Units.val_inv_eq_inv_val]; funext w; change Real.log (abv S w ((t : K)⁻¹)) = -Real.log (abv S w (t : K)); rw [map_inv₀,Real.log_inv]
  rw [div_eq_mul_inv,Units.val_mul,logs_mul S (a*s).ne_zero (t⁻¹).ne_zero,Units.val_mul,logs_mul S a.ne_zero s.ne_zero,inv]; abel
end

/-! ## From an off-`S` match and bounded relative words to fixed additions -/

universe u v z
section
variable {K W P τ I : Type*} [Field K] {m : ℕ}

omit [Field K] in
/-- An elementary finite-word pigeonhole. No probabilistic coloring. -/
private theorem word_fiber (rows : Finset P) (hr : rows.Nonempty) (menu : Finset K)
    (f : P → Fin 2 → Fin 2 → K) (hm : ∀ p ∈ rows, ∀ k j, f p k j ∈ menu) :
    ∃ a : Fin 2 → Fin 2 → K, (∀ k j, a k j ∈ menu) ∧ rows.card ≤ menu.card^4 * (rows.filter (fun p => f p = a)).card := by
  let words := univ.image (fun (a : Fin 2 → Fin 2 → ↥menu) k j => (a k j : K))
  have maps (p) (hp : p ∈ rows) : f p ∈ words := mem_image.mpr ⟨fun k j => ⟨f p k j,hm p hp k j⟩,mem_univ _,rfl⟩
  have card : words.card ≤ menu.card^4 := calc
    _ ≤ Fintype.card (Fin 2 → Fin 2 → ↥menu) := card_image_le.trans_eq card_univ
    _ = _ := by simp [Fintype.card_pi]; ring
  obtain ⟨p,hp⟩ := hr
  obtain ⟨a,ha,big⟩ := heavy_fiber rows words ⟨_,maps p hp⟩ f maps
  refine ⟨a,?_,?_⟩
  · obtain ⟨a,_,rfl⟩ := mem_image.mp ha; exact fun k j => (a k j).property
  · exact big.trans (Nat.mul_le_mul_right _ card)

/-- Four true coefficients, not four projective rays. `scale` is defined
once per wire even if a name recurs on both of the retained additions. -/
structure Fixed (R : Table K W P m) (rows : Finset P) (menu : Finset K) where
  scale : W → Kˣ
  word : Fin 2 → Fin 2 → K
  member : ∀ k j, word k j ∈ menu
  kept : Finset P
  sub : kept ⊆ rows
  population : rows.card ≤ menu.card^4 * kept.card
  add : ∀ p ∈ kept, ∀ k, (scale (R.output p k) : K) • R.q (R.output p k) =
    word k 0 • ((scale (R.input p 0) : K) • R.q (R.input p 0)) +
    word k 1 • ((scale (R.input p 1) : K) • R.q (R.input p 1))

variable [NumberField K]

def Table.Controlled (R : Table K W P m) {S : Finset (Prime K)} (X : W → LogSpace S) (M : ℝ) (p : P) :=
  ∀ k j, ‖logs S (R.raw p k j : K) + X (R.input p j) - X (R.output p k)‖ ≤ M

def Table.MatchedOff (R : Table K W P m) (C : Catalogue τ I K m) (S : Finset (Prime K)) (p : P) :=
  ∃ B : Block C R.q, B.Covers R p ∧ ∀ v ∉ S, Match (v.valuation K) (B.matrix : Mat m K)

abbrev Table.Matched (R : Table K W P m) (C : Catalogue τ I K m) := R.MatchedOff C (badPrimes C)

/-- Arithmetic client with explicit intrinsic-gauge input. `X` can depend
on the entire crop. Neither its norm nor the size of any raw coefficient
is bounded. The finite prime set and finite coefficient menu do not depend
on the rows, placements, chart scales or the choice of `X`. -/
theorem fixed_off (C : Catalogue τ I K m) (S : Finset (Prime K)) (larger : badPrimes C ⊆ S) (M : ℝ) : ∃ menu : Finset K, 0 ∉ menu ∧
    ∀ {W : Type u} {P : Type v} (R : Table K W P m) (rows : Finset P), rows.Nonempty →
    (∀ p ∈ rows, R.MatchedOff C S p) → ∀ X : W → LogSpace S,
    (∀ p ∈ rows, R.Controlled X M p) → Nonempty (Fixed R rows menu) := by
  obtain ⟨menu,nz,correct,test⟩ := calibration S M
  refine ⟨menu,nz,?_⟩
  intro W P R rows hr matched X controlled
  obtain ⟨s,primitive⟩ := R.has_primitives C
  let Y w := X w + logs S (s w : K)
  let scale w := s w * (correct (Y w)).val
  have accept (p) (hp : p ∈ rows) (k j) : (R.weight scale p k j : K) ∈ menu := by
    obtain ⟨B,cover,good⟩ := matched p hp
    let u : UnitGroup S := ⟨R.weight s p k j,B.unit_weight_off larger (fun w p hp => primitive w p (fun h => hp (larger h))) good cover k j⟩
    let o := R.output p k
    let i := R.input p j
    have intrinsic : logs S (u.val : K) + Y i - Y o = logs S (R.raw p k j : K) + X i - X o := intrinsic_rescale ..
    have ok := test (Y o) (Y i) u (intrinsic ▸ controlled p hp k j)
    have eqn : R.weight scale p k j = (u * correct (Y o) / correct (Y i)).val := by
      change R.raw p k j * (s o * _) / (s i * _) = (R.raw p k j * s o / s i) * _ / _
      simp only [div_eq_mul_inv,_root_.mul_inv_rev]; ac_rfl
    rwa [eqn]
  let f p k j := (R.weight scale p k j : K)
  obtain ⟨a,member,bound⟩ := word_fiber rows hr menu f accept
  refine ⟨⟨scale,a,member,rows.filter fun p => f p = a,filter_subset ..,bound,?_⟩⟩
  intro p hp k; have h := mem_filter.mp hp |>.2
  simpa only [Fin.sum_univ_two,← show ∀ j, (R.weight scale p k j : K) = a k j from fun j => congrFun (congrFun h k) j] using R.rescaled scale p k
end

/-! ## Handoff from the geometric weld on actual ambient marked rays -/
section
variable {L K W P τ I : Type*} [Field L] [Field K] {m : ℕ}

private theorem row_down (φ : K →+* L) {x : Fin 2 → Vec m K} {y : Vec m K} {X : Fin 2 → Vec m L} {Y : Vec m L}
    (hi : ∀ i, ∃ d : Lˣ, X i = (d : L) • (φ ∘ x i)) (ho : ∃ e : Lˣ, Y = (e : L) • (φ ∘ y))
    (ind : LinearIndependent L X) (rel : ∃ c : Fin 2 → Lˣ, Y = ∑ i, (c i : L) • X i) :
    LinearIndependent K x ∧ ∃ a : Fin 2 → Kˣ, y = ∑ i, (a i : K) • x i := by
  choose d hd using hi; obtain ⟨e,he⟩ := ho; obtain ⟨c,hc⟩ := rel
  let f i := φ ∘ x i
  have eqX : X = d • f := funext hd
  have independent : LinearIndependent L f := (LinearIndependent.units_smul_iff f d).mp (eqX ▸ ind)
  let a i := e⁻¹ * c i * d i
  have eqn : φ ∘ y = ∑ i, (a i : L) • f i := calc
    _ = ((e⁻¹ : Lˣ) : L) • Y := by rw [he,Units.val_inv_eq_inv_val,inv_smul_smul₀ e.ne_zero]
    _ = _ := by rw [hc,smul_sum]; apply sum_congr rfl; intro i _; rw [hd,smul_smul,smul_smul]; simp [a,f,mul_assoc]
  obtain ⟨ii,A,_,hA⟩ := descend_combination φ independent eqn
  exact ⟨ii,A,hA⟩

/-- Totalize only outside the tested field form. All uses on native or
retained list wires are identified with `part` by `reference_spec`. -/
def reference [NeZero m] (φ : K →+* L) (q : Vec m L) : Vec m K :=
  if part φ q = 0 then fun _ => 1 else part φ q

theorem reference_ne_zero [NeZero m] (φ : K →+* L) (q : Vec m L) : reference φ q ≠ 0 := by
  unfold reference; split
  · intro h; exact one_ne_zero (congrFun h (0 : Fin m))
  · assumption

theorem reference_spec [NeZero m] (φ : K →+* L) {q : Vec m L} (h : Rational φ q) (nz : q ≠ 0) :
    reference φ q = part φ q ∧ ∃ d : Lˣ, q = (d : L) • (φ ∘ reference φ q) := by
  have e : reference φ q = part φ q := ite_eq_right (part_ne_zero φ h nz)
  obtain ⟨c,hc,eq⟩ := part_spec φ h
  exact ⟨e,Units.mk0 c hc,e ▸ eq⟩

variable [NeZero m] {φ : K →+* L} {D : Patch W P} {A η : ℝ} {s r N e b d n : ℕ} {G : Tile → Bool} {o : Tile}
  {C : Catalogue τ I K m} (J : Atlas D A s G C φ)

private def nativeBlock {w z : Tile} (hw : G w = true) (hz : G z = true) (native : J.Native w z) :
    Block C (fun i => reference φ (J.read w i)) := by
  have ex (i : W) (hi : i ∈ D.wires A s z) : ∃ c : Kˣ, reference φ (J.read w i) =
      (c : K) • (J.relative w z : Mat m K).mulVec (J.x z i) := by
    have h := J.inside hw hz native hi
    have nz := J.nonzero _ hw _ (mem_filter.mp hi).1
    obtain ⟨_,_,eq⟩ := J.placed _ hw _ hz _ hi
    obtain ⟨a,ha,place⟩ := rational_comparison φ nz native h eq
    exact ⟨Units.mk0 a ha,((reference_spec φ h nz).1).trans place⟩
  let scale i := if h : i ∈ D.wires A s z then (ex i h).choose else 1
  exact ⟨⟨J.key z,J.member z hz⟩,D.wires A s z,J.num z,J.maps z hz,J.inj z hz,J.relative w z,scale,
    fun i hi => by simpa only [scale,dite_eq_left hi,Labeling.x] using (ex i hi).choose_spec⟩

/-- Role convention: `0,1` are the inputs; `2,3` are the outputs. -/
abbrev inRole (i : Fin 2) : Fin 4 := Fin.castAdd 2 i
abbrev outRole (i : Fin 2) : Fin 4 := Fin.natAdd 2 i

abbrev keptRows (D : Patch W P) (s : ℕ) (G : Tile → Bool) (o : Tile) (n d : ℕ) (η : ℝ) :=
  (D.kept s G o n d η).biUnion (D.rows s)

/-- Ambient rank two and the given signed nonzero additions on the actual
marked rays. This is only required on the retained rows. -/
def Marked (D : Patch W P) (read : W → Vec m L) (rows : Finset P) := ∀ p ∈ rows,
  LinearIndependent L (fun j => read (D.slot p (inRole j))) ∧ ∀ k, ∃ c : Fin 2 → Lˣ,
    read (D.slot p (outRole k)) = ∑ j, (c j : L) • read (D.slot p (inRole j))

variable [NumberField K]

/-- Rational table of the *entire named row set* in the chosen reference,
not an unrelated realization with the same local pencil ratios. -/
structure CropTable (J : Atlas D A s G C φ) (w : Tile) (U : Finset P) where
  table : Table K W U m
  coord : ∀ i, table.q i = reference φ (J.read w i)
  inp : ∀ p j, table.input p j = D.slot p (inRole j)
  out : ∀ p k, table.output p k = D.slot p (outRole k)
  read : ∀ p ∈ U, ∀ a, ∃ h : Lˣ, J.read w (D.slot p a) = (h : L) • (φ ∘ table.q (D.slot p a))
  matched : ∀ p, table.Matched C p

/-- The arithmetic table for any chosen seed, by the existing finite
geometric weld. No assumption of lattice equality is made in this adapter. -/
theorem crop_table (H : D.Run A s G r N e d n η) (broad : C.Broad b) (cost : m*b ≤ e)
    {w : Tile} (hw : w ∈ D.kept s G o n d η) (mark : Marked D (J.read w) (keptRows D s G o n d η)) :
    Nonempty (CropTable J w (keptRows D s G o n d η)) := by
  let U := keptRows D s G o n d η
  let x i := reference φ (J.read w i)
  let input (p : U) j := D.slot p (inRole j)
  let output (p : U) k := D.slot p (outRole k)
  have read (p) (hp : p ∈ U) (a : Fin 4) : ∃ h : Lˣ, J.read w (D.slot p a) = (h : L) • (φ ∘ x (D.slot p a)) := by
    obtain ⟨z,hz,hp⟩ := mem_biUnion.mp hp
    have hi := D.slot_listed H.quality.width H.quality.size hp a
    exact (reference_spec φ (J.inside (H.good hw) (H.good hz) (J.seed_native H broad cost hw hz) hi)
      (J.nonzero _ (H.good hw) _ (mem_filter.mp hi).1)).2
  have relations (p : U) (k) := row_down φ (fun i => read p p.property (inRole i)) (read p p.property (outRole k))
    (mark p p.property).1 ((mark p p.property).2 k)
  choose c rel using fun (p : U) k => (relations p k).2
  let R : Table K W U m := ⟨x,fun i => reference_ne_zero φ (J.read w i),input,output,c,fun p => (relations p 0).1,rel⟩
  refine ⟨⟨R,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,read,?_⟩⟩; intro p
  obtain ⟨z,hz,hp⟩ := mem_biUnion.mp p.property
  let B := nativeBlock J (H.good hw) (H.good hz) (J.seed_native H broad cost hw hz)
  refine ⟨B,?_,fun v hv => J.seed_match
    (fun _ ht => C.clean_off (fun h => hv (exceptions_sub C h)) ht) broad H cost hw hz⟩
  rintro _ (⟨j,rfl⟩ | ⟨k,rfl⟩)
  · exact D.slot_listed H.quality.width H.quality.size hp (inRole j)
  · exact D.slot_listed H.quality.width H.quality.size hp (outRole k)
end

/-! ## Finite-place and archimedean flags for a second catalogue -/
section
variable {K I τ T : Type*} [Field K] {m b : ℕ}

/-- Homogeneous size in rational coordinates for an arbitrary absolute value. -/
def size (v : AbsoluteValue K ℝ) (x : Vec m K) : ℝ := ∑ j, v (x j)
def mass (v : AbsoluteValue K ℝ) (M : Mat m K) : ℝ := ∑ j, size v (M.col j)

theorem size_nonneg (v : AbsoluteValue K ℝ) (x : Vec m K) : 0 ≤ size v x := sum_nonneg fun _ _ => v.nonneg _

theorem size_pos (v : AbsoluteValue K ℝ) {x : Vec m K} (hx : x ≠ 0) : 0 < size v x := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  exact (v.pos hj).trans_le (single_le_sum (fun i _ => v.nonneg (x i)) (mem_univ j))

theorem size_smul (v : AbsoluteValue K ℝ) (c : K) (x : Vec m K) : size v (c • x) = v c * size v x := by
  simp [size,mul_sum]

theorem mass_pos (v : AbsoluteValue K ℝ) {M : Mat m K} (hm : M ≠ 0) : 0 < mass v M := by
  have existsCol : ∃ j, M.col j ≠ 0 := by by_contra! h; exact hm (Matrix.ext fun i j => congrFun (h j) i)
  obtain ⟨j,hj⟩ := existsCol
  exact (size_pos v hj).trans_le (single_le_sum (fun i _ => size_nonneg v (M.col i)) (mem_univ j))

private theorem size_mulVec (v : AbsoluteValue K ℝ) (M : Mat m K) (x : Vec m K) :
    size v (M.mulVec x) ≤ mass v M * size v x := by
  calc _ ≤ ∑ i, ∑ j, v (M i j) * v (x j) := sum_le_sum fun i _ => by
            simpa only [Matrix.mulVec,dotProduct,map_mul] using v.sum_le univ (fun j => M i j * x j)
       _ = ∑ j, size v (M.col j) * v (x j) := by rw [sum_comm]; simp only [size,sum_mul,col_apply]
       _ ≤ ∑ j, size v (M.col j) * size v x := sum_le_sum fun j _ =>
         mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => v.nonneg (x i)) (mem_univ j)) (size_nonneg ..)
       _ = _ := by rw [mass,sum_mul]

private theorem mass_mul (v : AbsoluteValue K ℝ) (A B : Mat m K) : mass v (A*B) ≤ mass v A * mass v B := by
  unfold mass; rw [mul_sum]; apply sum_le_sum; intro j _; exact size_mulVec v A (B.col j)

def basisMat (x : I → Vec m K) {J : Finset I} (a : Fin m → J) : Mat m K := of fun i j => x (a j) i

/-- Explicit distortion bill: entries and inverse submatrices of a single
literal list only. The inverse of a singular matrix is harmless junk. -/
def cost (v : AbsoluteValue K ℝ) (J : Finset I) (x : I → Vec m K) : ℝ :=
  1 + (∑ i : J, size v (x i)) + m * ∑ a : Fin m → J, mass v (basisMat x a)⁻¹

private theorem nonneg_mass (v : AbsoluteValue K ℝ) (M : Mat m K) : 0 ≤ mass v M := sum_nonneg fun _ _ => size_nonneg ..

/-- All but `b` slots have sizes within a common factor of the matrix mass,
uniformly in the placement `M` (the exceptional slice may move). -/
theorem small_flags [NeZero m] (v : AbsoluteValue K ℝ) (J : Finset I) (x : I → Vec m K)
    (cap : Residue.HyperplaneCap K J x b) (M : Mat m K) {D : ℝ} (hD : cost v J x ≤ D) :
    (J.filter fun i => D * size v (M.mulVec (x i)) < mass v M).card ≤ b := by
  apply cap.test; intro a ha ind
  let k (j : Fin m) : J := ⟨a j,ha j⟩
  let B := basisMat x k
  have bu : IsUnit B := linearIndependent_cols_iff_isUnit.mp ind
  have invb := (isUnit_iff_isUnit_det B).mp bu
  obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun i => size v (M.mulVec (x (a i)))) univ_nonempty
  refine ⟨j,not_lt.mpr ?_⟩
  let z := size v (M.mulVec (x (a j)))
  have bound : mass v (M*B) ≤ m * z := calc
    _ ≤ ∑ _i : Fin m, z := sum_le_sum fun i _ => hj i (mem_univ _)
    _ = _ := by simp
  have bi : mass v B⁻¹ ≤ ∑ a : Fin m → J, mass v (basisMat x a)⁻¹ := single_le_sum (fun a _ => nonneg_mass v (basisMat x a)⁻¹) (mem_univ k)
  have h : (m:ℝ) * mass v B⁻¹ ≤ D := by
    apply le_trans _ hD; unfold cost; have hpos := sum_nonneg (s := univ) (fun (i : J) _ => size_nonneg v (x i)); linarith only [hpos,mul_le_mul_of_nonneg_left bi (Nat.cast_nonneg m)]
  calc mass v M = mass v ((M*B)*B⁻¹) := by rw [mul_assoc,mul_nonsing_inv B invb,mul_one]
       _ ≤ _ := mass_mul v _ _
       _ ≤ (m*z) * mass v B⁻¹ := mul_le_mul_of_nonneg_right bound (nonneg_mass ..)
       _ = (m * mass v B⁻¹) * z := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right h (size_nonneg ..)

/-- One log-width for every template in a second finite catalogue at a
fixed finite family of absolute values. A new placement may be chosen in
each chart, but it is common to its whole list. -/
theorem catalogue_flags [NeZero m] [Finite T] (C : Catalogue τ I K m) (broad : C.Broad b)
    (v : T → AbsoluteValue K ℝ) : ∃ H : ℝ, 0 ≤ H ∧ ∀ t ∈ C.menu, ∀ w, ∀ M : (Mat m K)ˣ,
      ((C.slots t).filter fun i => ¬ (0 < size (v w) ((M : Mat m K).mulVec (C.col t i)) ∧
        |log (size (v w) ((M : Mat m K).mulVec (C.col t i))) - log (mass (v w) (M : Mat m K))| ≤ H)).card ≤ b := by
  obtain ⟨d,hd⟩ := Finite.bddAbove_range (fun z : C.menu × T => cost (v z.2) (C.slots z.1) (C.col z.1))
  let D := max 1 d
  have one : 1 ≤ D := le_max_left ..
  have dp : 0 < D := zero_lt_one.trans_le one
  refine ⟨log D,log_nonneg one,?_⟩
  intro t ht w M
  have bound : cost (v w) (C.slots t) (C.col t) ≤ D :=
    (hd (Set.mem_range_self ((⟨t,ht⟩ : C.menu),w))).trans (le_max_right ..)
  have hm := mass_pos (v w) M.ne_zero
  apply le_trans _ (small_flags _ _ _ (broad t ht) (M : Mat m K) bound)
  apply card_le_card; intro i hi
  obtain ⟨hi,hbad⟩ := mem_filter.mp hi
  apply mem_filter.mpr; refine ⟨hi,?_⟩; by_contra! good
  let A := size (v w) ((M : Mat m K).mulVec (C.col t i))
  have ap : 0 < A := pos_of_mul_pos_right (hm.trans_le good) dp.le
  have xle : size (v w) (C.col t i) ≤ D := by
    apply le_trans _ bound; unfold cost
    have h₁ := single_le_sum (fun (j : C.slots t) _ => size_nonneg (v w) (C.col t (j : I))) (mem_univ (⟨i,hi⟩ : C.slots t))
    have h₂ := sum_nonneg (s := univ) fun (a : Fin m → C.slots t) _ => nonneg_mass (v w) (basisMat (C.col t) a)⁻¹
    linarith only [h₁,mul_nonneg (Nat.cast_nonneg m (α := ℝ)) h₂]
  have upper := (size_mulVec (v w) (M : Mat m K) (C.col t i)).trans (mul_le_mul_of_nonneg_left xle hm.le)
  apply hbad; refine ⟨ap,abs_le.mpr ⟨?_,?_⟩⟩
  · have low := log_le_log hm good; rw [log_mul dp.ne' ap.ne'] at low; linarith
  · have up := log_le_log ap upper; rw [log_mul hm.ne' dp.ne'] at up; linarith
end

/-! ## Relative control on a second pass, without hypothetical local gauges -/

section
variable {K W P τ I : Type*} [Field K] [NumberField K] {m b : ℕ}

def reading (S : Finset (Prime K)) (x : Vec m K) : LogSpace S := fun w => log (size (abv S w) x)

theorem reading_smul (S : Finset (Prime K)) (d : Kˣ) {x : Vec m K} (hx : x ≠ 0) :
    reading S ((d:K) • x) = reading S x + logs S (d:K) := by
  funext w; dsimp only [reading,logs,Pi.add_apply]; rw [size_smul,log_mul ((abv S w).pos d.ne_zero).ne' (size_pos _ hx).ne',add_comm]

/-- All finite and infinite places on the second pass, with no assumption
of integrality, or even bounded eccentricity, of its matrix. -/
theorem second_block [NeZero m] (S : Finset (Prime K)) (C : Catalogue τ I K m) (broad : C.Broad b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {W : Type u} {P : Type v} (R : Table K W P m) (B : Block C R.q), ∃ bad : Finset W,
      bad ⊆ B.wires ∧ bad.card ≤ Fintype.card (Places S)*b ∧ ∀ p, B.Covers R p →
      (∀ w, R.On p w → w ∉ bad) → ∀ k j,
        ‖logs S (R.raw p k j : K) + reading S (R.q (R.input p j)) - reading S (R.q (R.output p k))‖ ≤ M := by
  obtain ⟨H,hH,flags⟩ := catalogue_flags C broad (abv S)
  obtain ⟨L,hL⟩ := Finite.bddAbove_range (fun c : literals C => ‖logs S (c : K)‖)
  let D := max 0 L
  have hD : 0 ≤ D := le_max_left ..
  refine ⟨D+2*H,by linarith,?_⟩
  intro W P R B
  let good (w : Places S) (n : W) := 0 < size (abv S w) ((B.matrix : Mat m K).mulVec (B.x n)) ∧
    |reading S ((B.matrix : Mat m K).mulVec (B.x n)) w - log (mass (abv S w) (B.matrix : Mat m K))| ≤ H
  let cut (w : Places S) := B.wires.filter fun n => ¬ good w n
  let bad := univ.biUnion cut
  have count (w : Places S) : (cut w).card ≤ b := by
    apply le_trans _ (flags B.key B.key.property w B.matrix)
    exact card_le_card_of_injOn B.slot (fun n hn => mem_filter.mpr ⟨B.maps (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩)
      (B.inj.mono (filter_subset ..))
  refine ⟨bad,fun n hn => ?_,?_,?_⟩
  · obtain ⟨w,_,h⟩ := mem_biUnion.mp hn; exact (mem_filter.mp h).1
  · exact card_biUnion_le_card_mul univ cut b fun w _ => count w
  intro p cover avoid k j
  let i := R.input p j
  let o := R.output p k
  let a := R.weight (fun n => (B.scale n)⁻¹) p k j
  let placed (n : W) := (B.matrix : Mat m K).mulVec (B.x n)
  have pass (n) (hn : R.On p n) (w : Places S) : good w n := by
    by_contra h; exact avoid n hn (mem_biUnion.mpr ⟨w,mem_univ _,mem_filter.mpr ⟨cover n hn,h⟩⟩)
  have ri (n) (hn : R.On p n) : reading S (R.q n) = reading S (placed n) + logs S (B.scale n : K) := by
    have e := B.placed n (cover _ hn); rw [e]; apply reading_smul
    intro h; apply R.nz n; rw [e,h,smul_zero]
  have ai : R.On p i := Or.inl ⟨_,rfl⟩
  have ao : R.On p o := Or.inr ⟨_,rfl⟩
  have raw : R.raw p k j = a * B.scale o / B.scale i := by
    simp [a,Table.weight,i,o,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  rw [raw,ri i ai,ri o ao,intrinsic_rescale]
  have bound : ‖logs S (a : K)‖ ≤ D := (hL (Set.mem_range_self (⟨(a : K),B.literal cover k j⟩ : literals C))).trans (le_max_right ..)
  apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ D+2*H)).mpr; intro w
  have ac := (abs_le.mp <| (norm_le_pi_norm (logs S (a : K)) w).trans bound)
  have hi := abs_le.mp (pass i ai w).2; have ho := abs_le.mp (pass o ao w).2
  change |logs S (a : K) w + reading S (placed i) w - reading S (placed o) w| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end

/-! ## The deterministic two-pass arithmetic method -/

section
variable {K W P Z τ I σ J : Type*} [Field K] {m : ℕ}

/-- Index by the passing second blocks only. Rows not in their charts
are paid for in `miss`. Overlap is allowed and costs at most overcounting. -/
structure SecondPass (R : Table K W P m) (C : Catalogue σ J K m) (rows : Finset P) (Z : Type*) [Fintype Z]
    (load : ℕ) where
  block : Z → Block C R.q
  chunk : Z → Finset P
  miss : Finset P
  cover : rows ⊆ miss ∪ univ.biUnion chunk
  contains : ∀ z, ∀ p ∈ chunk z, (block z).Covers R p
  load_le : ∀ z, ∀ w ∈ (block z).wires, ((chunk z).filter fun p => R.On p w).card ≤ load

variable [NumberField K] {C : Catalogue σ J K m} {R : Table K W P m} {rows : Finset P} [Fintype Z] {load b : ℕ}

/-- Worst-case deterministic charge; the width or side of a crop never
enters a local field constant. In particular only `#S + #infinite places`
times the **second** cap appears here. -/
def SecondPass.bill (V : SecondPass R C rows Z load) (S : Finset (Prime K)) (b : ℕ) : ℕ :=
  V.miss.card + Fintype.card Z * ((Fintype.card (Places S) * b) * load)

omit [NumberField K] in
private theorem SecondPass.charge (V : SecondPass R C rows Z load) {good : P → Prop} {n : ℕ}
    (pass : ∀ z, ∃ bad : Finset W, bad ⊆ (V.block z).wires ∧ bad.card ≤ n ∧
      ∀ p ∈ V.chunk z, (∀ w, R.On p w → w ∉ bad) → good p) :
    (rows.filter fun p => ¬good p).card ≤ V.miss.card + Fintype.card Z*(n*load) := by
  choose bad sub card ok using pass
  let hit z := (bad z).biUnion fun w => (V.chunk z).filter fun p => R.On p w
  have inc : (rows.filter fun p => ¬good p) ⊆ V.miss ∪ univ.biUnion hit := by
    intro p hp; obtain ⟨hp,fail⟩ := mem_filter.mp hp
    rcases mem_union.mp (V.cover hp) with hm | hm
    · exact mem_union_left _ hm
    · obtain ⟨z,_,hc⟩ := mem_biUnion.mp hm
      by_contra h
      apply fail (ok z p hc ?_)
      intro w used hw; exact h (mem_union_right _ (mem_biUnion.mpr ⟨z,mem_univ _,mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨hc,used⟩⟩⟩))
  apply (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add_left _ _))
  apply card_biUnion_le_card_mul univ hit (n*load); intro z _
  exact (card_biUnion_le_card_mul (bad z) (fun w => (V.chunk z).filter fun p => R.On p w) load
    (fun w hw => V.load_le _ _ (sub z hw))).trans (Nat.mul_le_mul_right load (card z))

/-- Main finite arithmetic endpoint. The placements in the first pass are
required to match one class **only off** the fixed enlargement `S`. All that is
required of the second pass is its literal charts, a hyperplane cap and
a paid incidence bill. Both the prime set and coefficient menu precede
the wire and row types. The two displayed count bounds imply
`#rows ≤ bill + #menu^4 * #fixed.kept`. -/
theorem two_pass_off [NeZero m] (first : Catalogue τ I K m) (S : Finset (Prime K)) (larger : badPrimes first ⊆ S)
    (second : Catalogue σ J K m) (broad : second.Broad b) :
    ∃ menu : Finset K, 0 ∉ menu ∧ ∀ {W : Type u} {P : Type v} (R : Table K W P m) (rows : Finset P),
    (∀ p ∈ rows, R.MatchedOff first S p) → ∀ {Z : Type z} [Fintype Z] {load : ℕ} (V : SecondPass R second rows Z load),
    V.bill S b < rows.card → ∃ core : Finset P, core ⊆ rows ∧
      rows.card ≤ V.bill S b + core.card ∧ Nonempty (Fixed R core menu) := by
  obtain ⟨M,_,blockBound⟩ := second_block S second broad
  obtain ⟨menu,nozero,calibrate⟩ := fixed_off first S larger M
  refine ⟨menu,nozero,?_⟩; intro W P R rows matched Z _ load V paid
  let X w := reading S (R.q w)
  let keep p := R.Controlled X M p
  have count : (rows.filter fun p => ¬keep p).card ≤ V.bill S b := by
    apply V.charge; intro z
    obtain ⟨bad,inc,bd,ok⟩ := blockBound R (V.block z)
    exact ⟨bad,inc,bd,fun p hp => ok p (V.contains z p hp)⟩
  have total := card_filter_add_card_filter_not (s := rows) keep
  have bound : rows.card ≤ V.bill S b + (rows.filter keep).card := by omega
  have someRows : (rows.filter keep).Nonempty := card_pos.mp (by change V.bill S b < rows.card at paid; omega)
  exact ⟨_,filter_subset ..,bound,calibrate R _ someRows (fun p hp => matched p (mem_filter.mp hp).1) X (fun _ hp => (mem_filter.mp hp).2)⟩

/-- The method with exactly the canonical exceptional set. -/
theorem two_pass [NeZero m] (first : Catalogue τ I K m) (second : Catalogue σ J K m) (broad : second.Broad b) :
    ∃ menu : Finset K, 0 ∉ menu ∧ ∀ {W : Type u} {P : Type v} (R : Table K W P m) (rows : Finset P),
    (∀ p ∈ rows, R.Matched first p) → ∀ {Z : Type z} [Fintype Z] {load : ℕ} (V : SecondPass R second rows Z load),
    V.bill (badPrimes first) b < rows.card → ∃ core : Finset P, core ⊆ rows ∧
      rows.card ≤ V.bill (badPrimes first) b + core.card ∧ Nonempty (Fixed R core menu) :=
  two_pass_off first _ (Finset.Subset.refl _) second broad
end

/-! ## Finite arithmetic client of the physical weld -/

section
variable {L : Type*} [Field L] [CharZero L] {τ I σ J₀ : Type*} {m : ℕ} [NeZero m]

/-- End-to-end, deterministic, from algebraic-field placements, an uncolored
paid run and marked rank-two interpolation. `Q` is the *given wire table*
in one rational reference. Its second-pass bill is an incidence bill, not
a bound on the number of labels, on valuations, or on the readings. -/
theorem from_ambient (C : Catalogue τ I L m) (F : Descent C) (second : Catalogue σ J₀ F.K m)
    {b₂ : ℕ} (broad₂ : second.Broad b₂) : ∃ menu : Finset F.K, 0 ∉ menu ∧
    ∀ {W : Type u} {P : Type v} {D : Patch W P} {A η loss : ℝ} {s r N e b d n : ℕ} {G : Tile → Bool} {o : Tile}
      (J : Atlas D A s G C (RingHom.id L)), D.Run A s G r N e d n η → C.Broad b → m*b ≤ e →
      loss < 1 → D.Paid s G o n d η loss →
      let Z := D.kept s G o n d η
      let U := keptRows D s G o n d η
      (∀ w ∈ Z, Marked D (J.read w) U) → (1-loss)*(square o n).card ≤ Z.card ∧ r*Z.card ≤ U.card ∧
      ∃ w ∈ Z, ∃ Q : CropTable (F.atlas J) w U, ∀ {B : Type z} [Fintype B] {load : ℕ}
        (V : SecondPass Q.table second univ B load), V.bill (badPrimes F.cat) b₂ < U.card →
        ∃ core : Finset U, U.card ≤ V.bill (badPrimes F.cat) b₂ + core.card ∧ Nonempty (Fixed Q.table core menu) := by
  obtain ⟨menu,nz,finish⟩ := two_pass F.cat second broad₂
  refine ⟨menu,nz,?_⟩
  intro W P D A η loss s r N e b d n G o J H broad cost loss_lt paid Z U marked
  obtain ⟨w,hw⟩ := H.reference loss_lt paid
  obtain ⟨Q⟩ := crop_table (F.atlas J) H (F.broad _ broad) cost hw (marked w hw)
  refine ⟨H.population paid,H.kept_rows,w,hw,Q,?_⟩
  intro B _ load V hb
  obtain ⟨core,_,size,result⟩ := finish Q.table univ (fun p _ => Q.matched p) V (by simpa using hb)
  exact ⟨core,by simpa using size,result⟩

section Restore
variable {K W P : Type*} [Field K] [NumberField K] {φ : K →+* L} {C : Catalogue τ I K m} {D : Patch W P}
  {A : ℝ} {s : ℕ} {G : Tile → Bool} {J : Atlas D A s G C φ} {w : Tile} {U : Finset P}

omit [CharZero L] in
/-- Write the two returned additions on the actual ambient readings at the
reference seed. A single multiplier is selected for each original wire
name, not one per row. This makes no claim about unmarked crossings. -/
theorem CropTable.restore (Q : CropTable J w U) {core : Finset U} {menu : Finset K} (T : Fixed Q.table core menu) :
    ∃ scale : W → Lˣ, ∀ p ∈ T.kept, ∀ k, (scale (D.slot p (outRole k)) : L) • J.read w (D.slot p (outRole k)) =
      φ (T.word k 0) • ((scale (D.slot p (inRole 0)) : L) • J.read w (D.slot p (inRole 0))) +
      φ (T.word k 1) • ((scale (D.slot p (inRole 1)) : L) • J.read w (D.slot p (inRole 1))) := by
  let link i (d : Lˣ) := J.read w i = (d : L) • (φ ∘ Q.table.q i)
  let d i := if h : ∃ a, link i a then h.choose else 1
  let scale i := Units.map φ.toMonoidHom (T.scale i) / d i
  have eqn (p : U) (a : Fin 4) : (scale (D.slot p a) : L) • J.read w (D.slot p a) = φ ∘ ((T.scale (D.slot p a) : K) • Q.table.q (D.slot p a)) := by
    have ex : ∃ c, link (D.slot p a) c := Q.read p p.property a
    have he : link (D.slot p a) (d (D.slot p a)) := by simpa only [d,dite_eq_left ex] using ex.choose_spec
    rw [show J.read w (D.slot p a) = _ from he,smul_smul]; funext i; simp [scale,Function.comp_apply]
  refine ⟨scale,?_⟩; intro p hp k; rw [eqn,eqn,eqn,← Q.out,← Q.inp,← Q.inp,T.add p hp k]; funext j
  simp [Pi.smul_apply,Function.comp_apply]
end Restore
end
end E101.Weld.Arithmetic
