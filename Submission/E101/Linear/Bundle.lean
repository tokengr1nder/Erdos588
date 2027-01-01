/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Process.Mask
public import Submission.E101.Process.Core
public import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public noncomputable section

/-! # Borel frames in actual evaluation coordinates

The ambient space is a countable product, not a Hilbert completion. On a
constant finite-dimensional stratum a Borel range graph suffices: the tuple
of profiles reading the identity on a candidate pivot list is either absent
or unique. Lusin–Souslin applies to this *injective* projection. No choice
of a measurable extension of the profiles to the parent is involved.
-/
namespace E101.Bundle
open Process Stationary Module Submodule LinearMap Set Function MeasureTheory Motion Filter
section
abbrev Vec (r : ℕ) := Fin r → ℝ
abbrev unitVec {r : ℕ} (j : Fin r) : Vec r := Pi.single j 1

variable {Ω I : Type*} {r : ℕ}

/-- Read a list of actual slots in a subspace of the product. -/
def project (V : Submodule ℝ (I → ℝ)) (f : Fin r → I) : V →ₗ[ℝ] Vec r := (funLeft ℝ ℝ f).comp V.subtype

/-- Evaluations separate profiles, so in finite dimension a basis of the dual
can be picked among evaluations, including the empty basis in rank zero. -/
theorem exists_project_bijective (V : Submodule ℝ (I → ℝ)) [FiniteDimensional ℝ V]
    (hd : finrank ℝ V = r) : ∃ f : Fin r → I, Bijective (project V f) := by
  let a (i : I) : Dual ℝ V := (LinearMap.proj i).comp V.subtype
  have hz : (span ℝ (Set.range a)).dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    rw [← SetLike.mem_coe, coe_dualCoannihilator_span] at hw
    exact Subtype.ext (funext fun i => hw _ (mem_range_self i))
  have ht : span ℝ (Set.range a) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := span ℝ (Set.range a)), hz, dualAnnihilator_bot]
  have e : finrank ℝ (span ℝ (Set.range a)) = r := by rw [ht, finrank_top, Subspace.dual_finrank_eq, hd]
  obtain ⟨l,_,hl⟩ := (basis_criterion ℝ a r).mp ⟨inferInstance,e⟩
  simp only [← Set.range_comp] at hl
  have hi : Injective (project V l) := by
    apply ker_eq_bot.mp <| ker_eq_bot'.mpr ?_
    intro w hw
    have h : span ℝ (Set.range (a ∘ l)) ≤ ker (Dual.eval ℝ V w) := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩; exact congrFun hw j
    exact Subtype.ext (funext fun i => h (hl i))
  exact ⟨l, hi, (injective_iff_surjective_of_finrank_eq_finrank (hd.trans (finrank_fin_fun ℝ).symm)).mp hi⟩

variable [MeasurableSpace Ω]

/-- A Borel linear trivialization in fixed dimension. The inverse coefficients
of any member are just its readings on `pivot`; `eval` below gives the
forward coefficients on *every* slot. -/
structure ReadFrame (V : Ω → Submodule ℝ (I → ℝ)) (r : ℕ) where
  basisMap : ∀ z, Vec r ≃ₗ[ℝ] V z
  pivot : Ω → Fin r → I
  measurable_pivot : ∀ j i, MeasurableSet {z | pivot z j = i}
  pivot_apply : ∀ z c j, (basisMap z c).val (pivot z j) = c j
  measurable_column : ∀ i j, Measurable fun z => (basisMap z (unitVec j)).val i

namespace ReadFrame
variable {V : Ω → Submodule ℝ (I → ℝ)} (F : ReadFrame V r)

def eval (z : Ω) (i : I) (j : Fin r) : ℝ := (F.basisMap z (unitVec j)).val i

theorem reconstruct (z : Ω) (c : Vec r) (i : I) :
    (F.basisMap z c).val i = ∑ j, c j * F.eval z i j := by
  have h := congrArg (fun v : Vec r => (F.basisMap z v).val i) ((Pi.basisFun ℝ (Fin r)).sum_repr c)
  simpa [eval, Pi.basisFun_apply, unitVec, Finset.sum_apply] using h.symm

theorem coords (z : Ω) (w : V z) (j : Fin r) : (F.basisMap z).symm w j = w.val (F.pivot z j) := by
  simpa using (F.pivot_apply z ((F.basisMap z).symm w) j).symm
end ReadFrame

/-- Borel evaluation at a varying countable pivot, with no measurable-space
instance needed for the index type. -/
theorem measurable_pick [Countable I] {f : Ω → I → ℝ} {i : Ω → I}
    (hf : ∀ j, Measurable fun z => f z j) (hi : ∀ j, MeasurableSet {z | i z = j}) :
    Measurable fun z => f z (i z) := by
  intro s hs
  have he : (fun z => f z (i z)) ⁻¹' s = ⋃ j, {z | i z = j} ∩ (fun z => f z j) ⁻¹' s := by
    ext z; simp +contextual
  rw [he]; exact .iUnion fun j => (hi j).inter (hf j hs)

private theorem measurable_of_graph {B : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    [StandardBorelSpace Ω] (f : Ω → B) (h : MeasurableSet {p : Ω × B | p.2 = f p.1}) : Measurable f := by
  intro s hs
  have he : f ⁻¹' s = Prod.fst '' ({p : Ω × B | p.2 = f p.1} ∩ Prod.snd ⁻¹' s) := by ext x; simp
  rw [he]; apply (h.inter (measurable_snd hs)).image_of_measurable_injOn measurable_fst
  rintro ⟨x,b⟩ ⟨hb,_⟩ ⟨y,c⟩ ⟨hc,_⟩ (rfl : x = y)
  exact Prod.ext rfl (hb.trans hc.symm)

private theorem project_surj {V : Submodule ℝ (I → ℝ)} {f : Fin r → I}
    (h : ∀ j, unitVec j ∈ LinearMap.range (project V f)) : Surjective (project V f) := by
  apply range_eq_top.mp <| top_unique ?_
  rw [← (Pi.basisFun ℝ (Fin r)).span_eq]
  exact span_le.mpr (Set.forall_mem_range.mpr fun j => by simpa [Pi.basisFun_apply, unitVec] using h j)

/-- At the upper bound a surjective pivot projection must be injective.
Consequently its success set is Borel even before we know the exact rank. -/
theorem measurableSet_project_bijective [StandardBorelSpace Ω] [Countable I]
    (V : Ω → Submodule ℝ (I → ℝ)) (graph : MeasurableSet {p : Ω × (I → ℝ) | p.2 ∈ V p.1})
    (bound : ∀ z, FiniteDimensional ℝ (V z) ∧ finrank ℝ (V z) ≤ r) (f : Fin r → I) :
    MeasurableSet {z | Bijective (project (V z) f)} := by
  let N (f : Fin r → I) : Set (Ω × (Fin r → I → ℝ)) := {p | ∀ j, p.2 j ∈ V p.1 ∧ ∀ k, p.2 j (f k) = unitVec j k}
  have hm (f) : MeasurableSet (N f) := by
    apply Measurable.setOf; refine .forall fun j => Measurable.and ?_ (.forall fun k => ?_)
    · exact graph.mem.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
    · exact ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)).eq_const _
  have bij {f} {p} (hp : p ∈ N f) : Bijective (project (V p.1) f) := by
    have h := project_surj (fun j => ⟨⟨p.2 j, (hp j).1⟩, funext (hp j).2⟩)
    let := (bound p.1).1
    have eq := le_antisymm ((bound p.1).2.trans_eq (finrank_fin_fun ℝ).symm) (finrank_le_finrank_of_surjective h)
    exact ⟨(injective_iff_surjective_of_finrank_eq_finrank eq).mpr h,h⟩
  have he : {z | Bijective (project (V z) f)} = Prod.fst '' N f := by
    ext z; constructor
    · intro h; choose w hw using fun j => h.2 (unitVec j)
      exact ⟨(z,fun j => (w j).val), fun j => ⟨(w j).property, congrFun (hw j)⟩,rfl⟩
    · rintro ⟨p,hp,rfl⟩; exact bij hp
  rw [he]; apply (hm f).image_of_measurable_injOn measurable_fst
  rintro ⟨z,w⟩ hw ⟨_,u⟩ hu (rfl : z = _)
  refine Prod.ext rfl (funext fun j => congrArg Subtype.val ((bij hw).1 (a₁ := ⟨w j,(hw j).1⟩)
    (a₂ := ⟨u j,(hu j).1⟩) (funext fun k => ((hw j).2 k).trans ((hu j).2 k).symm)))

/-- Choose a countable witness measurably; no correctness assertion on the
locus where there is none. In particular no search through real matrices. -/
theorem countable_choice {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Countable A] [Nonempty A]
    (P : Ω → A → Prop) (hP : ∀ a, Measurable fun z => P z a) :
    ∃ f : Ω → A, Measurable f ∧ ∀ z, (∃ a, P z a) → P z (f z) := by
  classical
  obtain ⟨e,onto⟩ := exists_surjective_nat A
  let test z n := P z (e n) ∨ ¬ ∃ a, P z a
  have ex z : ∃ n, test z n := by
    by_cases h : ∃ a, P z a
    · obtain ⟨n,hn⟩ := onto.exists.mp h; exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr h⟩
  exact ⟨fun z => e (Nat.find (ex z)), (measurable_of_countable e).comp
    (measurable_find ex fun n => ((hP _).or (Measurable.exists hP).not).setOf),
    fun z h => (Nat.find_spec (ex z)).resolve_right (not_not_intro h)⟩

/-- Constant-rank graph constructor. `V` need not be presented by an operator,
or admit a measurable family of lifts. Only its actual Borel graph is used. -/
theorem exists_readFrame_of_graph [StandardBorelSpace Ω] [Countable I]
    (V : Ω → Submodule ℝ (I → ℝ)) (graph : MeasurableSet {p : Ω × (I → ℝ) | p.2 ∈ V p.1})
    (hd : ∀ z, FiniteDimensional ℝ (V z) ∧ finrank ℝ (V z) = r) : Nonempty (ReadFrame V r) := by
  classical
  cases isEmpty_or_nonempty Ω with
  | inl => exact ⟨⟨isEmptyElim, isEmptyElim, fun _ _ => (measurable_of_empty _).setOf, isEmptyElim, fun _ _ => measurable_of_empty _⟩⟩
  | inr =>
    let good z (f : Fin r → I) := Bijective (project (V z) f)
    have mg f : MeasurableSet {z | good z f} := measurableSet_project_bijective V graph (fun z => ⟨(hd z).1,(hd z).2.le⟩) f
    have ex (z) : ∃ f, good z f := by let := (hd z).1; exact exists_project_bijective _ (hd z).2
    let : Nonempty (Fin r → I) := ⟨(ex (Classical.arbitrary Ω)).choose⟩
    let : MeasurableSpace (Fin r → I) := ⊤
    obtain ⟨f,meas,spec⟩ := countable_choice good fun a => measurableSet_setOfPred.mp (mg a)
    have mf j i : MeasurableSet {z | f z j = i} := meas (t := {u | u j = i}) trivial
    let B z := (LinearEquiv.ofBijective (project (V z) (f z)) (spec z (ex z))).symm
    have piv z c j : (B z c).val (f z j) = c j := congrFun ((B z).symm_apply_apply c) j
    refine ⟨⟨B, f, mf, piv, fun i j => (measurable_pi_apply i).comp (measurable_of_graph (fun z => (B z (unitVec j)).val) ?_)⟩⟩
    have he : {p : Ω × (I → ℝ) | p.2 = (B p.1 (unitVec j)).val} =
        {p | p.2 ∈ V p.1} ∩ {p | ∀ l, p.2 (f p.1 l) = unitVec j l} := by
      ext ⟨z,w⟩; constructor
      · intro hw; change w = (B z (unitVec j)).val at hw; subst w; exact ⟨(B z _).property,piv z _⟩
      · rintro ⟨hw,hc⟩; exact congrArg Subtype.val ((spec z (ex z)).1
          (a₁ := ⟨w,hw⟩) (a₂ := B z _) (funext fun l => (hc l).trans (piv z _ l).symm))
    rw [he]; refine graph.inter <| Measurable.setOf <| .forall fun l => Measurable.eq_const ?_ _
    exact measurable_pick (fun i => (measurable_pi_apply i).comp measurable_snd) (fun i => (mf l i).preimage measurable_fst)
end

/-! ## Read-system and generator presentations of Borel fields -/
section
variable {Ω I J S : Type*} [MeasurableSpace Ω]

def HasDim (V : Submodule ℝ (I → ℝ)) (r : ℕ) := FiniteDimensional ℝ V ∧ finrank ℝ V = r

structure BorelField (Ω I : Type*) [MeasurableSpace Ω] where
  space : Ω → Submodule ℝ (I → ℝ)
  graph : MeasurableSet {p : Ω × (I → ℝ) | p.2 ∈ space p.1}
  stratum : ∀ n, MeasurableSet {z | HasDim (space z) n}

namespace BorelField
/-- Restrict the **base** (as opposed to restricting the read indices). -/
def comap {Ω' : Type*} [MeasurableSpace Ω'] (V : BorelField Ω I) (f : Ω' → Ω) (hf : Measurable f) :
    BorelField Ω' I where
  space := V.space ∘ f
  graph := V.graph.preimage ((hf.comp measurable_fst).prodMk measurable_snd)
  stratum n := (V.stratum n).preimage hf
end BorelField

theorem hasDim_read_iff (R : System J S) (a : I → Sparse S) (r : ℕ) :
    HasDim (LinearMap.range (read R a)) r ↔ ∃ f : Fin r → I, IsReadChart R a f := by
  constructor
  · rintro ⟨hfd,hd⟩
    have bound n (f : Fin n → I) : readRank R (a ∘ f) ≤ r := by
      have he : read R (a ∘ f) = (funLeft ℝ ℝ f).comp (read R a) := by ext w i; simp [Function.comp_def]
      rw [readRank, he, LinearMap.range_comp, ← hd]; exact finrank_map_le ..
    obtain ⟨n,_,f,hf⟩ := exists_readChart_of_bounded R a r bound
    have he := (LinearEquiv.ofBijective _ (chartMap_bijective R a f hf)).finrank_eq
    rw [hd, finrank_fin_fun] at he; subst n; exact ⟨f,hf⟩
  · rintro ⟨f,hf⟩
    let e := LinearEquiv.ofBijective _ (chartMap_bijective R a f hf)
    exact ⟨Module.Finite.equiv e.symm,e.finrank_eq.trans (finrank_fin_fun ℝ)⟩

/-- Simultaneous, possibly varying, countably many readings of a countable
sparse parent. No finite-dimensionality is required of the full kernel. -/
def BorelField.ofReads [Countable J] [Countable S] [Countable I] (R : Ω → System J S)
    (a : Ω → I → Sparse S) (hR : MeasurableRows R) (ha : MeasurableRows a) : BorelField Ω I where
  space z := LinearMap.range (read (R z) (a z))
  graph := measurableSet_readGraph R a hR ha
  stratum n := by simp_rw [hasDim_read_iff]; exact (Measurable.exists fun f => measurable_isReadChart R a hR ha f).setOf

/-- Borel columns in a common product. Independence is **not** a premise. -/
structure Generators (Ω J I : Type*) [MeasurableSpace Ω] where
  col : Ω → J → I → ℝ
  meas : ∀ j i, Measurable fun z => col z j i

namespace Generators
variable (A : Generators Ω J I)

def space (z : Ω) := span ℝ (Set.range (A.col z))

/-- Append generators without assuming transversality to the old span. -/
def append {K : Type*} (B : Generators Ω K I) : Generators Ω (J ⊕ K) I where
  col z := Sum.elim (A.col z) (B.col z)
  meas := fun j => Sum.rec (A.meas) (B.meas) j

@[simp] theorem space_append {K : Type*} (B : Generators Ω K I) (z : Ω) :
    (A.append B).space z = A.space z ⊔ B.space z := by simp [space,append,Set.Sum.elim_range,span_union]

def sparseGen [Fintype J] (z : Ω) (i : I) : Sparse J :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ J).symm fun j => A.col z j i

theorem genRange [Fintype J] (z : Ω) :
    LinearMap.range (read (0 : System Empty J) (A.sparseGen z)) = A.space z := by
  rw [space, ← Fintype.range_linearCombination]
  have he (w : full (0 : System Empty J)) : read 0 (A.sparseGen z) w = Fintype.linearCombination ℝ (A.col z) w.val := by
    funext i
    simp only [read_apply, sparseGen, pairing, Finsupp.linearCombination_eq_fintype_linearCombination_apply,
      Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  ext x; constructor
  · rintro ⟨w,rfl⟩; exact ⟨w.val,(he w).symm⟩
  · rintro ⟨c,rfl⟩; exact ⟨⟨c,(mem_full_iff ..).2 nofun⟩, he _⟩

/-- Finite lists are read systems on *free coefficients*, not independent
frames. Rank drops and identically zero gauges require no special cases. -/
def finiteField [Fintype J] [Countable I] : BorelField Ω I := by
  let V := BorelField.ofReads (fun _ : Ω => (0 : System Empty J)) A.sparseGen (fun j => nomatch j)
    (fun i j => A.meas j i)
  exact { space := A.space, graph := by simpa only [V, BorelField.ofReads,A.genRange] using V.graph,
          stratum := fun n => by simpa only [V, BorelField.ofReads,A.genRange] using V.stratum n }
end Generators
end

/-! ## Further restrictions and finite gauge enlargement -/
section
variable {Ω I J : Type*}

/-- Zero extension from the retained slots; in particular no dummy degrees of
freedom are introduced by using one fixed countable ambient product. -/
def pad (b : I → Bool) : ({i // b i = true} → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun w i := if h : b i = true then w ⟨i,h⟩ else 0
  map_add' x y := by ext i; split <;> simp_all
  map_smul' c x := by ext i; split <;> simp_all

def retain (b : I → Bool) : (I → ℝ) →ₗ[ℝ] (I → ℝ) := (pad b).comp (funLeft ℝ ℝ Subtype.val)

@[simp] theorem retain_apply (b : I → Bool) (w : I → ℝ) (i : I) :
    retain b w i = if b i then w i else 0 := by change dite _ _ _ = _; split <;> simp_all

theorem retain_comp (b c : I → Bool) : (retain c).comp (retain b) = retain (fun i => b i && c i) := by
  apply LinearMap.ext; intro w; funext i; cases hb : b i <;> cases hc : c i <;> simp [hb,hc]

variable [MeasurableSpace Ω]

/-- Restrict every generator, not just the members of one chosen basis. -/
def Generators.restrict (A : Generators Ω J I) (b : Ω → I → Bool) (hb : ∀ i, Measurable fun z => b z i) :
    Generators Ω J I where
  col z j := retain (b z) (A.col z j)
  meas j i := by simp only [retain_apply]; exact .ite ((hb i).eq_const true).setOf (A.meas j i) measurable_const

@[simp] theorem Generators.space_restrict (A : Generators Ω J I) (b : Ω → I → Bool) (hb) (z : Ω) :
    (A.restrict b hb).space z = (A.space z).map (retain (b z)) := by
  simp only [Generators.space,Submodule.map_span,← Set.range_comp]; rfl

section Algebra
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The dimension of `(U + G) / G`, computed as the image of `U` in the
ambient quotient. The gauge need not be contained in the tracked space. -/
def deficit (U G : Submodule ℝ E) : ℕ := finrank ℝ (U.map G.mkQ)

theorem deficit_le (U G : Submodule ℝ E) [FiniteDimensional ℝ U] :
    deficit U G ≤ finrank ℝ U := finrank_map_le ..

/-- A single inequality simultaneously allows restriction and replacement of
the restricted gauge by a larger one. -/
theorem deficit_map_le (U G : Submodule ℝ E) [FiniteDimensional ℝ U]
    (f : E →ₗ[ℝ] F) (H : Submodule ℝ F) (incl : G.map f ≤ H) :
    deficit (U.map f) H ≤ deficit U G := by
  let q := G.mapQ H f (map_le_iff_le_comap.mp incl)
  have he : (U.map G.mkQ).map q = (U.map f).map H.mkQ := by rw [← Submodule.map_comp, ← Submodule.map_comp, mapQ_mkQ]
  unfold deficit; rw [← he]; exact finrank_map_le ..

theorem deficit_eq_sub (U G : Submodule ℝ E) [FiniteDimensional ℝ U] [FiniteDimensional ℝ G] :
    deficit U G = finrank ℝ ↥(U ⊔ G) - finrank ℝ G := by
  let V := U ⊔ G
  let f := G.mkQ.domRestrict V
  have hR : LinearMap.range f = U.map G.mkQ := by
    simp only [f,LinearMap.range_domRestrict,V,Submodule.map_sup,mkQ_map_self,sup_bot_eq]
  have hK : finrank ℝ (ker f) = finrank ℝ G := by
    have he : (ker f).map V.subtype = G := by
      change (comap V.subtype (ker G.mkQ)).map V.subtype = G
      rw [ker_mkQ,map_comap_subtype,inf_eq_right.mpr (show G ≤ V from le_sup_right)]
    exact (Submodule.equivMapOfInjective _ V.subtype_injective _).finrank_eq.trans (congrArg (fun S : Submodule ℝ E => finrank ℝ S) he)
  have h := f.finrank_range_add_finrank_ker
  rw [hR,hK] at h; exact Nat.eq_sub_of_add_eq h

/-- Adding a genuinely new gauge member of the old sum pays at least one unit
of deficit *before* any subsequent restriction. -/
theorem deficit_lt_of_gauge (U G H : Submodule ℝ E) [FiniteDimensional ℝ U]
    [FiniteDimensional ℝ G] [FiniteDimensional ℝ H] (hGH : G < H) (hH : H ≤ U ⊔ G) :
    deficit U H < deficit U G := by
  rw [deficit_eq_sub, deficit_eq_sub, show U ⊔ H = U ⊔ G from
    le_antisymm (sup_le le_sup_left hH) (sup_le_sup_left hGH.le U)]
  have h := Submodule.finrank_lt_finrank_of_lt hGH
  have h' := Submodule.finrank_mono hH
  omega
end Algebra
end

/-! ## Moving a full parent motion between physical labs -/
section
open Matrix

abbrev Profile := FlagSlot → ℝ

def labMap (g : Cell) : Profile →ₗ[ℝ] Profile where
  toFun w s := if s.2 = 0 then w (Code.moveFlag g s.1,0) + (g.1 : ℝ) * w (Code.moveFlag g s.1,1)
    else w (Code.moveFlag g s.1,1)
  map_add' w u := by funext s; by_cases h : s.2 = 0 <;> simp [h]; ring
  map_smul' a w := by funext s; by_cases h : s.2 = 0 <;> simp [h]; ring

@[simp] theorem labMap_k (g : Cell) (w : Profile) (i : Flag) :
    labMap g w (i,0) = w (Code.moveFlag g i,0) + (g.1 : ℝ) * w (Code.moveFlag g i,1) := rfl
@[simp] theorem labMap_a (g : Cell) (w : Profile) (i : Flag) :
    labMap g w (i,1) = w (Code.moveFlag g i,1) := rfl

@[simp] theorem labMap_zero (w : Profile) : labMap 0 w = w := by funext ⟨i,c⟩; fin_cases c <;> simp

theorem labMap_add (g h : Cell) (w : Profile) : labMap (g+h) w = labMap g (labMap h w) := by
  funext ⟨i,c⟩; fin_cases c <;> simp [add_mul]; ring

/-- The ambient linear equivalence (the inverse is the negative lab shift). -/
def lab (g : Cell) : Profile ≃ₗ[ℝ] Profile :=
  { labMap g with
    invFun := labMap (-g)
    left_inv := fun w => by change labMap (-g) (labMap g w) = w; rw [← labMap_add,neg_add_cancel,labMap_zero]
    right_inv := fun w => by change labMap g (labMap (-g) w) = w; rw [← labMap_add,add_neg_cancel,labMap_zero] }

@[simp] theorem lab_apply (g : Cell) (w : Profile) : lab g w = labMap g w := rfl

theorem measurable_lab {Ω : Type*} [MeasurableSpace Ω] {w : Ω → Profile}
    (hw : ∀ i, Measurable fun z => w z i) (g : Cell) (s : FlagSlot) : Measurable fun z => lab g (w z) s := by
  rcases s with ⟨i,c⟩; fin_cases c
  · exact (hw _).add (measurable_const.mul (hw _))
  · exact hw _

/-- Site residuals, name equalities (both coefficients), and zero-padding
are all preserved. Nothing here discards any equation of the parent. -/
theorem lab_mem_full (g : Cell) (P : Code) {w : Profile} (hw : w ∈ full (flagRows P)) :
    lab g w ∈ full (flagRows (Code.shift g P)) := by
  have h := (mem_full_iff ..).1 hw
  apply (mem_full_iff ..).2
  rintro (⟨p,o⟩ | (⟨⟨i,j⟩,c⟩ | ⟨i,c⟩))
  · cases hp : P.live (g+p) with
    | false => simp [flagRows,hp]
    | true =>
      have H := h (.inl (g+p,o))
      simp only [flagRows,hp,ite_true,pairing_siteRow] at H
      simp only [flagRows,Code.shift_live,hp,ite_true,pairing_siteRow,Code.shift_pos,Prod.fst_sub,Code.shift_vel,
        lab_apply,labMap_k,labMap_a,Code.moveFlag]
      convert H using 2
      funext j; ring
  · cases hij : P.same (Code.moveFlag g i) (Code.moveFlag g j) with
    | false => simp [flagRows,hij]
    | true =>
      have H (d : Fin 2) : w (Code.moveFlag g i,d) = w (Code.moveFlag g j,d) := by
        simpa [flagRows,hij,sub_eq_zero] using h (.inr (.inl ((Code.moveFlag g i,Code.moveFlag g j),d)))
      fin_cases c <;> simp [flagRows,hij,H]
  · cases hi : P.live (g+i.1) with
    | true => simp [flagRows,hi]
    | false =>
      have H (d : Fin 2) : w (Code.moveFlag g i,d) = 0 := by
        simpa [flagRows,Code.moveFlag,hi] using h (.inr (.inr (Code.moveFlag g i,d)))
      fin_cases c <;> simp [flagRows,hi,H]

/-- Exact transport of the full parent, even before any rank bound. -/
theorem map_full_lab (g : Cell) (P : Code) :
    (full (flagRows P)).map (lab g).toLinearMap = full (flagRows (Code.shift g P)) := by
  apply le_antisymm
  · rintro _ ⟨w,hw,rfl⟩; exact lab_mem_full g P hw
  · intro w hw
    refine ⟨lab (-g) w, ?_, ?_⟩
    · change lab (-g) w ∈ full (flagRows P)
      simpa only [← Code.shift_add, neg_add_cancel, Code.shift_zero] using lab_mem_full (-g) _ hw
    · exact (lab g).apply_symm_apply w
end

/-! ## Actual restrictions of the full parent to live slots -/
def liveSlots (X : Code) (s : FlagSlot) : Bool := X.live s.1.1

def parentSpace (P X : Code) : Submodule ℝ Profile := (full (flagRows P)).map (retain (liveSlots X))

/-- One global extension, not a different motion for every finite list. -/
theorem mem_parentSpace (P X : Code) (w : Profile) : w ∈ parentSpace P X ↔
    ∃ u ∈ full (flagRows P), ∀ s : FlagSlot, w s = if X.live s.1.1 then u s else 0 := by
  constructor
  · rintro ⟨u,hu,rfl⟩; exact ⟨u,hu,fun s => retain_apply _ _ s⟩
  · rintro ⟨u,hu,h⟩; exact ⟨u,hu,funext fun s => (retain_apply ..).trans (h s).symm⟩

def slotRead (X : Code) (s : FlagSlot) : Sparse FlagSlot := if X.live s.1.1 then coord s else 0

theorem range_slotRead (P X : Code) : LinearMap.range (read (flagRows P) (slotRead X)) = parentSpace P X := by
  have he : read (flagRows P) (slotRead X) = (retain (liveSlots X)).domRestrict (full (flagRows P)) := by
    apply LinearMap.ext; intro w; funext s; cases h : X.live s.1.1 <;> simp [slotRead,h,liveSlots]
  rw [he,LinearMap.range_domRestrict,parentSpace]

/-- The Borel graph and finite rank strata of the actual padded restrictions. -/
def parentField {Ω : Type*} [MeasurableSpace Ω] (P X : Ω → Code) (hP : Measurable P) (hX : Measurable X) :
    BorelField Ω FlagSlot := by
  let V := BorelField.ofReads (flagRows ∘ P) (slotRead ∘ X) (fun j i => (measurable_flagRows j i).comp hP)
    (fun s i => by
      simp only [Function.comp_apply,slotRead,apply_ite (fun f : Sparse FlagSlot => f i)]
      exact Measurable.ite (((Code.continuous_live s.1.1).measurable.comp hX).eq_const true).setOf measurable_const measurable_const)
  exact { space := fun z => parentSpace (P z) (X z), graph := by simpa only [V,BorelField.ofReads,Function.comp_apply,range_slotRead] using V.graph,
          stratum := fun n => by simpa only [V,BorelField.ofReads,Function.comp_apply,range_slotRead] using V.stratum n }

/-- The core's list bound, testing only retained flags (and hence never
requiring a rank bound on all of `P`). Empty masks and rank zero are allowed. -/
theorem finite_parentSpace (P X : Code) (b : ℕ)
    (bound : ∀ m (l : Fin m → FlagSlot), (∀ j, X.live (l j).1.1 = true) → restrictionRank (flagRows P) l ≤ b) :
    FiniteDimensional ℝ (parentSpace P X) ∧ finrank ℝ (parentSpace P X) ≤ b := by
  let k := liveSlots X
  let f := (Subtype.val : {s // k s = true} → FlagSlot)
  obtain ⟨hf,hb⟩ := finiteDimensional_of_bounded (flagRows P) (coord ∘ f) b (fun m l => bound m (f ∘ l) (fun j => (l j).property))
  have he : parentSpace P X = (LinearMap.range (restrictSlots (flagRows P) f)).map (pad k) := by
    rw [← LinearMap.range_comp, ← range_slotRead]
    congr 1; apply LinearMap.ext; intro w; funext s
    change read _ _ _ s = dite (k s = true) _ _
    by_cases h : k s = true <;> simp [slotRead,k,liveSlots] at h ⊢ <;> simp [h,f]
    exact (restrictSlots_apply (flagRows P) f w ⟨s,h⟩).symm
  rw [he]; exact ⟨Module.Finite.map ..,(finrank_map_le ..).trans hb⟩

theorem retain_lab (X : Code) (g : Cell) : (lab g).toLinearMap.comp (retain (liveSlots X)) =
    (retain (liveSlots (Code.shift g X))).comp (lab g).toLinearMap := by
  apply LinearMap.ext; intro w; funext ⟨i,c⟩
  fin_cases c <;> cases h : X.live (g+i.1) <;> simp [liveSlots, Code.moveFlag,h]

/-- The rerooting is onto the *actual* new restricted space. -/
theorem map_parentSpace (P X : Code) (g : Cell) :
    (parentSpace P X).map (lab g).toLinearMap = parentSpace (Code.shift g P) (Code.shift g X) := by
  rw [parentSpace,parentSpace,← map_full_lab,← Submodule.map_comp,← Submodule.map_comp,retain_lab]

/-- Exact image under a second thinning. -/
theorem parentSpace_mask (P X : Code) (b : Keep.Bits) :
    parentSpace P (X.mask b) = (parentSpace P X).map (retain (fun s => b s.1.1)) := by
  simp only [parentSpace,← Submodule.map_comp,retain_comp]; congr 2; funext s
  exact Bool.and_comm ..

theorem live_vel_ne {P : Code} {gap : ℝ} (v : Valid gap P) (hg : 0 < gap) (p : Cell) (hp : P.live p = true) :
    P.vel (p,0) ≠ P.vel (p,1) := by
  have hh := v.cross_vel (i := (p,0)) (j := (p,1)) hp hp (show (0 : Role) < 1 by decide); linarith

/-- The tracked space satisfies the masked drawing's name, site, and padding
equations. This is only an inclusion: rebuilding the masked kernel need not
give parent-extendible motions. -/
theorem parentSpace_le_mask_full (P : Code) (b : Keep.Bits) :
    parentSpace P (P.mask b) ≤ full (flagRows (P.mask b)) := by
  intro w hw
  obtain ⟨u,hu,h⟩ := (mem_parentSpace ..).mp hw
  have H := (mem_full_iff ..).1 hu
  have kept (i : Flag) (c : Fin 2) (hi : b i.1 = true) : w (i,c) = u (i,c) := by
    cases hl : P.live i.1 with
    | true => simpa [hi,hl] using h (i,c)
    | false =>
      have h0 : u (i,c) = 0 := by simpa [flagRows,hl] using H (.inr (.inr (i,c)))
      simpa only [Code.mask_live, hl, Bool.and_false, Bool.false_eq_true, ite_false, h0] using h (i,c)
  apply (mem_full_iff ..).2
  rintro (⟨p,o⟩ | (⟨⟨i,j⟩,c⟩ | ⟨i,c⟩))
  · cases hl : (P.mask b).live p with
    | false => simp [flagRows,hl]
    | true =>
      obtain ⟨hb,hp⟩ := Code.mask_live_iff.1 hl
      have eq (j : Role) (c : Fin 2) := kept (p,j) c hb
      simpa only [flagRows,hl,hp,ite_true,pairing_siteRow,eq,Code.mask_pos,Code.mask_vel] using H (.inl (p,o))
  · cases hs : (P.mask b).same i j with
    | false => simp [flagRows,hs]
    | true =>
      obtain ⟨⟨hi,hj⟩,he⟩ : (b i.1 = true ∧ b j.1 = true) ∧ P.same i j = true := by simpa using hs
      simpa only [flagRows,hs,he,ite_true,map_sub,pairing_coord,kept i c hi,kept j c hj] using H (.inr (.inl ((i,j),c)))
  · cases hl : (P.mask b).live i.1 with
    | true => simp [flagRows,hl]
    | false => simpa only [flagRows,hl,Bool.false_eq_true,ite_false,pairing_coord] using h (i,c)

/-! ## Constant rank and a strict common domain -/
section
variable {Ω I : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {μ : Measure Ω}

abbrev ErgodicLaw (μ : Measure Ω) := PairErgodic (((1,0) : Cell) +ᵥ ·) (((0,1) : Cell) +ᵥ ·) μ

omit [MeasurableConstVAdd Cell Ω] in
/-- Bounded finite-dimensionality a.e. and linear isomorphisms over the two
a.e. shifts suffice. In particular the input need not have constant rank. -/
theorem BorelField.exists_dim [IsProbabilityMeasure μ] (V : BorelField Ω I) (erg : ErgodicLaw μ) (b : ℕ)
    (bound : ∀ᵐ z ∂μ, FiniteDimensional ℝ (V.space z) ∧ finrank ℝ (V.space z) ≤ b)
    (cov : ∀ g : Cell, ∀ᵐ z ∂μ, Nonempty (V.space z ≃ₗ[ℝ] V.space (g +ᵥ z))) :
    ∃ r ≤ b, ∀ᵐ z ∂μ, HasDim (V.space z) r := by
  classical
  let S r := {z | HasDim (V.space z) r}
  have inv r (g : Cell) : (g +ᵥ ·) ⁻¹' S r =ᵐ[μ] S r := by
    filter_upwards [cov g] with z ⟨e⟩
    apply propext; change HasDim _ _ ↔ HasDim _ _
    constructor
    · rintro ⟨_,h⟩; exact ⟨Module.Finite.equiv e.symm,e.finrank_eq.trans h⟩
    · rintro ⟨_,h⟩; exact ⟨Module.Finite.equiv e,e.finrank_eq.symm.trans h⟩
  by_contra hn
  have no (r) : ∀ᵐ z ∂μ, r ≤ b → z ∉ S r := by
    by_cases hr : r ≤ b
    · rcases erg.trivial _ (V.stratum r) (inv r _) (inv r _) with h | h
      · exact (show ∀ᵐ z ∂μ, z ∉ S r from by simpa only [ae_iff,not_not,Set.ofPred_mem_eq,S] using h).mono fun _ hz _ => hz
      · exact False.elim (hn ⟨r,hr,mem_ae_iff.mpr h⟩)
    · exact .of_forall fun _ h => (hr h).elim
  obtain ⟨z,⟨hfd,hb⟩,hz⟩ := (bound.and (ae_all_iff.mpr no)).exists
  exact hz _ hb ⟨hfd,rfl⟩

/-- Make an a.e. hypothesis pointwise on an invariant Borel conull set. The
hypothesis itself need not have been presented as a Borel predicate. -/
theorem exists_invariant_good (erg : ErgodicLaw μ) {p : Ω → Prop} (hp : ∀ᵐ z ∂μ, p z) :
    ∃ s : Set Ω, MeasurableSet s ∧ (∀ᵐ z ∂μ, z ∈ s) ∧ (∀ g : Cell, ∀ z, g +ᵥ z ∈ s ↔ z ∈ s) ∧ ∀ z ∈ s, p z := by
  obtain ⟨N,hN,mN,nN⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let s := {z : Ω | ∀ g : Cell, g +ᵥ z ∉ N}
  have hN' : ∀ᵐ z ∂μ, z ∉ N := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using nN
  refine ⟨s, (Measurable.forall fun g => (mN.mem.comp (measurable_const_vadd g)).not).setOf,
    ae_all_iff.mpr (fun g => (erg.preserving g).quasiMeasurePreserving.tendsto_ae hN'), ?_, ?_⟩
  · intro g z; constructor
    · intro h a; simpa only [← add_vadd,sub_add_cancel] using h (a-g)
    · intro h a; simpa only [← add_vadd] using h (a+g)
  · intro z hz; by_contra h; exact (hz 0) (by simpa only [zero_vadd] using hN h)
end

/-! ## Strict Borel rebasing in the profile bundle -/
section
variable (Ω : Type*) [MeasurableSpace Ω] [AddAction Cell Ω]

/-- A strict cocycle of linear isomorphisms with its actual affine-profile
readout. `Frames` below identifies the image and asserts independence a.e. -/
structure ProfileFrame (r : ℕ) where
  synth : Ω → Vec r →ₗ[ℝ] Profile
  measurable_eval : ∀ i j, Measurable fun z => synth z (unitVec j) i
  T : Cell → Ω → Vec r ≃ₗ[ℝ] Vec r
  measurable_T : ∀ g c j, Measurable fun z => T g z c j
  zero : ∀ z c, T 0 z c = c
  add : ∀ g h z c, T (g+h) z c = T g (h +ᵥ z) (T h z c)
  shift : ∀ g z c, synth (g +ᵥ z) (T g z c) = lab g (synth z c)

variable {Ω} {r : ℕ}
namespace ProfileFrame
variable (F : ProfileFrame Ω r)

/-- At slot `(i,0)` this is the intercept row; at `(i,1)` it is the slope. -/
def eval (z : Ω) (i : FlagSlot) (j : Fin r) : ℝ := F.synth z (unitVec j) i

theorem read_eq_sum (z : Ω) (c : Vec r) (i : FlagSlot) :
    F.synth z c i = ∑ j, c j * F.eval z i j := by
  have h := congrArg (fun v : Vec r => F.synth z v i) ((Pi.basisFun ℝ (Fin r)).sum_repr c)
  simpa [eval,Pi.basisFun_apply,unitVec,Finset.sum_apply] using h.symm

theorem measurable_read (c : Vec r) (i : FlagSlot) : Measurable fun z => F.synth z c i := by
  simp only [F.read_eq_sum]; exact Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (F.measurable_eval i j)

/-- Both physical transport laws, also on padded slots. -/
theorem shift_k (g : Cell) (z : Ω) (c : Vec r) (i : Flag) :
    F.synth (g +ᵥ z) (F.T g z c) (i,0) = F.synth z c (Code.moveFlag g i,0) + (g.1 : ℝ) * F.synth z c (Code.moveFlag g i,1) :=
  congrFun (F.shift g z c) (i,0)

theorem shift_a (g : Cell) (z : Ω) (c : Vec r) (i : Flag) :
    F.synth (g +ᵥ z) (F.T g z c) (i,1) = F.synth z c (Code.moveFlag g i,1) := congrFun (F.shift g z c) (i,1)

/-- The actual affine-in-time scalar on the named flag. -/
def atTime (z : Ω) (c : Vec r) (i : Flag) (t : ℝ) : ℝ := F.synth z c (i,0) + t * F.synth z c (i,1)

theorem atTime_shift (g : Cell) (z : Ω) (c : Vec r) (i : Flag) (t : ℝ) :
    F.atTime (g +ᵥ z) (F.T g z c) i t = F.atTime z c (Code.moveFlag g i) ((g.1 : ℝ) + t) := by
  simp only [atTime,F.shift_k,F.shift_a]; ring

/-- Faithfulness and exact spanning, not only an upper bound on the range. -/
def Frames (μ : Measure Ω) (V : Ω → Submodule ℝ Profile) : Prop :=
  ∀ᵐ z ∂μ, Injective (F.synth z) ∧ LinearMap.range (F.synth z) = V z

/-- Frame columns can be appended to gauge columns or restricted via the
generic generator API, including on a base with extra randomness. -/
def generators : Generators Ω (Fin r) FlagSlot := ⟨fun z j i => F.eval z i j, fun j i => F.measurable_eval i j⟩

@[simp] theorem generators_space (z : Ω) : F.generators.space z = LinearMap.range (F.synth z) := by
  rw [Generators.space,← Fintype.range_linearCombination]; congr 1
  apply LinearMap.ext; intro c; funext i
  simpa only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,generators] using (F.read_eq_sum z c i).symm
end ProfileFrame

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] {μ : Measure Ω}

/-- Generic construction for *any* bounded Borel field of profiles whose
space (not its supplied generators) transforms by the physical lab map. -/
theorem BorelField.exists_profileFrame [IsProbabilityMeasure μ] (V : BorelField Ω FlagSlot) (erg : ErgodicLaw μ)
    (b : ℕ) (bound : ∀ᵐ z ∂μ, FiniteDimensional ℝ (V.space z) ∧ finrank ℝ (V.space z) ≤ b)
    (cov : ∀ g : Cell, ∀ᵐ z ∂μ, (V.space z).map (lab g).toLinearMap = V.space (g +ᵥ z)) :
    ∃ r ≤ b, ∃ F : ProfileFrame Ω r, F.Frames μ V.space := by
  classical
  obtain ⟨r,hr,hd⟩ := V.exists_dim erg b bound fun g => (cov g).mono fun z hz => ⟨(lab g).ofSubmodules _ _ hz⟩
  obtain ⟨s,ms,full,inv,hs⟩ := exists_invariant_good erg (hd.and (ae_all_iff.mpr cov))
  let _ := ms.standardBorel
  obtain ⟨B⟩ := exists_readFrame_of_graph (fun z : s => V.space z.val)
    (V.comap Subtype.val measurable_subtype_coe).graph (fun z => (hs z z.property).1)
  let move (g : Cell) (z : s) : s := ⟨g +ᵥ z.val,(inv g _).2 z.property⟩
  have mm (g : Cell) : Measurable (move g) := ((measurable_const_vadd g).comp measurable_subtype_coe).subtype_mk
  let S (z : Ω) : Vec r →ₗ[ℝ] Profile := if h : z ∈ s then (V.space z).subtype ∘ₗ (B.basisMap ⟨z,h⟩).toLinearMap else 0
  let L g (z : s) := (lab g).ofSubmodules _ _ ((hs z z.property).2 g)
  let U g (z : s) := (B.basisMap z).trans ((L g z).trans (B.basisMap (move g z)).symm)
  let T g (z : Ω) := if h : z ∈ s then U g ⟨z,h⟩ else LinearEquiv.refl ℝ (Vec r)
  have trans g z c : S (g +ᵥ z) (T g z c) = lab g (S z c) := by
    by_cases h : z ∈ s
    · simp only [S,T,dite_eq_left h,dite_eq_left ((inv g z).2 h),U,LinearEquiv.trans_apply,LinearMap.comp_apply,
        LinearEquiv.coe_coe, Submodule.subtype_apply]
      exact congrArg Subtype.val ((B.basisMap (move g ⟨z,h⟩)).apply_symm_apply _)
    · simp [S,T,h,mt (inv g z).1 h]
  have inj z (h : z ∈ s) : Injective (S z) := by
    simp only [S,dite_eq_left h]; exact Subtype.val_injective.comp (B.basisMap _).injective
  have mU g c j : Measurable fun z => U g z c j := by
    simp only [U,LinearEquiv.trans_apply,B.coords, L,LinearEquiv.ofSubmodules_apply]
    apply measurable_pick _ (fun i => (B.measurable_pivot j i).preimage (mm g))
    apply measurable_lab
    intro i; simp only [B.reconstruct]; exact Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (B.measurable_column i j)
  let F : ProfileFrame Ω r := {
    synth := S
    measurable_eval := fun i j => by
      simp only [S,apply_dite (fun f : Vec r →ₗ[ℝ] Profile => f (unitVec j) i)]
      exact (B.measurable_column i j).dite measurable_const ms
    T := T
    measurable_T := fun g c j => by
      simp only [T,apply_dite (fun e : Vec r ≃ₗ[ℝ] Vec r => e c j)]
      exact (mU g c j).dite measurable_const ms
    shift := trans
    zero := fun z c => by
      by_cases h : z ∈ s
      · apply inj z h; simpa only [zero_vadd,lab_apply,labMap_zero] using trans 0 z c
      · simp [T,h]
    add := fun g h z c => by
      by_cases hz : z ∈ s
      · apply inj _ ((inv (g+h) z).2 hz)
        calc S ((g+h) +ᵥ z) (T (g+h) z c) = labMap (g+h) (S z c) := trans ..
          _ = lab g (lab h (S z c)) := labMap_add ..
          _ = _ := by rw [← trans h z c, ← trans g, add_vadd]
      · simp [T,hz,mt (inv h z).1 hz] }
  refine ⟨r,hr,F,full.mono fun z hz => ⟨inj z hz, ?_⟩⟩
  change LinearMap.range (S z) = V.space z
  simp only [S,dite_eq_left hz,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]
end

/-! ## Framing the full-parent restrictions on the active ergodic core -/
section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {P X : Ω → Code} {gap : ℝ} {r : ℕ}

namespace ProfileFrame
variable (F : ProfileFrame Ω r)

/-- The actual padded restrictions of **all** full parent motions, with
unique frame coefficients. This is stronger than solving every retained row. -/
abbrev FramesParent (μ : Measure Ω) (P X : Ω → Code) := F.Frames μ fun z => parentSpace (P z) (X z)

structure Physical (μ : Measure Ω) (X : Ω → Code) : Prop where
  named : ∀ᵐ z ∂μ, ∀ c i j, (X z).same i j = true → ∀ d, F.synth z c (i,d) = F.synth z c (j,d)
  compatible : ∀ᵐ z ∂μ, ∀ c p, (X z).live p = true → ∃ B A : ℝ, ∀ j : Role,
    F.synth z c ((p,j),0) + ((X z).pos p).1 * F.synth z c ((p,j),1) = B + A * (X z).vel (p,j)
  padded : ∀ᵐ z ∂μ, ∀ c i, (X z).live i.1 = false → ∀ d, F.synth z c (i,d) = 0

theorem physical_of_mem (D : IsDrawing μ gap X) (hg : 0 < gap)
    (mem : ∀ᵐ z ∂μ, ∀ c, F.synth z c ∈ full (flagRows (X z))) : F.Physical μ X := by
  have H {z} (v : Valid gap (X z)) (h : ∀ c, F.synth z c ∈ full (flagRows (X z))) c :=
    (mem_full_flagRows_iff (X z) (F.synth z c) (live_vel_ne v hg)).mp (h c)
  have h := D.valid.and mem
  exact ⟨h.mono fun _ hz c => (H hz.1 hz.2 c).2.1, h.mono fun _ hz c => (H hz.1 hz.2 c).1,
    h.mono fun _ hz c => (H hz.1 hz.2 c).2.2⟩

theorem Physical.range_le {F : ProfileFrame Ω r} (phys : F.Physical μ X) (D : IsDrawing μ gap X) (hg : 0 < gap) :
    ∀ᵐ z ∂μ, LinearMap.range (F.synth z) ≤ full (flagRows (X z)) := by
  filter_upwards [D.valid,phys.named,phys.compatible,phys.padded] with z v hn hc hp w ⟨c,hw⟩
  rw [← hw]; exact (mem_full_flagRows_iff _ _ (live_vel_ne v hg)).mpr ⟨hc c,hn c,hp c⟩

theorem physical_of_framesParent (D : IsDrawing μ gap X) (hg : 0 < gap) (hF : F.FramesParent μ P X)
    (b : Ω → Keep.Bits) (mask : ∀ᵐ z ∂μ, X z = (P z).mask (b z)) : F.Physical μ X := by
  apply F.physical_of_mem D hg
  filter_upwards [mask,hF] with z hz hf c
  have hw : F.synth z c ∈ parentSpace (P z) (X z) := hf.2.le ((F.synth z).mem_range_self c)
  rw [hz] at hw ⊢; exact parentSpace_le_mask_full _ _ hw

/-- Both directions of the extension assertion: every frame vector extends,
and every parent has exactly one set of coefficients **for its restriction**. -/
theorem parent_exact (h : F.FramesParent μ P X) : ∀ᵐ z ∂μ,
    (∀ c, ∃ u ∈ full (flagRows (P z)), ∀ s : FlagSlot, F.synth z c s = if (X z).live s.1.1 then u s else 0) ∧
    ∀ u : full (flagRows (P z)), ∃! c, F.synth z c = retain (liveSlots (X z)) u.val := by
  filter_upwards [h] with z hz
  constructor
  · intro c; apply (mem_parentSpace ..).mp; rw [← hz.2]; exact (F.synth z).mem_range_self c
  · intro u
    have hu : retain (liveSlots (X z)) u.val ∈ parentSpace (P z) (X z) := ⟨_,u.property,rfl⟩
    rw [← hz.2] at hu; obtain ⟨c,hc⟩ := hu
    exact ⟨c,hc,fun c' h' => hz.1 (h'.trans hc.symm)⟩

private def vertical (p : Code) (s : FlagSlot) : ℝ := if p.live s.1.1 && decide (s.2 = 0) then 1 else 0

private theorem vertical_mem {p : Code} (v : Valid gap p) (hg : 0 < gap) : vertical p ∈ full (flagRows p) := by
  apply (mem_full_flagRows_iff _ _ (live_vel_ne v hg)).2
  refine ⟨fun q hq => ⟨1,0,fun j => by simp [vertical,hq]⟩, fun i j hj c => ?_, fun i hi c => by simp [vertical,hi]⟩
  simp only [vertical,(v.same_data hj).1,(v.same_data hj).2.1]

/-- On an active thinning of a valid parent the restriction contains the
nonzero vertical translation. In particular the scenery sphere has seeds;
this is not an additional rank hypothesis. -/
theorem rank_pos (D : IsDrawing μ gap X) (hg : 0 < gap) (vp : ∀ᵐ z ∂μ, Valid gap (P z))
    (sub : ∀ᵐ z ∂μ, (X z).live 0 = true → (P z).live 0 = true) (hF : F.FramesParent μ P X) : 0 < r := by
  by_contra! h; obtain rfl := Nat.eq_zero_of_le_zero h
  have dead : ∀ᵐ z ∂μ, (X z).live 0 = false := by
    filter_upwards [vp, sub, F.parent_exact hF] with z v hs he
    refine Bool.eq_false_iff.mpr fun hon => ?_
    obtain ⟨c,hc,_⟩ := he.2 ⟨vertical (P z), vertical_mem v hg⟩
    have eq := congrFun hc (((0,0) : Flag),0)
    rw [Subsingleton.elim c 0, map_zero] at eq
    simp [liveSlots,vertical,hon,hs hon] at eq
  have h0 : ∫ z, liveAtZero (X z) ∂μ = 0 := by
    calc _ = ∫ _ : Ω, (0 : ℝ) ∂μ := integral_congr_ae (dead.mono fun z hz => by simp [liveAtZero,hz])
         _ = _ := by simp
  exact D.active.ne' h0
end ProfileFrame

/-- Given the thinned drawing and the parent factor, the finite retained-list
bound suffices. No control on the other slots, finite-dimensional parent,
Borel parent lifts, equivariant basis, or new rank bound after a shift is
required. The mask identity may itself be only a.e. -/
theorem exists_restricted_frame [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]
    (D : IsDrawing μ gap X) (hg : 0 < gap) (hP : Measurable P)
    (eP : ∀ g : Cell, ∀ᵐ z ∂μ, P (g +ᵥ z) = Code.shift g (P z))
    (bits : Ω → Keep.Bits) (mask : ∀ᵐ z ∂μ, X z = (P z).mask (bits z)) (b : ℕ)
    (bound : ∀ᵐ z ∂μ, ∀ (m : ℕ) (l : Fin m → FlagSlot), (∀ j, bits z (l j).1.1 = true) →
      restrictionRank (flagRows (P z)) l ≤ b) :
    ∃ r ≤ b, ∃ F : ProfileFrame Ω r, F.FramesParent μ P X ∧ F.Physical μ X := by
  let V := parentField P X hP D.measurable
  have hb : ∀ᵐ z ∂μ, FiniteDimensional ℝ (V.space z) ∧ finrank ℝ (V.space z) ≤ b := by
    filter_upwards [mask,bound] with z hz hr
    exact finite_parentSpace _ _ b fun m l hl => hr m l fun j => Code.mask_live_iff.mp (hz ▸ hl j) |>.1
  obtain ⟨r,hr,F,hF⟩ := V.exists_profileFrame D.erg b hb fun g => by
    filter_upwards [eP g,D.equivariant g] with z hp hx
    change (parentSpace _ _).map _ = parentSpace _ _; rw [hp,hx,map_parentSpace]
  exact ⟨r,hr,F,hF,F.physical_of_framesParent D hg hF bits mask⟩

/-- The actual crop/limit endpoint: both drawings are on the same extension;
the projection preserves the original marginal. The result does not replace
the retained geometry by a conditional law of the parent. -/
theorem exists_framed_extension [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]
    (D : IsDrawing μ gap P) (hg : 0 < gap) : ∃ ν : ProbabilityMeasure (Ω × Keep.Bits),
    let m := (ν : Measure (Ω × Keep.Bits))
    let Q := P ∘ Prod.fst (β := Keep.Bits)
    let X := fun z : Ω × Keep.Bits => (Q z).mask z.2
    MeasurePreserving Prod.fst m μ ∧ IsDrawing m gap Q ∧ IsDrawing m gap X ∧
    ∃ r > 0, ∃ F : ProfileFrame (Ω × Keep.Bits) r, F.FramesParent m Q X ∧ F.Physical m X := by
  obtain ⟨b,ν,hπ,parent,ha,hl,hb⟩ := Core.exists_ranked_extension D hg
  have thin := parent.mask (b := Prod.snd) measurable_snd (fun _ => .of_forall fun _ => rfl) hl ha
  obtain ⟨r,_,F,hF,hphys⟩ := exists_restricted_frame thin hg parent.measurable parent.equivariant Prod.snd (.of_forall fun _ => rfl) b hb
  have hr := F.rank_pos thin hg parent.valid (.of_forall fun _ h => (Code.mask_live_iff.mp h).2) hF
  exact ⟨ν,hπ,parent,thin,r,hr,F,hF,hphys⟩
end

/-! ## Reframing a tracked space after gauge enlargement or further thinning -/
section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω}

/-- Covariance of a space, as opposed to a chosen tuple of generators. -/
def Covariant (μ : Measure Ω) (V : Ω → Submodule ℝ Profile) :=
  ∀ g : Cell, ∀ᵐ z ∂μ, (V z).map (lab g).toLinearMap = V (g +ᵥ z)

theorem Covariant.sup {U G : Ω → Submodule ℝ Profile} (hU : Covariant μ U) (hG : Covariant μ G) :
    Covariant μ fun z => U z ⊔ G z := fun g => by
  filter_upwards [hU g,hG g] with z hu hg; rw [Submodule.map_sup,hu,hg]

/-- Both physical coefficients and all ports of one cell use the same bit. -/
def cut (b : Keep.Bits) : Profile →ₗ[ℝ] Profile := retain fun s => b s.1.1

theorem cut_lab (b : Keep.Bits) (g : Cell) : (lab g).toLinearMap.comp (cut b) = (cut (Keep.shift g b)).comp (lab g).toLinearMap := by
  apply LinearMap.ext; intro w; funext ⟨i,c⟩
  fin_cases c <;> cases h : b (g+i.1) <;> simp [cut, Code.moveFlag,h]

theorem Covariant.cut {V : Ω → Submodule ℝ Profile} (hv : Covariant μ V) {b : Ω → Keep.Bits}
    (he : ∀ g : Cell, ∀ᵐ z ∂μ, b (g +ᵥ z) = Keep.shift g (b z)) : Covariant μ fun z => (V z).map (cut (b z)) := fun g => by
  filter_upwards [hv g,he g] with z hz hb
  rw [← Submodule.map_comp,cut_lab,Submodule.map_comp,hz,hb]

namespace Generators
variable {J : Type*} (A : Generators Ω J FlagSlot)

def mask (b : Ω → Keep.Bits) (hm : Measurable b) : Generators Ω J FlagSlot :=
  A.restrict (fun z s => b z s.1.1) (fun s => (measurable_pi_apply s.1.1).comp hm)

omit [AddAction Cell Ω] in
@[simp] theorem space_mask (b : Ω → Keep.Bits) (hm) (z : Ω) : (A.mask b hm).space z = (A.space z).map (cut (b z)) :=
  space_restrict ..

/-- Strict transported frame from finite Borel columns, with no rank or
independence hypothesis on the chosen presentation. -/
theorem exists_profileFrame [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]
    [Fintype J] (erg : ErgodicLaw μ) (cov : Covariant μ A.space) :
    ∃ d ≤ Fintype.card J, ∃ F : ProfileFrame Ω d, F.Frames μ A.space := by
  apply A.finiteField.exists_profileFrame erg _ _ cov
  exact .of_forall fun z => ⟨Module.Finite.span_of_finite ℝ (Set.finite_range _),finrank_range_le_card _⟩
end Generators
namespace ProfileFrame
variable {r : ℕ} (F : ProfileFrame Ω r)

theorem map_range (g : Cell) (z : Ω) :
    (LinearMap.range (F.synth z)).map (lab g).toLinearMap = LinearMap.range (F.synth (g +ᵥ z)) := by
  ext w; constructor
  · rintro ⟨_,⟨c,rfl⟩,rfl⟩; exact ⟨F.T g z c,F.shift ..⟩
  · rintro ⟨c,rfl⟩; obtain ⟨v,rfl⟩ := (F.T g z).surjective c
    exact ⟨_,⟨v,rfl⟩,(F.shift ..).symm⟩

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] (erg : ErgodicLaw μ)
include erg

/-- Restrict the frame columns and extract a basis of their image. The new
rank may go down. The output is still a *strict* transported frame. -/
theorem exists_mask (b : Ω → Keep.Bits) (hm : Measurable b)
    (he : ∀ g : Cell, ∀ᵐ z ∂μ, b (g +ᵥ z) = Keep.shift g (b z)) :
    ∃ d ≤ r, ∃ H : ProfileFrame Ω d, H.Frames μ fun z => (LinearMap.range (F.synth z)).map (cut (b z)) := by
  have cov : Covariant μ fun z => LinearMap.range (F.synth z) := fun g => .of_forall (F.map_range g)
  have eqS : (F.generators.mask b hm).space = fun z => (LinearMap.range (F.synth z)).map (cut (b z)) :=
    funext fun z => by rw [Generators.space_mask,generators_space]
  obtain ⟨d,hd,H,hH⟩ := (F.generators.mask b hm).exists_profileFrame erg (eqS.symm ▸ cov.cut he)
  exact ⟨d,by simpa using hd,H,eqS ▸ hH⟩

/-- In particular full-parent spanning status survives a second mask, with
*the original parent* on the right. -/
theorem exists_mask_parent {P X : Ω → Code} (spans : F.FramesParent μ P X) (b : Ω → Keep.Bits) (hm : Measurable b)
    (he : ∀ g : Cell, ∀ᵐ z ∂μ, b (g +ᵥ z) = Keep.shift g (b z)) :
    ∃ d ≤ r, ∃ H : ProfileFrame Ω d, H.FramesParent μ P fun z => (X z).mask (b z) := by
  obtain ⟨d,hd,H,hH⟩ := F.exists_mask erg b hm he
  refine ⟨d,hd,H,?_⟩
  filter_upwards [hH,spans] with z hz hf
  exact ⟨hz.1, by rw [parentSpace_mask, hz.2, hf.2]; rfl⟩

/-- Adjoin finitely many (possibly dependent) gauge generators. Use this
with `exists_mask` for any number of subsequent restrictions. -/
theorem exists_addGauge {m : ℕ} (G : Generators Ω (Fin m) FlagSlot) (cov : Covariant μ G.space) :
    ∃ d ≤ r+m, ∃ H : ProfileFrame Ω d, H.Frames μ fun z => LinearMap.range (F.synth z) ⊔ G.space z := by
  have hF : Covariant μ fun z => LinearMap.range (F.synth z) := fun g => .of_forall (F.map_range g)
  have eqS : (F.generators.append G).space = fun z => LinearMap.range (F.synth z) ⊔ G.space z :=
    funext fun z => by rw [Generators.space_append,generators_space]
  obtain ⟨d,hd,H,hH⟩ := (F.generators.append G).exists_profileFrame erg (eqS.symm ▸ hF.sup cov)
  exact ⟨d,by simpa using hd,H,eqS ▸ hH⟩

/-- Compatible gauge columns give a physical frame of the enlarged space,
without requiring that the new columns extend to the original parent. -/
theorem exists_addGauge_physical {X : Ω → Code} {gap : ℝ} (D : IsDrawing μ gap X) (hg : 0 < gap)
    (phys : F.Physical μ X) {m : ℕ} (G : Generators Ω (Fin m) FlagSlot) (cov : Covariant μ G.space)
    (hG : ∀ᵐ z ∂μ, ∀ j, G.col z j ∈ full (flagRows (X z))) :
    ∃ d ≤ r+m, ∃ H : ProfileFrame Ω d, (H.Frames μ fun z => LinearMap.range (F.synth z) ⊔ G.space z) ∧ H.Physical μ X := by
  obtain ⟨d,hd,H,hH⟩ := F.exists_addGauge erg G cov
  refine ⟨d,hd,H,hH,H.physical_of_mem D hg ?_⟩
  filter_upwards [phys.range_le D hg,hG,hH] with z hf hg' hh c
  exact (sup_le hf (span_le.mpr (Set.forall_mem_range.mpr hg'))) (hh.2.le ((H.synth z).mem_range_self c))
end ProfileFrame

/-- One new vector outside the old gauge in the old sum pays a strict rank
drop, even with a subsequent mask and enlargement of the restricted gauge. -/
theorem deficit_lt_after_adjoin_cut (U G : Submodule ℝ Profile) [FiniteDimensional ℝ U] [FiniteDimensional ℝ G]
    {u : Profile} (hu : u ∈ U ⊔ G) (new : u ∉ G) (b : Keep.Bits) (H : Submodule ℝ Profile)
    (incl : (G ⊔ ℝ ∙ u).map (cut b) ≤ H) : deficit (U.map (cut b)) H < deficit U G :=
  (deficit_map_le _ _ _ _ incl).trans_lt <| deficit_lt_of_gauge U G _
    (left_lt_sup.mpr (mt (span_singleton_le_iff_mem ..).mp new)) (sup_le le_sup_right ((span_singleton_le_iff_mem ..).mpr hu))
end

/-! ## Compact frozen seeds -/
open NormedSpace Metric

abbrev Directions (r : ℕ) := ↥(sphere (0 : Vec r) 1)

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {r : ℕ} (F : ProfileFrame Ω r)

theorem image_ne (g : Cell) (z : Ω) (c : Directions r) : F.T g z c.val ≠ 0 :=
  (F.T g z).map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere c)

/-- Continuous on the compact sphere in each fiber. -/
def ProfileFrame.directionMap (g : Cell) (z : Ω) : C(Directions r, Directions r) where
  toFun c := ⟨normalize (F.T g z c.val), mem_sphere_zero_iff_norm.mpr (norm_normalize (image_ne F g z c))⟩
  continuous_toFun := by
    have hc := (F.T g z).toLinearMap.continuous_of_finiteDimensional.comp (continuous_subtype_val (p := (· ∈ sphere (0 : Vec r) 1)))
    exact ((hc.norm.inv₀ fun c => norm_ne_zero_iff.mpr (image_ne F g z c)).smul hc).subtype_mk _

@[simp] theorem ProfileFrame.directionMap_val (g : Cell) (z : Ω) (c : Directions r) :
    (F.directionMap g z c).val = normalize (F.T g z c.val) := rfl

/-- A compact, metrizable scenery mark, with strict transport at every root. -/
def ProfileFrame.directionCocycle : Scenery.Cocycle Ω (Directions r) where
  transport := F.directionMap
  meas g c := by
    have hm := Measurable.of_eval (F.measurable_T g c.val)
    exact (hm.norm.inv.smul hm).subtype_mk
  zero z c := Subtype.ext (by rw [F.directionMap_val,F.zero,normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere c)])
  add g h z c := Subtype.ext <| by
    simp only [F.directionMap_val,F.add]
    change _ = normalize (F.T g (h +ᵥ z) (‖F.T h z c.val‖⁻¹ • F.T h z c.val))
    rw [map_smul,normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr (image_ne F h z c)))]
end E101.Bundle
