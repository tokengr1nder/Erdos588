/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Camera.BreadthChart

@[expose] public noncomputable section

/-! # The finite one-role-hyperplane table

The fourth name gives the **direction** of a difference. `separate_offset`
verifies the extra incidence hypothesis used by the finite direction lemma:
different rows on the same direction occupy different parallel affine lines.
No assertion that the difference length is a wire label, or that the private
labels survive in the cap lift. -/
namespace E101.Camera.Breadth
open Process Stationary MeasureTheory Module Submodule Finset Function Filter
open scoped Classical ENNReal
section
variable {k : Subfield ℝ} {m n : ℕ} {σ : Equiv.Perm Role} {α : k}

structure Special (gap : ℝ) (x : Code) (q : Flag → V k m) (σ : Equiv.Perm Role) (α : k) (n : ℕ) (P : Finset Cell) where
  source : P ⊆ Core.liveRows n x
  valid : Valid gap x
  lift : PatchLiftable x
  named (i j : Flag) : x.live i.1 = true → x.live j.1 = true → (RayEq (q i) (q j) ↔ x.same i j = true)
  covector : V k m →ₗ[k] k
  zero (p) : p ∈ P → ∀ i, covector (slots q σ p i) = 0 ↔ i = 3
  frame (p) : p ∈ P → Frame (slots q σ p) α
  pair (p) : p ∈ P → ∀ a b : Role, a ≠ b → LinearIndependent k ![q (p,a),q (p,b)] ∧
    pencil q p = span k (Set.range ![q (p,a),q (p,b)])
  center : Set.InjOn (pencil q) P

namespace Special
variable {gap : ℝ} {x : Code} {q : Flag → V k m} {P : Finset Cell} (T : Special gap x q σ α n P)

include T in
theorem listed {p : Cell} (hp : p ∈ P) (a : Role) : repOf x (p,a) ∈ Core.names (Core.table n x) P :=
  Core.mem_names.mpr ⟨p,hp,Core.mem_table.mpr ⟨(Core.mem_liveRows.mp (T.source hp)).1,a,rfl⟩⟩

abbrev normal (p : Cell) (i : Role) := aff T.covector (slots q σ p i)
include T

theorem normalized {p : Cell} (hp : p ∈ P) : T.normal p 2 = α • T.normal p 0 + (1-α) • T.normal p 1 ∧
    RayEq (T.normal p 1-T.normal p 0) (slots q σ p 3) :=
  (T.frame p hp).read T.covector (fun h => (by decide : (0:Role) ≠ 3) ((T.zero p hp 0).mp h)) ((T.zero p hp 3).2 rfl)

/-- No two outsider labels coalesce in the normalization. Conversely, it is
one reading per name, independent of which occurrence was used. -/
theorem normal_eq_iff {p t : Cell} (hp : p ∈ P) (ht : t ∈ P) {i j : Role} (hi : i ≠ 3) (hj : j ≠ 3) :
    T.normal p i = T.normal t j ↔ x.same (p,σ i) (t,σ j) = true := by
  rw [← T.named _ _ (Core.mem_liveRows.mp (T.source hp)).2 (Core.mem_liveRows.mp (T.source ht)).2]
  refine ⟨fun h => ?_,fun h => aff_named h⟩
  have a := aff_ray (mt (T.zero p hp i).mp hi); have b := aff_ray (mt (T.zero t ht j).mp hj)
  exact ray_trans (ray_symm a) (h ▸ b : RayEq (T.normal p i) (slots q σ t j))

/-- Quotient by the *one given direction* separates its actual supporting
lines. Pair uniqueness in an abstract colored graph would not suffice. -/
theorem separate_offset {p t : Cell} (hp : p ∈ P) (ht : t ∈ P) (dir : RayEq (slots q σ p 3) (slots q σ t 3))
    (offset : T.normal p 0 - T.normal t 0 ∈ span k {slots q σ t 3}) : p = t := by
  let L := pencil q t
  have d : slots q σ t 3 ∈ L := subset_span ⟨σ 3,rfl⟩
  have s : span k {slots q σ t 3} ≤ L := (span_singleton_le_iff_mem ..).2 d
  have ht₀ : T.normal t 0 ∈ L := L.smul_mem _ (subset_span ⟨σ 0,rfl⟩)
  have hp₀ : T.normal p 0 ∈ L := by simpa only [sub_add_cancel] using L.add_mem (s offset) ht₀
  have non : (σ 0) ≠ σ 3 := σ.injective.ne (by decide)
  have src := T.pair p hp (σ 0) (σ 3) non
  have dst := T.pair t ht (σ 0) (σ 3) non
  have le := pencil_le src.2 ((ray_mem_iff (aff_ray (mt (T.zero p hp 0).mp (by decide))) L).1 hp₀) ((ray_mem_iff dir L).2 d)
  apply T.center hp ht; apply Submodule.eq_of_le_of_finrank_le le
  change finrank k (pencil q t) ≤ finrank k (pencil q p)
  rw [src.2,dst.2,finrank_span_eq_card src.1,finrank_span_eq_card dst.1]
end Special
end

/-! ## Finite-list versions of moving breadth and real incidence tests -/
section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
variable {k : Subfield ℝ} [Countable k] {m d : ℕ} (M : Model k m μ gap X)

omit [Countable k] in
theorem heavy_of_covector (z : Ω) (J : Finset Role) (W L : ℝ)
    (f : V k m →ₗ[k] k) (hf : f ≠ 0) (U : Finset Flag) (hL : L ≤ (U.card:ℝ))
    (h : ∀ i ∈ U, isRep (X z) i ∧ |(X z).off i| < W ∧ i.2 ∈ J ∧ f (M.q z i) = 0) :
    z ∈ Heavy M J W L (m-1) := by
  refine ⟨(LinearMap.ker f,U),⟨?_,h⟩,hL⟩
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero hf; rw [finrank_fin_fun] at dim; dsimp; omega
end

/-! ## Scalar extension is harmless for the two *private* finite tests -/
section
variable {k : Subfield ℝ} {m : ℕ}

def extendVec (K : Type*) [Field K] [Algebra k K] : V k m →ₗ[k] (Fin m → K) where
  toFun v i := algebraMap k K (v i)
  map_add' x y := funext fun i => map_add (algebraMap k K) (x i) (y i)
  map_smul' c x := funext fun i => (map_mul (algebraMap k K) c (x i)).trans (Algebra.smul_def c _).symm

/-- A real length multiplier between public vectors can be recovered from
one nonzero coordinate. This does not rescale a fourth *name* across rows. -/
theorem mem_public_line {v w : V k m} (h : extendVec ℝ v ∈ span ℝ {extendVec ℝ w}) : v ∈ span k {w} := by
  obtain ⟨c,he⟩ := mem_span_singleton.mp h
  by_cases hw : w = 0
  · subst w; rw [map_zero,smul_zero] at he
    have v0 : v = 0 := by funext i; apply Subtype.ext; exact (congrFun he i).symm
    simp [v0]
  · obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by simpa only [funext_iff,Pi.zero_apply,not_forall] using hw
    have h0 : (w i : ℝ) ≠ 0 := fun h => hi (Subtype.ext h)
    have eqn (j : Fin m) : c*(w j : ℝ) = (v j : ℝ) := congrFun he j
    have cc : (v i : ℝ)/(w i : ℝ) = c := (div_eq_iff h0).mpr (eqn i).symm
    refine mem_span_singleton.mpr ⟨v i/w i,funext fun j => Subtype.ext ?_⟩
    change ((v i/w i : k):ℝ)*(w j:ℝ) = (v j:ℝ); rw [Subfield.coe_div,cc,eqn]

theorem public_ray {v w : V k m} (hv : v ≠ 0) (h : extendVec ℝ v ∈ span ℝ {extendVec ℝ w}) : RayEq v w := by
  obtain ⟨c,he⟩ := mem_span_singleton.mp (mem_public_line h)
  exact ⟨Units.mk0 c (fun e => hv (he.symm.trans (by rw [e,zero_smul]))),he.symm⟩

/-- Equal real direction and equal real quotient offset force the same
assigned cell: the hypotheses can be checked directly in real space. -/
theorem Special.real_offset {gap : ℝ} {x : Code} {q : Flag → V k m} {n : ℕ} {σ : Equiv.Perm Role} {α : k} {P : Finset Cell}
    (T : Special gap x q σ α n P) {p t : Cell} (hp : p ∈ P) (ht : t ∈ P)
    (dir : extendVec ℝ (slots q σ p 3) ∈ span ℝ {extendVec ℝ (slots q σ t 3)})
    (offset : extendVec ℝ (T.normal p 0) - extendVec ℝ (T.normal t 0) ∈ span ℝ {extendVec ℝ (slots q σ t 3)}) : p = t := by
  have li := (T.pair p hp (σ 3) (σ 0) (σ.injective.ne (by decide))).1
  exact T.separate_offset hp ht (public_ray (li.ne_zero (0 : Fin 2)) dir) (mem_public_line (by rwa [map_sub]))
end

/-! ## Put the minimized moving carrier into `k^r` -/

variable {k : Subfield ℝ} {m r : ℕ}

def basisChart (E : Flat k m) (h : finrank k E = r) : V k r ≃ₗ[k] E :=
  LinearEquiv.ofFinrankEq _ _ ((finrank_fin_fun k).trans h.symm)

def embed (r : ℕ) (E : Flat k m) : V k r →ₗ[k] V k m :=
  if h : finrank k E = r then E.subtype.comp (basisChart E h).toLinearMap else 0

private def coords (r : ℕ) (E : Flat k m) (x : V k m) : V k r :=
  if h : finrank k E = r ∧ x ∈ E then (basisChart E h.1).symm ⟨x,h.2⟩ else 0

theorem faithful {E : Flat k m} (h : finrank k E = r) : Injective (embed r E) := by
  rw [embed,dite_eq_left h]; exact Subtype.val_injective.comp (basisChart E h).injective

private theorem image {E : Flat k m} (h : finrank k E = r) : LinearMap.range (embed r E) = E := by
  rw [embed,dite_eq_left h,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,E.range_subtype]

private theorem read_back {E : Flat k m} (h : finrank k E = r) {x : V k m} (hx : x ∈ E) : embed r E (coords r E x) = x := by
  simp [embed,coords,h,hx,LinearMap.comp_apply]

def restrictDisplay (F : Display k m) (e : V k r →ₗ[k] V k m) (q : Flag → V k r) : Display k r :=
  ⟨q,fun j => F.synth (e (Pi.single j 1))⟩

theorem restrict_synth (F : Display k m) (e : V k r →ₗ[k] V k m) (q : Flag → V k r) :
    (restrictDisplay F e q).synth = F.synth.comp e := by
  apply (Pi.basisFun k (Fin r)).ext; intro j
  simp only [restrictDisplay,Display.synth,Pi.basisFun_apply,Fintype.linearCombination_apply_single,one_smul,LinearMap.comp_apply]

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
/-- Restrict the original camera to the minimal carrier. The ambient map
already moves this carrier onto the next one, so the same lifting lemma
as for the initial chart applies with the embedding in place of synthesis. -/
theorem law_on_cut [Countable k] (L : Law k μ gap X m) (C : Cut μ gap X)
    (rank : ∀ᵐ z ∂C.law, finrank k ((C.model (ofChart L)).carrier z) = r)
    (hb : Broad (C.model (ofChart L)) (r-1)) :
    ∃ K : Law k C.law gap C.Y r, Broad (ofChart K) (r-1) := by
  let M := C.model (ofChart L)
  let q z (i : Flag) := if (C.Y z).live i.1 = true then coords r (M.carrier z) (M.q z i) else 0
  let e z := embed r (M.carrier z)
  have mq (i : Flag) : Measurable fun z => q z i := by
    let f : Flat k m × V k m → V k r := fun x => coords r x.1 x.2
    have readC : Measurable (f ∘ fun z => (M.carrier z,M.q z i)) := (measurable_of_countable f).comp (M.measurable_carrier.prodMk (M.read i))
    exact Measurable.ite (measurableSet_liveEvent M.drawing.measurable i.1) readC measurable_const
  have read' : ∀ᵐ z ∂C.law, ∀ i : Flag, (C.Y z).live i.1 = true → e z (q z i) = M.q z i := by
    filter_upwards [rank] with z h i hi
    simpa only [q,ite_eq_left hi] using read_back h (mem_rowSpan (q := M.q z) (b := (C.Y z).live) (p := i.1) hi (mem_univ i.2))
  let F z := restrictDisplay (L.view (C.π z)) (e z) (q z)
  have geo : ∀ᵐ z ∂C.law, Geometry (C.Y z) (F z) := by
    have old := C.projection.quasiMeasurePreserving.tendsto_ae L.geometry
    filter_upwards [old,C.sub,read',rank,C.drawing.valid] with z h ⟨b,eqn⟩ read dim v
    have inj : Injective (e z) := faithful dim
    have back (i : Flag) (hi : (C.Y z).live i.1 = true) : e z (q z i) = (L.view (C.π z)).q i := read i hi
    have live {p : Cell} (hp : (C.Y z).live p = true) := Code.mask_live_iff.mp (eqn ▸ hp)
    refine ⟨fun i hi => ?_,fun {i j} he => ?_,fun {i j} hi hj c he => ?_,fun p hp a b' d hab had hbd => ?_⟩
    · obtain ⟨t,ht,he⟩ := h.sees i (live hi).2
      rw [Display.camera_public] at he ⊢; refine ⟨t,ht,?_⟩
      change (restrictDisplay (L.view (C.π z)) (e z) (q z)).synth (q z i) = _
      rw [restrict_synth,LinearMap.comp_apply,back i hi,he,eqn]; rfl
    · obtain ⟨hi,hj,_,_⟩ := v.same_data he; change q z i = q z j; apply inj; rw [back i hi,back j hj]
      rw [eqn,Code.mask_same_of_keep (live hi).1 (live hj).1] at he; exact h.named he
    · rw [eqn,Code.mask_same_of_keep (live hi).1 (live hj).1]; apply h.distinct (live hi).2 (live hj).2 c
      rw [← back i hi,← back j hj,show q z i = c • q z j from he,map_smul]
    · obtain ⟨u,w,rel⟩ := h.pencil p (live hp).2 a b' d hab had hbd
      refine ⟨u,w,inj ?_⟩; change e z (q z _) = e z (_ • q z _ + _ • q z _)
      rw [map_add,map_smul,map_smul,back _ hp,back _ hp,back _ hp,rel]
  have moves (g : Cell) : ∀ᵐ z ∂C.law, ∃ A : GLab k r, ∀ i,
      RayEq (q (g +ᵥ z) i) (A • q z (Code.moveFlag g i)) := by
    have mp := (C.drawing.erg.preserving g).quasiMeasurePreserving
    filter_upwards [M.drawing.equivariant g,M.transport g,M.carrier_move g,rank,mp.tendsto_ae rank,
      read',mp.tendsto_ae read'] with z eqn h moved dim dim' old new
    apply lift_rays (faithful dim) (faithful dim') (M.move g z)
    · rw [image dim,image dim',moved]
    intro i
    have live : (C.Y (g +ᵥ z)).live i.1 = (C.Y z).live (Code.moveFlag g i).1 := by rw [eqn]; rfl
    by_cases hp : (C.Y z).live (Code.moveFlag g i).1 = true
    · change ∃ c : kˣ, e _ (q _ _) = (c : k) • M.move g z (e z (q z _))
      rw [new i (live.trans hp),old _ hp]; exact h i
    · exact ⟨1,by simp [q,live,hp]⟩
  obtain ⟨K,view⟩ := Law.of_rays F C.drawing mq geo moves
  refine ⟨K,?_⟩
  intro A ε η hA hε hη; filter_upwards [hb A ε η hA hε hη] with n hn
  apply lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hn
  filter_upwards [read'] with z read H
  obtain ⟨⟨S,U⟩,⟨hS,hU⟩,hL⟩ := H
  refine ⟨(S.map (e z),U),⟨(Submodule.finrank_map_le _ _).trans hS,fun i hi => ?_⟩,hL⟩
  obtain ⟨hr,hW,hJ,hm⟩ := hU i hi
  refine ⟨hr,hW,hJ,_,hm,?_⟩
  change e z ((K.view z).q i) = _
  rw [view]; exact read i hr.1
end E101.Camera.Breadth
