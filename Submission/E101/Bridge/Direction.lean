/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Additive.Incid
public import Submission.E101.Bridge.Run

@[expose] public noncomputable section

/-! # Two counts on the assigned rows, without completing their relation

A value is popular if it occurs on a linear number of rows. Once the
*whole* difference set is linear in size, choose a popular vector for each
direction meeting the popular rows. Its entire fiber has that direction.
-/
namespace E101.Bridge.Direction
open Camera Camera.Breadth Process MeasureTheory Periods Finset Function Submodule Terminal.Sampler
open scoped Classical Pointwise
section
variable {ι D V : Type*}

/-- Pruning values of a single function on the given rows. `J` allows the
list of values (e.g. all differences) to cost a constant times `n`. -/
theorem popular_rows (P : Finset ι) (v : ι → V) {k J n : ℕ} (hJ : 0 < J)
    (width : (P.image v).card ≤ J*n) (mass : n*n ≤ k*P.card) :
    let f w := (P.filter fun p => v p = w).card
    n*n ≤ (2*k)*(P.filter fun p => n ≤ (2*k*J)*f (v p)).card := by
  let f w := (P.filter fun p => v p = w).card
  have total : n*n ≤ k * (P.image v).sum f := by
    exact mass.trans_eq (congrArg (k*·) (card_eq_sum_card_fiberwise fun _ => mem_image_of_mem v))
  have h := popular_mass _ _ hJ width total
  rw [sum_card_fiberwise_eq_card_filter P _ v] at h
  refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  exact fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp (mem_filter.mp hi).2).2⟩

/-- A linear cap per value forces a linear number of distinct values. -/
theorem many_values (P : Finset ι) (d : ι → D) {k n : ℕ} (hn : 0 < n) (mass : n*n ≤ k*P.card)
    (cap : ∀ u ∈ P.image d, (P.filter fun p => d p = u).card ≤ n) : n ≤ k*(P.image d).card := by
  refine count_of_mass (K := k) hn ?_ cap
  exact mass.trans_eq (congrArg (k*·) (card_eq_sum_card_fiberwise fun _ => mem_image_of_mem d))

/-- Pick **one** vector for each used direction, privately by direction, on
quadratically many of the original rows. No scale or vector is prescribed
on unused keys. -/
theorem private_values (P : Finset ι) (d : ι → D) (v : ι → V) [Nonempty V] {k J n : ℕ}
    (hn : 0 < n) (hJ : 0 < J) (mass : n*n ≤ k*P.card) (width : (P.image v).card ≤ J*n)
    (cap : ∀ u, (P.filter fun p => d p = u).card ≤ n)
    (key : ∀ p ∈ P, ∀ q ∈ P, v p = v q → d p = d q) :
    ∃ S ⊆ P, ∃ length : D → V, n*n ≤ ((2*k)*(2*k*J))*S.card ∧ ∀ p ∈ S, v p = length (d p) := by
  let f w := (P.filter fun p => v p = w).card
  let E := P.filter fun p => n ≤ (2*k*J)*f (v p)
  have e : n*n ≤ (2*k)*E.card := popular_rows P v hJ width mass
  have sub : E ⊆ P := filter_subset ..
  have enough := many_values E d hn e (fun u _ => (card_le_card (filter_subset_filter _ sub)).trans (cap u))
  let D' := E.image d
  let atKey (u : D') := (mem_image.mp u.property).choose
  have atData (u : D') : atKey u ∈ E ∧ d (atKey u) = u.val := (mem_image.mp u.property).choose_spec
  let length (u : D) := if h : u ∈ D' then v (atKey ⟨u,h⟩) else Classical.ofNonempty
  let S := P.filter fun p => v p = length (d p)
  have rows (u) (hu : u ∈ D') : n ≤ (2*k*J)*(S.filter fun p => d p = u).card := by
    let i := atKey ⟨u,hu⟩
    obtain ⟨hi,he⟩ := atData ⟨u,hu⟩
    apply (mem_filter.mp hi).2.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro p hp
    obtain ⟨hp,hv⟩ := mem_filter.mp hp
    have eqn : d p = u := (key p hp i (sub hi) hv).trans he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp,by rw [eqn]; simpa only [length,dite_eq_left hu] using hv⟩,eqn⟩
  refine ⟨S,filter_subset ..,length,?_,fun _ h => (mem_filter.mp h).2⟩
  have h := mass_of_count (fun u => (S.filter fun p => d p = u).card) enough rows
  rw [sum_card_fiberwise_eq_card_filter S (E.image d) d] at h
  exact h.trans (Nat.mul_le_mul_left _ (card_filter_le ..))
end

/-! ## Offset Ruzsa and the real finite projection estimate -/
section
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- One nonzero representative per projective direction. The last field is
the extra distinct-supporting-line hypothesis, not pair uniqueness. -/
structure Bearings (P : Finset ι) (a b d : ι → V) : Prop where
  nz : ∀ p ∈ P, d p ≠ 0
  line : ∀ p ∈ P, span ℝ {b p-a p} = span ℝ {d p}
  distinct : ∀ p ∈ P, ∀ t ∈ P, d p ∈ span ℝ {d t} → d p = d t
  separate : ∀ p ∈ P, ∀ t ∈ P, d p = d t → a p-a t ∈ span ℝ {d t} → p = t

namespace Bearings
variable {P S : Finset ι} {a b d : ι → V} (H : Bearings P a b d)
include H

theorem mono (sub : S ⊆ P) : Bearings S a b d where
  nz _ h := H.nz _ (sub h)
  line _ h := H.line _ (sub h)
  distinct _ h _ h' := H.distinct _ (sub h) _ (sub h')
  separate _ h _ h' := H.separate _ (sub h) _ (sub h')

theorem along (p) (hp : p ∈ P) : b p-a p ∈ span ℝ {d p} := by rw [← H.line p hp]; exact mem_span_singleton_self _

theorem key_of_diff {p t} (hp : p ∈ P) (ht : t ∈ P) (eqn : b p-a p = b t-a t) : d p = d t := by
  apply H.distinct _ hp _ ht; rw [←H.line t ht,←eqn,H.line p hp]; exact mem_span_singleton_self _

theorem fiber_cap (u : V) : (P.filter fun p => d p = u).card ≤ (P.image a).card := by
  apply card_le_card_of_injOn a (fun _ h => mem_image_of_mem _ (mem_filter.mp h).1)
  intro p hp t ht e
  obtain ⟨hp,ep⟩ := mem_filter.mp hp; obtain ⟨ht,et⟩ := mem_filter.mp ht
  exact H.separate _ hp _ ht (ep.trans et.symm) (by rw [e,sub_self]; exact zero_mem _)
end Bearings

omit [Module ℝ V] in
private theorem map_diffs {W : Type*} [AddCommGroup W] (f : V →+ W) (B A : Finset V) :
    (B-A).image f = B.image f - A.image f := by
  ext z; constructor
  · rintro hz; obtain ⟨w,hw,rfl⟩ := mem_image.mp hz; obtain ⟨b,hb,a,ha,rfl⟩ := mem_sub.mp hw
    rw [map_sub]; exact sub_mem_sub (mem_image_of_mem _ hb) (mem_image_of_mem _ ha)
  · rintro hz; obtain ⟨b,hb,a,ha,rfl⟩ := mem_sub.mp hz
    obtain ⟨b,hB,rfl⟩ := mem_image.mp hb; obtain ⟨a,hA,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨b-a,sub_mem_sub hB hA,map_sub ..⟩

/-- Width in the quotient on a direction with many distinct supporting rows. -/
theorem quotient_width (P : Finset ι) (a b d : ι → V) (H : Bearings P a b d) (u : V) {K M n : ℕ}
    (hn : 0 < n) (rich : n ≤ K*(P.filter fun p => d p = u).card)
    (left : (P.image a - P.image a).card ≤ M*n) (right : (P.image b - P.image b).card ≤ M*n) :
    ((P.image b - P.image a).image (span ℝ {u}).mkQ).card ≤ (K*M^2)*n := by
  let π := (span ℝ {u}).mkQ.toAddMonoidHom
  let F := P.filter fun p => d p = u
  let A := P.image a; let B := P.image b
  let Z := F.image fun p => π (a p)
  have count : Z.card = F.card := card_image_of_injOn fun p hp q hq eqn => by
    obtain ⟨hp,hpu⟩ := mem_filter.mp hp; obtain ⟨hq,hqu⟩ := mem_filter.mp hq
    exact H.separate p hp q hq (hpu.trans hqu.symm) (hqu ▸ (Submodule.Quotient.eq _).mp eqn)
  have commonA : Z ⊆ A.image π := by
    intro w hw; obtain ⟨p,hp,rfl⟩ := mem_image.mp hw; exact mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mp hp).1)
  have commonB : Z ⊆ B.image π := by
    intro w hw; obtain ⟨p,hp,rfl⟩ := mem_image.mp hw; obtain ⟨hp,ep⟩ := mem_filter.mp hp
    exact mem_image.mpr ⟨b p,mem_image_of_mem _ hp,(Submodule.Quotient.eq _).mpr (ep ▸ H.along p hp)⟩
  have bound (L : Finset V) (h : Z ⊆ L.image π) (small : (L-L).card ≤ M*n) : (L.image π - Z).card ≤ M*n := by
    apply (card_le_card (sub_subset_sub (s₁ := L.image π) Subset.rfl h)).trans
    rw [←map_diffs]; exact card_image_le.trans small
  let X := B-A
  have tri : (X.image π).card*Z.card ≤ (M*n)*(M*n) := by
    rw [show X = B-A from rfl,map_diffs]
    exact (ruzsa_triangle_inequality_sub_sub_sub (B.image π) Z (A.image π)).trans
      (Nat.mul_le_mul (bound _ commonB right) (bound _ commonA left))
  change (X.image π).card ≤ _
  apply Nat.le_of_mul_le_mul_right (c := n) _ hn
  calc _ ≤ (X.image π).card*(K*Z.card) := Nat.mul_le_mul_left _ (count.symm ▸ rich)
       _ = K*((X.image π).card*Z.card) := by ring
       _ ≤ K*((M*n)*(M*n)) := Nat.mul_le_mul_left _ tri
       _ = _ := by ring

/-- The full mixed-difference constant after restricting the rows. -/
def projectionCost (M : ℕ) := let K := 2*M; let C := K*M^2; 72*C+288*K*C^2

/-- Linear size of **all** differences between the two banks, not just
those on the graph. The proof tests linearly many popular directions. -/
theorem full_differences (P : Finset ι) (a b d : ι → V) (H : Bearings P a b d) {M n : ℕ}
    (hM : 0 < M) (large : 4*M ≤ n) (mass : n*n ≤ M*P.card) (asz : (P.image a).card ≤ n) (dsz : (P.image d).card ≤ n)
    (left : (P.image a - P.image a).card ≤ M*n) (right : (P.image b - P.image b).card ≤ M*n) :
    (P.image b - P.image a).card ≤ projectionCost M*n := by
  let K := 2*M
  let E := P.filter fun p => n ≤ K*(P.filter fun t => d t = d p).card
  have sub : E ⊆ P := filter_subset ..
  have hn : 0 < n := by omega
  have pop : n*n ≤ K*E.card := by
    simpa only [Nat.mul_one] using popular_rows P d (J := 1) (by decide) (by simpa using dsz) mass
  have many := many_values E d hn pop (fun u _ => (card_le_card (filter_subset_filter _ sub)).trans ((H.fiber_cap u).trans asz))
  apply Incid.projection_bound_quotients (k := ℝ) _ (E.image d) (K := K) (C := K*M^2) _ _ (by dsimp [K]; positivity) (by dsimp [K]; omega) many
  · intro u hu; obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact quotient_width P a b d H (d p) hn (mem_filter.mp hp).2 left right
  · intro u hu; obtain ⟨p,hp,rfl⟩ := mem_image.mp hu; exact H.nz p (sub hp)
  · intro u hu v hv; obtain ⟨p,hp,rfl⟩ := mem_image.mp hu; obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    exact H.distinct _ (sub hp) _ (sub ht)
end

/-! ## The actual named inputs to the finite direction lemma -/
section
variable {k : Subfield ℝ} {m n : ℕ} {σ : Equiv.Perm Role} {α : k}
variable {gap : ℝ} {x : Code} {q : Flag → V k m} {P : Finset Cell}

abbrev key (x : Code) (σ : Equiv.Perm Role) (p : Cell) (j : Role) := repOf x (p,σ j)

/-- A single outsider normalization per name. -/
def outside (T : Special gap x q σ α n P) (p : Cell) (j : Role) := extendVec ℝ (aff T.covector (q (key x σ p j)))

/-- A single representative of each fourth direction. It is not the
vector difference until a *private length* has been selected. -/
def axis (x : Code) (q : Flag → V k m) (σ : Equiv.Perm Role) (p : Cell) := extendVec ℝ (q (key x σ p 3))

theorem extend_inj : Injective (extendVec (k := k) (m := m) ℝ) := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

theorem real_unit {v w : V k m} (h : RayEq v w) : ∃ c : ℝˣ, extendVec ℝ v = (c:ℝ) • extendVec ℝ w := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨Units.map k.subtype.toMonoidHom u,(extendVec ℝ).map_smul u w⟩

theorem real_span {v w : V k m} (h : RayEq v w) : span ℝ {extendVec ℝ v} = span ℝ {extendVec ℝ w} := by
  obtain ⟨c,e⟩ := real_unit h; rw [e,span_singleton_smul_eq c.isUnit]

variable (T : Special gap x q σ α n P)
include T

theorem row_live {p} (hp : p ∈ P) : x.live p = true := (Core.mem_liveRows.mp (T.source hp)).2

theorem at_key {p} (hp : p ∈ P) (j : Role) : RayEq (slots q σ p j) (q (key x σ p j)) := by
  have h := T.valid.nameLaw.same_repOf (i := (p,σ j)) (row_live T hp)
  exact (T.named _ _ (row_live T hp) (T.valid.same_data h).2.1).mpr h

theorem outside_eq {p} (hp : p ∈ P) (j : Role) : outside T p j = extendVec ℝ (T.normal p j) :=
  congrArg (extendVec ℝ) (aff_named (f := T.covector) (at_key T hp j)).symm

theorem first_sum {p} (hp : p ∈ P) : outside T p 2 = (α:ℝ) • outside T p 0 + (1-(α:ℝ)) • outside T p 1 := by
  rw [outside_eq T hp,outside_eq T hp,outside_eq T hp,(T.normalized hp).1,map_add,map_smul,map_smul]
  rfl

theorem axis_span {p} (hp : p ∈ P) : span ℝ {extendVec ℝ (slots q σ p 3)} = span ℝ {axis x q σ p} :=
  real_span (at_key T hp 3)

private theorem key_nz {p} (hp : p ∈ P) : q (key x σ p 3) ≠ 0 := by
  have li := (T.pair _ hp (σ 3) (σ 0) (σ.injective.ne (by decide))).1
  obtain ⟨c,eqn⟩ := at_key T hp 3
  intro e; exact li.ne_zero (0 : Fin 2) (eqn.trans (by rw [e,smul_zero]))

/-- All four parts are verified at the same `Special`. In particular the
last part is `Special.real_offset`, not an appeal to distinct graph edges. -/
theorem bearings : Bearings P (fun p => outside T p 0) (fun p => outside T p 1) (axis x q σ) where
  nz p hp h := key_nz T hp (extend_inj (h.trans (extendVec ℝ).map_zero.symm))
  line p hp := by rw [outside_eq T hp,outside_eq T hp,←map_sub,real_span (T.normalized hp).2,axis_span T hp]
  distinct p hp t ht mem := by
    have rp := T.valid.nameLaw.isRep_repOf (i := (p,σ 3)) (row_live T hp)
    have rt := T.valid.nameLaw.isRep_repOf (i := (t,σ 3)) (row_live T ht)
    have same := (T.named _ _ rp.1 rt.1).mp (public_ray (key_nz T hp) mem)
    exact congrArg (fun i => extendVec ℝ (q i)) (T.valid.nameLaw.eq_of_isRep_same rp rt same)
  separate p hp t ht eqn off := by
    apply T.real_offset hp ht
    · rw [axis_span T ht,←eqn,←axis_span T hp]; exact mem_span_singleton_self _
    · rw [←outside_eq T hp,←outside_eq T ht,axis_span T ht]; exact off

theorem banks_inj : (P : Set Cell).InjOn fun p => (outside T p 0,outside T p 1) := by
  intro p hp t ht eqn
  have same (i : Role) (hi : i ≠ 3) (e : outside T p i = outside T t i) : x.same (p,σ i) (t,σ i) = true := by
    rw [outside_eq T hp,outside_eq T ht] at e; exact (T.normal_eq_iff hp ht hi hi).mp (extend_inj e)
  exact eq_of_two T.lift (row_live T hp) (row_live T ht) (σ.injective.ne (by decide : (0:Role) ≠ 1))
    (same _ (by decide) (congrArg Prod.fst eqn)) (same _ (by decide) (congrArg Prod.snd eqn))

theorem name_width {W : Type*} (g : Flag → W) (j : Role) :
    (P.image (fun p => g (key x σ p j))).card ≤ (Core.names (Core.table n x) P).card := by
  apply le_trans (card_le_card (t := (Core.names (Core.table n x) P).image g) ?_) card_image_le
  exact image_subset_iff.mpr fun p hp => mem_image_of_mem _ (T.listed hp (σ j))
end

/-! ## Physical, named terminal interface for a permuted four-row crop -/
/-- Pointwise physical reading. This must be available at the crop sample,
not merely almost surely on its base. The real map may have a kernel. -/
def Reads {k : Subfield ℝ} {m : ℕ} (x : Code) (q : Flag → V k m) (F : (Fin m → ℝ) →ₗ[ℝ] Periods.Col) : Prop :=
  ∀ i : Flag, x.live i.1 = true → ∃ t : ℝˣ, F (extendVec ℝ (q i)) = (t:ℝ) • labCol x.vel x.off i

theorem Reads.mask {k : Subfield ℝ} {m : ℕ} {x : Code} {q : Flag → V k m} {F : (Fin m → ℝ) →ₗ[ℝ] Periods.Col}
    (h : Reads x q F) (b : Stationary.Keep.Bits) : Reads (x.mask b) q F := fun i hi => h i (Code.mask_live_iff.mp hi).2

theorem reads_of_geometry {k : Subfield ℝ} {m : ℕ} {x : Code} {F : Display k m} (h : Geometry x F) : Reads x F.q F.camera := by
  intro i hi; obtain ⟨t,ht,e⟩ := h.sees i hi; exact ⟨Units.mk0 t ht.ne',e⟩

/-- Dimensionless mixing parameter. The denominator was fixed by `freeze`,
not by selecting the finite direction lengths. -/
def lambda (a : ℝ) := -a/(1-a)

theorem lambda_ne_zero {a : ℝ} (ha : a ≠ 0) (hb : 1-a ≠ 0) : lambda a ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hb

theorem lambda_ne_one {a : ℝ} (hb : 1-a ≠ 0) : lambda a ≠ 1 := by
  intro h; have e := (div_eq_iff hb).mp h; linarith

def lab (x : Code) (s : Role → Flag → ℝˣ) (σ : Equiv.Perm Role) (p : Cell) (j : Role) : Periods.Col :=
  (s j (key x σ p j) : ℝ) • labCol x.vel x.off (key x σ p j)

/-- The same ordered, calibrated inputs on both equations of every kept
actual cell. Off-domain names have no restrictions. -/
def Calibrated (x : Code) (S : Finset Cell) (σ : Equiv.Perm Role) (t : ℝ) : Prop :=
  ∃ s : Role → Flag → ℝˣ, ∀ p ∈ S, lab x s σ p 2 = lab x s σ p 0 + lab x s σ p 1 ∧
    lab x s σ p 3 = lab x s σ p 0 + t • lab x s σ p 1

/-! ## Single-sum restriction on actual assigned rows -/
section
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem scaled_diff_le (S U : Finset V) {t : ℝ} (ht : t ≠ 0) (sub : ∀ a ∈ S, t • a ∈ U) :
    (S-S).card ≤ (U-U).card := by
  apply card_le_card_of_injOn (t • ·) _ (smul_right_injective V ht).injOn
  intro x hx; obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
  change t • (a-b) ∈ U-U; rw [smul_sub]; exact sub_mem_sub (sub _ ha) (sub _ hb)

/-- On a dense subset of the same indexed rows the two unscaled input
banks have linear self-differences. The constant is independent of both
scalars and of the dimension of the name space. -/
theorem restrict_one_sum (P : Finset ι) (a b : ι → V) {α β : ℝ} (ha : α ≠ 0) (hb : β ≠ 0)
    {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (mass : n*n ≤ k*P.card)
    (asz : (P.image a).card ≤ n) (bsz : (P.image b).card ≤ n)
    (csz : (P.image fun i => α • a i + β • b i).card ≤ n)
    (pair : (P : Set ι).InjOn fun i => (a i,b i)) :
    ∃ Q ⊆ P, n*n ≤ restrictionCost k*Q.card ∧
      (Q.image a - Q.image a).card ≤ restrictionCost k*n ∧
      (Q.image b - Q.image b).card ≤ restrictionCost k*n := by
  let u i := α • a i
  let v i := β • b i
  let edge i := (u i,v i)
  let sums := P.image fun i => u i + v i
  have inj : (P : Set ι).InjOn edge := fun i hi j hj he => pair hi hj
    (Prod.ext ((smul_right_inj ha).mp (congrArg Prod.fst he)) ((smul_right_inj hb).mp (congrArg Prod.snd he)))
  let T : Table V 1 k n := {
    A := P.image u, B := P.image v, C := sums, D := sums, cells := P.image edge
    sizeA := by change (P.image ((α • ·) ∘ a)).card ≤ n; rw [←image_image]; exact card_image_le.trans asz
    sizeB := by change (P.image ((β • ·) ∘ b)).card ≤ n; rw [←image_image]; exact card_image_le.trans bsz
    sizeC := csz, sizeD := csz
    banks := by intro w hw; obtain ⟨i,hi,rfl⟩ := mem_image.mp hw; exact mk_mem_product (mem_image_of_mem _ hi) (mem_image_of_mem _ hi)
    laws := by intro w hw; obtain ⟨i,hi,rfl⟩ := mem_image.mp hw; rw [one_smul]; exact ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩
    mass := (card_image_of_injOn inj).symm ▸ mass }
  obtain ⟨U,Z,c,_,uu,_,_,_,ud,pin,edges⟩ := restrict_table T hk hn
  let Q := P.filter fun i => u i ∈ U ∧ v i ∈ Z
  have Usize := (card_le_card uu).trans T.sizeA
  have ud' := ud.trans (Nat.mul_le_mul_left (restrictionCost k) Usize)
  have sub : (U ×ˢ Z).filter (· ∈ T.cells) ⊆ Q.image edge := by grind
  refine ⟨Q,filter_subset ..,edges.trans (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_image_le)),?_,?_⟩
  · apply le_trans (scaled_diff_le _ U ha ?_) ud'; rintro _ h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h; exact (mem_filter.mp hi).2.1
  · apply le_trans (scaled_diff_le _ Z hb ?_) _
    · rintro _ h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h; exact (mem_filter.mp hi).2.2
    · exact (card_le_card (reflected_diff fun j hj => (pin j hj).1)).trans ud'
/-! ## The finite direction-exit lemma, independent of codes or cameras -/
/-- A uniform reciprocal density. No dependence on the frozen fraction. -/
def lengthCost (k : ℕ) := let M := restrictionCost k; (2*M)*(2*M*(projectionCost M+1))

/-- Finite projection and private-length conclusion, on *nested subsets of
original rows*. `Q.image b - Q.image a` includes unassigned pairs. -/
theorem direction_exit (P : Finset ι) (a b d : ι → V) (H : Bearings P a b d) {α β : ℝ} (ha : α ≠ 0) (hb : β ≠ 0)
    {k n : ℕ} (hk : 0 < k) (mass : n*n ≤ k*P.card)
    (asz : (P.image a).card ≤ n) (bsz : (P.image b).card ≤ n) (dsz : (P.image d).card ≤ n)
    (csz : (P.image fun i => α • a i + β • b i).card ≤ n) (pair : (P : Set ι).InjOn fun i => (a i,b i)) :
    ∃ Q ⊆ P, n*n ≤ restrictionCost k*Q.card ∧ (Q.image b - Q.image a).card ≤ projectionCost (restrictionCost k)*n ∧
      ∃ S ⊆ Q, ∃ length : V → V, n*n ≤ lengthCost k*S.card ∧ ∀ p ∈ S, b p-a p = length (d p) := by
  let M := restrictionCost k
  have pos : 0 < M := by dsimp [M,restrictionCost]; omega
  by_cases hz : n = 0
  · subst n; exact ⟨∅,empty_subset _,by simp,by simp,∅,Subset.rfl,fun _ => 0,by simp,by simp⟩
  have hn := Nat.pos_of_ne_zero hz
  obtain ⟨Q,sub,den,left,right⟩ := restrict_one_sum P a b ha hb hk hn mass asz bsz csz pair
  have G := H.mono sub
  have qa := (card_le_card (image_subset_image (f := a) sub)).trans asz
  have qd := (card_le_card (image_subset_image (f := d) sub)).trans dsz
  have full : (Q.image b - Q.image a).card ≤ projectionCost M*n := by
    by_cases large : 4*M ≤ n
    · exact full_differences Q a b d G pos large den qa qd left right
    · -- Below the incidence threshold the full Cartesian bound already suffices.
      have qb := (card_le_card (image_subset_image (f := b) sub)).trans bsz
      have le : 2*M ≤ (2*M)*M^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)
      have budget : n ≤ projectionCost M := by unfold projectionCost; dsimp only; omega
      exact card_sub_le.trans ((Nat.mul_le_mul qb qa).trans (Nat.mul_le_mul_right n budget))
  have used : Q.image (fun p => b p-a p) ⊆ Q.image b - Q.image a := by
    intro w hw; obtain ⟨p,hp,rfl⟩ := mem_image.mp hw; exact sub_mem_sub (mem_image_of_mem _ hp) (mem_image_of_mem _ hp)
  refine ⟨Q,sub,den,full,?_⟩
  exact private_values Q d (fun p => b p-a p) hn (Nat.zero_lt_succ (projectionCost M)) den
    (((card_le_card used).trans full).trans (Nat.mul_le_mul_right n (Nat.le_succ _)))
    (fun u => (G.fiber_cap u).trans qa) (fun _ h _ h' => G.key_of_diff h h')
end

/-! ## One privately calibrated fourth vector per actual fourth name -/
section
local instance (priority := high) (m : ℕ) : DecidableEq (Fin m → ℝ) := fun u v => Classical.propDecidable (u=v)
variable {k : Subfield ℝ} {m n : ℕ} {σ : Equiv.Perm Role} {α : k}
variable {gap : ℝ} {x : Code} {q : Flag → V k m} {P S : Finset Cell}
variable (T : Special gap x q σ α n P)

/-- Apply the finite projection lemma in name space. `N` is the linear
name budget, not necessarily the physical side `n`. Distinct chosen rows
remain actual original rows, with their original fourth-name key. -/
theorem special_exit (ha : α ≠ 0) (hb : 1-α ≠ 0) {K N : ℕ} (hK : 0 < K)
    (budget : (Core.names (Core.table n x) P).card ≤ N) (mass : N*N ≤ K*P.card) :
    ∃ S ⊆ P, ∃ length : Flag → Fin m → ℝ, N*N ≤ lengthCost K*S.card ∧ ∀ p ∈ S,
        outside T p 1-outside T p 0 = length (key x σ p 3) ∧
        ∃ u : ℝˣ, length (key x σ p 3) = (u:ℝ) • extendVec ℝ (q (key x σ p 3)) := by
  let a p := outside T p 0; let b p := outside T p 1; let c p := outside T p 2
  have width (j : Role) : (P.image (fun p => outside T p j)).card ≤ N :=
    (name_width T (fun i => extendVec ℝ (aff T.covector (q i))) j).trans budget
  have sumEq : (P.image fun p => (α:ℝ) • a p + (1-(α:ℝ)) • b p) = P.image c := image_congr fun p hp => (first_sum T hp).symm
  have hn : (1-(α:ℝ)) ≠ 0 := by exact_mod_cast hb
  obtain ⟨Q,sub,_,_,S,ss,L,rich,selected⟩ := direction_exit P a b (axis x q σ) (bearings T)
    (α := (α:ℝ)) (by exact_mod_cast ha) hn hK mass (width 0) (width 1)
    ((name_width T (fun i => extendVec ℝ (q i)) 3).trans budget) (by rw [sumEq]; exact width 2) (banks_inj T)
  refine ⟨S,ss.trans sub,fun i => L (extendVec ℝ (q i)),rich,fun p hp => ⟨selected p hp,?_⟩⟩
  have h := sub (ss hp)
  change ∃ u : ℝˣ, L (axis x q σ p) = _
  rw [←selected p hp]
  change ∃ u : ℝˣ, outside T p 1-outside T p 0 = _
  rw [outside_eq T h,outside_eq T h,←map_sub]
  exact real_unit (ray_trans (T.normalized h).2 (at_key T h 3))
/-! ## Transfer the two laws through one common, original real camera -/
open Matrix
/-- Outside covector normalization is by name. The fourth private multiplier
can be either sign and is not obtained by dividing one of its coordinates. -/
theorem calibrated_of_selected (ha : α ≠ 0) (hb : 1-α ≠ 0) (F : (Fin m → ℝ) →ₗ[ℝ] Periods.Col) (reads : Reads x q F)
    (sub : S ⊆ P) (length : Flag → Fin m → ℝ) (selected : ∀ p ∈ S,
      outside T p 1-outside T p 0 = length (key x σ p 3) ∧ ∃ u : ℝˣ, length (key x σ p 3) = (u:ℝ) • extendVec ℝ (q (key x σ p 3))) :
    Calibrated x S σ (lambda (α:ℝ)) := by
  let o i := extendVec ℝ (aff T.covector (q i))
  let R (i : Flag) : Role → Fin m → ℝ := ![(α:ℝ) • o i,(1-(α:ℝ)) • o i,o i,(-(α:ℝ)) • length i]
  have na : (α:ℝ) ≠ 0 := by exact_mod_cast ha
  have nb : 1-(α:ℝ) ≠ 0 := by exact_mod_cast hb
  have outsider (p) (hp : p ∈ S) (j : Role) (hj : j ≠ 3) : ∃ u : ℝˣ, o (key x σ p j) = (u:ℝ) • extendVec ℝ (q (key x σ p j)) := by
    change ∃ u : ℝˣ, outside T p j = _; rw [outside_eq T (sub hp)]
    exact real_unit (ray_trans (aff_ray (mt (T.zero _ (sub hp) j).mp hj)) (at_key T (sub hp) j))
  have times {v w : Fin m → ℝ} {a : ℝ} (nz : a ≠ 0) (h : ∃ u : ℝˣ, v = (u:ℝ) • w) : ∃ u : ℝˣ, a • v = (u:ℝ) • w := by
    obtain ⟨u,rfl⟩ := h; exact ⟨Units.mk0 a nz*u,(mul_smul ..).symm⟩
  have align (p) (hp : p ∈ S) (j : Role) : ∃ u : ℝˣ, R (key x σ p j) j = (u:ℝ) • extendVec ℝ (q (key x σ p j)) := by
    fin_cases j
    · exact times na (outsider p hp 0 (by decide))
    · exact times nb (outsider p hp 1 (by decide))
    · exact outsider p hp 2 (by decide)
    · exact times (neg_ne_zero.mpr na) (selected p hp).2
  let seen (j : Role) (i : Flag) (t : ℝˣ) := F (R i j) = (t:ℝ) • labCol x.vel x.off i
  let s (j : Role) (i : Flag) := if h : ∃ t, seen j i t then h.choose else 1
  have evaluate (p) (hp : p ∈ S) (j : Role) : lab x s σ p j = F (R (key x σ p j) j) := by
    let i := key x σ p j
    obtain ⟨u,eu⟩ := align p hp j
    obtain ⟨v,ev⟩ := reads i (T.valid.nameLaw.isRep_repOf (i := (p,σ j)) (row_live T (sub hp))).1
    have ex : ∃ t, seen j i t := ⟨u*v,by change F (R (key x σ p j) j) = _; rw [eu,map_smul,ev,smul_smul]; rfl⟩
    change ((s j i):ℝ) • _ = _; simp only [s,dite_eq_left ex]; exact ex.choose_spec.symm
  refine ⟨s,?_⟩; intro p hp
  simp only [evaluate p hp,← map_add,← map_smul]
  constructor
  · exact congrArg F (first_sum T (sub hp))
  · apply congrArg F
    change (-(α:ℝ)) • length (key x σ p 3) = (α:ℝ) • outside T p 0 + lambda (α:ℝ) • ((1-(α:ℝ)) • outside T p 1)
    rw [←(selected p hp).1,smul_sub,smul_smul,lambda,div_mul_cancel₀ _ nb]
    simp only [neg_smul]; abel

include T

/-- A calibrated actual crop, uniformly in the physical camera, dimension,
role order and side. It is in the original (possibly masked) code. -/
theorem calibrated_crop (ha : α ≠ 0) (hb : 1-α ≠ 0) {F : (Fin m → ℝ) →ₗ[ℝ] Periods.Col} (reads : Reads x q F)
    {K N : ℕ} (hK : 0 < K) (budget : (Core.names (Core.table n x) P).card ≤ N) (mass : N*N ≤ K*P.card) :
    ∃ S ⊆ P, N*N ≤ lengthCost K*S.card ∧ Calibrated x S σ (lambda (α:ℝ)) := by
  obtain ⟨S,ss,L,rich,sel⟩ := special_exit T ha hb hK budget mass
  exact ⟨S,ss,rich,calibrated_of_selected T ha hb F reads ss L sel⟩
end

/-! ## Pull the original camera through a cut and the final finite mask -/
open Stationary
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
variable {k : Subfield ℝ} [Countable k] {m r : ℕ}

/-- This is `L.view (B.π z)`, also when `B` was obtained by composing cuts.
`B.Y` is only a.e. a mask; use `B.sub` rather than a pointwise factor law. -/
theorem cut_reads (L : Law k μ gap X m) (B : Cut μ gap X) : ∀ᵐ z ∂B.law, ∀ b : Keep.Bits,
    Reads ((B.Y z).mask b) ((B.model (ofChart L)).q z) (L.view (B.π z)).camera := by
  filter_upwards [B.projection.quasiMeasurePreserving.tendsto_ae L.geometry,B.sub] with z geom ⟨c,eqn⟩ b
  rw [eqn]; exact ((reads_of_geometry geom).mask c).mask b
end E101.Bridge.Direction

/-! ## Address the calibrated terminal on the actual permuted slots -/
namespace E101.Bridge.Direction.Assigned
open Process Terminal.Packet Run Finset Function Submodule
open scoped Classical
variable {x : Code} {S : Finset Cell} {gap t : ℝ}

abbrev N := Run.Banks.N

def index : Terminal.Pivot.Role → Role
  | .A => 0 | .B => 1 | .C => 2 | .D => 3

abbrev name (x : Code) (σ : Equiv.Perm Role) {S : Finset Cell} (p : S) (j : Role) := Banks.slot x p (σ j)

def pair (x : Code) (σ : Equiv.Perm Role) {S : Finset Cell} (p : S) := (name x σ p 0,name x σ p 1)

def labels (x : Code) (S : Finset Cell) (s : Role → Flag → ℝˣ) : Drawing (fun _ => N x S) := fun r i =>
  Lab.vec (s (index r) i) (x.vel i) (x.off i)

theorem labels_inj (valid : Valid gap x) (hg : 0 < gap) (live : ∀ p ∈ S, x.live p = true)
    (s : Role → Flag → ℝˣ) (r) : Injective (labels x S s r) := by
  have rep (i : N x S) : isRep x i := by
    obtain ⟨p,j,e⟩ := Banks.used i; rw [←e]; exact valid.nameLaw.isRep_repOf (live _ p.property)
  intro i j eqn
  have scaled : (1:ℝ) • Lab.vec (s (index r) i) (x.vel i) (x.off i) = Lab.vec (s (index r) j) (x.vel j) (x.off j) := (one_smul ℝ _).trans eqn
  exact Subtype.ext (valid.nameLaw.eq_of_isRep_same (rep i) (rep j) ((valid.same_iff_vel_off hg (rep i).1 (rep j).1).mpr (Lab.data_of_scaled scaled)))

private theorem pair_inj (valid : Valid gap x) (live : ∀ p ∈ S, x.live p = true) (lift : PatchLiftable x) (σ : Equiv.Perm Role) :
    Injective (pair x σ (S := S)) := by
  intro p q h; apply Subtype.ext
  apply Camera.Breadth.eq_of_two lift (live _ p.property) (live _ q.property) (σ.injective.ne (by decide : (0:Role) ≠ 1))
  · exact (valid.nameLaw.same_iff_repOf_eq (live _ p.property) (live _ q.property)).mpr (congrArg Subtype.val (congrArg Prod.fst h))
  · exact (valid.nameLaw.same_iff_repOf_eq (live _ p.property) (live _ q.property)).mpr (congrArg Subtype.val (congrArg Prod.snd h))

private theorem rep_data (valid : Valid gap x) (live : ∀ p ∈ S, x.live p = true) (p : S) (j : Role) :
    x.vel (p,j) = x.vel (Banks.slot x p j) ∧ x.off (p,j) = x.off (Banks.slot x p j) :=
  (valid.same_data (valid.nameLaw.same_repOf (i := (p,j)) (live _ p.property))).2.2

private theorem diff_speed (valid : Valid gap x) (hg : 0 < gap) (live : ∀ p ∈ S, x.live p = true)
    (σ : Equiv.Perm Role) (p : S) : x.vel (name x σ p 0) ≠ x.vel (name x σ p 1) := by
  intro e; have eqn := (rep_data valid live p (σ 0)).1.trans (e.trans (rep_data valid live p (σ 1)).1.symm)
  exact (by decide : (0:Role) ≠ 1) (σ.injective (valid.role_of_vel_eq hg (live _ p.property) (live _ p.property) eqn))

private theorem at_site (valid : Valid gap x) (live : ∀ p ∈ S, x.live p = true) (σ : Equiv.Perm Role) (p : S) (j : Role) :
    x.vel (name x σ p j)*(x.pos p).1+x.off (name x σ p j) = (x.pos p).2 := by
  obtain ⟨v,h⟩ := rep_data valid live p (σ j)
  rw [←v,←h]; unfold Code.off; ring

/-- A common **physical** two-plane implies the same site, even when the
real camera on the entire name space is singular. -/
private theorem pencils (valid : Valid gap x) (hg : 0 < gap) (live : ∀ p ∈ S, x.live p = true)
    (σ : Equiv.Perm Role) (s : Role → Flag → ℝˣ) {p q : S}
    (same : plane (lab x s σ p 0) (lab x s σ p 1) = plane (lab x s σ q 0) (lab x s σ q 1)) : p = q := by
  have ker : plane (lab x s σ q 0) (lab x s σ q 1) ≤ (Lab.test (x.pos q)).ker := Lab.plane_le
    (Lab.mem_ker.mpr (at_site valid live σ q 0)) (Lab.mem_ker.mpr (at_site valid live σ q 1))
  rw [←same] at ker
  have ha := @Lab.mem_ker (x.pos q) (s 0 (name x σ p 0)) (x.vel (name x σ p 0)) (x.off (name x σ p 0)) |>.mp
    (ker (subset_span ⟨0,rfl⟩ : lab x s σ p 0 ∈ plane (lab x s σ p 0) (lab x s σ p 1)))
  have hb := @Lab.mem_ker (x.pos q) (s 1 (name x σ p 1)) (x.vel (name x σ p 1)) (x.off (name x σ p 1)) |>.mp
    (ker (subset_span ⟨1,rfl⟩ : lab x s σ p 1 ∈ plane (lab x s σ p 0) (lab x s σ p 1)))
  have pa := at_site valid live σ p 0; have pb := at_site valid live σ p 1
  have e : (x.vel (name x σ p 0)-x.vel (name x σ p 1))*((x.pos p).1-(x.pos q).1) = 0 := by linear_combination pa-pb-ha+hb
  have fst := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (diff_speed valid hg live σ p)))
  have pos : x.pos p = x.pos q := Prod.ext fst (by rwa [←pa,fst])
  apply Subtype.ext; by_contra ne; have sep := valid.separated (live _ p.property) (live _ q.property) ne
  rw [pos,dist_self] at sep; norm_num at sep

def Covered (σ : Equiv.Perm Role) {K n : ℕ} (T : Named (fun _ => N x S) t K n) : Prop :=
  ∀ ab ∈ T.pairs, ∃ p : S, ab = pair x σ p ∧ T.sumKey ab = name x σ p 2 ∧ T.mixKey ab = name x σ p 3

/-- `Named` on the actual wire identities and the same calibrated ordered
input pair. The coverage witness is retained for one simultaneous redraw. -/
theorem named (valid : Valid gap x) (hg : 0 < gap) (live : ∀ p ∈ S, x.live p = true) (σ : Equiv.Perm Role)
    (lift : PatchLiftable x) {K n : ℕ} (p₀ : S) (size : (Run.names x S).card ≤ n) (mass : n*n ≤ K*S.card)
    (cal : Calibrated x S σ t) : ∃ (s : Role → Flag → ℝˣ) (T : Named (fun _ => N x S) t K n),
      source T = labels x S s ∧ Covered σ T := by
  obtain ⟨s,law⟩ := cal
  let f := pair x σ (S := S)
  have inj : Injective f := pair_inj valid live lift σ
  let atPair (w) : S := if h : ∃ p, f p = w then h.choose else p₀
  have back (p) : atPair (f p) = p := by
    have h : ∃ a, f a = f p := ⟨p,rfl⟩; simp only [atPair,dite_eq_left h]; exact inj h.choose_spec
  have many : (univ.image f).card = S.card := (card_image_of_injective _ inj).trans (by simp)
  have fit : Fintype.card (N x S) ≤ n := by simpa [N,Banks.N] using size
  let T : Named (fun _ => N x S) t K n := {
    a := labels x S s .A, b := labels x S s .B, c := labels x S s .C, d := labels x S s .D
    pairs := univ.image f, sumKey := fun ab => name x σ (atPair ab) 2, mixKey := fun ab => name x σ (atPair ab) 3
    size := ⟨fit,fit,fit,fit⟩, mass := many.symm ▸ mass
    laws := by intro w hw; obtain ⟨p,_,rfl⟩ := mem_image.mp hw; rw [back]; exact law p p.property
    two := by intro w hw; obtain ⟨p,_,rfl⟩ := mem_image.mp hw; exact Lab.independent (diff_speed valid hg live σ p)
    distinct := by intro w hw w' hw' eqn; obtain ⟨p,_,rfl⟩ := mem_image.mp hw; obtain ⟨q,_,rfl⟩ := mem_image.mp hw'
                   exact congrArg f (pencils valid hg live σ s (p := p) (q := q) eqn) }
  refine ⟨s,T,funext (fun r => by cases r <;> rfl),?_⟩
  intro ab hab; obtain ⟨p,_,rfl⟩ := mem_image.mp hab
  exact ⟨p,rfl,congrArg (fun u => name x σ u 2) (back p),congrArg (fun u => name x σ u 3) (back p)⟩
end E101.Bridge.Direction.Assigned

/-! ## Finite impossibility on the actual permuted rows -/
namespace E101.Bridge.Direction
open Process Camera Camera.Breadth MeasureTheory Filter Run Finset Function
open scoped Classical Topology
section
open Terminal.Packet

/-- Uniform bound for genuine finite codes with both calibrated laws.
Every ordered physical port may play every role. No four-cap is imposed on
the code itself and no calibrated vector equality is imposed on its redraw. -/
theorem calibrated_bound {t : ℝ} (ht : t ≠ 0) (h1 : t ≠ 1) {K : ℕ} (hK : 0 < K) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {gap : ℝ} (x : Code) (S : Finset Cell) (σ : Equiv.Perm Role),
      0 < gap → Valid gap x → PatchLiftable x → (∀ p ∈ S, x.live p = true) →
      (Run.names x S).card ≤ n → n*n ≤ K*S.card → Calibrated x S σ t → False := by
  obtain ⟨M,exclude⟩ := terminal_bound ht h1 hK
  refine ⟨max 1 M,?_⟩; intro n large gap x S σ hg valid lift live width mass cal
  have pos : 0 < n := (le_max_left 1 M).trans large
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.mul_pos pos pos).trans_le mass))
  obtain ⟨s,T,read,covered⟩ := Assigned.named valid hg live σ lift ⟨p,hp⟩ width mass cal
  have inj (r) : Injective (source T r) := read ▸ Assigned.labels_inj valid hg live s r
  have deny := exclude n ((le_max_right 1 M).trans large) _ T inj
  let old (i : Assigned.N x S) := (x.vel i,x.off i)
  let draw (params : Assigned.N x S → ℝ × ℝ) : Drawing (fun _ => Assigned.N x S) := fun r i =>
    Lab.vec (s (Assigned.index r) i) (params i).1 (params i).2
  have ct : Continuous draw := by apply continuous_pi; intro r; apply continuous_pi; intro i; dsimp [draw,Lab.vec]; fun_prop
  have orig : draw old = source T := read.symm
  rw [←orig] at deny
  obtain ⟨η,hη,ban⟩ := Metric.eventually_nhds_iff.mp ((ct.tendsto old).eventually deny)
  obtain ⟨D⟩ := lift S live η hη
  let params (i : Assigned.N x S) := (D.D.vel (Banks.wire D i),D.D.off (Banks.wire D i))
  have close : dist params old < η := by
    apply (dist_pi_lt_iff hη).mpr; intro i; rw [Prod.dist_eq]
    obtain ⟨hv,hh⟩ := Banks.data valid live i
    dsimp only [params,old,Banks.wire]; rw [←hv,←hh]; exact max_lt (D.vel_lt ..) (D.off_lt ..)
  apply ban close
  · intro ab hab b; obtain ⟨q,rfl,c,d⟩ := covered ab hab
    have atKer (r : Terminal.Pivot.Role) (j : Role) : draw params r (Assigned.name x σ q j) ∈ (Lab.test (D.D.pos q)).ker := by
      apply Lab.mem_ker.mpr; dsimp only [params,Assigned.name]; rw [Banks.wire_slot valid live]; exact D.D.on_wire q (σ j)
    cases b with
    | false =>
      change OnLine (draw params .A (Assigned.name x σ q 0)) (draw params .B (Assigned.name x σ q 1)) (draw params .C (T.sumKey (Assigned.pair x σ q)))
      rw [c]; exact Lab.onLine (atKer _ _) (atKer _ _) (atKer _ _)
    | true =>
      change OnLine (draw params .A (Assigned.name x σ q 0)) (draw params .B (Assigned.name x σ q 1)) (draw params .D (T.mixKey (Assigned.pair x σ q)))
      rw [d]; exact Lab.onLine (atKer _ _) (atKer _ _) (atKer _ _)
  · intro b; exact Lab.bank_cap D.D (Banks.wire D) (Banks.wire_inj valid live D) (fun i => s (Assigned.index (role b)) i)
end

/-! ## No stationary one-port hyperplane alternative for a real chart -/
section
open Stationary Periods Terminal.Sampler

/-- Finite exclusion uniform in the chart dimension, physical side, role
order, and all entries. Only `K` and the **fixed first coefficient** are
needed for the threshold on the name-budget parameter `N`. -/
theorem special_bound {k : Subfield ℝ} {α : k} (ha : α ≠ 0) (hb : 1-α ≠ 0) {K : ℕ} (hK : 0 < K) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {gap : ℝ} {m n : ℕ} {x : Code} {q : Flag → V k m} {σ : Equiv.Perm Role} {P : Finset Cell},
      0 < gap → Special gap x q σ α n P → (∃ F, Reads x q F) →
      (Core.names (Core.table n x) P).card ≤ N → N*N ≤ K*P.card → False := by
  have na : (α:ℝ) ≠ 0 := by exact_mod_cast ha
  have nb : 1-(α:ℝ) ≠ 0 := by exact_mod_cast hb
  have rich : 0 < lengthCost K := by unfold lengthCost restrictionCost; positivity
  obtain ⟨n₀,deny⟩ := calibrated_bound (lambda_ne_zero na nb) (lambda_ne_one nb) rich
  refine ⟨n₀,?_⟩
  intro N large gap m n x q σ P hg T ⟨F,reads⟩ width mass
  obtain ⟨S,sub,retained,both⟩ := calibrated_crop T ha hb reads hK width mass
  apply deny N large x S σ hg T.valid T.lift (fun _ h => row_live T (sub h)) _ retained both
  apply le_trans (card_le_card (t := Core.names (Core.table n x) P) ?_) width
  intro i hi; obtain ⟨p,hp,h⟩ := mem_biUnion.mp hi; obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact T.listed (sub hp) j

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
variable {k : Subfield ℝ} [Countable k] {m r : ℕ}

/-- Turn real crop bounds into a single integer density parameter. This works
for both the original and the permuted four roles. -/
private theorem budget {δ : ℝ} (hd : 0 < δ) (B : ℝ) :
    ∃ K > 0, ∀ n p w : ℕ, δ*n^2 ≤ (p : ℝ) → (w : ℝ) ≤ B*n →
      ∃ N ≥ n, w ≤ N ∧ N*N ≤ K*p := by
  let b := ⌈B⌉₊ + 1
  let K := ⌈(b:ℝ)^2/δ⌉₊ + 1
  have sz : B ≤ b := (Nat.le_ceil _).trans (by simp [b])
  have rate : (b:ℝ)^2 ≤ (K:ℝ)*δ := (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (by simp [K]))
  refine ⟨K,Nat.zero_lt_succ _,fun n p w mass width =>
    ⟨b*n,Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _),?_,?_⟩⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    exact width.trans (mul_le_mul_of_nonneg_right sz (Nat.cast_nonneg _))
  · apply Nat.cast_le (α := ℝ) |>.mp
    simp only [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right rate (sq_nonneg (n:ℝ)),
      mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (α := ℝ) K)]

variable [IsProbabilityMeasure μ]

/-- Freeze the coefficient before choosing the crop. The actual camera
and all incidence data are imposed at the very same sample. -/
theorem no_hyper (L : Law k μ gap X m) (B : Cut μ gap X) (r : ℕ) (hg : 0 < gap) :
    ¬Nonempty (Hyper (B.model (ofChart L)) r) := by
  rintro ⟨H⟩
  let M := B.model (ofChart L)
  obtain ⟨σ,α,ed,ha,hb,mass⟩ := freeze H
  let C := calibratedCut σ α mass
  let N := C.model M
  obtain ⟨δ,hδ,R,_,crops⟩ := dense_crops C.drawing hg
  obtain ⟨K,hK,chooseSize⟩ := budget hδ R
  obtain ⟨n₀,deny⟩ := special_bound ha hb hK
  obtain ⟨n,large,hn⟩ := ((eventually_ge_atTop n₀).and crops).exists
  have data := H.covector.and (N.pairs.and (N.names.and (N.centers.and (N.drawing.valid.and N.drawing.liftable))))
  obtain ⟨z,⟨reads,⟨f,_,port⟩,pair,named,center,v,lift⟩,P,sub,size,width⟩ := hn _ ((cut_reads L B).and data)
  obtain ⟨D,hD,w,h⟩ := chooseSize n _ _ size width
  have live p (hp : p ∈ P) := (Core.mem_liveRows.mp (sub hp)).2
  have row p (hp : p ∈ P) : At M σ α z p := mark_read.mp (Code.mask_live_iff.mp (live p hp)).1
  refine deny D (large.trans hD) (x := C.Y z) (q := N.q z) (σ := σ) (P := P) (n := n) hg ?_ ⟨_,reads (mark (At M σ α) z)⟩ w h
  refine ⟨sub,v,lift,named,f,?_,fun p hp => (row p hp).2,fun p hp => pair p (live p hp),
    fun p hp t ht => center p t (live p hp) (live t ht)⟩
  intro p hp i; rw [slots]; exact (port p (row p hp).1 (σ i)).trans (by rw [←ed,σ.injective.eq_iff])
end

/-! Both camera cases use one named redraw. For the broad case the role
permutation is the identity and the scales are the common word gains. -/

theorem no_broad {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} {m : ℕ}
    (L : Law Periods.k₀ μ gap X m) (hg : 0 < gap) : ¬ Broad (ofChart L) (m-1) := by
  intro hb
  obtain ⟨B,_,δ,hd,word,nz,z,valid,lift,hit⟩ := physical_crops L hg hb
  let w : Word ℝˣ := fun j l => Units.mk0 (word j l) (nz j l)
  have h₁ : (Banks.ratio w : ℝ) ≠ 1 := by
    obtain ⟨n,hn,⟨C⟩⟩ := frequently_atTop.mp hit 1
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
      ((mul_pos hd (sq_pos_of_pos (Nat.cast_pos.mpr hn))).trans_le C.count))
    obtain ⟨s,laws⟩ := C.laws
    exact Banks.ratio_ne_one valid hg C.live ⟨p,hp⟩ w s (laws p hp)
  obtain ⟨K,hK,chooseSize⟩ := budget hd B
  obtain ⟨M,deny⟩ := calibrated_bound (Banks.ratio w).ne_zero h₁ hK
  obtain ⟨n,large,⟨C⟩⟩ := frequently_atTop.mp hit M
  obtain ⟨N,hN,width,mass⟩ := chooseSize n _ _ C.count C.width
  apply deny N (large.trans hN) (X z) C.sites (Equiv.refl Role) hg valid lift C.live width mass
  obtain ⟨s,laws⟩ := C.laws
  let gain : Role → ℝˣ := ![Banks.gain w .A,Banks.gain w .B,Banks.gain w .C,Banks.gain w .D]
  exact ⟨fun j i => gain j * s i, fun p hp =>
    Banks.normalized (x := X z) w s (⟨p,hp⟩ : C.sites) (laws p hp)⟩

/-- Apply the two exclusions directly at the breadth dichotomy. -/
theorem no_public_camera {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω]
    [MeasurableConstVAdd Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} {m : ℕ}
    (L : Law Periods.k₀ μ gap X m) (hg : 0 < gap) : False := by
  obtain ⟨B,d,_,hr,broad | ⟨A,H⟩⟩ := dichotomy (ofChart L) hg
  · obtain ⟨K,hK⟩ := law_on_cut L B hr broad
    exact no_broad K hg hK
  · exact no_hyper L (B.comp A) d hg H
end E101.Bridge.Direction
