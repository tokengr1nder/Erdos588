/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Process.Pin
public import Submission.E101.Model.Carrier

@[expose] public noncomputable section

/-! # The real line of representatives of a transported direction

The coordinate `t` stands for `t • c z`. Its multiplier is signed. Extract it
from the two vectors, then totalize on the complement of one invariant Borel
conull set; no pointwise cocycle law is required of the input ray. -/
namespace E101.Model.Normalize
open Process E101.Bundle Stationary Radial MeasureTheory Function Finset Set Filter Core
open scoped Classical ENNReal Topology
section
open Matrix
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {r : ℕ} {μ : Measure Ω}
  {F : ProfileFrame Ω r} {c : Ω → Vec r}

abbrev reading (F : ProfileFrame Ω r) (c : Ω → Vec r) (z : Ω) (i : Flag) := F.synth z (c z) (i,0)

theorem measurable_slot (hc : Measurable c) (F : ProfileFrame Ω r) (s : Motion.FlagSlot) :
    Measurable fun z => F.synth z (c z) s := by
  simp_rw [F.read_eq_sum]
  exact Finset.measurable_fun_sum _ fun j _ => ((measurable_pi_apply j).comp hc).mul (F.measurable_eval s j)

structure LineScale (μ : Measure Ω) (F : ProfileFrame Ω r) (c : Ω → Vec r) where
  mult : Cell → Ω → ℝ
  measurable : ∀ g, Measurable (mult g)
  nz : ∀ g z, mult g z ≠ 0
  zero : ∀ z, mult 0 z = 1
  add : ∀ g h z, mult (g+h) z = mult g (h +ᵥ z) * mult h z
  carries : ∀ᵐ z ∂μ, ∀ g : Cell, F.T g z (c z) = mult g z • c (g +ᵥ z)

theorem exists_lineScale [MeasurableConstVAdd Cell Ω] (erg : ErgodicLaw μ) (hc : Measurable c)
    (nz : ∀ᵐ z ∂μ, c z ≠ 0)
    (line : ∀ g : Cell, ∀ᵐ z ∂μ, ∃ u : ℝ, u ≠ 0 ∧ F.T g z (c z) = u • c (g +ᵥ z)) :
    Nonempty (LineScale μ F c) := by
  obtain ⟨s,ms,full,inv,good⟩ := exists_invariant_good erg (nz.and (ae_all_iff.mpr line))
  let a (g : Cell) (z : Ω) := (F.T g z (c z) ⬝ᵥ c (g +ᵥ z)) / (c (g +ᵥ z) ⬝ᵥ c (g +ᵥ z))
  have mT (g : Cell) : Measurable fun z => F.T g z (c z) :=
    (measurable_uncurry_of_continuous_of_measurable (fun z => (F.T g z).toLinearMap.continuous_of_finiteDimensional)
      (fun v => Measurable.of_eval (F.measurable_T g v))).comp (hc.prodMk measurable_id)
  have ma (g : Cell) : Measurable (a g) := by fun_prop
  have ok g z (hz : z ∈ s) : a g z ≠ 0 ∧ F.T g z (c z) = a g z • c (g +ᵥ z) := by
    obtain ⟨u,hu,e⟩ := (good z hz).2 g
    have hd := not_imp_not.mpr (dotProduct_self_eq_zero (v := c (g +ᵥ z))).mp ((good _ ((inv g z).2 hz)).1)
    have ea : a g z = u := by simp [a,e,smul_dotProduct,hd]
    exact ea ▸ ⟨hu,e⟩
  let b g z := if z ∈ s then a g z else 1
  refine ⟨⟨b,fun g => Measurable.ite ms (ma g) measurable_const,fun g z => ?_,fun z => ?_,fun g h z => ?_,
    full.mono fun z hz g => by simpa only [b,ite_eq_left hz] using (ok g z hz).2⟩⟩
  · by_cases hz : z ∈ s <;> simp [b,hz,(fun h => (ok g z h).1)]
  · by_cases hz : z ∈ s
    · apply smul_left_injective ℝ (good z hz).1
      simpa only [b,ite_eq_left hz,F.zero,zero_vadd,one_smul] using (ok 0 z hz).2.symm
    · simp [b,hz]
  · by_cases hz : z ∈ s
    · have hh := (inv h z).2 hz
      apply smul_left_injective ℝ (good _ ((inv (g+h) z).2 hz)).1
      simp only [b,ite_eq_left hz,ite_eq_left hh,← (ok (g+h) z hz).2,F.add,(ok h z hz).2,map_smul,(ok g _ hh).2,
        ← add_vadd,smul_smul,mul_comm (a h z)]
    · simp [b,hz,mt (inv h z).1 hz]

namespace LineScale
variable (L : LineScale μ F c)

def equiv (g : Cell) (z : Ω) : ℝ ≃ₗ[ℝ] ℝ := LinearEquiv.smulOfUnit (Units.mk0 _ (L.nz g z))

@[simp] theorem equiv_apply (g : Cell) (z : Ω) (t : ℝ) : L.equiv g z t = L.mult g z * t := rfl

def radial : Scenery.Cocycle Ω (Fiber ℝ) := linearCocycle L.equiv
  (fun g _ => (L.measurable g).mul measurable_const) (fun z t => by simp [L.zero])
  (fun g h z t => by simp [L.add,mul_assoc])

@[simp] theorem radial_finite (g : Cell) (z : Ω) (t : ℝ) :
    L.radial.transport g z (finite t) = finite (L.mult g z * t) := transport_finite ..

@[instance_reducible] def action : AddAction Cell (Ω × Fiber ℝ) := L.radial.action

variable {X : Ω → Code} {gap : ℝ}

include L in
theorem slopes [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] (D : IsDrawing μ gap X)
    (phys : F.Physical μ X) (hc : Measurable c) : ∀ᵐ z ∂μ, ∀ i : Flag, F.synth z (c z) (i,1) = 0 := by
  have h := Pin.parallel_of_stationary_ray D (measurable_slot hc F)
    (phys.named.mono fun z h => h (c z)) (fun g => L.carries.mono fun z hz => by
      refine ⟨(L.mult g z)⁻¹,inv_ne_zero (L.nz g z),?_⟩
      rw [← F.shift,hz,map_smul,inv_smul_smul₀ (L.nz g z)])
  filter_upwards [h,phys.padded] with z hz hp i
  cases e : (X z).live i.1 with
  | true => exact hz i e
  | false => exact hp _ i e 1

theorem read_shift (sl : ∀ᵐ z ∂μ, ∀ i : Flag, F.synth z (c z) (i,1) = 0) :
    ∀ᵐ z ∂μ, ∀ g i, L.mult g z * reading F c (g +ᵥ z) i = reading F c z (Code.moveFlag g i) := by
  filter_upwards [L.carries,sl] with z hz hs g i
  simpa only [hz g,map_smul,Pi.smul_apply,smul_eq_mul,hs,mul_zero,add_zero] using F.shift_k g z (c z) i
end LineScale
end

/-! ## Two fixed roles on positive root mass -/
section
theorem three_nonzero {v f : Role → ℝ} (hv : Function.Injective v) {B A : ℝ}
    (aff : ∀ i, f i = B + A*v i) (nz : ∃ i, f i ≠ 0) : 3 ≤ (univ.filter fun i => f i ≠ 0).card := by
  have h : (univ.filter fun i => f i = 0).card ≤ 1 := by
    refine card_le_one_iff.mpr fun {i j} hi hj => ?_
    have ei := (mem_filter.mp hi).2; have ej := (mem_filter.mp hj).2
    by_contra ne
    have e : A*(v i-v j) = 0 := by linarith [aff i,aff j]
    have a := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (hv.ne ne))
    obtain ⟨k,hk⟩ := nz
    exact hk (by simpa [aff,a] using ei)
  have hh := card_filter_add_card_filter_not (s := (univ : Finset Role)) (fun i => f i = 0)
  change (univ.filter fun i => f i = 0).card + (univ.filter fun i => f i ≠ 0).card = 4 at hh
  omega

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {X : Ω → Code} {gap : ℝ}
  {r : ℕ} {F : ProfileFrame Ω r} {c : Ω → Vec r}

/-- The drawing used for counting. Names need not have the same *first flag*
there as in the original drawing. `named` is about equality bits. -/
structure Bank (μ : Measure Ω) (gap : ℝ) (w : Ω → Flag → ℝ) where
  Y : Ω → Code
  drawing : IsDrawing μ gap Y
  i : Role
  j : Role
  ne : i ≠ j
  M : ℕ
  pos : 0 < M
  rows : ∀ᵐ z ∂μ, ∀ p, (Y z).live p = true → w z (p,i) ≠ 0 ∧ |w z (p,j)/w z (p,i)| ∈ Icc (1/(M:ℝ)) M
  named : ∀ᵐ z ∂μ, ∀ i j, (Y z).same i j = true → w z i = w z j

variable [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

theorem exists_bank (D : IsDrawing μ gap X) (hg : 0 < gap) (phys : F.Physical μ X) (hc : Measurable c)
    (nz : ∀ᵐ z ∂μ, c z ≠ 0) (inj : ∀ᵐ z ∂μ, Function.Injective (F.synth z)) (L : LineScale μ F c) :
    Nonempty (Bank μ gap (reading F c)) := by
  let w := reading F c
  let E (p : Cell) (i j : Role) (M : ℕ) := {z | (X z).live p = true ∧ w z (p,i) ≠ 0 ∧
    |w z (p,j)/w z (p,i)| ∈ Icc (1/(M:ℝ)) M}
  have mw (i : Flag) : Measurable fun z => w z i := measurable_slot hc F _
  have mE p i j M : MeasurableSet (E p i j M) :=
    (measurableSet_eq_fun ((Code.continuous_live p).measurable.comp D.measurable) measurable_const).inter
      ((measurableSet_eq_fun (mw _) measurable_const).compl.inter (measurableSet_Icc.preimage ((mw _).div (mw _)).abs))
  have sl := L.slopes D phys hc
  have move : ∀ᵐ z ∂μ, ∀ g p i j M, g +ᵥ z ∈ E p i j M ↔ z ∈ E (g+p) i j M := by
    filter_upwards [ae_all_iff.mpr D.equivariant,L.read_shift sl] with z hx hs g p i j M
    have h k : w z (g+p,k) = L.mult g z * w (g +ᵥ z) (p,k) := (hs g (p,k)).symm
    simp only [E,mem_ofPred_eq,hx,Code.shift_live,h,mul_div_mul_left _ _ (L.nz g z),ne_eq,mul_eq_zero,L.nz g z,false_or]
  have someRow : ∀ᵐ z ∂μ, ∃ p i j M, i ≠ j ∧ 0 < M ∧ z ∈ E p i j M := by
    filter_upwards [D.valid,phys.compatible,phys.padded,sl,inj,nz] with z v ha hp hs hi hz
    have hn : F.synth z (c z) ≠ 0 := fun e => hz (hi (e.trans (map_zero (F.synth z)).symm))
    obtain ⟨⟨⟨p,k⟩,d⟩,hd⟩ := Function.ne_iff.mp hn
    have hl : (X z).live p = true := Bool.eq_true_of_not_eq_false fun e => hd (hp _ _ e d)
    have hk : w z (p,k) ≠ 0 := by fin_cases d <;> first | exact hd | exact (hd (hs _)).elim
    obtain ⟨B,A,aff⟩ := ha (c z) p hl
    have aff' (k : Role) : w z (p,k) = B + A*(X z).vel (p,k) := by simpa only [hs,mul_zero,add_zero] using aff k
    have card := three_nonzero (v := fun i => (X z).vel (p,i)) (fun i j e => v.role_of_vel_eq hg hl hl e) aff' ⟨k,hk⟩
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 3) card)
    have h₁ := (mem_filter.mp hi).2; have h₂ := (mem_filter.mp hj).2
    let t := |w z (p,j)/w z (p,i)|
    have ht : 0 < t := abs_pos.mpr (div_ne_zero h₂ h₁)
    obtain ⟨M,hM⟩ := exists_nat_gt (max (1/t) t)
    have mpos := ht.trans ((le_max_right ..).trans_lt hM)
    have hm : 0 < M := by exact_mod_cast mpos
    refine ⟨p,i,j,M,ne,hm,hl,h₁,(div_le_iff₀ mpos).mpr ?_,((le_max_right ..).trans_lt hM).le⟩
    linarith [(div_lt_iff₀ ht).mp ((le_max_left ..).trans_lt hM)]
  let T := {t : Role × Role × ℕ // t.1 ≠ t.2.1 ∧ 0 < t.2.2}
  obtain ⟨⟨p,⟨⟨i,j,M⟩,ne,hm⟩⟩,mass⟩ := D.positive_member
    (fun a : Cell × T => E a.1 a.2.val.1 a.2.val.2.1 a.2.val.2.2) (by
      filter_upwards [someRow] with z hz _
      obtain ⟨p,i,j,M,ne,hm,h⟩ := hz
      exact ⟨⟨p,⟨(i,j,M),ne,hm⟩⟩,h⟩)
  have root : μ (E 0 i j M) ≠ 0 := by
    rw [← (D.erg.preserving p).measure_preimage (mE 0 i j M).nullMeasurableSet]
    have eq : E p i j M =ᵐ[μ] (p +ᵥ ·) ⁻¹' E 0 i j M :=
      move.mono fun z hz => propext (by simpa only [Set.mem_preimage,add_zero] using (hz p 0 i j M).symm)
    rwa [← measure_congr eq]
  obtain ⟨K,live⟩ := RowMask.of_events D (fun p => E p i j M) (fun _ => mE ..) root
    (fun _ _ h => h.1) (fun g => move.mono fun z h p => h g p i j M)
  refine ⟨⟨_,K.drawing,i,j,ne,M,hm,.of_forall fun z p h => ((live z p).mp h).2,?_⟩⟩
  filter_upwards [phys.named] with z hn a d e
  exact hn (c z) a d (Bool.and_eq_true_iff.mp e).2 0
end

/-! ## Many different partners of one calibrated first wire -/
section
private theorem row_eq {x : Code} {gap : ℝ} (V : Valid gap x) (hg : 0 < gap) {p q : Cell}
    (hp : x.live p = true) (hq : x.live q = true) {i j : Role} (ne : i ≠ j)
    (ei : repOf x (p,i) = repOf x (q,i)) (ej : repOf x (p,j) = repOf x (q,j)) : p = q := by
  have eqn (k : Role) (e : repOf x (p,k) = repOf x (q,k)) :
      (x.pos p).2 - x.vel (p,k)*(x.pos p).1 = (x.pos q).2 - x.vel (p,k)*(x.pos q).1 := by
    obtain ⟨_,_,hv,ho⟩ := V.same_data ((V.nameLaw.same_iff_repOf_eq hp hq).mpr e)
    simpa only [Code.off,← hv] using ho
  have e : (x.vel (p,i)-x.vel (p,j))*((x.pos p).1-(x.pos q).1) = 0 := by linear_combination eqn j ej - eqn i ei
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (fun h => ne (V.role_of_vel_eq hg hp hp h))))
  have h := eqn i ei; rw [ht] at h
  have same := Prod.ext ht (sub_left_inj.mp h)
  by_contra diff; simpa only [same,dist_self,not_le.mpr zero_lt_one] using V.separated hp hq diff

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {w : Ω → Flag → ℝ}
namespace Bank
variable (B : Bank μ gap w) (Q : Source B.drawing)

def first (S : Finset Cell) : Cell := if h : S.Nonempty then h.choose else 0
private theorem first_mem {S : Finset Cell} (h : S.Nonempty) : first S ∈ S := by simpa [first,h] using h.choose_spec

/-- Zero on failure. The reciprocal is signed and is taken from one slot,
not from the norm in the frame at the current root. -/
def seed (n : ℕ) (z : Ω) : ℝ := if (Q.cells n z).Nonempty then (w z (first (Q.cells n z),B.i))⁻¹ else 0

theorem measurable_seed (mw : ∀ i, Measurable fun z => w z i) (n : ℕ) : Measurable (B.seed Q n) := by
  have m : Measurable fun u : Ω × Finset Cell => w u.1 (first u.2,B.i) := measurable_from_prod_countable_left fun s => mw (first s,B.i)
  exact Measurable.ite ((Set.to_countable {s : Finset Cell | s.Nonempty}).measurableSet.preimage (Q.measurable_cells n))
    ((m.comp (measurable_id.prodMk (Q.measurable_cells n))).inv) measurable_const

theorem partners : ∀ᵐ z ∂μ, ∀ n, (Q.cells n z).Nonempty → ∃ J : Finset Flag, Q.θ*n ≤ (J.card : ℝ) ∧
    ∀ k ∈ J, isRep (B.Y z) k ∧ |(B.Y z).off k| ≤ 2*(n:ℝ) ∧ |w z k * B.seed Q n z| ∈ Icc (1/(B.M:ℝ)) B.M := by
  filter_upwards [B.drawing.valid,B.rows,B.named] with z V rows named n active
  let x := B.Y z
  let S := Q.cells n z
  let p := first S
  have hp : p ∈ S := first_mem active
  have site {q : Cell} (hq : q ∈ S) : q ∈ square n ∧ x.live q = true := mem_liveRows.mp (Q.sub_liveRows n z hq)
  let l := repOf x (p,B.i)
  have hl : l ∈ names (table n x) S := mem_names.mpr ⟨p,hp,mem_table.mpr ⟨(site hp).1,B.i,rfl⟩⟩
  let H := hits (table n x) S l
  have occurs {q : Cell} (hq : q ∈ H) : q ∈ S ∧ repOf x (q,B.i) = l := by
    obtain ⟨hs,he⟩ := mem_hits.mp hq
    obtain ⟨_,j,hj⟩ := mem_table.mp he
    have bit : x.same (q,j) (p,B.i) = true := (V.nameLaw.same_iff_repOf_eq (site hs).2 (site hp).2).mpr hj
    have ej : j = B.i := V.role_of_same Q.gap_pos bit
    exact ⟨hs,by simpa only [ej] using hj⟩
  let k (q : Cell) := repOf x (q,B.j)
  have inj : InjOn k H := by
    intro a ha b hb h
    obtain ⟨sa,ea⟩ := occurs ha; obtain ⟨sb,eb⟩ := occurs hb
    exact row_eq V Q.gap_pos (site sa).2 (site sb).2 B.ne (ea.trans eb.symm) h
  refine ⟨H.image k,by rw [card_image_of_injOn inj]; exact Q.degree n z l hl,?_⟩
  intro i hi; obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
  obtain ⟨hs,he⟩ := occurs hq
  obtain ⟨hq',live⟩ := site hs
  have bit : x.same (q,B.j) (k q) = true := V.nameLaw.same_repOf live
  have eq₁ := named (q,B.i) (p,B.i) ((V.nameLaw.same_iff_repOf_eq live (site hp).2).mpr he)
  have eq₂ := named (q,B.j) (k q) bit
  refine ⟨V.nameLaw.isRep_repOf live,?_,?_⟩
  · change |x.off (k q)| ≤ _; rw [← (V.same_data bit).2.2.2]; exact off_bound x hq' _
  · rw [seed,ite_eq_left active]; change |w z (k q) * (w z (p,B.i))⁻¹| ∈ _
    rw [← eq₁,← eq₂,← div_eq_mul_inv]; exact (rows q live).2
end Bank
end

/-! ## A compactly supported test of a whole wire's scalar evaluation -/
def clip (y : ℝ) := min 1 (max 0 y)
private theorem clip_mem (y : ℝ) : clip y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
private theorem clip_one {y : ℝ} (h : 1 ≤ y) : clip y = 1 := min_eq_left (h.trans (le_max_right ..))

/-- Flat on the requested annulus; zero on neighborhoods of both ends of
that annulus in the radial chart. -/
def bump (M : ℕ) (x : Fiber ℝ) : ℝ := min (clip (2*(M+1)*|x.val|-1)) (clip (2*(M+1)*height x-1))

theorem continuous_bump (M : ℕ) : Continuous (bump M) := by unfold bump clip; fun_prop

theorem bump_mem (M : ℕ) (x : Fiber ℝ) : bump M x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (clip_mem _).1 (clip_mem _).1,(min_le_left ..).trans (clip_mem _).2⟩

@[simp] theorem bump_origin (M : ℕ) : bump M (finite (0:ℝ)) = 0 := by simp [bump,clip,height]
@[simp] theorem bump_boundary (M : ℕ) (e : Direction ℝ) : bump M (boundary e) = 0 := by
  simp_all [bump, height_boundary, mul_zero, zero_sub, clip]

theorem bump_one {M : ℕ} {t : ℝ} (h : |t| ∈ Icc (1/(M:ℝ)) M) (hm : 0 < M) : bump M (finite t) = 1 := by
  have hpos : 0 < (M:ℝ) := by exact_mod_cast hm
  have hlo := (div_le_iff₀ hpos).mp h.1
  have hd : 0 < 1 + |t| := by positivity
  have hval : |(finite t).val| = |t| / (1 + |t|) := by simp [abs_mul,abs_of_pos (inv_pos.mpr hd),div_eq_inv_mul]
  rw [bump,hval,height_finite,Real.norm_eq_abs,clip_one,clip_one,min_self]
  · rw [← div_eq_mul_inv,le_sub_iff_add_le,le_div_iff₀ hd]; linarith [h.2]
  · rw [← mul_div_assoc,le_sub_iff_add_le,le_div_iff₀ hd]; nlinarith

def dilate (a : ℝ) (ha : a ≠ 0) : ℝ ≃ₗ[ℝ] ℝ := LinearEquiv.smulOfUnit (Units.mk0 a ha)

/-- Unlike an evaluation compactified in a higher rank fiber this has no
indeterminate directions of escape. No continuity in the base is asserted. -/
def weight (M : ℕ) (a : ℝ) : C(Fiber ℝ, ℝ) := if ha : a = 0 then 0 else
  (⟨bump M,continuous_bump M⟩ : C(Fiber ℝ,ℝ)).comp (transport (dilate a ha))

@[simp] theorem weight_finite (M : ℕ) (a t : ℝ) : weight M a (finite t) = bump M (finite (a*t)) := by
  by_cases ha : a = 0 <;> simp [weight,ha]; rfl

@[simp] theorem weight_boundary (M : ℕ) (a : ℝ) (e : Direction ℝ) : weight M a (boundary e) = 0 := by
  by_cases ha : a = 0 <;> simp [weight,ha]

theorem weight_mem (M : ℕ) (a : ℝ) (x : Fiber ℝ) : weight M a x ∈ Icc (0:ℝ) 1 := by
  rcases finite_or_boundary x with ⟨t,rfl⟩ | ⟨e,rfl⟩
  · rw [weight_finite]; exact bump_mem ..
  · simp

theorem measurable_weight (M : ℕ) (x : Fiber ℝ) : Measurable fun a => weight M a x := by
  rcases finite_or_boundary x with ⟨t,rfl⟩ | ⟨e,rfl⟩
  · simp only [weight_finite]; exact ((continuous_bump M).comp (continuous_finite.comp (continuous_id.mul continuous_const))).measurable
  · simp only [weight_boundary]; exact measurable_const

/-! ## The unit strip observer and the number of observing lattice origins -/
section
def inUnit (x : Code) : Set Flag := {i | isRep x i ∧ x.off i ∈ Ico (0:ℝ) 1}

def unitList (x : Code) : Finset Flag := if h : (inUnit x).Finite then h.toFinset else ∅

theorem mem_unitList {x : Code} (h : (inUnit x).Finite) (i : Flag) : i ∈ unitList x ↔ i ∈ inUnit x := by
  simp [unitList,h]

theorem measurable_unitList : Measurable unitList := by
  have mem (i : Flag) : Measurable fun x => i ∈ inUnit x :=
    (measurable_isRep i).and (measurableSet_Ico.mem.comp (Code.measurable_off i))
  have m : MeasurableSet {x | (inUnit x).Finite} := by
    have e (x : Code) : (inUnit x).Finite ↔ ∃ s : Finset Flag, ∀ i, i ∈ inUnit x ↔ i ∈ s :=
      ⟨fun h => ⟨h.toFinset,fun _ => h.mem_toFinset.symm⟩, fun ⟨s,h⟩ => s.finite_toSet.subset fun a ha => (h a).mp ha⟩
    simp only [e]; exact (Measurable.exists fun s => Measurable.forall fun i => (mem i).iff measurable_const).setOf
  apply measurable_finset_iff.mpr; intro i
  have eqn (x : Code) : i ∈ unitList x ↔ (inUnit x).Finite ∧ i ∈ inUnit x := by
    by_cases h : (inUnit x).Finite <;> simp [unitList,h]
  simp only [eqn]; exact (measurableSet_setOfPred.mp m).and (mem i)

theorem list_card {x : Code} (hf : Core.bin 0 x < ∞) : ((unitList x).card : ℝ) ≤ (Core.bin 0 x).toReal := by
  apply le_trans _ (ENNReal.toReal_mono hf.ne (a := ((unitList x).card : ℝ≥0∞)) ?_)
  · simp
  · rw [Core.bin,unitStrip,wireStrip,wireSum_eq_tsum]
    apply le_trans _ (ENNReal.sum_le_tsum (unitList x))
    calc _ = ∑ _ ∈ unitList x, (1:ℝ≥0∞) := by simp
         _ ≤ _ := by
           apply sum_le_sum; intro i hi
           by_cases h : (inUnit x).Finite
           · obtain ⟨h₁,h₂⟩ := (mem_unitList h i).mp hi
             simpa only [Int.cast_zero,zero_add,ite_eq_left h₁,ite_eq_left h₂] using (le_refl (1:ℝ≥0∞))
           · simp [unitList,h] at hi

variable {Ω : Type*} {X : Ω → Code} {w : Ω → Flag → ℝ}

/-- On a locally infinite bad base point the list is empty. In particular
this is everywhere continuous in the compactified scalar. -/
def observer (M : ℕ) (X : Ω → Code) (w : Ω → Flag → ℝ) (z : Ω) : C(Fiber ℝ,ℝ) :=
  ∑ i ∈ unitList (X z), weight M (w z i)

theorem observer_apply (M : ℕ) (z : Ω) (x : Fiber ℝ) : observer M X w z x = ∑ i ∈ unitList (X z), weight M (w z i) x := by
  simp [observer,ContinuousMap.sum_apply]

theorem observer_mem (M : ℕ) (z : Ω) (x : Fiber ℝ) : observer M X w z x ∈ Icc (0:ℝ) ((unitList (X z)).card:ℝ) := by
  rw [observer_apply]
  refine ⟨sum_nonneg fun i _ => (weight_mem M (w z i) x).1,?_⟩
  simpa using sum_le_sum (s := unitList (X z)) (fun i _ => (weight_mem M (w z i) x).2)

@[simp] theorem observer_origin (M : ℕ) (z : Ω) : observer M X w z (finite 0) = 0 := by simp [observer_apply]
@[simp] theorem observer_boundary (M : ℕ) (z : Ω) (e : Direction ℝ) : observer M X w z (boundary e) = 0 := by simp [observer_apply]

variable [MeasurableSpace Ω]

theorem integrable_observer [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} (D : IsDrawing μ gap X)
    (mw : ∀ i, Measurable fun z => w z i) (M : ℕ) : Integrable (observer M X w) μ := by
  refine Scenery.integrable_test_of_envelope _ ?_ (Core.bin_moment D 0).2 ?_
  · intro x; simp only [observer_apply]
    let f (s : Finset Flag) z := ∑ i ∈ s, weight M (w z i) x
    have h : Measurable (Function.uncurry f) := measurable_from_prod_countable_right fun s =>
      Finset.measurable_fun_sum _ fun i _ => (measurable_weight M x).comp (mw i)
    exact h.comp ((measurable_unitList.comp D.measurable).prodMk measurable_id)
  · filter_upwards [(Core.bin_moment D 0).1] with z hz x
    rw [Real.norm_of_nonneg (observer_mem M z x).1]; exact (observer_mem M z x).2.trans (list_card hz)

theorem ae_unit_finite [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} (D : IsDrawing μ gap X) :
    ∀ᵐ z ∂μ, (inUnit (X z)).Finite := D.locallyFinite.mono fun z h => (h 1).subset fun i ⟨hi,hl,hr⟩ =>
      ⟨hi,by rwa [abs_of_nonneg hl]⟩

/-- Each old wire has a *distinct root for each time* `0,...,n-1`. The
receiving heights are floors, also when an intercept lies on the grid. -/
theorem tubes {n : ℕ} (x : Code) (J : Finset Flag) (bound : ∀ i ∈ J, |x.off i| ≤ 2*(n:ℝ)) :
    n*J.card ≤ ∑ g ∈ rootWindow (3*n), (J.filter (fun i => ⌊x.off i + x.vel i*(g.1:ℝ)⌋ = g.2)).card := by
  let hit (i : Flag) (g : Cell) := ⌊x.off i+x.vel i*(g.1:ℝ)⌋ = g.2
  have one (i : Flag) (hi : i ∈ J) : n ≤ ((rootWindow (3*n)).filter (hit i)).card := by
    let f (t : ℕ) : Cell := (t,⌊x.off i + x.vel i*(t:ℝ)⌋)
    have sz : ((range n).image f).card = n := (card_image_of_injective _ (fun a b e => Nat.cast_injective (congrArg Prod.fst (e : f a = f b)))).trans (card_range n)
    apply sz.ge.trans
    apply Finset.card_le_card; intro g hg; obtain ⟨t,ht,rfl⟩ := mem_image.mp hg
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_⟩,rfl⟩
    · have := mem_range.mp ht; dsimp [f]; constructor <;> omega
    · have ht' : (t:ℝ) ≤ n := by exact_mod_cast (mem_range.mp ht).le
      have ha : |x.off i + x.vel i*(t:ℝ)| ≤ 3*(n:ℝ) := calc
        _ ≤ |x.off i| + |x.vel i*(t:ℝ)| := abs_add_le ..
        _ ≤ 2*(n:ℝ) + 1*(n:ℝ) := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)]; gcongr; exacts [bound i hi,Core.speed_bound x i]
        _ = _ := by ring
      obtain ⟨lo,up⟩ := abs_le.mp ha
      have lo' : -(3*(n:ℤ)) ≤ (f t).2 := Int.le_floor.mpr (by push_cast; exact lo)
      have up' : (f t).2 ≤ 3*(n:ℤ) := by
        apply (Int.cast_le (R := ℝ)).mp; exact (Int.floor_le _).trans (by push_cast; exact up)
      push_cast; omega
  calc n*J.card = ∑ _ ∈ J, n := by simp [mul_comm]
       _ ≤ ∑ i ∈ J, ((rootWindow (3*n)).filter (hit i)).card := sum_le_sum one
       _ = _ := by
         have cnt {α : Type} (S : Finset α) (P : α → Prop) [DecidablePred P] :
             (S.filter P).card = ∑ a ∈ S, if P a then (1:ℕ) else 0 := by simp
         simp only [cnt,hit]; rw [sum_comm]
end

/-! ## Unconditional finite sources over the given base -/
/-- Every bounded wire visits a unit strip at least once per time.
Scores may depend on the new representative, provided that every copy
of a designated old name scores one and all other scores are nonnegative. -/
theorem score_tubes {x : Code} {n : ℕ} (V : NameLaw x) (J : Finset Flag)
    (hf : ∀ g, (inUnit (Code.shift g x)).Finite) {total : Cell → ℝ} (score : Cell → Flag → ℝ)
    (nn : ∀ g i, 0 ≤ score g i)
    (read : ∀ g, total g = ∑ i ∈ unitList (Code.shift g x), score g i)
    (hJ : ∀ i ∈ J, isRep x i ∧ |x.off i| ≤ 2*(n:ℝ) ∧
      ∀ g j, x.same (Code.moveFlag g j) i = true → score g j = 1) :
    (n:ℝ)*J.card ≤ ∑ g ∈ rootWindow (3*n), total g := by
  have visits : (n:ℝ)*J.card ≤ ∑ g ∈ rootWindow (3*n),
      ((J.filter (fun i => ⌊x.off i+x.vel i*(g.1:ℝ)⌋ = g.2)).card : ℝ) := by
    exact_mod_cast tubes (n := n) x J (fun i hi => (hJ i hi).2.1)
  refine visits.trans (sum_le_sum fun g _ => ?_)
  rw [read]
  let H := J.filter fun i => ⌊x.off i+x.vel i*(g.1:ℝ)⌋ = g.2
  let re (i : Flag) := repOf (Code.shift g x) (Code.moveFlag (-g) i)
  let e := V.shiftRepEquiv g
  have pre (i : Rep x) : (e.symm i).val = re i := rfl
  have eqn (i : Rep x) : x.same (Code.moveFlag g (re i)) i = true := by
    simpa only [← pre i, Equiv.apply_symm_apply,e] using V.shiftRepEquiv_same g (e.symm i)
  have ho (i : Rep x) : (Code.shift g x).off (re i) = x.off i+x.vel i*(g.1:ℝ)-g.2 := by
    simpa only [← pre i,e,Equiv.apply_symm_apply] using V.shiftRepEquiv_off g (e.symm i)
  have rep {i : Flag} (h : i ∈ H) : isRep x i := (hJ _ (mem_filter.mp h).1).1
  have inj : InjOn re H := by
    intro i hi j hj he
    have eq : e.symm ⟨i,rep hi⟩ = e.symm ⟨j,rep hj⟩ := Subtype.ext he
    exact congrArg Subtype.val (e.symm.injective eq)
  have sub : H.image re ⊆ unitList (Code.shift g x) := by
    intro i hi; obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    apply (mem_unitList (hf g) _).mpr
    refine ⟨(e.symm ⟨k,rep hk⟩).property,?_⟩
    rw [ho ⟨k,rep hk⟩]; obtain ⟨lo,hi⟩ := Int.floor_eq_iff.mp (mem_filter.mp hk).2
    constructor <;> linarith
  let f := score g
  have one (k : Flag) (hk : k ∈ H) : f (re k) = 1 :=
    (hJ k (mem_filter.mp hk).1).2.2 g _ (eqn ⟨k,rep hk⟩)
  calc (H.card : ℝ) = ∑ k ∈ H, f (re k) := by simp [sum_eq_card_nsmul one]
       _ = ∑ j ∈ H.image re, f j := (sum_image inj).symm
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn g i)

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {r : ℕ}
  {F : ProfileFrame Ω r} {c : Ω → Vec r} {X : Ω → Code} {gap : ℝ}

/-- A different seed may be chosen for each window, not for each origin. -/
def frozenScore (L : LineScale μ F c) (U : Ω → C(Fiber ℝ,ℝ)) (s : Ω → ℝ) (g : Cell) (z : Ω) : ℝ :=
  U (g +ᵥ z) (L.radial.transport g z (finite (s z)))

omit [AddAction Cell Ω] in
/-- A quadratic payment in a window of radius three times the scale
gives a uniform bound for the mean of the translated tests. -/
theorem mean_lower {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hd : 0 ≤ δ)
    {f : Cell → Ω → ℝ} (hi : ∀ g, Integrable (f g) μ)
    {y : Ω → ℝ} (hy : Integrable y μ)
    (point : ∀ᵐ z ∂μ, y z ≤ ∑ g ∈ rootWindow (3*n), f g z)
    (pay : δ*441*(n:ℝ)^2 ≤ ∫ z, y z ∂μ) :
    δ ≤ rootMean (3*n) (fun g => ∫ z, f g z ∂μ) := by
  have h := pay.trans (integral_mono_ae hy (integrable_finsetSum _ fun g _ => hi g) point)
  rw [integral_finsetSum _ (fun g _ => hi g)] at h
  have win := rootWindow_card_le (L := 3*n) (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at win
  exact (le_div_iff₀ (Nat.cast_pos.mpr (rootWindow_nonempty _).card_pos)).mpr
    ((mul_le_mul_of_nonneg_left win hd).trans (by convert h using 1; ring))

/-- A Carathéodory witness vanishing at zero and at both infinities. The
lower bound concerns actual finite-window integrals under the original law. -/
structure SourceWitness (L : LineScale μ F c) where
  test : Ω → C(Fiber ℝ,ℝ)
  integrable : Integrable test μ
  vanish : ∀ z x, unscale x = 0 → test z x = 0
  seed : ℕ → Ω → ℝ
  measurable_seed : ∀ n, Measurable (seed n)
  lower : ℝ
  positive : 0 < lower
  observed : ∀ᶠ n : ℕ in atTop, lower ≤
    rootMean (3*n) (fun g => ∫ z, frozenScore L test (seed n) g z ∂μ)

section
variable [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

theorem exists_sourceWitness (D : IsDrawing μ gap X) (hg : 0 < gap) (phys : F.Physical μ X)
    (hc : Measurable c) (nz : ∀ᵐ z ∂μ, c z ≠ 0) (inj : ∀ᵐ z ∂μ, Injective (F.synth z)) (L : LineScale μ F c) :
    Nonempty (SourceWitness L) := by
  obtain ⟨B⟩ := exists_bank D hg phys hc nz inj L
  obtain ⟨Q⟩ := exists_source B.drawing hg
  let w := reading F c
  let U := observer B.M B.Y w
  let s := B.seed Q
  have mw (i : Flag) : Measurable fun z => w z i := measurable_slot hc F _
  have hi : Integrable U μ := integrable_observer B.drawing mw B.M
  have ms n : Measurable (s n) := B.measurable_seed Q mw n
  let f n g := frozenScore L U (s n) g
  have hI n : ∀ g, Integrable (f n g) μ := (Keep.marked_average
    (fun g => (L.radial.measurable_shift g).comp (measurable_id.prodMk (continuous_finite.measurable.comp (ms n))))
    (fun g => D.erg.preserving g) hi).1
  have finiteAt (g : Cell) := (D.erg.preserving g).quasiMeasurePreserving.ae (ae_unit_finite B.drawing)
  have point : ∀ᵐ z ∂μ, ∀ n, (Q.θ/4)*((Q.cells n z).card:ℝ) ≤ ∑ g ∈ rootWindow (3*n), f n g z := by
    filter_upwards [B.partners Q,B.drawing.valid,B.named,ae_all_iff.mpr B.drawing.equivariant,
      ae_all_iff.mpr finiteAt,L.read_shift (L.slopes D phys hc)] with z partners v named hx hf carry n
    by_cases hon : (Q.cells n z).Nonempty
    · obtain ⟨J,degree,good⟩ := partners n hon
      have lower : (n:ℝ)*J.card ≤ ∑ g ∈ rootWindow (3*n), f n g z := by
        let f' (g : Cell) (i : Flag) := weight B.M (w (g +ᵥ z) i) (finite (L.mult g z * s n z))
        refine score_tubes (n := n) v.nameLaw J (fun g => hx g ▸ hf g)
          (total := fun g => f n g z) f' (fun _ _ => (weight_mem ..).1) ?_ ?_
        · intro g; unfold f frozenScore U; rw [observer_apply,L.radial_finite,hx]
        intro i hi; refine ⟨(good i hi).1,(good i hi).2.1,fun g j bit => ?_⟩
        have eq : w (g +ᵥ z) j * (L.mult g z * s n z) = w z i * s n z := by
          unfold w; rw [← named _ _ bit,← carry g j]; ring
        exact (weight_finite ..).trans (eq ▸ bump_one (good i hi).2.2 B.pos)
      have pack : ((Q.cells n z).card : ℝ) ≤ (2*(n:ℝ))^2 := by
        have h := Finset.card_le_card ((Q.sub_liveRows n z).trans (filter_subset ..)); rw [card_square] at h; exact_mod_cast h
      nlinarith only [lower,mul_le_mul_of_nonneg_left degree n.cast_nonneg,mul_le_mul_of_nonneg_left pack Q.θ_pos.le]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hon,Finset.card_empty,Nat.cast_zero,mul_zero]
      exact sum_nonneg fun g _ => (observer_mem ..).1
  let A := ∫ z, liveAtZero (B.Y z) ∂μ
  have pos : 0 < A := B.drawing.active
  have hθ := Q.θ_pos
  refine ⟨⟨U,hi,?_,s,ms,Q.θ*A/882,by positivity,?_⟩⟩
  · intro z x hx; rcases finite_or_boundary x with ⟨t,rfl⟩ | ⟨e,rfl⟩
    · rw [unscale_finite] at hx; rw [hx]; exact observer_origin ..
    · exact observer_boundary ..
  · filter_upwards [Q.expected,eventually_ge_atTop 1] with n hn hn₁
    have hc' := integrable_card (μ := μ) (Q.measurable_cells n) (fun z =>
      Finset.card_le_card ((Q.sub_liveRows n z).trans (filter_subset ..)))
    apply mean_lower hn₁ (by positivity : 0 ≤ Q.θ*A/882) (hI n) (hc'.const_mul (Q.θ/4)) (point.mono fun z hz => hz n)
    rw [integral_const_mul]
    change (2*A)*(n:ℝ)^2 ≤ _ at hn
    convert mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ Q.θ/4) using 1; ring
end

/-! ## The finite nonzero stratum of the radial skew product -/
section
variable (L : LineScale μ F c)

@[simp] theorem unscale_end (e : Direction ℝ) : unscale (boundary e) = 0 := by simp [unscale]

theorem measurable_scalar : Measurable (unscale (V := ℝ)) := continuous_height.measurable.inv.smul measurable_subtype_coe

@[simp] theorem LineScale.unscale_transport (g : Cell) (z : Ω) (x : Fiber ℝ) :
    unscale (L.radial.transport g z x) = L.mult g z * unscale x := by
  rcases finite_or_boundary x with ⟨t,rfl⟩ | ⟨e,rfl⟩
  · simp
  · change unscale (transport (L.equiv g z) (boundary e)) = _; simp

structure FiniteLaw (L : LineScale μ F c) (ν : Measure (Ω × Fiber ℝ)) : Prop where
  base : MeasurePreserving Prod.fst ν μ
  erg : PairErgodic (L.radial.shift (1,0)) (L.radial.shift (0,1)) ν
  nonzero : ∀ᵐ u ∂ν, unscale u.2 ≠ 0
end

/-! ## A stationary finite vector law over exactly the original ergodic base -/
section
variable {L : LineScale μ F c}

namespace SourceWitness
variable (W : SourceWitness L)

def sample (n : ℕ) (g : Cell) (z : Ω) := L.radial.shift g (z,finite (W.seed n z))

def windowLaw (n : ℕ) : Measure (Ω × Fiber ℝ) := finsetLawAverage (rootWindow (3*n)) (fun g => μ.map (W.sample n g))

variable [MeasurableConstVAdd Cell Ω]

theorem measurable_sample (n : ℕ) (g : Cell) : Measurable (W.sample n g) :=
  (L.radial.measurable_shift g).comp (measurable_id.prodMk (continuous_finite.measurable.comp (W.measurable_seed n)))

theorem window_integral (erg : ErgodicLaw μ) (n : ℕ) : stableIntegral (W.windowLaw n) W.test =
    rootMean (3*n) (fun g => ∫ z, frozenScore L W.test (W.seed n) g z ∂μ) :=
  (Keep.marked_average (W.measurable_sample n) (fun g => erg.preserving g) W.integrable).2 _

variable [StandardBorelSpace Ω] [IsProbabilityMeasure μ]

/-- The stable law is a limit of translates of actual finite seeds, before
conditioning on any base or mark event. -/
theorem exists_charged_limit (erg : ErgodicLaw μ) : ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q : ProbabilityMeasure (Ω × Fiber ℝ),
    StableLimit μ (fun n => W.windowLaw (s n)) atTop (q : Measure (Ω × Fiber ℝ)) ∧
    (∀ g : Cell, MeasurePreserving (L.radial.shift g) (q : Measure (Ω × Fiber ℝ)) q) ∧
    (q : Measure (Ω × Fiber ℝ)) {u | unscale u.2 ≠ 0} ≠ 0 := by
  have hr : Tendsto (fun n : ℕ => 3*n) atTop atTop := tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 3*n) tendsto_id
  obtain ⟨s,hs,q,lim,inv⟩ := Keep.exists_seed_limit erg.toPairInvariant L.radial hr
    (fun n z => finite (W.seed n z)) (fun n => continuous_finite.measurable.comp (W.measurable_seed n))
  change StableLimit μ (fun n => W.windowLaw (s n)) atTop (q : Measure (Ω × Fiber ℝ)) at lim
  refine ⟨s,hs,q,lim,inv,fun h => ?_⟩
  have lower := ge_of_tendsto (lim.tendsto_integral W.test W.integrable) (b := W.lower) (by
    simp_rw [W.window_integral erg]; exact hs.tendsto_atTop.eventually W.observed)
  have eq : stableIntegral (q : Measure (Ω × Fiber ℝ)) W.test = 0 := integral_eq_zero_of_ae
    ((measure_eq_zero_iff_ae_notMem.mp h).mono fun u hu => W.vanish u.1 u.2 (not_not.mp hu))
  exact W.positive.not_ge (eq ▸ lower)

include W in
/-- Select a finite component directly from the stationary limit. -/
theorem exists_finiteLaw (erg : ErgodicLaw μ) : ∃ ν : ProbabilityMeasure (Ω × Fiber ℝ), FiniteLaw L ν := by
  obtain ⟨_,_,q,lim,inv,charge⟩ := W.exists_charged_limit erg
  let B : Set (Ω × Fiber ℝ) := {u | unscale u.2 ≠ 0}
  have mB : MeasurableSet B := (measurableSet_eq_fun (measurable_scalar.comp measurable_snd) measurable_const).compl
  have π : MeasurePreserving Prod.fst (q : Measure (Ω × Fiber ℝ)) μ := ⟨measurable_fst,lim.fst_limit⟩
  have binv g : L.radial.shift g ⁻¹' B =ᵐ[(q : Measure (Ω × Fiber ℝ))] B := .of_forall fun u => by
    apply propext; change unscale (L.radial.transport g u.1 u.2) ≠ 0 ↔ unscale u.2 ≠ 0
    simp [L.nz]
  let H := PairInvariant.mk (inv (1,0)) (inv (0,1))
  obtain ⟨l,he,hπ,hn⟩ := H.charged_component erg π .rfl .rfl mB charge (binv _) (binv _)
  exact ⟨⟨H.componentKernel l,inferInstance⟩,hπ,he,hn⟩
end SourceWitness
end

/-! ## Readback on the real-line extension -/

/-- Exact coefficient vector in the supplied frame (zero padding on the
exceptional boundary, which has zero mass in the selected law). -/
def vector (c : Ω → Vec r) (u : Ω × Fiber ℝ) : Vec r := unscale u.2 • c u.1

omit [AddAction Cell Ω] in
theorem measurable_vector {c : Ω → Vec r} (hc : Measurable c) : Measurable (vector c) :=
  (measurable_scalar.comp measurable_snd).smul (hc.comp measurable_fst)

variable {L : LineScale μ F c} {ν : Measure (Ω × Fiber ℝ)}

abbrev profile (F : ProfileFrame Ω r) (c : Ω → Vec r) (u : Ω × Fiber ℝ) := F.synth u.1 (vector c u)

abbrev value (F : ProfileFrame Ω r) (c : Ω → Vec r) (u : Ω × Fiber ℝ) (i : Flag) := profile F c u (i,0)

/-- All conclusions concern the original drawing factor. In particular,
the ratio mask used in the calibration is not an output thinning. -/
structure Normalized (X : Ω → Code) (gap : ℝ) (L : LineScale μ F c) (ν : Measure (Ω × Fiber ℝ)) : Prop
    extends FiniteLaw L ν where
  drawing : let _ := L.action; IsDrawing ν gap (X ∘ Prod.fst)
  measurable_vector : Measurable (vector c)
  measurable_value : ∀ i, Measurable fun u => value F c u i
  profile_nonzero : ∀ᵐ u ∂ν, profile F c u ≠ 0
  transport : ∀ᵐ u ∂ν, ∀ g : Cell, vector c (L.radial.shift g u) = F.T g u.1 (vector c u)
  parallel : ∀ᵐ u ∂ν, ∀ i : Flag, profile F c u (i,1) = 0
  named : ∀ᵐ u ∂ν, ∀ i j, (X u.1).same i j = true → value F c u i = value F c u j
  compatible : ∀ᵐ u ∂ν, ∀ p, (X u.1).live p = true → ∃ B A : ℝ, ∀ k : Role, value F c u (p,k) = B+A*(X u.1).vel (p,k)

theorem FiniteLaw.normalized [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] (h : FiniteLaw L ν)
    (D : IsDrawing μ gap X) (phys : F.Physical μ X) (hc : Measurable c) (nz : ∀ᵐ z ∂μ, c z ≠ 0)
    (inj : ∀ᵐ z ∂μ, Injective (F.synth z)) : Normalized X gap L ν := by
  let _ := L.action
  have π := h.base.quasiMeasurePreserving
  have sl : ∀ᵐ u ∂ν, ∀ i : Flag, profile F c u (i,1) = 0 := by
    filter_upwards [π.ae (L.slopes D phys hc)] with u hu i
    simp only [profile,vector,map_smul,Pi.smul_apply,smul_eq_mul,hu,mul_zero]
  refine ⟨h,D.comap h.base h.erg (fun _ => .of_forall fun _ => rfl),measurable_vector hc,?_,?_,?_,sl,?_,?_⟩
  · intro i
    simp only [value,profile,vector,map_smul,Pi.smul_apply,smul_eq_mul]
    exact (measurable_scalar.comp measurable_snd).mul ((measurable_slot hc F _).comp measurable_fst)
  · filter_upwards [h.nonzero,π.ae nz,π.ae inj] with u ht hc hi
    exact fun e => smul_ne_zero ht hc (hi (e.trans (map_zero _).symm))
  · filter_upwards [π.ae L.carries] with u hu g
    change unscale (L.radial.transport g u.1 u.2) • c (g +ᵥ u.1) = F.T g u.1 (unscale u.2 • c u.1)
    rw [L.unscale_transport,map_smul,hu,smul_smul,mul_comm]
  · filter_upwards [π.ae phys.named] with u hu i j e using hu _ i j e 0
  · filter_upwards [sl,π.ae phys.compatible] with u hs hu p hl
    obtain ⟨B,A,hh⟩ := hu (vector c u) p hl
    change ∀ i : Flag, F.synth u.1 (vector c u) (i,1) = 0 at hs
    exact ⟨B,A,fun k => by simpa only [hs,mul_zero,add_zero] using hh k⟩

/-- Read old static marks over a strict factor map. This can be iterated, for
example along the direction and scalar projections. -/
def pullMarks {Λ : Type*} [MeasurableSpace Λ] [AddAction Cell Λ] {η : Measure Λ} {π : Λ → Ω}
    {A : Role → Type*} [∀ k, MeasurableSpace (A k)] (M : StaticMarks μ X A)
    (hπ : MeasurePreserving π η μ) (comm : ∀ (g : Cell) u, π (g +ᵥ u) = g +ᵥ π u) : StaticMarks η (X ∘ π) A where
  mark u := M.mark (π u)
  measurable_mark p k := (M.measurable_mark p k).comp hπ.measurable
  named := hπ.quasiMeasurePreserving.ae M.named
  covariant g := (hπ.quasiMeasurePreserving.ae (M.covariant g)).mono fun u h p k hl => by rw [comm]; exact h p k hl
  speed := M.speed
  measurable_speed := M.measurable_speed
  speed_bound := M.speed_bound
  speed_eq := hπ.quasiMeasurePreserving.ae M.speed_eq
  transverse := M.transverse

namespace Normalized
variable (N : Normalized X gap L ν)

include N in
theorem profile_transport : ∀ᵐ u ∂ν, ∀ g : Cell, profile F c (L.radial.shift g u) = lab g (profile F c u) := by
  filter_upwards [N.transport] with u hu g
  change F.synth (g +ᵥ u.1) _ = _; rw [hu,F.shift]

include N in
theorem value_transport : ∀ᵐ u ∂ν, ∀ g i, value F c (L.radial.shift g u) i = value F c u (Code.moveFlag g i) := by
  filter_upwards [N.profile_transport,N.parallel] with u he hs g i
  simpa only [lab_apply,labMap_k,hs,mul_zero,add_zero] using congrFun (he g) (i,0)

include N in
/-- Works even for an arbitrary base-dependent subspace: no new null-set or
measurability test in a space of submodules is needed. -/
theorem outside (G : Ω → Submodule ℝ Profile) (out : ∀ᵐ z ∂μ, F.synth z (c z) ∉ G z) :
    ∀ᵐ u ∂ν, profile F c u ∉ G u.1 := by
  filter_upwards [N.base.quasiMeasurePreserving.ae out,N.nonzero] with u ho ht
  simpa only [profile,vector,map_smul,(G u.1).smul_mem_iff ht] using ho

/-- Add the scalar to the original (possibly random) marks, on the same
extension. Neither the speed projection nor its transverse ports change. -/
def appendMarks {A : Role → Type*} [∀ k, MeasurableSpace (A k)] (M : StaticMarks μ X A) :
    let _ := L.action; StaticMarks ν (X ∘ Prod.fst) (fun k => A k × ℝ) := by
  let _ := L.action
  let old := pullMarks M N.base (fun _ _ => rfl)
  exact old.withPayload (fun u p k => value F c u (p,k)) (fun p k => N.measurable_value (p,k))
    (N.named.mono fun _ h p q k => h (p,k) (q,k)) (fun g => N.value_transport.mono fun _ h p k _ => h g (p,k))
end Normalized
end E101.Model.Normalize

/-! ## Calibration of a stationary profile line -/
namespace E101.Model
open Process E101.Bundle Stationary MeasureTheory Radial Normalize Function
section
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} {r : ℕ}

/-- On a standard Borel ergodic extension over `μ`, a finite **vector** on the
specified profile line with exactly transported coefficients and named static
wire values. A normalized direction suffices; in fact its norm need not be
one. There is no boundedness, moment, sign or Borel-multiplier hypothesis.
The first projection intertwines the skew shifts everywhere. -/
theorem exists_normalized (D : IsDrawing μ gap X) (hg : 0 < gap) (F : ProfileFrame Ω r) (phys : F.Physical μ X)
    (inj : ∀ᵐ z ∂μ, Injective (F.synth z)) (c : Ω → Vec r) (hc : Measurable c) (nz : ∀ᵐ z ∂μ, c z ≠ 0)
    (line : ∀ g : Cell, ∀ᵐ z ∂μ, ∃ a : ℝ, a ≠ 0 ∧ F.T g z (c z) = a • c (g +ᵥ z)) :
    ∃ L : LineScale μ F c, ∃ ν : ProbabilityMeasure (Ω × Fiber ℝ), Normalized X gap L ν := by
  obtain ⟨L⟩ := exists_lineScale D.erg hc nz line
  obtain ⟨W⟩ := exists_sourceWitness D hg phys hc nz inj L
  obtain ⟨ν,law⟩ := W.exists_finiteLaw D.erg
  exact ⟨L,ν,law.normalized D phys hc nz inj⟩
end

/-! ## Handoff from the outside-direction extension -/
open NormedSpace
variable {Ω Λ : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableSpace Λ] [AddAction Cell Λ] {r : ℕ}

/-- Read the old basis, synthesis and rebase on an extension. No basis is
reconstructed from the extension's random marks. -/
def Normalize.pullFrame (F : ProfileFrame Ω r) (π : Λ → Ω) (hπ : Measurable π)
    (comm : ∀ (g : Cell) z, π (g +ᵥ z) = g +ᵥ π z) : ProfileFrame Λ r where
  synth z := F.synth (π z)
  measurable_eval i j := (F.measurable_eval i j).comp hπ
  T g z := F.T g (π z)
  measurable_T g v j := (F.measurable_T g v j).comp hπ
  zero z := F.zero (π z)
  add g h z v := by rw [comm]; exact F.add g h (π z) v
  shift g z v := by rw [comm]; exact F.shift g (π z) v

variable [MeasurableConstVAdd Cell Ω]

def directionFrame (F : ProfileFrame Ω r) : let _ := directionAction F; ProfileFrame (Ω × Directions r) r :=
  let _ := directionAction F; pullFrame F Prod.fst measurable_fst (fun _ _ => rfl)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] {b : ℕ} {D : IsDrawing μ gap X}
  {M : StaticMarks μ X A} {φ : ∀ k, A k → Coeff b} {S : GaugeSetup D M φ} {F : ProfileFrame Ω r}

/-- An actual finite synthesized profile outside the same subgauge, without
requiring a measurable scalar trivialization from the caller. `Normalized`
also provides exact wire and vector transport on the new lattice action. -/
theorem OutsideDirection.exists_normalized [StandardBorelSpace Ω] {η : Measure (Ω × Directions r)}
    [IsProbabilityMeasure η] (H : OutsideDirection S F η) (hg : 0 < gap) (phys : F.Physical μ X)
    (inj : ∀ᵐ z ∂μ, Injective (F.synth z)) : let _ := directionAction F
    let c := fun u : Ω × Directions r => u.2.val
    ∃ L : LineScale η (directionFrame F) c, ∃ ν : ProbabilityMeasure ((Ω × Directions r) × Fiber ℝ),
      Normalized (X ∘ Prod.fst) gap L ν ∧ MeasurePreserving (fun u => u.1.1) (ν : Measure ((Ω × Directions r) × Fiber ℝ)) μ ∧
      ∀ᵐ u ∂(ν : Measure ((Ω × Directions r) × Fiber ℝ)), F.synth u.1.1 (vector c u) ∉ S.gens.space u.1.1 := by
  let _ := directionAction F
  let _ := F.directionCocycle.measurable_action
  let c (u : Ω × Directions r) := u.2.val
  have π := H.base.quasiMeasurePreserving
  have physical : (directionFrame F).Physical η (X ∘ Prod.fst) := ⟨π.ae phys.named,π.ae phys.compatible,π.ae phys.padded⟩
  have line (g : Cell) : ∀ᵐ u ∂η, ∃ a : ℝ, a ≠ 0 ∧ (directionFrame F).T g u (c u) = a • c (g +ᵥ u) := by
    apply ae_of_all; intro u
    let v := F.T g u.1 u.2.val
    exact ⟨‖v‖,norm_ne_zero_iff.mpr ((F.T g u.1).map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere u.2)),(norm_smul_normalize v).symm⟩
  obtain ⟨L,ν,h⟩ := Model.exists_normalized H.drawing hg (directionFrame F) physical (π.ae inj) c
    (measurable_subtype_coe.comp measurable_snd) (.of_forall fun u => ne_zero_of_mem_unit_sphere u.2) line
  exact ⟨L,ν,h,H.base.comp h.base,h.outside (fun u => S.gens.space u.1) H.outside⟩
end E101.Model
