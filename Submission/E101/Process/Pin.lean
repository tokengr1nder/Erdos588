/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Linear.Bundle

@[expose] public noncomputable section

/-! # A stationary whole wire cannot carry a private finite origin

One pin uses only one cell. Conversely several different wires may put their
pins in the very same cell. Count nonempty cells; no second moments or lower
separation of the pins are then needed.
-/
namespace E101.Process.Pin
open Finset MeasureTheory Filter Set E101.Bundle
open scoped Classical ENNReal
abbrev Address := Flag → Option Cell

/-- There is no observation on an unused flag. -/
def Hit (x : Code) (a : Address) (p : Cell) : Prop := ∃ i, x.live i.1 = true ∧ a i = some p

def score (x : Code) (a : Address) (p : Cell) : ℝ := if Hit x a p then 1 else 0

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Code} {a : Ω → Address}

theorem measurable_hit (mX : Measurable X) (ma : ∀ i p, MeasurableSet {z | a z i = some p}) (p : Cell) :
    MeasurableSet {z | Hit (X z) (a z) p} := by
  have h : {z | Hit (X z) (a z) p} = ⋃ i : Flag, {z | (X z).live i.1 = true} ∩ {z | a z i = some p} := by
    ext; simp [Hit]
  rw [h]; apply MeasurableSet.iUnion; intro i
  exact (measurableSet_eq_fun ((Code.continuous_live i.1).measurable.comp mX) measurable_const).inter
    (ma i p)

theorem integrable_score {μ : Measure Ω} [IsFiniteMeasure μ] (mX : Measurable X)
    (ma : ∀ i p, MeasurableSet {z | a z i = some p}) (p : Cell) : Integrable (fun z => score (X z) (a z) p) μ := by
  have h : (fun z => score (X z) (a z) p) = {z | Hit (X z) (a z) p}.indicator (fun _ : Ω => (1:ℝ)) := by
    ext; rfl
  rw [h]; exact (integrable_const 1).indicator (measurable_hit mX ma p)

theorem count_le {x : Code} (h : NameLaw x) {n : ℕ} {u : Address}
    (name : ∀ i j, x.same i j = true → u i = u j)
    (loc : ∀ i : Rep x, ∀ p ∈ Core.square n, u i = some p → ∃ t : ℝ, |t| ≤ n ∧ |x.off i+x.vel i*t| ≤ n) :
    (((Core.square n).filter (Hit x u)).card : ℝ≥0∞) ≤ Core.crossingCount n x := by
  let W (p : Cell) (i : Flag) : ℝ≥0∞ := if u i = some p then 1 else 0
  have one (p : Cell) (hp : Hit x u p) : 1 ≤ wireSum x (W p) := by
    obtain ⟨i,hi,hp⟩ := hp
    let j : Rep x := ⟨repOf x i,h.isRep_repOf hi⟩
    have e : u j = some p := (name i j (h.same_repOf hi)).symm.trans hp
    calc 1 = W p j := (ite_eq_left e).symm
         _ ≤ _ := ENNReal.le_tsum (f := fun y : Rep x => W p y) j
  rw [← Finset.sum_boole]
  refine (Finset.sum_le_sum (fun p (_ : p ∈ Core.square n) => show (if Hit x u p then (1:ℝ≥0∞) else 0) ≤ wireSum x (W p) by
    split_ifs with hp; exacts [one p hp, bot_le])).trans ?_
  rw [← wireSum_finsetSum,Core.crossingCount_eq]
  apply wireSum_mono; intro i
  cases e : u i with
  | none => simp [W,e]
  | some q =>
    simp only [W,e,Option.some.injEq,Finset.sum_ite_eq]
    split_ifs with hq ht ht
    · exact le_rfl
    · exact False.elim (ht (loc i q hq e))
    all_goals exact bot_le

variable [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ}

/-- `addr` is transported only on live flags; there is no demand on padding.
The growth assumption `loc` is checked on *the pinned wire*, not on the flag's
witness site, which can be arbitrarily far from the pin. -/
theorem no_address (D : IsDrawing μ gap X) (ma : ∀ i p, MeasurableSet {z | a z i = some p})
    (name : ∀ᵐ z ∂μ, ∀ i j, (X z).same i j = true → a z i = a z j)
    (cov : ∀ g : Cell, ∀ᵐ z ∂μ, ∀ i : Flag, (X (g +ᵥ z)).live i.1 = true → ∀ p : Cell,
      (a (g +ᵥ z) i = some p ↔ a z (Code.moveFlag g i) = some (g+p)))
    (loc : ∀ᵐ z ∂μ, ∀ (n : ℕ) (i : Rep (X z)), ∀ p ∈ Core.square n, a z i = some p →
      ∃ t : ℝ, |t| ≤ n ∧ |(X z).off i + (X z).vel i*t| ≤ n) :
    ∀ᵐ z ∂μ, ∀ i : Flag, (X z).live i.1 = true → a z i = none := by
  let scoreAt (p : Cell) (z : Ω) := score (X z) (a z) p
  have shiftH (g : Cell) : ∀ᵐ z ∂μ, Hit (X (g +ᵥ z)) (a (g +ᵥ z)) 0 ↔ Hit (X z) (a z) g := by
    filter_upwards [D.equivariant g, cov g] with z he hc
    have live (i : Flag) : (X (g +ᵥ z)).live i.1 = (X z).live (Code.moveFlag g i).1 := by rw [he]; rfl
    constructor
    · rintro ⟨i,hi,hpin⟩; exact ⟨_,(live i).symm.trans hi,by simpa only [add_zero] using (hc i hi 0).1 hpin⟩
    · rintro ⟨j,hj,hpin⟩
      let i := Code.moveFlag (-g) j
      have e : Code.moveFlag g i = j := by simp [i,← Code.moveFlag_add]
      have hi : (X (g +ᵥ z)).live i.1 = true := by rwa [live,e]
      exact ⟨i,hi,(hc i hi 0).2 (by simpa only [e,add_zero] using hpin)⟩
  let I := ∫ z, scoreAt 0 z ∂μ
  have hi (p) : Integrable (scoreAt p) μ := integrable_score D.measurable ma p
  have constI (p : Cell) : (∫ z, scoreAt p z ∂μ) = I := by
    dsimp only [I]
    rw [← (D.erg.preserving p).integral_comp (MeasurableEquiv.vadd p).measurableEmbedding (scoreAt 0)]
    exact integral_congr_ae ((shiftH p).mono fun z h => by simp only [scoreAt,score,h])
  obtain ⟨K,_,hb⟩ := Core.exists_crossing_budget D
  have bound (n : ℕ) (hn : 1 ≤ n) : (2*(n:ℝ))^2 * I ≤ K*n := by
    have hs : (∫ z, ∑ p ∈ Core.square n, scoreAt p z ∂μ) ≤ ∫ z, (Core.crossingCount n (X z)).toReal ∂μ := by
      apply integral_mono_ae (integrable_finsetSum _ (fun p _ => hi p)) (Core.integrable_crossingCount D n)
      filter_upwards [D.valid,name,loc,Core.crossingCount_finite D n] with z hz he hl hf
      simpa only [scoreAt,score,sum_boole,ENNReal.toReal_natCast] using
        ENNReal.toReal_mono hf.ne (count_le hz.nameLaw (he · ·) (hl n))
    rw [integral_finsetSum _ (fun p _ => hi p)] at hs
    simp only [constI,sum_const,Core.card_square,nsmul_eq_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at hs
    exact hs.trans (hb n hn)
  have I0 : I = 0 := by
    apply le_antisymm _ (integral_nonneg (fun z => by simp only [scoreAt,score]; split <;> norm_num))
    by_contra! hp
    obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (K/I))
    have hn' : (1 : ℝ) < n := (le_max_left ..).trans_lt hn
    have h₁ := (div_lt_iff₀ hp).mp ((le_max_right ..).trans_lt hn)
    have h₂ := bound n (by exact_mod_cast hn'.le)
    nlinarith [mul_lt_mul_of_pos_right h₁ (lt_trans zero_lt_one hn'), mul_nonneg (sq_nonneg (n:ℝ)) hp.le]
  have noneAt (p : Cell) : ∀ᵐ z ∂μ, ¬ Hit (X z) (a z) p := by
    have e := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall
      (fun z => show 0 ≤ scoreAt p z by simp only [scoreAt,score]; split <;> norm_num)) (hi p)).1 ((constI p).trans I0)
    filter_upwards [e] with z hz hh
    simp only [scoreAt,score,hh,ite_true,Pi.zero_apply,one_ne_zero] at hz
  filter_upwards [ae_all_iff.mpr noneAt] with z hz i hi
  cases e : a z i with
  | none => rfl
  | some p => exact (hz p ⟨i,hi,e⟩).elim

/-! # An invariant profile line consists of parallel readings

No joint first moment of the profile values is required. A representative
of a moving vector line can be rescaled, even by a negative scalar, on each
origin change. A nonconstant affine reading would mark its own zero.
-/

/-- Address of the unique zero, if any; a constant zero profile has no pin. -/
def zeroAddr (x : Code) (w : Profile) (i : Flag) : Option Cell :=
  if w (i,1) = 0 then none else
    let t := -w (i,0) / w (i,1)
    some (⌊t⌋,⌊x.off i + x.vel i*t⌋)

@[simp] theorem zeroAddr_eq_none (x : Code) (w : Profile) (i : Flag) :
    zeroAddr x w i = none ↔ w (i,1) = 0 := by simp [zeroAddr]

theorem zeroAddr_named {x : Code} (hx : NameLaw x) {w : Profile}
    (hw : ∀ i j, x.same i j = true → ∀ c, w (i,c) = w (j,c)) {i j : Flag} (e : x.same i j = true) :
    zeroAddr x w i = zeroAddr x w j := by
  simp only [zeroAddr,hw i j e,(hx.same_data e).2.2.1,(hx.same_data e).2.2.2]

theorem zeroAddr_loc {x : Code} {w : Profile} {i : Flag} {p : Cell} {n : ℕ}
    (hp : p ∈ Core.square n) (ha : zeroAddr x w i = some p) :
    ∃ t : ℝ, |t| ≤ n ∧ |x.off i+x.vel i*t| ≤ n := by
  rw [zeroAddr] at ha
  split_ifs at ha with h
  obtain rfl := Option.some.inj ha
  have axis {z : ℝ} (h : ⌊z⌋ ∈ Core.axis n) : |z| ≤ n := by
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp h
    have lo : -(n:ℝ) ≤ (⌊z⌋:ℝ) := by exact_mod_cast hl
    have hi : (⌊z⌋:ℝ) + 1 ≤ n := by exact_mod_cast (show ⌊z⌋ + 1 ≤ (n:ℤ) by omega)
    exact abs_le.mpr ⟨lo.trans (Int.floor_le _),(Int.lt_floor_add_one _).le.trans hi⟩
  exact ⟨_,axis (Finset.mem_product.mp hp).1,axis (Finset.mem_product.mp hp).2⟩

theorem zeroAddr_shift_iff (x : Code) (w : Profile) (g : Cell) {u : ℝ} (hu : u ≠ 0) (i : Flag) (p : Cell) :
    zeroAddr (Code.shift g x) (u • lab g w) i = some p ↔ zeroAddr x w (Code.moveFlag g i) = some (g+p) := by
  let j := Code.moveFlag g i
  let t := -w (j,0)/w (j,1)
  let y := x.off j+x.vel j*t
  by_cases ha : w (j,1) = 0
  · simp [zeroAddr,← show j = Code.moveFlag g i from rfl,ha]
  have e : -(u*(w (j,0)+(g.1:ℝ)*w (j,1)))/(u*w (j,1)) = t-g.1 := by dsimp [t]; field_simp; ring
  have e' : x.off j+x.vel j*(g.1:ℝ)-g.2+x.vel j*(t-g.1) = y-g.2 := by dsimp [y]; ring
  simp only [zeroAddr,Pi.smul_apply,smul_eq_mul,lab_apply,labMap_a,labMap_k,
    ← show j = Code.moveFlag g i from rfl,mul_ne_zero hu ha,ha,ite_false,e,Code.shift_off,Code.shift_vel]
  change some (⌊t-(g.1:ℝ)⌋,⌊x.off j+x.vel j*(g.1:ℝ)-g.2+x.vel j*(t-g.1)⌋) = some p ↔ some (⌊t⌋,⌊y⌋) = some (g+p)
  simp only [e',Int.floor_sub_intCast,Option.some.injEq,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
  omega

/-- Simultaneously every live flag has zero time slope, for *any*
representative (only its line need be invariant). -/
theorem parallel_of_stationary_ray {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
    {X : Ω → Code} {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} (D : IsDrawing μ gap X)
    {w : Ω → Profile} (mw : ∀ s, Measurable fun z => w z s)
    (names : ∀ᵐ z ∂μ, ∀ i j, (X z).same i j = true → ∀ c, w z (i,c) = w z (j,c))
    (cov : ∀ g : Cell, ∀ᵐ z ∂μ, ∃ u : ℝ, u ≠ 0 ∧ w (g +ᵥ z) = u • lab g (w z)) :
    ∀ᵐ z ∂μ, ∀ i : Flag, (X z).live i.1 = true → w z (i,1) = 0 := by
  apply (no_address (a := fun z => zeroAddr (X z) (w z)) D ?_ ?_ ?_ ?_).mono
  · intro z h i hi
    exact (zeroAddr_eq_none ..).1 (h i hi)
  · intro i p
    have e (z : Ω) : (zeroAddr (X z) (w z) i = some p) ↔ w z (i,1) ≠ 0 ∧
        (⌊-w z (i,0)/w z (i,1)⌋ = p.1 ∧ ⌊(X z).off i + (X z).vel i * (-w z (i,0)/w z (i,1))⌋ = p.2) := by
      by_cases a : w z (i,1) = 0 <;> simp [zeroAddr,a,Prod.ext_iff]
    simp only [e,Set.ofPred_and]
    apply MeasurableSet.inter (measurableSet_eq_fun (mw _) measurable_const).compl
    have mt := (mw (i,0)).neg.div (mw (i,1))
    exact (measurableSet_eq_fun mt.floor measurable_const).inter (measurableSet_eq_fun
      (((Code.measurable_off i).comp D.measurable).add (((Code.measurable_vel i).comp D.measurable).mul mt)).floor measurable_const)
  · exact (D.valid.and names).mono fun _ ⟨v,h⟩ _ _ e => zeroAddr_named v.nameLaw h e
  · intro g
    filter_upwards [D.equivariant g,cov g] with z he ⟨u,hu,e⟩ i _ p
    rw [he,e]; exact zeroAddr_shift_iff _ _ _ hu i p
  · exact .of_forall fun _ _ _ _ hp h => zeroAddr_loc hp h

end E101.Process.Pin
