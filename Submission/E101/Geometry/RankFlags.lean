/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Geometry.Basic
public import Submission.E101.Extract.RankTree

@[expose] public noncomputable section

/-!
# A physical wire-vertex bill on the padded rank board

The flags are pairs of an actual label and a physical point, not pairs of
ranks or designated rows. Distinct partners at the same vertex on the same
wire generate just one flag. Different wires there still pay separately.
The address is total even at vertices which are not hits of either bank.
-/

namespace E101
open Finset RankBill
open scoped Classical
section
variable {W R : Type*} [Fintype W] {n m : ℕ} {aLo aHi bLo bHi : ℝ}

namespace FourDiagram
variable (D : FourDiagram W R)

/-- The point of the named physical wire at real time `t`. -/
def wirePoint (w : W) (t : ℝ) : ℝ × ℝ := (t, D.vel w * t + D.off w)

/-- Image, not sum, over ordered pairs: a contact with three partners on `w`
produces just one `(w,z)`. Unequal velocities give a unique intersection. -/
def vertexFlags : Finset (W × (ℝ × ℝ)) :=
  (univ : Finset W).offDiag.image fun p => (p.1, Sweep.vertex D.vel D.off p.1 p.2)

theorem card_vertexFlags_le : D.vertexFlags.card ≤ Fintype.card W * (Fintype.card W - 1) :=
  (card_image_le (s := (univ : Finset W).offDiag)).trans_eq (by rw [offDiag_card, card_univ, Nat.mul_sub_one])

/-- Exact incidence test, including undesignated vertices. -/
theorem mem_vertexFlags {w : W} {z : ℝ × ℝ} : (w,z) ∈ D.vertexFlags ↔
    D.wirePoint w z.1 = z ∧ ∃ v ≠ w, D.wirePoint v z.1 = z := by
  constructor
  · rintro hf
    obtain ⟨⟨x,v⟩, h, he⟩ := mem_image.mp hf
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hne := (mem_offDiag.mp h).2.2
    exact ⟨rfl, v, hne.symm, Prod.ext rfl ((Sweep.vertex_eq_iff D.vel D.off (D.vel_inj.ne hne) _).mp rfl).2⟩
  · rintro ⟨hw,v,hv,he⟩
    exact mem_image.mpr ⟨(w,v), mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hv.symm⟩,
      Prod.ext rfl ((Sweep.vertex_eq_iff D.vel D.off (D.vel_inj.ne hv.symm) z).mpr
        ⟨congrArg Prod.snd hw, congrArg Prod.snd he⟩)⟩

/-- Every slot of a true fourfold is an actual flag at the recorded point. -/
theorem slot_mem_vertexFlags (r : R) (j : Fin 4) : (D.slot r j, D.pos r) ∈ D.vertexFlags := by
  have hit (i : Fin 4) : D.wirePoint (D.slot r i) (D.pos r).1 = D.pos r := Prod.ext rfl (D.on_wire r i)
  obtain ⟨i,hi⟩ := exists_ne j
  exact D.mem_vertexFlags.mpr ⟨hit j, D.slot r i, (D.slot r).injective.ne hi, hit i⟩

variable (A : WireBank n aLo aHi) (B : WireBank m bLo bHi) (o : ℕ × ℕ)

/-- One token per physical flag, placed at the very same shifted upper-knot
address as the rank source. This counts a fiber, not the image of the fiber. -/
def flagBill (p : ℕ × ℕ) : ℕ := (D.vertexFlags.filter fun f => o + A.knotAddress B f.2 = p).card

def flagsIn (H : Rect) : Finset (W × (ℝ × ℝ)) :=
  D.vertexFlags.filter fun f => o + A.knotAddress B f.2 ∈ H.cells

/-- The part of the top bill paid by **this** wire. -/
def wireFlagsIn (H : Rect) (w : W) : Finset (W × (ℝ × ℝ)) := (D.flagsIn A B o H).filter fun f => f.1 = w

theorem mass_flagBill (H : Rect) : H.mass (D.flagBill A B o) = (D.flagsIn A B o H).card :=
  sum_card_fiberwise_eq_card_filter ..

theorem mass_flagBill_le (H : Rect) : H.mass (D.flagBill A B o) ≤
    Fintype.card W * (Fintype.card W - 1) := by
  rw [D.mass_flagBill]; exact (card_filter_le ..).trans D.card_vertexFlags_le

theorem sum_wireFlagsIn_le (H : Rect) (used : Finset W) :
    ∑ w ∈ used, (D.wireFlagsIn A B o H w).card ≤ H.mass (D.flagBill A B o) := by
  rw [D.mass_flagBill]
  exact (sum_card_fiberwise_eq_card_filter _ used Prod.fst).le.trans (card_filter_le ..)
end FourDiagram

namespace WireBank
variable (P : WireBank n aLo aHi) (D : FourDiagram W R)

/-- Bank labels are original physical lines; neither surjectivity nor a choice
of within-bank rank order is required. -/
structure InDiagram where
  label : Fin (n+1) ↪ W
  vel_eq : ∀ i, D.vel (label i) = P.slope i
  off_eq : ∀ i, D.off (label i) = P.offset i

variable {P D} (I : P.InDiagram D)

theorem InDiagram.height_eq (i : Fin (n+1)) (t : ℝ) :
    P.height i t = (D.wirePoint (I.label i) t).2 := by
  simp only [height, FourDiagram.wirePoint, I.vel_eq, I.off_eq, add_comm]

include I in
/-- The ambient cap applies to all ties in a realized bank, also away
from designated rows. The injection matters here. -/
theorem InDiagram.card_tied_le (z : ℝ × ℝ) : (univ.filter fun i => P.height i z.1 = z.2).card ≤ ambientCap := by
  apply le_trans _ (D.cap z.1 z.2)
  apply card_le_card_of_injOn I.label _ I.label.injective.injOn
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (I.height_eq i z.1).symm.trans (mem_filter.mp hi).2⟩
end WireBank
end

/-! ## Rank travel paid by physical flags on one wire -/
section
variable {W R : Type*} [Fintype W] {D : FourDiagram W R}
variable {n m : ℕ} {aLo aHi bLo bHi : ℝ} {A : WireBank n aLo aHi} {B : WireBank m bLo bHi}

namespace FourDiagram
variable (D)

/-- Flags of the named wire on the **closed** segment in either time order. -/
def flagsAlong (w : W) (s t : ℝ) : Finset (W × (ℝ × ℝ)) :=
  D.vertexFlags.filter fun f => f.1 = w ∧ f.2.1 ∈ Set.uIcc s t

/-- Same segment, omitting the terminal point (possibly not a vertex). -/
def flagsBefore (w : W) (s t : ℝ) : Finset (W × (ℝ × ℝ)) :=
  (D.flagsAlong w s t).filter fun f => f.2.1 ≠ t

theorem flagsAlong_comm (w : W) (s t : ℝ) : D.flagsAlong w s t = D.flagsAlong w t s := by
  simp only [flagsAlong, Set.uIcc_comm s t]

/-- Omitting the terminal point costs at most one flag, not one per partner. -/
theorem card_flagsAlong_le (w : W) (s t : ℝ) :
    (D.flagsAlong w s t).card ≤ (D.flagsBefore w s t).card + 1 := by
  apply le_trans (card_le_card (t := insert (w, D.wirePoint w t) (D.flagsBefore w s t)) ?_) (card_insert_le ..)
  intro ⟨v,z⟩ hf
  obtain ⟨he,rfl,ht⟩ := mem_filter.mp hf
  by_cases hz : z.1 = t
  · exact mem_insert.mpr (Or.inl (Prod.ext rfl (hz ▸ (D.mem_vertexFlags.mp he).1.symm)))
  · exact mem_insert_of_mem (mem_filter.mpr ⟨hf,hz⟩)
end FourDiagram

namespace WireBank
/-- One-sided difference of the actual weak counts on a closed segment. -/
theorem InDiagram.countLE_travel (I : A.InDiagram D) (w : W) (s t : ℝ) :
    A.countLE t (D.wirePoint w t).2 ≤ A.countLE s (D.wirePoint w s).2 + ambientCap*(D.flagsAlong w s t).card := by
  let below (u : ℝ) := univ.filter fun i => A.height i u ≤ (D.wirePoint w u).2
  let tied (f : W × (ℝ × ℝ)) := univ.filter fun i => A.height i f.2.1 = f.2.2
  let F := D.flagsAlong w s t
  have cover : below t ⊆ below s ∪ F.biUnion tied := by
    intro i hi
    by_cases hs : A.height i s ≤ (D.wirePoint w s).2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hs⟩)
    have hne : I.label i ≠ w := by
      intro he
      exact hs ((I.height_eq i s).trans (by rw [he])).le
    let g (u : ℝ) := A.height i u - (D.wirePoint w u).2
    have hc : Continuous g := by dsimp [g,height,FourDiagram.wirePoint]; fun_prop
    have hzero : 0 ∈ Set.uIcc (g s) (g t) :=
      Set.mem_uIcc_of_ge (sub_nonpos.mpr (mem_filter.mp hi).2) (sub_nonneg.mpr (le_of_not_ge hs))
    obtain ⟨u,hu,he⟩ := intermediate_value_uIcc hc.continuousOn hzero
    have eqn : A.height i u = (D.wirePoint w u).2 := sub_eq_zero.mp he
    have flag : (w, D.wirePoint w u) ∈ D.vertexFlags := D.mem_vertexFlags.mpr
      ⟨rfl,I.label i,hne,Prod.ext rfl ((I.height_eq i u).symm.trans eqn)⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨(w,D.wirePoint w u),
      mem_filter.mpr ⟨flag,rfl,hu⟩,mem_filter.mpr ⟨mem_univ _,eqn⟩⟩)
  have cost : (F.biUnion tied).card ≤ ambientCap*F.card := by
    rw [mul_comm]; exact card_biUnion_le_card_mul _ _ _ fun f _ => I.card_tied_le f.2
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left cost _))

/-- The absolute change in a zero-based knot (also translated by `o`).
Clamping `countLE - 1` at zero can only decrease the change. -/
theorem InDiagram.upperKnot_travel (I : A.InDiagram D) (w : W) (s t : ℝ) (o : ℕ) :
    Nat.dist (o + (A.upperKnot (D.wirePoint w s)).val) (o + (A.upperKnot (D.wirePoint w t)).val) ≤
      ambientCap*(D.flagsAlong w s t).card := by
  have h := I.countLE_travel w s t
  have h' := I.countLE_travel w t s
  rw [D.flagsAlong_comm w t s] at h'
  change Nat.dist (o + (A.countLE s _ - 1)) (o + (A.countLE t _ - 1)) ≤ _
  unfold Nat.dist
  omega

/-- One finite bank is strictly on one side in slope of the traveling wire. -/
def OneSided (A : WireBank n aLo aHi) (v : ℝ) : Prop := (∀ i, A.slope i < v) ∨ (∀ i, v < A.slope i)

/-- In particular the separated slow/fast chart needs no classification of
non-bank witnesses (e.g. from the third and fourth ports). -/
theorem oneSided_or_of_gap (A : WireBank n aLo aHi) (B : WireBank m bLo bHi)
    (gap : aHi < bLo) (v : ℝ) : A.OneSided v ∨ B.OneSided v := by
  rcases lt_or_ge aHi v with h | h
  · exact Or.inl (Or.inl fun i => (A.slope_mem i).2.trans_lt h)
  · exact Or.inr (Or.inr fun i => (h.trans_lt gap).trans_le (B.slope_mem i).1)

/-- At some finite time on the forward or backward ray the count is full.
Here `n` is the last knot, so this is the upper knot `n`, not `n+1`.
No asymptotic rank or extrapolation through padding is needed. -/
theorem OneSided.exists_full_knot {w : W} (side : A.OneSided (D.vel w)) :
    ∃ t : ℝ, (A.upperKnot (D.wirePoint w t)).val = n := by
  let τ (i : Fin (n+1)) := (A.offset i - D.off w) / (D.vel w - A.slope i)
  suffices ∃ t : ℝ, ∀ i, A.height i t ≤ (D.wirePoint w t).2 by
    obtain ⟨t,ht⟩ := this
    refine ⟨t, ?_⟩
    change A.countLE t (D.wirePoint w t).2 - 1 = n
    simp [countLE,ht]
  rcases side with h | h
  · obtain ⟨t,ht⟩ := (Set.finite_range τ).bddAbove
    refine ⟨t,fun i => ?_⟩
    have he := (div_le_iff₀ (sub_pos.mpr (h i))).mp (ht (Set.mem_range_self i))
    dsimp only [height,FourDiagram.wirePoint]; linarith only [he]
  · obtain ⟨t,ht⟩ := (Set.finite_range τ).bddBelow
    refine ⟨t,fun i => ?_⟩
    have he := (le_div_iff_of_neg (sub_neg.mpr (h i))).mp (ht (Set.mem_range_self i))
    dsimp only [height,FourDiagram.wirePoint]; linarith only [he]
end WireBank

namespace FourDiagram
/-- Sup norm of the actual shifted address difference. -/
theorem address_travel (I : A.InDiagram D) (J : B.InDiagram D) (o : ℕ × ℕ) (w : W) (s t : ℝ) :
    let p := o + A.knotAddress B (D.wirePoint w s)
    let q := o + A.knotAddress B (D.wirePoint w t)
    max (Nat.dist p.1 q.1) (Nat.dist p.2 q.2) ≤ ambientCap*(D.flagsAlong w s t).card :=
  max_le (I.upperKnot_travel w s t o.1) (J.upperKnot_travel w s t o.2)
end FourDiagram
end

/-! ## Paying before leaving a half-open rank top -/

namespace RankFlags
/-- Unit address buffered on all four sides of `H`. Upper endpoints of `H`
are exclusive for the bill; distance `L` suffices even on an upper edge. -/
structure Deep (H : Rect) (L : ℕ) (p : ℕ × ℕ) : Prop where
  xl : H.xLo + L ≤ p.1
  xh : p.1 + L ≤ H.xHi
  yl : H.yLo + L ≤ p.2
  yh : p.2 + L ≤ H.yHi

theorem Deep.le_dist {H : Rect} {L : ℕ} {p q : ℕ × ℕ} (h : Deep H L p) (out : q ∉ H.cells) :
    L ≤ max (Nat.dist p.1 q.1) (Nat.dist p.2 q.2) := by
  obtain ⟨a,b,c,d⟩ := h
  rw [Rect.mem_cells] at out
  simp only [Nat.dist,le_max_iff]; omega

/-- Every vertex of `Q` (in particular every unit address) has margin `L`. -/
structure Margin (Q H : Rect) (L : ℕ) : Prop where
  xl : H.xLo + L ≤ Q.xLo
  xh : Q.xHi + L ≤ H.xHi
  yl : H.yLo + L ≤ Q.yLo
  yh : Q.yHi + L ≤ H.yHi

theorem Margin.deep {Q H : Rect} {L : ℕ} (h : Margin Q H L) {p : ℕ × ℕ} (hp : p ∈ Q.vertices) :
    Deep H L p := by
  obtain ⟨a,b,c,d⟩ := h
  obtain ⟨⟨x,y⟩,z,t⟩ := Rect.mem_vertices.mp hp
  constructor <;> omega
end RankFlags

namespace FourDiagram
open RankFlags
variable {W R : Type*} [Fintype W] {D : FourDiagram W R}
variable {n m : ℕ} {aLo aHi bLo bHi : ℝ} {A : WireBank n aLo aHi} {B : WireBank m bLo bHi}

/-- Starting from `s`, if we have reached a flag strictly before `t`, every
cut at or on the way to that flag has a strictly smaller preceding bill. -/
private theorem before_ssubset {w : W} {s t u : ℝ} {f : W × (ℝ × ℝ)}
    (hf : f ∈ D.flagsBefore w s t) (hu : u ∈ Set.uIcc s f.2.1) :
    D.flagsBefore w s u ⊂ D.flagsBefore w s t := by
  obtain ⟨hft,hnt⟩ := mem_filter.mp hf
  have hseg := (mem_filter.mp hft).2.2
  have miss : t ∉ Set.uIcc s f.2.1 := fun ht => hnt (Set.eq_of_mem_uIcc_of_mem_uIcc' hseg ht)
  have sub : D.flagsBefore w s u ⊆ D.flagsBefore w s t := by
    intro g hg
    obtain ⟨hv,hw,hg'⟩ := mem_filter.mp (mem_filter.mp hg).1
    have h := Set.uIcc_subset_uIcc_left hu hg'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hw,Set.uIcc_subset_uIcc_left hseg h⟩,fun he => miss (he ▸ h)⟩
  exact (ssubset_iff_of_subset sub).mpr ⟨f,hf,fun hg =>
    (mem_filter.mp hg).2 (Set.eq_of_mem_uIcc_of_mem_uIcc' hu (mem_filter.mp (mem_filter.mp hg).1).2.2).symm⟩

private theorem prefix_to_failure (D : FourDiagram W R) (w : W) (good : ℝ → Prop) (s e : ℝ) (bad : ¬good e) :
    ∃ t ∈ Set.uIcc s e, ¬good t ∧ ∀ f ∈ D.flagsBefore w s t, ∀ u ∈ Set.uIcc s f.2.1, good u := by
  let outside := {u ∈ Set.uIcc s e | ¬good u}
  obtain ⟨t,⟨ht,ho⟩,hmin⟩ := (measure fun u => (D.flagsBefore w s u).card).wf.has_min outside
    ⟨e,Set.right_mem_uIcc,bad⟩
  refine ⟨t,ht,ho,?_⟩
  intro f hf u hu
  by_contra h
  have hseg := (mem_filter.mp (mem_filter.mp hf).1).2.2
  exact hmin u ⟨Set.uIcc_subset_uIcc_left ht (Set.uIcc_subset_uIcc_left hseg hu),h⟩
    (card_lt_card (before_ssubset hf hu))

/-- A real path certificate for **one named wire** starting at a physical
vertex. All flags counted in `[s,t)` (or `(t,s]`) are before any exit, not
just later returns to `H`. We only need the two *last knots* outside the
half-open top; in particular a top interior to the actual rank domain works. -/
theorem exists_paid_prefix (I : A.InDiagram D) (J : B.InDiagram D) {w : W} {z : ℝ × ℝ}
    {o : ℕ × ℕ} {H : Rect} {L : ℕ} (seed : (w,z) ∈ D.vertexFlags)
    (deep : Deep H L (o + A.knotAddress B z))
    (extent : H.xHi ≤ o.1+n ∧ H.yHi ≤ o.2+m) (side : A.OneSided (D.vel w) ∨ B.OneSided (D.vel w)) :
    let addr (u : ℝ) := o + A.knotAddress B (D.wirePoint w u)
    ∃ t : ℝ, addr t ∉ H.cells ∧ L ≤ ambientCap * 2 * (D.flagsBefore w z.1 t).card ∧
      ∀ f ∈ D.flagsBefore w z.1 t, ∀ u ∈ Set.uIcc z.1 f.2.1, addr u ∈ H.cells := by
  intro addr
  have reaches : ∃ e : ℝ, addr e ∉ H.cells := by
    rcases side with ha | hb
    · obtain ⟨e,he⟩ := ha.exists_full_knot
      refine ⟨e,fun hin => ?_⟩
      have h := (Rect.mem_cells.mp hin).1.2
      change o.1 + (A.upperKnot _).val < H.xHi at h
      rw [he] at h; exact h.not_ge extent.1
    · obtain ⟨e,he⟩ := hb.exists_full_knot
      refine ⟨e,fun hin => ?_⟩
      have h := (Rect.mem_cells.mp hin).2.2
      change o.2 + (B.upperKnot _).val < H.yHi at h
      rw [he] at h; exact h.not_ge extent.2
  obtain ⟨e,he⟩ := reaches
  obtain ⟨t,_,out,inside⟩ := prefix_to_failure D w (fun u => addr u ∈ H.cells) z.1 e he
  refine ⟨t,out,?_,inside⟩
  have hstart := (D.mem_vertexFlags.mp seed).1
  have hdeep : Deep H L (addr z.1) := by simpa only [addr,hstart] using deep
  have far := hdeep.le_dist out
  by_cases heq : z.1 = t
  · simp [heq,Nat.dist] at far
    omega
  · have drift := address_travel I J o w z.1 t
    have cost : L ≤ ambientCap*(D.flagsAlong w z.1 t).card := far.trans drift
    have start : (w,z) ∈ D.flagsBefore w z.1 t :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨seed,rfl,Set.left_mem_uIcc⟩,heq⟩
    have pos := card_pos.mpr ⟨_,start⟩
    have len := D.card_flagsAlong_le w z.1 t
    rw [Nat.mul_assoc]
    exact cost.trans (Nat.mul_le_mul_left ambientCap (by omega))

/-- Per-wire top bill, packaged without the time parameter. -/
theorem wireFlagsIn_pay (I : A.InDiagram D) (J : B.InDiagram D) {w : W} {z : ℝ × ℝ}
    {o : ℕ × ℕ} {H : Rect} {L : ℕ} (seed : (w,z) ∈ D.vertexFlags)
    (deep : Deep H L (o + A.knotAddress B z))
    (extent : H.xHi ≤ o.1+n ∧ H.yHi ≤ o.2+m) (side : A.OneSided (D.vel w) ∨ B.OneSided (D.vel w)) :
    L ≤ ambientCap * 2 * (D.wireFlagsIn A B o H w).card := by
  obtain ⟨t,_,paid,inside⟩ := exists_paid_prefix I J seed deep extent side
  apply paid.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro ⟨v,p⟩ hf
  obtain ⟨flag,rfl,_⟩ := mem_filter.mp (mem_filter.mp hf).1
  have hp := inside _ hf _ Set.right_mem_uIcc
  change o + A.knotAddress B (D.wirePoint v p.1) ∈ H.cells at hp
  rw [(D.mem_vertexFlags.mp flag).1] at hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨flag,hp⟩,rfl⟩
end FourDiagram
end E101

/-! ## Physical arity of a finite rank crop -/
namespace E101.FourDiagram
open Finset RankBill RankFlags
open scoped Classical
variable {W R : Type*} [Fintype W] {D : FourDiagram W R} {n m k : ℕ}
variable {aLo aHi bLo bHi cLo cHi : ℝ} {A : WireBank n aLo aHi} {B : WireBank m bLo bHi}

/-- Full nonnegative upper bill; neither collisions of addresses nor ties at
a vertex discard any physical wire's token. -/
def rankTariff (D : FourDiagram W R) (A : WireBank n aLo aHi) (B : WireBank m bLo bHi)
    (gap : aHi < bLo) (C : WireBank k cLo cHi) (o p : ℕ × ℕ) : ℕ :=
  bill (A.paddedCount B gap C o) p + D.flagBill A B o p

theorem mass_rankTariff_le (D : FourDiagram W R) (A : WireBank n aLo aHi) (B : WireBank m bLo bHi)
    (gap : aHi < bLo) (C : WireBank k cLo cHi) (hAC : aHi ≤ cLo) (hCB : cHi ≤ bLo) (o : ℕ × ℕ) (P : ℕ) :
    (Rect.square 0 0 P).mass (D.rankTariff A B gap C o) ≤
      2*P*(k+1) + Fintype.card W * (Fintype.card W - 1) := by
  unfold rankTariff
  rw [Rect.mass_add]
  exact add_le_add (A.paddedCount_bill_le B gap C hAC hCB o P) (D.mass_flagBill_le A B o _)

/-- Sum over *distinct labels*. No disjointness in rank address or event time
is assumed; flags with different first component are distinct. -/
theorem arity_mul_margin_le (I : A.InDiagram D) (J : B.InDiagram D) (used : Finset W)
    {o : ℕ × ℕ} {H : Rect} {L : ℕ} (extent : H.xHi ≤ o.1+n ∧ H.yHi ≤ o.2+m)
    (seed : ∀ w ∈ used, ∃ z, (w,z) ∈ D.vertexFlags ∧ Deep H L (o + A.knotAddress B z))
    (side : ∀ w ∈ used, A.OneSided (D.vel w) ∨ B.OneSided (D.vel w)) :
    used.card * L ≤ ambientCap * 2 * H.mass (D.flagBill A B o) := calc
  _ = ∑ _ ∈ used, L := by simp
  _ ≤ ∑ w ∈ used, ambientCap * 2 * (D.wireFlagsIn A B o H w).card := sum_le_sum fun w hw => by
    obtain ⟨z,hz,hd⟩ := seed w hw
    exact wireFlagsIn_pay I J hz hd extent (side w hw)
  _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (D.sum_wireFlagsIn_le A B o H used)

/-- The actual alphabet to pass to `FourDiagram.crop`, not the rank indices
appearing in a crop. Repeated uses of a wire count only once. -/
def witnessWires (D : FourDiagram W R) (rows : Finset R) : Finset W :=
  rows.biUnion fun r => univ.map (D.slot r)

theorem mem_witnessWires {rows : Finset R} {w : W} : w ∈ D.witnessWires rows ↔
    ∃ r ∈ rows, ∃ j, D.slot r j = w := by simp [witnessWires]

theorem slot_mem_witnessWires (D : FourDiagram W R) (rows : Finset R) :
    ∀ r ∈ rows, ∀ j, D.slot r j ∈ D.witnessWires rows := fun r hr j => mem_witnessWires.mpr ⟨r,hr,j,rfl⟩

/-- Crop to the same positions and all four original slots of these rows. -/
def rankCrop (D : FourDiagram W R) (rows : Finset R) : FourDiagram (D.witnessWires rows) rows :=
  D.crop _ rows (D.slot_mem_witnessWires rows)

/-- Finite physical arity bill for a rank crop. One can use closed vertex
membership in `Q`; all payments are in the *half-open cells* of `H`. -/
theorem rankCrop_arity (I : A.InDiagram D) (J : B.InDiagram D) (gap : aHi < bLo) (rows : Finset R)
    {o : ℕ × ℕ} {Q H : Rect} {L : ℕ} (margin : Margin Q H L)
    (extent : H.xHi ≤ o.1+n ∧ H.yHi ≤ o.2+m)
    (loc : ∀ r ∈ rows, o + A.knotAddress B (D.pos r) ∈ Q.vertices) :
    (D.witnessWires rows).card * L ≤ ambientCap * 2 * H.mass (D.flagBill A B o) := by
  apply arity_mul_margin_le I J _ extent _ (fun w _ => A.oneSided_or_of_gap B gap (D.vel w))
  intro w hw
  obtain ⟨r,hr,j,rfl⟩ := mem_witnessWires.mp hw
  exact ⟨D.pos r,D.slot_mem_vertexFlags r j,margin.deep (loc r hr)⟩

/-- A top of side `4L` and tariff density at most `U` pays at most `32 ambientCap U L`
physical labels, with no small-cell upper bound. Use `U/2` for the Jensen
good-top convention (`16 ambientCap U L`). -/
theorem rankCrop_arity_of_budget (I : A.InDiagram D) (J : B.InDiagram D) (gap : aHi < bLo) (rows : Finset R)
    {o : ℕ × ℕ} {Q H : Rect} {L : ℕ} (hL : 0 < L) (margin : Margin Q H L)
    (extent : H.xHi ≤ o.1+n ∧ H.yHi ≤ o.2+m)
    (loc : ∀ r ∈ rows, o + A.knotAddress B (D.pos r) ∈ Q.vertices) {U : ℝ} {tariff : ℕ × ℕ → ℝ}
    (dom : ∀ p ∈ H.cells, (D.flagBill A B o p : ℝ) ≤ tariff p)
    (budget : H.mass tariff ≤ U * (4*(L : ℝ))^2) :
    ((D.witnessWires rows).card : ℝ) ≤ 32 * (ambientCap : ℝ) * U * L := by
  have paid : ((D.witnessWires rows).card : ℝ)*L ≤ (ambientCap : ℝ) * 2 * ((H.mass (D.flagBill A B o) : ℕ) : ℝ) := by
    exact_mod_cast rankCrop_arity I J gap rows margin extent loc
  rw [Rect.cast_mass] at paid
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hL : (0:ℝ) < L)
  calc
    _ ≤ _ := paid.trans (mul_le_mul_of_nonneg_left ((Rect.mass_mono dom).trans budget) (by positivity))
    _ = _ := by ring
end E101.FourDiagram

/-! ## Dyadic rank-source interface to the physical arity bill -/
namespace E101.RankTree
open RankBill RankFlags

/-- The actual quarter used by `harvest_of_top` has a full side's buffer. -/
theorem quarter_flagMargin (l : ℕ) (a : Addr) :
    Margin (Node.quarter l a).rect (top l a).rect (2^l) := by
  constructor <;>
    simp only [Node.quarter,Node.rect,Rect.square,Node.x,Node.y,Node.side,pow_add,add_mul] <;>
    ring_nf <;> omega

/-- Every finite subcollection of true rows from the quarter, for instance
one representative per selected leaf. The conclusion is about the actual
wire alphabet of `D.rankCrop rows`. -/
theorem rankCrop_arity_of_top_mean {W R : Type*} [Fintype W] {D : FourDiagram W R} (G : RankLocal.Chart)
    (I : G.A.InDiagram D) (J : G.B.InDiagram D) (rows : Finset R) {l : ℕ} {a : Addr}
    (extent : (top l a).rect.xHi ≤ G.o.1+G.n ∧ (top l a).rect.yHi ≤ G.o.2+G.m)
    (loc : ∀ r ∈ rows, G.o + G.A.knotAddress G.B (D.pos r) ∈ (Node.quarter l a).cells)
    {U : ℝ} {tariff : Addr → ℝ}
    (dom : ∀ p ∈ (top l a).cells, (D.flagBill G.A G.B G.o p : ℝ) ≤ tariff p)
    (topMean : Jensen.mean (top l a).cells tariff ≤ U/2) :
    ((D.witnessWires rows).card : ℝ) ≤ 16 * (ambientCap : ℝ) * U * (2:ℝ)^l := by
  let H := top l a
  have area : (H.cells.card : ℝ) = (4*((2^l : ℕ) : ℝ))^2 := by
    rw [Node.card_cells]
    change (((2^(l+2))^2 : ℕ) : ℝ) = _
    push_cast; rw [pow_add]; ring
  have budget : H.rect.mass tariff ≤ U/2 * (4*((2^l : ℕ) : ℝ))^2 := by
    rw [← area,mul_comm (U/2)]
    exact (Jensen.card_mul_mean H.cells tariff).symm.le.trans
      (mul_le_mul_of_nonneg_left topMean (Nat.cast_nonneg _))
  have h := FourDiagram.rankCrop_arity_of_budget I J G.ab rows (Nat.two_pow_pos l)
    (quarter_flagMargin l a) extent (fun r hr => Rect.cells_subset_vertices _ (loc r hr)) dom budget
  push_cast at h
  exact h.trans_eq (by ring)
end E101.RankTree
