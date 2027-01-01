/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Field.Subfield
public import Mathlib.Algebra.Module.Submodule.Union

@[expose] public noncomputable section

/-! # Inversions in one strip

A dual line is encoded by its two height ranks on the sides of the strip.
The rank pairs are distinct. Group them into diagonal bands of width `w`.
Two rank pairs in the same band either invert or are within `w` of each
other in **both** coordinates. Cauchy–Schwarz counts pairs in the bands;
the close non-inversions cost at most `(2*w)^2` per line.
-/

namespace E101.Incid
open Finset Function
open scoped Classical

/-- Strict reversals between two orders with ties. Count ordered pairs;
coincidences at either endpoint are not reversals. -/
def inversions {α β : Type*} [Fintype α] [LT β] (l r : α → β) : Finset (α × α) :=
  univ.filter fun z => (l z.1 < l z.2 ∧ r z.2 < r z.1) ∨ (l z.2 < l z.1 ∧ r z.1 < r z.2)

@[simp] theorem mem_inversions {α β : Type*} [Fintype α] [LT β] {l r : α → β} {z : α × α} :
    z ∈ inversions l r ↔ (l z.1 < l z.2 ∧ r z.2 < r z.1) ∨ (l z.2 < l z.1 ∧ r z.1 < r z.2) := by
  simp [inversions]

private theorem collisions {α β : Type*} [Fintype α] [Fintype β] (f : α → β) :
    (Fintype.card α)^2 ≤ Fintype.card β * (univ.filter (fun z : α × α => f z.1 = f z.2)).card := by
  let F (b : β) := univ.filter (fun x : α => f x = b)
  let E := univ.filter (fun z : α × α => f z.1 = f z.2)
  have mass : ∑ b, (F b).card = Fintype.card α := by
    simpa only [card_univ] using
      (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) (fun _ _ => mem_univ _)).symm
  have fiber (b : β) : E.filter (fun z => f z.1 = b) = F b ×ˢ F b := by ext ⟨x,y⟩; simp [E,F]; grind
  have energy : E.card = ∑ b, (F b).card^2 := by
    rw [card_eq_sum_card_fiberwise (s := E) (t := univ) (f := fun z => f z.1) (fun _ _ => mem_univ _)]
    simp_rw [fiber, card_product, sq]
  simpa only [mass, ← energy, card_univ, Nat.cast_id] using
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun b => (F b).card))

private def Near (w x y : ℕ) := x < y + w ∧ y < x + w

private theorem near_bound {α : Type*} [Fintype α] (l r : α → ℕ)
    (inj : Injective fun p => (l p, r p)) (w : ℕ) :
    (univ.filter (fun z : α × α => Near w (l z.1) (l z.2) ∧ Near w (r z.1) (r z.2))).card ≤
      Fintype.card α * (2*w)^2 := by
  let N := univ.filter (fun z : α × α => Near w (l z.1) (l z.2) ∧ Near w (r z.1) (r z.2))
  let code (z : α × α) := (z.1, l z.2 + w - l z.1, r z.2 + w - r z.1)
  have mem {p q : α} (h : (p,q) ∈ N) :
      (l p < l q+w ∧ l q < l p+w) ∧ (r p < r q+w ∧ r q < r p+w) := (mem_filter.mp h).2
  have bound : N.card ≤ ((univ : Finset α) ×ˢ (range (2*w) ×ˢ range (2*w))).card := by
    apply card_le_card_of_injOn code
    · rintro ⟨p,q⟩ h
      obtain ⟨⟨_,hq⟩,⟨_,hq'⟩⟩ := mem h
      exact mk_mem_product (mem_univ _) (mk_mem_product (mem_range.mpr (by dsimp [code]; omega))
        (mem_range.mpr (by dsimp [code]; omega)))
    · rintro ⟨p,q⟩ h ⟨a,b⟩ h' eq
      change (p, l q + w - l p, r q + w - r p) = (a, l b + w - l a, r b + w - r a) at eq
      obtain ⟨rfl,el,er⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
      obtain ⟨⟨hl,_⟩,⟨hr,_⟩⟩ := mem h
      obtain ⟨⟨hl',_⟩,⟨hr',_⟩⟩ := mem h'
      have eql : l q = l b := by omega
      have eqr : r q = r b := by omega
      have e : q = b := inj (show (l q, r q) = (l b, r b) by rw [eql,eqr])
      rw [e]
  simpa only [card_product,card_univ,card_range,sq] using bound

private theorem near_of_band {a b w : ℕ} (hw : 0 < w) (e : a / w = b / w) : Near w a b := by
  have ha := Nat.mod_add_div a w
  have hb := Nat.mod_add_div b w
  rw [e] at ha
  have := Nat.mod_lt a hw
  have := Nat.mod_lt b hw
  constructor <;> omega

/-- A crossing estimate for a simple two-layer drawing in rank coordinates.
`B` bands of width `w` suffice to contain all sums of the two ranks. -/
theorem strip_bound {α : Type*} [Fintype α] (l r : α → ℕ)
    (inj : Injective fun p => (l p, r p)) {B w : ℕ} (hw : 0 < w)
    (fits : ∀ p, l p + r p < B * w) :
    (Fintype.card α)^2 ≤ B * ((inversions l r).card + Fintype.card α * (2*w)^2) := by
  let band (p : α) : Fin B := ⟨(l p+r p)/w, (Nat.div_lt_iff_lt_mul hw).2 (fits p)⟩
  let N := univ.filter (fun z : α × α => Near w (l z.1) (l z.2) ∧ Near w (r z.1) (r z.2))
  have sub : univ.filter (fun z : α × α => band z.1 = band z.2) ⊆ inversions l r ∪ N := by
    rintro ⟨a,b⟩ h
    by_cases hc : (a,b) ∈ inversions l r
    · exact mem_union_left _ hc
    · apply mem_union_right; apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
      have e := near_of_band hw (congrArg Fin.val (mem_filter.mp h).2)
      change l a + r a < l b + r b + w ∧ l b + r b < l a + r a + w at e
      simp only [mem_inversions] at hc
      change (l a < l b+w ∧ l b < l a+w) ∧ (r a < r b+w ∧ r b < r a+w)
      omega
  have hc := (card_le_card sub).trans (card_union_le ..)
  have base := collisions band
  rw [Fintype.card_fin] at base
  apply base.trans; apply Nat.mul_le_mul_left
  convert! hc.trans (Nat.add_le_add_left (near_bound l r inj w) _) using 1
  apply congrArg card; ext; simp

/-! ## Few offsets in many directions -/
section
variable {k : Type*} [Field k] [LinearOrder k]

/-- Intercept of the line of slope `d` through `p`. -/
def offset (d : k) (p : k × k) : k := p.2 - d*p.1

/-- Height rank in the *set* of offsets; equal heights have the same rank. -/
private def rank (X : Finset (k × k)) (d : k) (p : X) : ℕ :=
  (((X.image (offset d)).orderIsoOfFin rfl).symm ⟨_, mem_image_of_mem (offset d) p.2⟩).val

private theorem rank_lt_iff (X : Finset (k × k)) (d : k) (p q : X) :
    rank X d p < rank X d q ↔ offset d p < offset d q :=
  ((X.image (offset d)).orderIsoOfFin rfl).symm.lt_iff_lt

private theorem rank_lt (X : Finset (k × k)) (d : k) (p : X) :
    rank X d p < (X.image (offset d)).card :=
  (((X.image (offset d)).orderIsoOfFin rfl).symm ⟨_, mem_image_of_mem (offset d) p.2⟩).isLt

private theorem rank_eq (X : Finset (k × k)) (d : k) {p q : X} (eq : rank X d p = rank X d q) :
    offset d p = offset d q := by
  apply le_antisymm <;> apply le_of_not_gt <;> intro h
  · exact (rank_lt_iff X d q p |>.2 h).ne eq.symm
  · exact (rank_lt_iff X d p q |>.2 h).ne eq

private theorem mem_strip {X : Finset (k × k)} {d e : k} {z : X × X} :
    z ∈ inversions (rank X d) (rank X e) ↔
      (offset d z.1 < offset d z.2 ∧ offset e z.2 < offset e z.1) ∨
      (offset d z.2 < offset d z.1 ∧ offset e z.1 < offset e z.2) := by
  simp only [mem_inversions, rank_lt_iff]

variable [IsStrictOrderedRing k]

private theorem offset_pair_injective {d e : k} (h : d ≠ e) :
    Injective fun p : k × k => (offset d p, offset e p) := by
  rintro ⟨a,b⟩ ⟨x,y⟩ eq
  obtain ⟨eq₀,eq₁⟩ := Prod.mk.inj eq
  dsimp [offset] at eq₀ eq₁
  have prod : (d-e)*(a-x) = 0 := by linarith only [eq₀,eq₁]
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr h))
  subst x
  exact Prod.ext rfl (by dsimp; linarith only [eq₀])

/-- A strict reversal persists: after overtaking, the line is strictly
above the other at every later abscissa. -/
private theorem stays_above {d e t : k} {p q : k × k} (hde : d < e) (het : e ≤ t)
    (hl : offset d p < offset d q) (hr : offset e q < offset e p) : offset t q < offset t p := by
  dsimp [offset] at *
  have dir : p.1 < q.1 := by
    by_contra! hn
    nlinarith only [hl,hr,mul_nonneg (sub_nonneg.mpr hde.le) (sub_nonneg.mpr hn)]
  nlinarith only [hr,mul_nonneg (sub_nonneg.mpr het) (sub_nonneg.mpr dir.le)]

/-- The ordered inversion pairs from different open strips are disjoint.
This uses only the order of the abscissae and the affine difference law. -/
private theorem disjoint_strips (X : Finset (k × k)) {t : ℕ} (d : Fin (t+1) ↪o k) :
    ((univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint (fun i => inversions (rank X (d i.castSucc)) (rank X (d i.succ))) := by
  have sep {i j : Fin t} (hij : i < j) : Disjoint
      (inversions (rank X (d i.castSucc)) (rank X (d i.succ)))
      (inversions (rank X (d j.castSucc)) (rank X (d j.succ))) := by
    have a := d.strictMono (Fin.castSucc_lt_succ (i := i))
    have b := d.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    have c := b.trans (d.strictMono (Fin.castSucc_lt_succ (i := j))).le
    apply disjoint_left.mpr; intro z hi hj
    rcases mem_strip.mp hi with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;>
      rcases mem_strip.mp hj with ⟨hl',hr'⟩ | ⟨hl',hr'⟩
    · exact (stays_above a b hl hr).asymm hl'
    · exact (stays_above a c hl hr).asymm hr'
    · exact (stays_above a c hl hr).asymm hr'
    · exact (stays_above a b hl hr).asymm hl'
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact sep h
  · exact (sep h).symm

/-- Quantitative band form of the projection bound. If `2*B+1` directions
are available, use `B` bands for the sums of two height ranks. -/
theorem projection_bands (X : Finset (k × k)) (D : Finset k) {h B w : ℕ}
    (hdir : 2*B+1 ≤ D.card) (hB : 0 < B) (hw : 0 < w) (budget : 2*h ≤ B*w)
    (cover : ∀ d ∈ D, (X.image (offset d)).card ≤ h) :
    X.card ≤ 2*B*(2*w)^2 := by
  let d := D.orderEmbOfCardLe hdir
  let T (i : Fin (2*B)) := inversions (rank X (d i.castSucc)) (rank X (d i.succ))
  have hRank (i : Fin (2*B+1)) (p : X) : rank X (d i) p < h :=
    (rank_lt X (d i) p).trans_le (cover _ (D.orderEmbOfCardLe_mem hdir i))
  have loc (i : Fin (2*B)) : X.card^2 ≤ B*((T i).card + X.card*(2*w)^2) := by
    have inj : Injective (fun p => (rank X (d i.castSucc) p, rank X (d i.succ) p)) := by
      intro p q eq
      obtain ⟨el,er⟩ := Prod.mk.inj eq
      exact Subtype.ext (offset_pair_injective (d.strictMono Fin.castSucc_lt_succ).ne
        (Prod.ext (rank_eq X _ el) (rank_eq X _ er)))
    simpa only [Fintype.card_coe] using strip_bound _ _ inj hw (fun p =>
      (Nat.add_lt_add (hRank i.castSucc p) (hRank i.succ p)).trans_le (by omega : h+h ≤ B*w))
  have total : ∑ i, (T i).card ≤ X.card^2 := by
    rw [← card_biUnion (s := univ) (t := T) (disjoint_strips X d)]
    simpa only [Fintype.card_prod,Fintype.card_coe,sq] using
      card_le_univ (univ.biUnion T)
  have summed := sum_le_sum (s := univ) (fun i _ => loc i)
  simp only [← mul_sum] at summed
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at summed
  have hh : B*(2*X.card^2) ≤ B*(X.card^2 + (2*B)*(X.card*(2*w)^2)) := calc
    B*(2*X.card^2) = (2*B)*X.card^2 := by ring
    _ ≤ _ := summed.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right total _))
  have hc := Nat.le_of_mul_le_mul_left hh hB
  by_cases empty : X.card = 0
  · simp [empty]
  · apply Nat.le_of_mul_le_mul_left (c := X.card) _ (Nat.pos_of_ne_zero empty)
    nlinarith only [hc]

/-- Two tested slopes already give an injective pair of offsets. -/
theorem projection_two (X : Finset (k × k)) (D : Finset k) {h : ℕ} (two : 2 ≤ D.card)
    (cover : ∀ d ∈ D, (X.image (offset d)).card ≤ h) : X.card ≤ h^2 := by
  let d := D.orderEmbOfCardLe two
  have inj := offset_pair_injective (d.strictMono (by decide : (0 : Fin 2) < 1)).ne
  calc X.card ≤ ((X.image (offset (d 0))) ×ˢ (X.image (offset (d 1)))).card :=
         card_le_card_of_injOn _ (fun x hx => mk_mem_product (mem_image_of_mem _ hx) (mem_image_of_mem _ hx)) inj.injOn
       _ ≤ _ := by
         rw [card_product,sq]
         exact Nat.mul_le_mul (cover _ (D.orderEmbOfCardLe_mem two 0)) (cover _ (D.orderEmbOfCardLe_mem two 1))

/-- Finite projection estimate `m = O(h + h²/s)`, in division-free form.
Here `m = X.card`, `s = D.card`, and `h` bounds every offset image. There
is **no upper bound** on the number of directions. -/
theorem projection_dichotomy (X : Finset (k × k)) (D : Finset k) {h : ℕ} (two : 2 ≤ D.card)
    (cover : ∀ d ∈ D, (X.image (offset d)).card ≤ h) :
    X.card ≤ 72*h ∨ X.card*D.card ≤ 288*h^2 := by
  have crude := projection_two X D two cover
  by_cases hz : h = 0
  · left; simpa [hz] using crude
  by_cases few : D.card = 2
  · right; rw [few]; omega
  let B := min h ((D.card-1)/2)
  have Bpos : 0 < B := by dsimp [B]; omega
  have hdir : 2*B+1 ≤ D.card := by dsimp [B]; omega
  let w := 2*h/B + 1
  have fit : 2*h ≤ B*w := (Nat.lt_mul_div_succ (2*h) Bpos).le
  have short : B*w ≤ 3*h := calc
    B*w = B*(2*h/B) + B := by dsimp [w]; ring
    _ ≤ 2*h + h := Nat.add_le_add (Nat.mul_div_le ..) (min_le_left ..)
    _ = 3*h := by omega
  have bound := projection_bands X D hdir Bpos (Nat.succ_pos _ : 0 < w) fit cover
  have scaled : X.card*B ≤ 72*h^2 := calc
    X.card*B ≤ (2*B*(2*w)^2)*B := Nat.mul_le_mul_right _ bound
    _ = 8*(B*w)^2 := by ring
    _ ≤ 8*(3*h)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left short _)
    _ = _ := by ring
  by_cases bh : B = h
  · left; apply Nat.le_of_mul_le_mul_right (c := h) _ (Nat.pos_of_ne_zero hz)
    simpa only [bh,sq,mul_assoc] using scaled
  · right
    have ds : D.card ≤ 4*B := by dsimp [B] at bh ⊢; omega
    calc X.card*D.card ≤ X.card*(4*B) := Nat.mul_le_mul_left _ ds
         _ = 4*(X.card*B) := by ring
         _ ≤ 4*(72*h^2) := Nat.mul_le_mul_left _ scaled
         _ = _ := by ring

/-- Scale-normalized version for integer budgets. `K` is a reciprocal
lower bound for the density of slopes. The threshold is only `2*K`. -/
theorem projection_bound (X : Finset (k × k)) (D : Finset k) {K C n : ℕ}
    (hK : 0 < K) (large : 2*K ≤ n) (many : n ≤ K*D.card)
    (cover : ∀ d ∈ D, (X.image (offset d)).card ≤ C*n) :
    X.card ≤ (72*C + 288*K*C^2)*n := by
  have two : 2 ≤ D.card := Nat.le_of_mul_le_mul_left (by simpa only [mul_comm 2 K] using large.trans many) hK
  rcases projection_dichotomy X D two cover with small | small
  · calc X.card ≤ (72*C)*n := small.trans_eq (by ring)
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  · have hn : 0 < n := by omega
    have le : X.card*n ≤ (288*K*C^2*n)*n := calc
      X.card*n ≤ X.card*(K*D.card) := Nat.mul_le_mul_left _ many
      _ = K*(X.card*D.card) := by ring
      _ ≤ K*(288*(C*n)^2) := Nat.mul_le_mul_left _ small
      _ = _ := by ring
    exact (Nat.le_of_mul_le_mul_right le hn).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
end

/-! ## A finite faithful slope-offset chart -/
open Submodule

/-- Two scalar readings, in the same field as the original vector table. -/
structure Chart (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  x : V →ₗ[k] k
  y : V →ₗ[k] k

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
namespace Chart
variable (L : Chart k V)

def point : V →ₗ[k] k × k := L.x.prod L.y

def slope (d : V) : k := L.y d / L.x d

/-- The scalar offset is a linear map, also on point differences. -/
def intercept (d : V) : V →ₗ[k] k := L.y - L.slope d • L.x

theorem intercept_self {d : V} (h : L.x d ≠ 0) : L.intercept d d = 0 := by
  change L.y d - (L.y d/L.x d)*L.x d = 0
  rw [div_mul_cancel₀ _ h,sub_self]

structure FaithfulOn (X D : Finset V) : Prop where
  points : (X : Set V).InjOn L.point
  nonvertical : ∀ d ∈ D, L.x d ≠ 0
  slopes : ∀ d ∈ D, ∀ e ∈ D, L.slope d = L.slope e ↔ d ∈ span k {e}
  offsets : ∀ d ∈ D, ∀ p ∈ X, ∀ q ∈ X, L.intercept d p = L.intercept d q ↔ p-q ∈ span k {d}
end Chart

private theorem avoid_zeros [Infinite k] (S : Finset V) :
    ∃ f : V →ₗ[k] k, ∀ v ∈ S, v ≠ 0 → f v ≠ 0 := by
  let A := S.filter (· ≠ 0)
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := k)
    (fun i : A => (i : V)) (fun i => (mem_filter.mp i.2).2)
  exact ⟨f, fun v hv hn => hf ⟨v,mem_filter.mpr ⟨hv,hn⟩⟩⟩

/-- A **single** linear chart works simultaneously for the finite point
and direction lists. Proportional direction representatives are allowed;
only the zero vector is excluded. Include any further finite differences
whose values must remain distinct in `X` when choosing this chart. -/
theorem exists_chart [Infinite k] (X D : Finset V) (nz : ∀ d ∈ D, d ≠ 0) :
    ∃ L : Chart k V, L.FaithfulOn X D := by
  let T := D ∪ (X ×ˢ X).image (fun p => p.1-p.2)
  have dif {p q : V} (hp : p ∈ X) (hq : q ∈ X) : p-q ∈ T :=
    mem_union_right _ (mem_image_of_mem _ (mk_mem_product hp hq))
  obtain ⟨f,hf⟩ := avoid_zeros (k := k) T
  have nv (d) (hd : d ∈ D) : f d ≠ 0 := hf d (mem_union_left _ hd) (nz d hd)
  let transverse (z : V × V) := z.2 - (f z.2 / f z.1) • z.1
  obtain ⟨g,hg⟩ := avoid_zeros (k := k) ((D ×ˢ T).image transverse)
  let L : Chart k V := ⟨f,g⟩
  have test {d v : V} (hd : d ∈ D) (hv : v ∈ T) : L.intercept d v = 0 ↔ v ∈ span k {d} := by
    constructor
    · intro h
      have he : g (transverse (d,v)) = L.intercept d v := by
        change g (v - (f v / f d) • d) = g v - (g d / f d)*f v
        rw [map_sub,map_smul,smul_eq_mul]; ring
      have z : transverse (d,v) = 0 := by
        by_contra hn
        exact hg _ (mem_image_of_mem _ (mk_mem_product hd hv)) hn (he.trans h)
      exact mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp z).symm⟩
    · intro hm
      obtain ⟨a,rfl⟩ := mem_span_singleton.mp hm
      rw [map_smul,L.intercept_self (nv d hd),smul_zero]
  refine ⟨L,⟨?_,nv,?_,?_⟩⟩
  · intro p hp q hq eq
    have e : f p = f q := congrArg Prod.fst eq
    by_contra ne
    exact hf _ (dif hp hq) (sub_ne_zero.mpr ne) (by rw [map_sub,e,sub_self])
  · intro d hd e he
    change g d/f d = g e/f e ↔ _
    rw [div_eq_iff (nv d hd), ← sub_eq_zero]
    exact test he (mem_union_left _ hd)
  · intro d hd p hp q hq
    rw [← sub_eq_zero, ← map_sub]
    exact test hd (dif hp hq)

/-- In a faithful chart the number of planar scalar offsets is **exactly**
the number of original cosets of the direction, not just bounded by it. -/
theorem Chart.FaithfulOn.offset_card [DecidableEq k] {L : Chart k V} {X D : Finset V}
    (H : L.FaithfulOn X D) {d : V} (hd : d ∈ D) :
    ((X.image L.point).image (offset (L.slope d))).card = (X.image (span k {d}).mkQ).card := by
  let g := liftQSpanSingleton d (L.intercept d) (L.intercept_self (H.nonvertical d hd))
  have eq : (X.image L.point).image (offset (L.slope d)) = (X.image (span k {d}).mkQ).image g := by
    rw [image_image,image_image]; rfl
  rw [eq]; apply card_image_of_injOn
  intro a ha b hb he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  exact (Submodule.Quotient.eq _).mpr ((H.offsets d hd p hp q hq).mp he)

/-- Vector-space client: offsets may be counted directly in the quotient
by each direction. No scalar extension, dimension bound, genericity
hypothesis, or supply of nonvertical input vectors is needed. -/
theorem projection_bound_quotients [LinearOrder k] [IsStrictOrderedRing k]
    (X D : Finset V) {K C n : ℕ}
    (nz : ∀ d ∈ D, d ≠ 0) (distinct : ∀ d ∈ D, ∀ e ∈ D, d ∈ span k {e} → d = e)
    (hK : 0 < K) (large : 2*K ≤ n) (many : n ≤ K*D.card)
    (cover : ∀ d ∈ D, (X.image (span k {d}).mkQ).card ≤ C*n) :
    X.card ≤ (72*C + 288*K*C^2)*n := by
  obtain ⟨L,H⟩ := exists_chart (k := k) X D nz
  have sd : (D.image L.slope).card = D.card := card_image_of_injOn fun d hd e he eq =>
    distinct d hd e he ((H.slopes d hd e he).mp eq)
  have px : (X.image L.point).card = X.card := card_image_of_injOn H.points
  rw [← px]
  apply projection_bound _ (D.image L.slope) hK large (sd.symm ▸ many)
  intro s hs
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
  exact (H.offset_card hd).le.trans (cover d hd)
end E101.Incid
