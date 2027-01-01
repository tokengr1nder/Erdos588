/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Stationary.Cross
public import Submission.E101.Process.Wire
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public noncomputable section

namespace E101.Weld
open Finset Process MeasureTheory
open scoped Classical ENNReal

/-!
# Lattice tiles and their empirical color fractions

`none` means bad and `some b` means good of sign `b`. Fractions count tiles,
not distinct wire colors, and are normalized by **all** tiles in the square.
-/

abbrev Tile := ℤ × ℤ
abbrev Coloring := Tile → Option Bool

/-- The closed index square `z + [-n,n]²` (not a physical square of wires). -/
def square (z : Tile) (n : ℕ) : Finset Tile := Icc (z.1 - n) (z.1 + n) ×ˢ Icc (z.2 - n) (z.2 + n)

theorem mem_square {u z : Tile} {n : ℕ} : u ∈ square z n ↔
    (z.1 - n ≤ u.1 ∧ u.1 ≤ z.1 + n) ∧ (z.2 - n ≤ u.2 ∧ u.2 ≤ z.2 + n) := by
  simp only [square, mem_product, mem_Icc]

@[simp] theorem square_zero (z : Tile) : square z 0 = {z} := by simp_all [square]

@[simp] theorem card_square (z : Tile) (n : ℕ) : (square z n).card = (2*n + 1)^2 := by
  have side (x : ℤ) : (Icc (x - n) (x + n)).card = 2*n + 1 := by rw [Int.card_Icc]; omega
  rw [square, card_product, side, side, pow_two]

theorem card_square_pos (z : Tile) (n : ℕ) : 0 < (square z n).card := by rw [card_square]; positivity

theorem square_mono (z : Tile) {m n : ℕ} (hmn : m ≤ n) : square z m ⊆ square z n := by
  intro u hu
  rw [mem_square] at hu ⊢
  omega

/-- Number of tiles of a *specified* label (including `none`) in the test square. -/
def count (c : Coloring) (z : Tile) (n : ℕ) (a : Option Bool) : ℕ :=
  ((square z n).filter (fun u => c u = a)).card

noncomputable def fraction (c : Coloring) (z : Tile) (n : ℕ) (a : Option Bool) : ℝ :=
  (count c z n a : ℝ) / (square z n).card

@[simp] theorem fraction_zero (c : Coloring) (z : Tile) (a : Option Bool) :
    fraction c z 0 a = if c z = a then 1 else 0 := by
  by_cases h : c z = a <;> simp [fraction, count, filter_singleton, h]

theorem fraction_nonneg (c : Coloring) (z : Tile) (n : ℕ) (a : Option Bool) :
    0 ≤ fraction c z n a := by unfold fraction; positivity

theorem fraction_mul_card (c : Coloring) (z : Tile) (n : ℕ) (a : Option Bool) :
    fraction c z n a * (square z n).card = count c z n a := by
  apply div_mul_cancel₀
  exact_mod_cast (card_square_pos z n).ne'

theorem count_mono (c : Coloring) (z : Tile) (a : Option Bool) {m n : ℕ} (hmn : m ≤ n) :
    count c z m a ≤ count c z n a := card_le_card (filter_subset_filter _ (square_mono z hmn))

/-- Quantitative dilution by going to a larger index square. -/
theorem fraction_le_dilution (c : Coloring) (z : Tile) (a : Option Bool) {m n K : ℕ}
    (hmn : m ≤ n) (hK : (square z n).card ≤ K * (square z m).card) :
    fraction c z m a ≤ K * fraction c z n a := by
  have hpos : (0 : ℝ) < (square z m).card := by exact_mod_cast card_square_pos z m
  have hsize : ((square z n).card : ℝ) ≤ K * (square z m).card := by exact_mod_cast hK
  apply (le_of_mul_le_mul_right · hpos)
  calc
    fraction c z m a * (square z m).card = count c z m a := fraction_mul_card ..
    _ ≤ (count c z n a : ℝ) := by exact_mod_cast count_mono c z a hmn
    _ = fraction c z n a * (square z n).card := (fraction_mul_card ..).symm
    _ ≤ fraction c z n a * (K * (square z m).card) :=
      mul_le_mul_of_nonneg_left hsize (fraction_nonneg ..)
    _ = K * fraction c z n a * (square z m).card := by ring

theorem count_partition (c : Coloring) (z : Tile) (n : ℕ) :
    count c z n (some true) + count c z n (some false) + count c z n none =
      (square z n).card := by
  unfold count
  generalize square z n = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert u s hu ih =>
    have hf (a : Option Bool) : u ∉ s.filter (fun x => c x = a) := fun h => hu (mem_filter.mp h).1
    cases h : c u with
    | none => simp [filter_insert, h, hf, hu]; omega
    | some b => cases b <;> simp [filter_insert, h, hf, hu] <;> omega

theorem fraction_partition (c : Coloring) (z : Tile) (n : ℕ) :
    fraction c z n (some true) + fraction c z n (some false) + fraction c z n none = 1 := by
  have hpos : (0 : ℝ) < (square z n).card := by exact_mod_cast card_square_pos z n
  rw [fraction, fraction, fraction, ← add_div, ← add_div, div_eq_iff hpos.ne', one_mul]
  exact_mod_cast count_partition c z n

/-! # The actual finite drawing and its half-open physical tiles

The lab units are those of `Process.Valid`: speeds in `[-1,1]`, sup-spacing
at least one. The finite bank can be the union of the full offset strips in
the needed halo. It is **not** required to be a four-capped drawing, to have
distinct speeds, or to preserve any unmarked crossing in a later lift.
Tile `z` has lower left corner `s*z`; the offset strip is read at that corner.
-/

structure Patch (W P : Type*) where
  bank : Finset W
  sites : Finset P
  vel : W → ℝ
  off : W → ℝ
  pos : P → ℝ × ℝ
  role : W → Fin 4
  slot : P → Fin 4 → W
  live : ∀ p ∈ sites, ∀ a, slot p a ∈ bank
  port : ∀ p ∈ sites, ∀ a, role (slot p a) = a
  speed : ∀ i ∈ bank, |vel i| ≤ 1
  onWire : ∀ p ∈ sites, ∀ a, (pos p).2 = off (slot p a) + vel (slot p a)*(pos p).1
  separated : ∀ p ∈ sites, ∀ q ∈ sites, p ≠ q → 1 ≤ dist (pos p) (pos q)

/-- One address even for a site or a many-way crossing on the grid boundary. -/
def addr (s : ℕ) (p : ℝ × ℝ) : Tile := (⌊p.1/s⌋, ⌊p.2/s⌋)

def side (s n : ℕ) := (2*n+1)*s

private theorem axis {s : ℕ} (hs : 0 < s) {x : ℝ} {z : ℤ} {n : ℕ}
    (h : z-n ≤ ⌊x/s⌋ ∧ ⌊x/s⌋ ≤ z+n) :
    ((z-n : ℤ) : ℝ)*s ≤ x ∧ x < ((z+n+1 : ℤ) : ℝ)*s := by
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  exact ⟨(le_div_iff₀ hp).mp (Int.le_floor.mp h.1),
    (div_lt_iff₀ hp).mp (Int.floor_lt.mp (show ⌊x/s⌋ < z+n+1 by omega))⟩

private theorem axis_abs {s : ℕ} (hs : 0 < s) {x : ℝ} {z : ℤ} {n : ℕ}
    (h : z-n ≤ ⌊x/s⌋ ∧ ⌊x/s⌋ ≤ z+n) : |x-(z:ℝ)*s| ≤ side s n := by
  obtain ⟨a,b⟩ := axis hs h
  push_cast at a b
  simp only [side,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) n,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) s)]

theorem within {s n : ℕ} (hs : 0 < s) {q : ℝ × ℝ} {z : Tile} (h : addr s q ∈ square z n) :
    |q.1-(z.1:ℝ)*s| ≤ side s n ∧ |q.2-(z.2:ℝ)*s| ≤ side s n :=
  ⟨axis_abs hs (mem_square.mp h).1,axis_abs hs (mem_square.mp h).2⟩

namespace Patch
variable {W P : Type*} (D : Patch W P)

def rows (s : ℕ) (z : Tile) := D.sites.filter fun p => addr s (D.pos p) = z

def wires (A : ℝ) (s : ℕ) (z : Tile) := D.bank.filter fun i =>
  |D.off i + D.vel i*((z.1:ℝ)*s) - (z.2:ℝ)*s| ≤ A*s

def On (q : ℝ × ℝ) (i : W) : Prop := q.2 = D.off i + D.vel i*q.1

theorem offset_bound {s n : ℕ} (hs : 0 < s) {z : Tile} {q : ℝ × ℝ} (hq : addr s q ∈ square z n)
    {i : W} (hi : i ∈ D.bank) (hit : D.On q i) :
    |D.off i + D.vel i*((z.1:ℝ)*s) - (z.2:ℝ)*s| ≤ 2 * side s n := by
  obtain ⟨t,y⟩ := within hs hq
  calc _ = |(q.2-(z.2:ℝ)*s) - D.vel i*(q.1-(z.1:ℝ)*s)| := by rw [hit]; ring_nf
       _ ≤ |q.2-(z.2:ℝ)*s| + |D.vel i*(q.1-(z.1:ℝ)*s)| := abs_sub ..
       _ ≤ side s n + 1 * side s n := add_le_add y (by rw [abs_mul]; gcongr; exact D.speed i hi)
       _ = _ := by ring

theorem listed {A : ℝ} (hA : 2 ≤ A) {s : ℕ} (hs : 0 < s) {q : ℝ × ℝ} {i : W}
    (hi : i ∈ D.bank) (hit : D.On q i) : i ∈ D.wires A s (addr s q) := by
  refine mem_filter.mpr ⟨hi,?_⟩
  have h := D.offset_bound hs (z := addr s q) (n := 0) (by simp) hi hit
  simpa [side] using h.trans (by simp [side]; gcongr : 2*(side s 0 : ℝ) ≤ A*s)

theorem slot_listed {A : ℝ} (hA : 2 ≤ A) {s : ℕ} (hs : 0 < s) {z : Tile} {p : P}
    (hp : p ∈ D.rows s z) (a : Fin 4) : D.slot p a ∈ D.wires A s z := by
  obtain ⟨h,e⟩ := mem_filter.mp hp
  exact e ▸ D.listed hA hs (D.live p h a) (D.onWire p h a)

/-- A whole wire has at most `L` separated sites in a physical square of
integer side `L`. Count the half-open *unit time bins*, not tile visits. -/
theorem wire_load {s n : ℕ} (hs : 0 < s) {z : Tile} {F : Finset P} {i : W}
    (hi : i ∈ D.bank) (sub : F ⊆ D.sites) (box : ∀ p ∈ F, addr s (D.pos p) ∈ square z n)
    (hits : ∀ p ∈ F, D.On (D.pos p) i) : F.card ≤ side s n := by
  let bins := Ico ((z.1-n)*(s:ℤ)) ((z.1+n+1)*(s:ℤ))
  have range' (p) (hp : p ∈ F) : ⌊(D.pos p).1⌋ ∈ bins := by
    obtain ⟨l,r⟩ := axis hs (mem_square.mp (box p hp)).1
    exact mem_Ico.mpr ⟨Int.le_floor.mpr (by push_cast at *; exact l),
      Int.floor_lt.mpr (by push_cast at *; exact r)⟩
  have inj : Set.InjOn (fun p => ⌊(D.pos p).1⌋) F := by
    intro p hp q hq eqn
    by_contra ne
    have lb := D.separated p (sub hp) q (sub hq) ne
    have ht : |(D.pos p).1-(D.pos q).1| < 1 := Process.abs_sub_lt_one_of_floor_eq eqn
    have hh : |(D.pos p).2-(D.pos q).2| < 1 := calc
      _ = |D.vel i| * |(D.pos p).1-(D.pos q).1| := by rw [hits p hp,hits q hq,← abs_mul]; ring_nf
      _ ≤ 1 * |(D.pos p).1-(D.pos q).1| := by gcongr; exact D.speed _ hi
      _ < _ := by simpa using ht
    exact (not_lt_of_ge lb) (max_lt ht hh)
  apply (card_le_card_of_injOn _ range' inj).trans
  simp only [bins,Int.card_Ico,side]
  rw [show (z.1+n+1)*(s:ℤ)-(z.1-n)*s = (2*(n:ℤ)+1)*s by ring]
  simp

/-- Inverse gap in integer units; `4 ≤ d*gap` suffices. Only the two
indicated ports are compared; parallel names inside a port are legal. -/
def PortGap (d : ℕ) : Prop := ∀ i ∈ D.bank, D.role i = 0 → ∀ j ∈ D.bank, D.role j = 1 →
  4 ≤ (d:ℝ)*|D.vel i-D.vel j|

def cross (ij : W × W) := Stationary.crossPoint (D.vel ij.1) (D.vel ij.2) (D.off ij.1) (D.off ij.2)

def radius (d n : ℕ) := (d+2)*(2*n+1)

private theorem axis_addr {s k : ℕ} (hs : 0 < s) {x : ℝ} {z : ℤ}
    (hd : |x-(z:ℝ)*s| ≤ (k:ℝ)*s) : z-k ≤ ⌊x/s⌋ ∧ ⌊x/s⌋ ≤ z+k := by
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  obtain ⟨l,r⟩ := abs_le.mp hd
  constructor
  · apply Int.le_floor.mpr; rw [le_div_iff₀ hp]; push_cast; linarith
  · apply Int.le_of_lt_add_one; apply Int.floor_lt.mpr; rw [div_lt_iff₀ hp]; push_cast; nlinarith

/-- Two possibly different sites in the original square supply two whole
wires. Their *unmarked* intersection is assigned to the enlarged square. -/
theorem cross_addr {d s n : ℕ} (gap : D.PortGap d) (hs : 0 < s) {z : Tile} {p q : ℝ × ℝ}
    (hp : addr s p ∈ square z n) (hq : addr s q ∈ square z n)
    {i j : W} (hi : i ∈ D.bank) (ri : D.role i = 0) (hj : j ∈ D.bank) (rj : D.role j = 1)
    (hit : D.On p i) (hit' : D.On q j) : addr s (D.cross (i,j)) ∈ square z (radius d n) := by
  let t := (z.1:ℝ)*s; let y := (z.2:ℝ)*s; let L : ℝ := side s n
  let a := D.off i + D.vel i*t-y; let b := D.off j + D.vel j*t-y
  have ha : |a| ≤ 2*L := D.offset_bound hs hp hi hit
  have hb : |b| ≤ 2*L := D.offset_bound hs hq hj hit'
  have hgap := gap i hi ri j hj rj
  have ne : D.vel i ≠ D.vel j := by rintro he; norm_num [he] at hgap
  let c := D.cross (i,j)
  obtain ⟨e,f⟩ : D.On c i ∧ D.On c j := Stationary.crossPoint_solves ne _ _
  have hg : 0 < |D.vel i-D.vel j| := abs_pos.mpr (sub_ne_zero.mpr ne)
  have prod : |c.1-t| * |D.vel i-D.vel j| = |b-a| := by
    rw [← abs_mul]; congr 1; dsimp [a,b]; change c.2 = _ at e f; linear_combination f-e
  have ct : |c.1-t| ≤ (d:ℝ)*L := by
    apply le_of_mul_le_mul_right _ hg
    calc _ = |b-a| := prod
         _ ≤ 2*L + 2*L := (abs_sub ..).trans (add_le_add hb ha)
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hgap (show 0 ≤ L by positivity)]
  have cy : |c.2-y| ≤ ((d:ℝ)+2)*L := calc
    _ = |a + D.vel i*(c.1-t)| := by rw [e]; dsimp [a]; ring_nf
    _ ≤ |a| + |D.vel i| * |c.1-t| := by rw [← abs_mul]; exact abs_add_le ..
    _ ≤ 2*L + 1*((d:ℝ)*L) := add_le_add ha (mul_le_mul (D.speed _ hi) ct (abs_nonneg _) zero_le_one)
    _ = _ := by ring
  have scale : ((d:ℝ)+2)*L = (radius d n : ℝ)*s := by simp [radius,L,side]; ring
  apply mem_square.mpr
  exact ⟨axis_addr hs (ct.trans (by rw [← scale]; nlinarith [show 0 ≤ L by positivity])),
    axis_addr hs (cy.trans_eq scale)⟩
end Patch

/-! # Finite physical adapter to `Process.Valid`

Use canonical whole-name flags on a finite (halo-complete) bank. Validity
alone supplies the port separation, packing, and incidence of named slots.
There is no global simplicity or four-cap requirement at unmarked sites. -/

section
variable {x : Code} {δ : ℝ} (h : Valid δ x) (pos : 0 < δ) (P : Finset Cell) (B : Finset Flag)
  (live : ∀ p ∈ P, x.live p = true) (rep : ∀ i ∈ B, isRep x i)
  (inside : ∀ p ∈ P, ∀ j, repOf x (p,j) ∈ B)

def fromCode : Patch Flag Cell where
  sites := P
  bank := B
  vel := x.vel
  off := x.off
  pos := x.pos
  role := Prod.snd
  slot p j := repOf x (p,j)
  live := inside
  port p hp j := (h.role_of_same pos (h.nameLaw.same_repOf (i := (p,j)) (live p hp))).symm
  speed i _ := abs_le.mpr ((x.1 i.1).2.2 i.2).property
  onWire p hp j := by
    obtain ⟨_,_,v,o⟩ := h.same_data (h.nameLaw.same_repOf (i := (p,j)) (live p hp))
    rw [← v,← o,Code.off]; ring
  separated p hp q hq ne := h.separated (live p hp) (live q hq) ne

include rep in
/-- The physical port-gap constant is fixed by the law, not a minimum
speed difference calculated after looking at a crop. -/
theorem fromCode_gap (d : ℕ) (hd : 4 ≤ (d:ℝ)*δ) : (fromCode h pos P B live inside).PortGap d := by
  intro i hi ri j hj rj
  have lt : i.2 < j.2 := by change i.2 = 0 at ri; change j.2 = 1 at rj; rw [ri,rj]; decide
  have gap := h.cross_vel (rep _ hi).1 (rep _ hj).1 lt
  exact hd.trans (mul_le_mul_of_nonneg_left (show δ ≤ |x.vel i-x.vel j| by linarith [neg_le_abs (x.vel i-x.vel j)]) (Nat.cast_nonneg _))

/-- Local finiteness in origin offset strips gives the full translated list;
a representative far from the observing tile is not omitted. -/
theorem finite_offset_list (x : Code) (loc : ∀ M : ℝ, {i : Flag | isRep x i ∧ |x.off i| < M}.Finite)
    (t y w : ℝ) : {i : Flag | isRep x i ∧ |x.off i+x.vel i*t-y| ≤ w}.Finite := by
  apply (loc (w+|t|+|y|+1)).subset; intro i hi
  refine ⟨hi.1,?_⟩
  have speed : |x.vel i| ≤ 1 := abs_le.mpr ((x.1 i.1).2.2 i.2).property
  have prod : |x.vel i*t| ≤ |t| := by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right speed (abs_nonneg t)
  calc |x.off i| = |(x.off i+x.vel i*t-y) - x.vel i*t + y| := by ring_nf
       _ ≤ |x.off i+x.vel i*t-y| + |x.vel i*t| + |y| := (abs_add_le ..).trans (add_le_add_left (abs_sub ..) _)
       _ < _ := by linarith only [hi.2,prod]
end

/-! ## A finite bank complete on every specified physical halo tile -/

private theorem cell_range {p u : ℤ} {s : ℕ} (hs : 0 < s) {l : ℝ} (hl : l ∈ Set.Icc (0:ℝ) 1)
    (h : ⌊((p:ℝ)+l)/s⌋ = u) : p ∈ Icc (u*s-1) ((u+1)*s) := by
  have pos : (0:ℝ) < s := Nat.cast_pos.mpr hs
  obtain ⟨lo,hi⟩ := Int.floor_eq_iff.mp h
  have a := (le_div_iff₀ pos).mp lo; have b := (div_lt_iff₀ pos).mp hi
  apply mem_Icc.mpr; constructor <;> apply (Int.cast_le (R := ℝ)).mp <;> push_cast <;> linarith [hl.1,hl.2]

private theorem finite_rows (x : Code) {s : ℕ} (hs : 0 < s) (u : Weld.Tile) :
    {p : Cell | x.live p = true ∧ addr s (x.pos p) = u}.Finite := by
  apply ((Set.finite_Icc (u.1*(s:ℤ)-1) ((u.1+1)*s)).prod (Set.finite_Icc (u.2*(s:ℤ)-1) ((u.2+1)*s))).subset
  intro p hp
  exact ⟨mem_Icc.mp (cell_range hs ((x.1 p).2.1.1).property (congrArg Prod.fst hp.2)),
    mem_Icc.mp (cell_range hs ((x.1 p).2.1.2).property (congrArg Prod.snd hp.2))⟩

/-- The anonymous crop is not a capped approximant: it has the actual
representative names, straight wires, incidence and exact half-open physical
tile counts on the whole requested finite set. `loc` is the pointwise
conclusion of `ae_locallyFinite_reps` from the strip first moments. -/
theorem complete_crop {x : Code} {δ : ℝ} (valid : Valid δ x) (pos : 0 < δ)
    (loc : ∀ M : ℝ, {i : Flag | isRep x i ∧ |x.off i| < M}.Finite)
    (A : ℝ) {s : ℕ} (hs : 0 < s) (H : Finset Weld.Tile) :
    ∃ D : Patch Flag Cell, D.pos = x.pos ∧ D.vel = x.vel ∧ D.off = x.off ∧
      D.role = Prod.snd ∧ (∀ p j, D.slot p j = repOf x (p,j)) ∧
      (∀ d : ℕ, 4 ≤ (d:ℝ)*δ → D.PortGap d) ∧ (∀ i ∈ D.bank, isRep x i) ∧
      ∀ u ∈ H, (D.rows s u : Set Cell) = {p | x.live p = true ∧ addr s (x.pos p) = u} ∧
        (D.wires A s u : Set Flag) = {i | isRep x i ∧ |x.off i + x.vel i*((u.1:ℝ)*s)-(u.2:ℝ)*s| ≤ A*s} := by
  let rows u := (finite_rows x hs u).toFinset
  let wires (u : Weld.Tile) := (finite_offset_list x loc ((u.1:ℝ)*s) ((u.2:ℝ)*s) (A*s)).toFinset
  let P := H.biUnion rows
  have live (p) (hp : p ∈ P) : x.live p = true := by
    obtain ⟨u,_,hr⟩ := mem_biUnion.mp hp; exact ((Set.Finite.mem_toFinset _).mp hr).1
  let B := H.biUnion wires ∪ P.biUnion (fun p => univ.image (fun j => repOf x (p,j)))
  have hits (p) (hp : p ∈ P) (j : Role) : repOf x (p,j) ∈ B :=
    mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ (mem_univ _)⟩)
  have names (i) (hi : i ∈ B) : isRep x i := by
    rcases mem_union.mp hi with a | a
    · obtain ⟨u,_,hr⟩ := mem_biUnion.mp a; exact ((Set.Finite.mem_toFinset _).mp hr).1
    · obtain ⟨p,hp,hr⟩ := mem_biUnion.mp a; obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      exact valid.nameLaw.isRep_repOf (live p hp)
  let D := fromCode valid pos P B live hits
  refine ⟨D,rfl,rfl,rfl,rfl,fun _ _ => rfl,fromCode_gap valid pos P B live names hits,names,?_⟩
  intro u hu; constructor
  · ext p; constructor
    · intro hp; obtain ⟨h,e⟩ := mem_filter.mp hp; exact ⟨live p h,e⟩
    · intro hp; exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨u,hu,(Set.Finite.mem_toFinset _).mpr hp⟩,hp.2⟩
  · ext i; constructor
    · intro hi; obtain ⟨h,e⟩ := mem_filter.mp hi; exact ⟨names i h,e⟩
    · intro hi; exact mem_filter.mpr ⟨mem_union_left _ (mem_biUnion.mpr ⟨u,hu,(Set.Finite.mem_toFinset _).mpr hi⟩),hi.2⟩

/-! ## Emission from all-four rows on finite physical tiles -/

namespace Patch
variable {W P : Type*} {D : Patch W P} {A : ℝ} {s N e r : ℕ} {G : Tile → Bool}

/-- `r` is the desired *net* good row count. `e*s` covers all rows touching
one of at most `e` exceptional names (a wire has at most `s` sites here). -/
structure Quality (D : Patch W P) (A : ℝ) (s : ℕ) (G : Tile → Bool) (r N e : ℕ) : Prop where
  width : 2 ≤ A
  size : 0 < s
  rows_le : ∀ u, G u = true → r + e*s ≤ (D.rows s u).card
  wires_le : ∀ u, G u = true → (D.wires A s u).card ≤ N

/-- Chosen *after* the good tiles, the budget, and both seed centers. All
wires on the whole offset list are tested, not just marked flags. -/
structure Test (D : Patch W P) (A : ℝ) (s : ℕ) (G : Tile → Bool) (e : ℕ) where
  E : W → Bool
  sign : Tile → Bool
  few : ∀ u, G u = true → ((D.wires A s u).filter fun i => E i ≠ sign u).card ≤ e

variable (Q : D.Quality A s G r N e) (T : D.Test A s G e)

def Test.color : Coloring := fun u => if G u then some (T.sign u) else none

theorem Test.of_color {u b} (h : T.color u = some b) : G u = true ∧ T.sign u = b := by
  cases hg : G u <;> simp_all [Test.color]

def Test.pureRows (u : Tile) := (D.rows s u).filter fun p => ∀ a, T.E (D.slot p a) = T.sign u

include Q in
/-- Charge a failed row only once, even if several flags fail. -/
theorem pureRows_lower {u : Tile} (hg : G u = true) : r ≤ (T.pureRows u).card := by
  let F := (D.rows s u).filter fun p => ¬ ∀ a, T.E (D.slot p a) = T.sign u
  let X := (D.wires A s u).filter fun i => T.E i ≠ T.sign u
  let L (i : W) := (D.rows s u).filter fun p => D.On (D.pos p) i
  have hsub : F ⊆ X.biUnion L := by
    intro p hp; obtain ⟨hp,fail⟩ := mem_filter.mp hp
    obtain ⟨a,ha⟩ := not_forall.mp fail
    exact mem_biUnion.mpr ⟨D.slot p a, mem_filter.mpr ⟨D.slot_listed Q.width Q.size hp a,ha⟩,
      mem_filter.mpr ⟨hp,D.onWire p (mem_filter.mp hp).1 a⟩⟩
  have loss : F.card ≤ e*s := by
    refine (card_le_card hsub).trans ((card_biUnion_le_card_mul X L s ?_).trans
      (Nat.mul_le_mul_right s (T.few u hg)))
    intro i hi
    have bound := D.wire_load (n := 0) (z := u) (F := L i) Q.size
      (mem_filter.mp (mem_filter.mp hi).1).1
      (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1)
      (fun p hp => by simpa using (mem_filter.mp (mem_filter.mp hp).1).2)
      (fun p hp => (mem_filter.mp hp).2)
    simpa [side] using bound
  have part : (T.pureRows u).card + F.card = (D.rows s u).card := card_filter_add_card_filter_not ..
  have enough := Q.rows_le u hg
  omega

def Test.tiles (z : Tile) (n : ℕ) (b : Bool) := (square z n).filter fun u => T.color u = some b

def Test.sourceRows (z : Tile) (n : ℕ) (b : Bool) := (T.tiles z n b).biUnion T.pureRows

def Test.emit (z : Tile) (n : ℕ) (b : Bool) (a : Fin 4) := (T.sourceRows z n b).image fun p => D.slot p a

theorem Test.source_spec {z n b p} (hp : p ∈ T.sourceRows z n b) :
    p ∈ D.sites ∧ addr s (D.pos p) ∈ square z n ∧ ∀ a, T.E (D.slot p a) = b := by
  obtain ⟨u,hu,hr⟩ := mem_biUnion.mp hp
  obtain ⟨hz,c⟩ := mem_filter.mp hu
  obtain ⟨hr,all⟩ := mem_filter.mp hr
  obtain ⟨hs,eq⟩ := mem_filter.mp hr
  exact ⟨hs,eq ▸ hz,fun a => (all a).trans (T.of_color c).2⟩

theorem Test.emit_spec {z n b a i} (hi : i ∈ T.emit z n b a) :
    i ∈ D.bank ∧ D.role i = a ∧ T.E i = b ∧
    ∃ p : ℝ × ℝ, addr s p ∈ square z n ∧ D.On p i := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨hs,hz,h⟩ := T.source_spec hp
  exact ⟨D.live _ hs _,D.port _ hs _,h _,D.pos p,hz,D.onWire _ hs _⟩

/-- The tiles of a patch have disjoint rows, even after any thinning within tiles. -/
theorem rows_lower (I : Finset Tile) (F : Tile → Finset P) (sub : ∀ u, F u ⊆ D.rows s u)
    (low : ∀ u ∈ I, r ≤ (F u).card) : r*I.card ≤ (I.biUnion F).card := by
  have dis : (I : Set Tile).PairwiseDisjoint F := by
    intro u _ v _ ne; apply disjoint_left.mpr; intro p hu hv
    exact ne ((mem_filter.mp (sub u hu)).2.symm.trans (mem_filter.mp (sub v hv)).2)
  rw [card_biUnion dis,Nat.mul_comm]
  exact card_nsmul_le_sum I _ _ low

include Q in
/-- Lower bound on the supply of actual wires in *each specified port*. The
sites in different tiles are disjoint, and each wire pays once per site. -/
theorem emission (z : Tile) (n : ℕ) (b : Bool) (a : Fin 4) :
    r * count T.color z n (some b) ≤ side s n * (T.emit z n b a).card := by
  let F := T.sourceRows z n b
  refine le_trans (rows_lower (D := D) (s := s) (T.tiles z n b) T.pureRows (fun _ => filter_subset ..)
    (fun u hu => pureRows_lower Q T (T.of_color (mem_filter.mp hu).2).1)) ?_
  refine card_le_mul_card_image (f := fun p => D.slot p a) F _ (fun i hi => ?_)
  exact D.wire_load Q.size (T.emit_spec hi).1 (fun p h => (T.source_spec (mem_filter.mp h).1).1)
    (fun p h => (T.source_spec (mem_filter.mp h).1).2.1)
    (fun p h => (mem_filter.mp h).2 ▸ D.onWire p (T.source_spec (mem_filter.mp h).1).1 a)
end Patch

/-! ## Deterministic amplification of the good seed sign -/
/-- Write `p,q` for the two good fractions. The product cutoff is the strict
one in the note; a crossing estimate `p*q ≤ δ` suffices if `δ` is below it. -/
structure ScaleTest (c : Coloring) (z : Tile) (n : ℕ) (η γ : ℝ) : Prop where
  bad_le : fraction c z n none ≤ η
  mixed_lt : fraction c z n (some true) * fraction c z n (some false) < γ * ((1 - η) / 2)

/-- On one tested square some good sign is scarce. Indeed if both fractions
exceeded or equalled `γ`, we would have `2pq ≥ γ(p+q) ≥ γ(1-η)`. -/
theorem ScaleTest.minority {c z n η γ} (t : ScaleTest c z n η γ) (hγ : 0 ≤ γ) :
    fraction c z n (some true) < γ ∨ fraction c z n (some false) < γ := by
  by_contra! h
  have hsum : 1 - η ≤ fraction c z n (some true) + fraction c z n (some false) := by
    linarith [t.bad_le, fraction_partition c z n]
  nlinarith only [t.mixed_lt, mul_le_mul_of_nonneg_left hsum hγ,
    mul_le_mul_of_nonneg_left h.2 (fraction_nonneg c z n (some true)),
    mul_le_mul_of_nonneg_right h.1 (fraction_nonneg c z n (some false))]

/-- A sign already occupying at least `γ` must occupy all but `η+γ`. -/
theorem ScaleTest.amplify {c z n η γ} (t : ScaleTest c z n η γ) (hγ : 0 ≤ γ)
    {b : Bool} (hb : γ ≤ fraction c z n (some b)) :
    1 - η - γ ≤ fraction c z n (some b) := by
  rcases t.minority hγ with h | h <;> cases b <;>
    linarith [t.bad_le, fraction_partition c z n]

/-! ## Opposite-seed obstruction in a finite crop -/

/-- If the centers have sup-distance at most `n`, each coordinate intersection
contains a segment of `n+1` consecutive integers. -/
theorem overlap_card_lower {z w : Tile} {n : ℕ} (hw : w ∈ square z n) :
    (n+1)^2 ≤ (square z n ∩ square w n).card := by
  let x := min z.1 w.1
  let y := min z.2 w.2
  let box := Icc x (x + n) ×ˢ Icc y (y + n)
  have hbox : box ⊆ square z n ∩ square w n := by
    intro u hu
    rw [mem_square] at hw
    simp only [box, mem_product, mem_Icc, x, y] at hu
    simp only [mem_inter, mem_square]
    omega
  have side (a : ℤ) : (Icc a (a + n)).card = n+1 := by rw [Int.card_Icc]; omega
  calc
    (n+1)^2 = box.card := by simp only [box, card_product, side, pow_two]
    _ ≤ _ := card_le_card hbox

theorem quarter_le_overlap {z w : Tile} {n : ℕ} (hw : w ∈ square z n) :
    (square z n).card ≤ 4 * (square z n ∩ square w n).card := by
  calc
    _ = (2*n+1)^2 := card_square ..
    _ ≤ 4 * (n+1)^2 := by ring_nf; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (overlap_card_lower hw)

/-- With distinct labels, every point of the overlap misses at least one of
the labels. This is a count of the actual filtered sets, not independence. -/
theorem overlap_charge (c : Coloring) (z w : Tile) (n : ℕ) {a b : Option Bool} (hab : a ≠ b) :
    (square z n ∩ square w n).card + count c z n a + count c w n b ≤
      (square z n).card + (square w n).card := by
  have hsub : square z n ∩ square w n ⊆
      (square z n).filter (fun u => ¬ c u = a) ∪ (square w n).filter (fun u => ¬ c u = b) := by grind
  have hi := (card_le_card hsub).trans (card_union_le ..)
  have hz := card_filter_add_card_filter_not (s := square z n) (fun u => c u = a)
  have hw := card_filter_add_card_filter_not (s := square w n) (fun u => c u = b)
  unfold count
  omega

/-- For centers at distance at most `n`, two labels each missing at most an
`e`-fraction of their own square agree as soon as `2*e < 1/4`. -/
theorem labels_eq_of_dense_squares {c : Coloring} {z w : Tile} {n : ℕ} {a b : Option Bool}
    (hnear : w ∈ square z n) {e : ℝ} (he : 2*e < 1/4)
    (hz : 1 - e ≤ fraction c z n a) (hw : 1 - e ≤ fraction c w n b) : a = b := by
  by_contra hne
  have same : (square w n).card = (square z n).card := by simp only [card_square]
  have hzpos : (0 : ℝ) < (square z n).card := by exact_mod_cast card_square_pos z n
  have hwpos : (0 : ℝ) < (square w n).card := by rwa [same]
  have hquarter : ((square z n).card : ℝ) ≤ 4 * (square z n ∩ square w n).card := by
    exact_mod_cast quarter_le_overlap hnear
  have hcharge : ((square z n ∩ square w n).card : ℝ) + count c z n a + count c w n b ≤
      ((square z n).card : ℝ) + (square w n).card := by exact_mod_cast overlap_charge c z w n hne
  have hzc := mul_le_mul_of_nonneg_right hz hzpos.le
  have hwc := mul_le_mul_of_nonneg_right hw hwpos.le
  rw [fraction_mul_card] at hzc hwc
  rw [same] at hcharge hwc
  nlinarith only [hquarter, hcharge, hzc, hwc, mul_lt_mul_of_pos_right he hzpos]

theorem mem_square_of_common_crop {o z w : Tile} {R n : ℕ} (hz : z ∈ square o R)
    (hw : w ∈ square o R) (hn : 2*R ≤ n) : w ∈ square z n := by
  rw [mem_square] at hz hw ⊢
  omega

/-- The singleton and dyadic subfamily of test radii. -/
def TestRadius (R n : ℕ) : Prop := n ≤ 4*R ∧ (n = 0 ∨ ∃ j : ℕ, n = 2^j)

/-! ## Passing a common bad-list budget to the color test -/

/-- The centered empirical budget (2) at *every* index radius through `K`.
For the note's enlargement one takes `K = D*R`. -/
def BudgetSeed (Y : Tile → ℝ) (z : Tile) (K : ℕ) (η : ℝ) : Prop :=
  ∀ n ≤ K, (∑ u ∈ square z n, Y u) / (square z n).card ≤ η

theorem BudgetSeed.bad_le {Y : Tile → ℝ} {c : Coloring} {z : Tile} {K n : ℕ} {η : ℝ}
    (seed : BudgetSeed Y z K η) (hn : n ≤ K)
    (hdom : ∀ u ∈ square z n, (if c u = none then (1 : ℝ) else 0) ≤ Y u) :
    fraction c z n none ≤ η := by
  apply le_trans ?_ (seed n hn)
  unfold fraction count
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [natCast_card_filter]
  exact sum_le_sum hdom

/-! ## A finite halo bill trims all centered radii at once -/

def seeds (Y : Tile → ℝ) (o : Tile) (R K : ℕ) (η : ℝ) := (square o R).filter fun z => BudgetSeed Y z K η

private theorem nested_square {o z u : Tile} {R k K : ℕ} (hz : z ∈ square o R)
    (hu : u ∈ square z k) (hk : k ≤ K) : u ∈ square o (R+K) := by rw [mem_square] at *; push_cast; omega

/-- The total halo weight, not just its number of bad tiles, pays for every
center failing at *some* radius ≤ K. The constant 9 is independent of K. -/
theorem maximal_bill (Y : Tile → ℝ) (o : Tile) (R K : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hn : ∀ u ∈ square o (R+K), 0 ≤ Y u) :
    η * ((square o R).card - ((seeds Y o R K η).card : ℝ)) ≤ 9 * ∑ u ∈ square o (R+K), Y u := by
  let F := (square o R).filter fun z => ¬ BudgetSeed Y z K η
  have witness (z) (hz : z ∈ F) : ∃ n ≤ K, η*(square z n).card ≤ ∑ u ∈ square z n, Y u := by
    have h := (mem_filter.mp hz).2
    simp only [BudgetSeed,not_forall,not_le] at h
    obtain ⟨k,hk,h⟩ := h
    exact ⟨k,hk,((lt_div_iff₀ (Nat.cast_pos.mpr (card_square_pos z k))).mp h).le⟩
  let r z := if h : z ∈ F then (witness z h).choose else 0
  have hr {z} (hz : z ∈ F) : r z ≤ K ∧ η*(square z (r z)).card ≤ ∑ u ∈ square z (r z), Y u := by
    simpa only [r,dite_eq_left hz] using (witness z hz).choose_spec
  obtain ⟨U,hU,dis,cover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun z => (square z (r z) : Set Tile)) (F : Set Tile) (fun z => (r z : ℝ)) 2 (by norm_num)
    (fun _ _ => Nat.cast_nonneg _) K (fun _ hz => Nat.cast_le.mpr (hr hz).1)
    (fun z _ => ⟨z,mem_square.mpr (by omega)⟩)
  let H := (F.finite_toSet.subset hU).toFinset
  have memH {z} : z ∈ H ↔ z ∈ U := Set.Finite.mem_toFinset _
  have ha : F ⊆ H.biUnion (fun z => square z (3*r z)) := by
    intro z hz
    obtain ⟨v,hv,⟨w,hw,hv'⟩,hle⟩ := cover z hz
    have hle' : r z ≤ 2*r v := by exact_mod_cast hle
    refine mem_biUnion.mpr ⟨v,memH.mpr hv,?_⟩
    have ha := mem_square.mp hw; have hb := mem_square.mp hv'; rw [mem_square]; push_cast; omega
  have hd : (H : Set Tile).PairwiseDisjoint fun v => square v (r v) := by
    intro i hi j hj ne
    exact disjoint_coe.mp (dis (memH.mp hi) (memH.mp hj) ne)
  have hb : H.biUnion (fun v => square v (r v)) ⊆ square o (R+K) := by
    intro u hu; obtain ⟨v,hv,he⟩ := mem_biUnion.mp hu
    have hv' := hU (memH.mp hv)
    exact nested_square (mem_filter.mp hv').1 he (hr hv').1
  have count' : F.card ≤ 9 * ∑ v ∈ H, (square v (r v)).card := calc
    _ ≤ _ := (card_le_card ha).trans card_biUnion_le
    _ ≤ ∑ v ∈ H, 9 * (square v (r v)).card := sum_le_sum fun v _ => by simp only [card_square]; ring_nf; omega
    _ = _ := (mul_sum ..).symm
  have bill : ∑ v ∈ H, η*(square v (r v)).card ≤ ∑ u ∈ square o (R+K), Y u := calc
    _ ≤ ∑ v ∈ H, ∑ u ∈ square v (r v), Y u := sum_le_sum fun v hv => (hr (hU (memH.mp hv))).2
    _ = _ := (sum_biUnion hd).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hb fun u hu _ => hn u hu
  have part : (seeds Y o R K η).card + F.card = (square o R).card := card_filter_add_card_filter_not ..
  have part' : ((square o R).card : ℝ) - (seeds Y o R K η).card = F.card := by exact_mod_cast
    (show ((square o R).card : ℤ) - (seeds Y o R K η).card = F.card by omega)
  have cr : (F.card:ℝ) ≤ 9 * ∑ v ∈ H, ((square v (r v)).card:ℝ) := by exact_mod_cast count'
  rw [part',← mul_sum] at *
  nlinarith only [mul_le_mul_of_nonneg_left cr hη,bill]

/-- Producer interface: a single small uncolored bill, normalized by the
*central* population. In particular it works with a Markov estimate on the
halo sum; there is no probabilistic choice per prime or per radius. -/
theorem many_seeds (Y : Tile → ℝ) (o : Tile) (R K : ℕ) {η τ : ℝ} (hη : 0 < η)
    (hn : ∀ u ∈ square o (R+K), 0 ≤ Y u)
    (small : 9 * ∑ u ∈ square o (R+K), Y u ≤ η * (τ * (square o R).card)) :
    (1-τ)*(square o R).card ≤ (seeds Y o R K η).card := by
  have h := le_of_mul_le_mul_left ((maximal_bill Y o R K hη.le hn).trans small) hη
  linarith

/-! ## The mixed-pair bill producing the product test -/

namespace Patch
variable {W P : Type*} (D : Patch W P)

def ports (a : Fin 4) := D.bank.filter fun i => D.role i = a

def contacts (s : ℕ) (u : Tile) := ((D.ports 0) ×ˢ (D.ports 1)).filter fun ij => addr s (D.cross ij) = u

def weight (s : ℕ) (G : Tile → Bool) (u : Tile) : ℝ :=
  if G u then 0 else 1 + (D.contacts s u).card / (s:ℝ)^2

theorem weight_nn (s : ℕ) (G : Tile → Bool) (u : Tile) : 0 ≤ D.weight s G u := by
  unfold weight; split <;> positivity

variable {D} {s N e r d : ℕ} {A η : ℝ} {G : Tile → Bool}
variable (Q : D.Quality A s G r N e) (T : D.Test A s G e)

def Test.mixed (s : ℕ) (u : Tile) := (D.contacts s u).filter fun ij => T.E ij.1 = true ∧ T.E ij.2 = false

include Q in
theorem mixed_good (gap : D.PortGap d) {u} (h : G u = true) : (T.mixed s u).card ≤ N*e := by
  let B := D.wires A s u
  let X := B.filter fun i => T.E i ≠ T.sign u
  have hx (ij) (hp : ij ∈ T.mixed s u) : ij.1 ∈ B ∧ ij.2 ∈ B ∧ T.E ij.1 = true ∧ T.E ij.2 = false := by
    obtain ⟨hc,he⟩ := mem_filter.mp hp; obtain ⟨hab,ha⟩ := mem_filter.mp hc
    obtain ⟨i,j⟩ := mem_product.mp hab
    obtain ⟨hi,ri⟩ := mem_filter.mp i; obtain ⟨hj,rj⟩ := mem_filter.mp j
    have ne : D.vel ij.1 ≠ D.vel ij.2 := by
      intro eqn; have impossible := gap _ hi ri _ hj rj; norm_num [eqn] at impossible
    obtain ⟨h1,h2⟩ := Stationary.crossPoint_solves ne (D.off ij.1) (D.off ij.2)
    dsimp only [B]; rw [← ha]
    exact ⟨D.listed Q.width Q.size (q := D.cross ij) hi h1, D.listed Q.width Q.size (q := D.cross ij) hj h2,he⟩
  cases eqn : T.sign u with
  | true =>
    have sub : T.mixed s u ⊆ B ×ˢ X := fun ij hp =>
      mem_product.mpr ⟨(hx ij hp).1,mem_filter.mpr ⟨(hx ij hp).2.1,by simp [eqn,(hx ij hp).2.2.2]⟩⟩
    exact (card_le_card sub).trans ((card_product ..) ▸ Nat.mul_le_mul (Q.wires_le u h) (T.few u h))
  | false =>
    have sub : T.mixed s u ⊆ X ×ˢ B := fun ij hp =>
      mem_product.mpr ⟨mem_filter.mpr ⟨(hx ij hp).1,by simp [eqn,(hx ij hp).2.2.1]⟩,(hx ij hp).2.1⟩
    rw [Nat.mul_comm N]; exact (card_le_card sub).trans ((card_product ..) ▸ Nat.mul_le_mul (T.few u h) (Q.wires_le u h))

/-- Each product pair is charged to its actual physical contact tile. Even
if many pairs concur their ordered names survive the injection unchanged. -/
theorem pair_bill (gap : D.PortGap d) (hs : 0 < s) (z : Tile) (n : ℕ) :
    (T.emit z n true 0).card * (T.emit z n false 1).card ≤ ∑ u ∈ square z (radius d n), (T.mixed s u).card := by
  let F := T.emit z n true 0 ×ˢ T.emit z n false 1
  have sub : F ⊆ (square z (radius d n)).biUnion (T.mixed s) := by
    intro ij h
    obtain ⟨h1,h2⟩ := mem_product.mp h
    obtain ⟨hi,ri,ei,p,hp,hit⟩ := T.emit_spec h1
    obtain ⟨hj,rj,ej,q,hq,hit'⟩ := T.emit_spec h2
    have he := D.cross_addr gap hs hp hq hi ri hj rj hit hit'
    exact mem_biUnion.mpr ⟨addr s (D.cross ij),he,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hi,ri⟩,mem_filter.mpr ⟨hj,rj⟩⟩,rfl⟩,ei,ej⟩⟩
  rw [← card_product]; exact (card_le_card sub).trans card_biUnion_le

include Q in
theorem mixed_budget (gap : D.PortGap d) {z : Tile} {n K : ℕ} (seed : BudgetSeed (D.weight s G) z K η)
    (hn : radius d n ≤ K) :
    ((T.emit z n true 0).card : ℝ) * (T.emit z n false 1).card ≤
      (N*e + (s:ℝ)^2*η) * (square z (radius d n)).card := by
  let C := square z (radius d n)
  have local' (u : Tile) : ((T.mixed s u).card : ℝ) ≤ N*e + (s:ℝ)^2*(D.weight s G u) := by
    cases h : G u with
    | true => simpa only [weight,h,ite_true,mul_zero,add_zero] using
                (show ((T.mixed s u).card : ℝ) ≤ N*e by exact_mod_cast mixed_good Q T gap h)
    | false =>
      have le : ((T.mixed s u).card : ℝ) ≤ (D.contacts s u).card := by exact_mod_cast card_le_card (filter_subset ..)
      have hs : (0:ℝ) < s := by exact_mod_cast Q.size
      simp only [weight,h,Bool.false_eq_true,ite_false,mul_add,mul_one,mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne')]
      linarith [sq_nonneg (s:ℝ),mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) e)]
  have avg : (∑ u ∈ C, D.weight s G u) ≤ η*C.card := (div_le_iff₀ (Nat.cast_pos.mpr (card_square_pos ..))).mp (seed _ hn)
  calc _ ≤ ∑ u ∈ C, ((T.mixed s u).card:ℝ) := by exact_mod_cast pair_bill T gap Q.size z n
       _ ≤ ∑ u ∈ C, ((N:ℝ)*e + (s:ℝ)^2 * D.weight s G u) := sum_le_sum fun u _ => local' u
       _ ≤ _ := by
         rw [sum_add_distrib,← mul_sum C (fun u => D.weight s G u), sum_const,nsmul_eq_mul]; change _ ≤ _ * (C.card:ℝ)
         linarith only [mul_le_mul_of_nonneg_left avg (sq_nonneg (s:ℝ))]

def halo (d R : ℕ) := 9*(d+2)*R

def areaFactor (d : ℕ) := (2*(d+2)+1)^2

theorem radius_le_halo {R n : ℕ} (hR : 0 < R) (hn : n ≤ 4*R) : radius d n ≤ halo d R := by
  dsimp [radius,halo]; calc _ ≤ (d+2)*(9*R) := Nat.mul_le_mul_left _ (by omega)
                            _ = _ := by ring

theorem area_le (z : Tile) (n : ℕ) : (square z (radius d n)).card ≤ areaFactor d * (square z n).card := by
  simp only [card_square,areaFactor,← mul_pow]; apply Nat.pow_le_pow_left; dsimp [radius]; nlinarith

/-- Comparison of the two physical bills in row-count units. The remaining
strict inequality on constants is independent of the crop radius. -/
def Slack (s r N e d : ℕ) (η : ℝ) : Prop :=
  (s:ℝ)^2 * (areaFactor d) * ((N:ℝ)*e+(s:ℝ)^2*η) < (r:ℝ)^2*((1-η)/64)

include Q in
theorem physical_test (gap : D.PortGap d) {z : Tile} {R n : ℕ} (hR : 0 < R) (hn : n ≤ 4*R)
    (hη : 0 ≤ η) (slack : Slack s r N e d η) (seed : BudgetSeed (D.weight s G) z (halo d R) η) :
    ScaleTest T.color z n η (1/32) := by
  have hk := radius_le_halo (d := d) hR hn
  have hn' : n ≤ radius d n := by dsimp [radius]; nlinarith
  constructor
  · apply seed.bad_le (hn'.trans hk); intro u _; cases h : G u <;> simp [weight,Test.color,h]; positivity
  · let C : ℝ := (square z n).card
    let U : ℝ := (T.emit z n true 0).card; let V : ℝ := (T.emit z n false 1).card
    let p := fraction T.color z n (some true); let q := fraction T.color z n (some false)
    have l (b : Bool) (a : Fin 4) : (r:ℝ)*(fraction T.color z n (some b)*C) ≤ (side s n:ℝ)*(T.emit z n b a).card := by
      dsimp only [C]; rw [fraction_mul_card]; exact_mod_cast emission Q T z n b a
    have prod := mul_le_mul (l true 0) (l false 1) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (fraction_nonneg ..) (Nat.cast_nonneg _))) (by positivity)
    have iden : (side s n:ℝ)^2 = (s:ℝ)^2*C := by simp [C,side]; ring
    have area : ((square z (radius d n)).card : ℝ) ≤ areaFactor d * C := by dsimp only [C]; exact_mod_cast area_le (d := d) z n
    have nn : 0 ≤ (N:ℝ)*e + (s:ℝ)^2*η := by positivity
    have mixed : U*V ≤ ((N:ℝ)*e + (s:ℝ)^2*η)*(areaFactor d*C) :=
      (mixed_budget Q T gap seed hk).trans (mul_le_mul_of_nonneg_left area nn)
    have Cpos : 0 < C := Nat.cast_pos.mpr (card_square_pos ..)
    have main : (r:ℝ)^2*(p*q) ≤ (s:ℝ)^2*(areaFactor d)*((N:ℝ)*e+(s:ℝ)^2*η) := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos Cpos)
      calc _ ≤ (side s n:ℝ)^2*(U*V) := by dsimp only [p,q,U,V]; linarith only [prod]
           _ ≤ _ := by rw [iden]; linarith only [mul_le_mul_of_nonneg_left mixed (mul_nonneg (sq_nonneg (s:ℝ)) Cpos.le)]
    have strict := main.trans_lt slack
    have := lt_of_mul_lt_mul_left strict (sq_nonneg (r:ℝ))
    change p*q < _; linarith
end Patch

/-! ## The counted pair bill is a crossing mass -/
open Stationary Set

@[fun_prop] theorem measurable_addr (s : ℕ) : Measurable (addr s) := by unfold addr; fun_prop

def physicalTile (s : ℕ) (u : Tile) : Set CrossPlane := addr s ⁻¹' {u}

theorem measurableSet_physicalTile (s : ℕ) (u : Tile) : MeasurableSet (physicalTile s u) :=
  (measurableSet_singleton u).preimage (measurable_addr s)

theorem physicalTile_zero {s : ℕ} (hs : 0 < s) : physicalTile s (0,0) = crossSquare s := by
  ext q; have pos : (0:ℝ) < s := by exact_mod_cast hs
  simp only [physicalTile,Set.mem_preimage,Set.mem_singleton_iff,addr,Prod.mk.injEq,Int.floor_eq_iff,Int.cast_zero,
    zero_add,crossSquare,mem_prod,Set.mem_Ico,le_div_iff₀ pos,div_lt_iff₀ pos,zero_mul,one_mul]

namespace Patch
end Patch
end E101.Weld

/-! ## The residual linear all/few test, independent of the lattice geometry -/
namespace E101.Weld.Residue
open Finset LinearMap
open scoped Classical
variable {ι F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- Every residual source hyperplane (kernel of a nonzero covector) contains
at most `m` list slots. No cap on *target* hyperplanes is assumed. -/
def HyperplaneCap (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (L : Finset ι) (x : ι → V) (m : ℕ) : Prop :=
  ∀ f : V →ₗ[F] F, f ≠ 0 → (L.filter (fun i => f (x i) = 0)).card ≤ m

/-- Pull a slice count back along a slot injection and a surjective change of coordinates. -/
theorem HyperplaneCap.pull {I : Type*} {L : Finset ι} {x : ι → V} {m : ℕ}
    (cap : HyperplaneCap F L x m) {J : Finset I} {q : I → W} (p : I → ι)
    (maps : Set.MapsTo p J L) (inj : Set.InjOn p J) (B : V →ₗ[F] W) (onto : Function.Surjective B)
    (place : ∀ i ∈ J, ∃ c : F, B (x (p i)) = c • q i) : HyperplaneCap F J q m := by
  intro f hf
  have ng : f.comp B ≠ 0 := by
    intro h; apply hf; ext w; obtain ⟨v,rfl⟩ := onto w; exact LinearMap.congr_fun h v
  apply le_trans _ (cap _ ng)
  apply card_le_card_of_injOn p _ (inj.mono (filter_subset ..))
  intro i hi; obtain ⟨hj,zero⟩ := mem_filter.mp hi
  obtain ⟨c,eqn⟩ := place i hj
  exact mem_filter.mpr ⟨maps hj,by simp [eqn,zero]⟩

theorem HyperplaneCap.proper_slice {L U : Finset ι} {x : ι → V} {m : ℕ}
    (cap : HyperplaneCap F L x m) (S : Submodule F V) (hS : S ≠ ⊤)
    (sub : U ⊆ L) (mem : ∀ i ∈ U, x i ∈ S) : U.card ≤ m := by
  obtain ⟨f,hf,hSf⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hS)
  apply le_trans _ (cap f hf)
  exact card_le_card fun i hi => mem_filter.mpr ⟨sub hi,hSf (mem i hi)⟩

/-- The assigned tile sign is `+` precisely when the *whole image* is in `H`.
This definition does not use the empirical counts or an inferred majority. -/
noncomputable def sign (T : V →ₗ[F] W) (H : Submodule F W) : Bool := decide (T.range ≤ H)

/-- Exceptions lie in the kernel on the all side and in the inverse image on the few side. -/
theorem all_few {L : Finset ι} {x : ι → V} {E : ι → Bool} {m : ℕ}
    (cap : HyperplaneCap F L x m) (T : V →ₗ[F] W) (hT : T ≠ 0) (H : Submodule F W)
    (compat : ∀ i ∈ L, T (x i) ≠ 0 → (E i = true ↔ T (x i) ∈ H)) :
    (L.filter (fun i => E i ≠ sign T H)).card ≤ m := by
  by_cases him : T.range ≤ H
  · apply cap.proper_slice T.ker (ker_eq_top.not.mpr hT) (filter_subset ..)
    intro i hi; obtain ⟨hi,he⟩ := mem_filter.mp hi
    apply mem_ker.mpr; by_contra hx
    exact he (by simpa [sign,him] using (compat i hi hx).mpr (him (mem_range_self T (x i))))
  · apply cap.proper_slice (H.comap T) (range_le_iff_comap.not.mp him) (filter_subset ..)
    intro i hi; obtain ⟨hi,he⟩ := mem_filter.mp hi
    apply Submodule.mem_comap.mpr; by_cases hx : T (x i) = 0
    · rw [hx]; exact H.zero_mem
    · exact (compat i hi hx).mp (Bool.eq_true_of_not_eq_false (by simpa [sign,him] using he))

/-- A proper image versus a surjective transition really supplies opposite
signs for a *single* target hyperplane, even if the source spaces differ. -/
theorem exists_opposite_hyperplane {V' : Type*} [AddCommGroup V'] [Module F V']
    (T : V →ₗ[F] W) (U : V' →ₗ[F] W) (hT : ¬ Function.Surjective T) (hU : Function.Surjective U) :
    ∃ f : W →ₗ[F] F, sign T f.ker = true ∧ sign U f.ker = false := by
  obtain ⟨f, hf, hTf⟩ := T.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (range_eq_top.not.mpr hT))
  have hUf : ¬ U.range ≤ f.ker := by
    rw [range_eq_top.mpr hU, top_le_iff, ker_eq_top]
    exact hf
  exact ⟨f, by simp [sign, hTf], by simp [sign, hUf]⟩
end E101.Weld.Residue

/-! ## Uniform finite welding interface -/
namespace E101.Weld
open scoped Classical
open Finset
namespace Patch
variable {W P : Type*} {D : Patch W P} {s r N e d R : ℕ} {A η : ℝ} {G : Tile → Bool} {o : Tile}

structure Run (D : Patch W P) (A : ℝ) (s : ℕ) (G : Tile → Bool) (r N e d R : ℕ) (η : ℝ) : Prop where
  quality : D.Quality A s G r N e
  ports : D.PortGap d
  radius_pos : 0 < R
  positive : 0 < η
  cutoff : η ≤ 1/32
  slack : Slack s r N e d η

/-- The retained set depends on physical counts and good-list membership only. -/
def kept (D : Patch W P) (s : ℕ) (G : Tile → Bool) (o : Tile) (R d : ℕ) (η : ℝ) :=
  seeds (D.weight s G) o R (halo d R) η

variable (H : D.Run A s G r N e d R η)
include H

theorem Run.good {u} (hu : u ∈ D.kept s G o R d η) : G u = true := by
  have bud := (mem_filter.mp hu).2 0 (Nat.zero_le _)
  by_contra! bad
  simp [weight,bad] at bud
  linarith [H.cutoff,div_nonneg (Nat.cast_nonneg (α := ℝ) (D.contacts s u).card) (sq_nonneg (s:ℝ))]

/-- Increasing the radius by one multiplies area by at most nine, including
the first step from a single tile. Each physical test restores the density. -/
theorem Run.sign_density (T : D.Test A s G e) {z} (hz : z ∈ D.kept s G o R d η)
    {n : ℕ} (hn : n ≤ 4*R) : 1 - (η + 1/32) ≤ fraction T.color z n (some (T.sign z)) := by
  induction n with
  | zero =>
    simp only [fraction_zero, Test.color, H.good hz, ite_true]
    linarith [H.positive]
  | succ n ih =>
    have dilute := fraction_le_dilution T.color z (some (T.sign z)) (K := 9) (Nat.le_succ n)
      (by simp only [card_square, Nat.succ_eq_add_one]; ring_nf; omega)
    rw [show 1 - (η + 1/32) = 1 - η - 1/32 by ring]
    apply (physical_test H.quality T H.ports H.radius_pos hn H.positive.le H.slack (mem_filter.mp hz).2).amplify (by norm_num)
    push_cast at dilute
    linarith only [ih (by omega),dilute,H.cutoff]

theorem Run.same_sign (T : D.Test A s G e) {z w} (hz : z ∈ D.kept s G o R d η)
    (hw : w ∈ D.kept s G o R d η) : T.sign z = T.sign w := by
  have near := mem_square_of_common_crop (mem_filter.mp hz).1 (mem_filter.mp hw).1 le_rfl
  exact Option.some.inj (labels_eq_of_dense_squares near (e := η + 1/32) (by linarith [H.cutoff])
    (H.sign_density T hz (by omega)) (H.sign_density T hw (by omega)))

/-- A single small uncolored physical halo bill. -/
def Paid (D : Patch W P) (s : ℕ) (G : Tile → Bool) (o : Tile) (R d : ℕ) (η τ : ℝ) : Prop :=
  9 * ∑ u ∈ square o (R + halo d R), D.weight s G u ≤ η*(τ*(square o R).card)

theorem Run.population {τ : ℝ} (paid : D.Paid s G o R d η τ) :
    (1-τ)*(square o R).card ≤ (D.kept s G o R d η).card :=
  many_seeds _ _ _ _ H.positive (fun u _ => D.weight_nn _ _ u) paid

theorem Run.reference {τ : ℝ} (ht : τ < 1) (paid : D.Paid s G o R d η τ) :
    (D.kept s G o R d η).Nonempty := by
  have pos := (mul_pos (sub_pos.mpr ht) (Nat.cast_pos.mpr (card_square_pos o R))).trans_le (H.population paid)
  exact card_pos.mp (Nat.cast_pos.mp pos)

/-- Physical output rows in the actual central crop, with their four names.
Their count is linear in the number of retained tiles, not the list arity
summed over overlapping strips. -/
theorem Run.kept_rows :
    r * (D.kept s G o R d η).card ≤ ((D.kept s G o R d η).biUnion (D.rows s)).card := by
  exact rows_lower _ (D.rows s) (fun _ => Subset.rfl) fun u hu =>
    (Nat.le_add_right r _).trans (H.quality.rows_le u (H.good hu))
end Patch
end E101.Weld

/-! ## Normalize an individual transition at one valuation -/
namespace E101.Weld.Local
open Matrix Finset Function
open scoped Classical
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
abbrev O := v.valuationSubring
abbrev F := IsLocalRing.ResidueField (O v)
abbrev red := IsLocalRing.residue (O v)
abbrev inc := (v.valuationSubring).subtype

/-- Totalized just for unused list slots. All uses on template entries carry
an integrality proof. -/
def liftInt (x : K) : O v := if h : v x ≤ 1 then ⟨x,h⟩ else 0

theorem coe_liftInt {x : K} (h : v x ≤ 1) : ((liftInt v x : O v) : K) = x := by simp [liftInt,h]

def reduce (x : K) : F v := red v (liftInt v x)

theorem red_ne_zero {x : O v} (hx : v (x:K) = 1) : red v x ≠ 0 := by
  rw [ne_eq,IsLocalRing.residue_eq_zero_iff,v.mem_maximalIdeal_iff]; simp [hx]

variable {ι : Type*} [Fintype ι]

/-- A scalar normalization of a nonzero finite vector (also used on the
entries of a matrix). It suffices to divide by an entry of largest value. -/
structure Primitive (x : ι → K) where
  scale : K
  nz : scale ≠ 0
  val : ι → O v
  represents : ∀ i, (val i : K) = scale * x i
  survives : red v ∘ val ≠ 0

def normalize {x : ι → K} (hx : x ≠ 0) : Primitive v x := by
  classical
  apply Classical.choice
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  obtain ⟨j,_,best⟩ := univ.exists_max_image (fun k => v (x k)) ⟨i,mem_univ _⟩
  have hj : v (x j) ≠ 0 := ne_of_gt ((zero_lt_iff.mpr ((v.ne_zero_iff).mpr hi)).trans_le (best i (mem_univ i)))
  have hn : x j ≠ 0 := v.ne_zero_iff.mp hj
  have fits (k) : v (x k/x j) ≤ 1 := by rw [v.map_div,div_le_one₀ (zero_lt_iff.mpr hj)]; exact best _ (mem_univ _)
  refine ⟨⟨(x j)⁻¹, inv_ne_zero hn, fun k => ⟨x k/x j,fits k⟩,fun k => by simp [div_eq_inv_mul],?_⟩⟩
  intro e
  have atj := congrFun e j
  have one : (⟨x j/x j,fits j⟩ : O v) = 1 := Subtype.ext (div_self hn)
  change red v ⟨_,_⟩ = 0 at atj; simp [one] at atj

omit [Fintype ι] in
/-- Two integral vectors on the same field-ray with surviving reductions.
The proportionality scalar is integral because the source has a unit slot;
its residue is nonzero because the target survives. -/
theorem parallel_reduce {x y : ι → O v} (hx : red v ∘ x ≠ 0) (hy : red v ∘ y ≠ 0)
    {c : K} (eqn : ∀ i, (y i : K) = c*(x i : K)) :
    ∃ b : F v, b ≠ 0 ∧ red v ∘ y = b • (red v ∘ x) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have unit := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hi
  let a := y i * (↑(unit.unit⁻¹) : O v)
  have prod : a * x i = y i := by simp [a,mul_assoc]
  have ac : (a:K) = c := by
    have eq' := congrArg (inc v) prod
    change inc v (a*x i) = inc v (y i) at eq'
    rw [map_mul] at eq'; apply mul_right_cancel₀ (b := (x i:K)) _ (eq'.trans (eqn i))
    exact fun h => unit.ne_zero (Subtype.ext h)
  have res : red v ∘ y = red v a • (red v ∘ x) := by
    funext k
    have e : y k = a*x k := Subtype.ext (by change (y k:K) = (a:K)*(x k:K); rw [ac,eqn])
    change red v (y k) = red v a * red v (x k); rw [e,map_mul]
  exact ⟨red v a,fun h => hy (by simpa [h] using res),res⟩

abbrev Mat (m : ℕ) (K : Type*) := Matrix (Fin m) (Fin m) K
abbrev Vec (m : ℕ) (K : Type*) := Fin m → K

/-- Operational equality of lattice classes: the relative frame change is
in `Kˣ GL_m(O_v)`. This is stronger than a determinant size test. -/
def Match {m : ℕ} (M : Mat m K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∃ U : Mat m (O v), IsUnit U ∧ U.map (inc v) = c • M

structure Normal {m : ℕ} (M : Mat m K) where
  scale : K
  nz : scale ≠ 0
  integral : Mat m (O v)
  eqn : integral.map (inc v) = scale • M
  survives : integral.map (red v) ≠ 0

variable {v} {m : ℕ} {M : Mat m K}

def normal (v : Valuation K Γ) (hm : M ≠ 0) : Normal v M := by
  let A := normalize v (x := fun ij : Fin m × Fin m => M ij.1 ij.2) (fun h => hm (Matrix.ext fun i j => congrFun h (i,j)))
  refine ⟨A.scale,A.nz,fun i j => A.val (i,j),Matrix.ext fun i j => A.represents _,?_⟩
  exact fun e => A.survives (funext fun ij => congrFun (congrFun e ij.1) ij.2)

def identity (v : Valuation K Γ) [NeZero m] : Normal v (1 : Mat m K) := ⟨1,one_ne_zero,1,by simp,by simp⟩

/-- Select identity literally at the target itself. All other individual
matrices may be normalized independently and at arbitrary valuations. -/
def normalGL (v : Valuation K Γ) [NeZero m] (U : (Mat m K)ˣ) : Normal v (U : Mat m K) :=
  if h : U = 1 then h ▸ identity v else normal v U.ne_zero

@[simp] theorem normalGL_one (v : Valuation K Γ) [NeZero m] : normalGL v (1 : (Mat m K)ˣ) = identity v := by
  simp [normalGL]

/-- Fallback at zero is never used for an actual target ray. -/
def project (v : Valuation K Γ) (x : Vec m K) : Vec m (F v) :=
  if h : x = 0 then 0 else red v ∘ (normalize v h).val

variable (B : Normal v M)

def Normal.T : Vec m (F v) →ₗ[F v] Vec m (F v) := Matrix.toLin' (B.integral.map (red v))

theorem Normal.nonzero : B.T ≠ 0 := fun h => B.survives (Matrix.toLin'.injective (h.trans (map_zero _).symm))

theorem identity_surj (v : Valuation K Γ) [NeZero m] : Surjective (identity v (m := m)).T := by
  change Surjective (Matrix.toLin' ((1 : Mat m (O v)).map (red v)))
  simp; exact fun x => ⟨x,rfl⟩

theorem Normal.match_of_surj (h : Surjective B.T) : Match v M := by
  have unit := Matrix.mulVec_surjective_iff_isUnit.mp (show Surjective (B.integral.map (red v)).mulVec from h)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp unit
  have hdet : red v B.integral.det ≠ 0 := by rw [RingHom.map_det]; exact hu.ne_zero
  exact ⟨B.scale,B.nz,B.integral,(Matrix.isUnit_iff_isUnit_det _).mpr ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hdet),B.eqn⟩

/-- Projective compatibility off the kernel is a theorem of valuation-ring
arithmetic, not an independence or generic-position assumption. -/
theorem Normal.parallel {x : Vec m (O v)} {y : Vec m K} (P : Primitive v y)
    {a : K} (eqn : y = a • M.mulVec (inc v ∘ x)) (surv : B.T (red v ∘ x) ≠ 0) :
    ∃ b : F v, b ≠ 0 ∧ red v ∘ P.val = b • B.T (red v ∘ x) := by
  let X := B.integral.mulVec x
  have eqX : red v ∘ X = B.T (red v ∘ x) := funext fun k => (red v).map_mulVec _ _ k
  rw [← eqX] at surv ⊢
  have incX : inc v ∘ X = B.scale • M.mulVec (inc v ∘ x) := by
    rw [← smul_mulVec,← B.eqn]; exact funext fun k => (inc v).map_mulVec _ _ k
  apply parallel_reduce v surv P.survives (c := P.scale*a/B.scale)
  intro i; have h := congrFun incX i
  change (X i:K) = B.scale * M.mulVec (inc v ∘ x) i at h
  rw [P.represents,congrFun eqn i,h,Pi.smul_apply,smul_eq_mul]; field_simp [B.nz]
end E101.Weld.Local
