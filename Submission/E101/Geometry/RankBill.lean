/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Geometry.RankArea
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Dist

@[expose] public noncomputable section

/-!
# Integer addresses and the middle count

The point of a rank pair is `WireBank.meetPoint` (time, *slow* quantile height).
Quantile knots are zero-based, whereas the number of middle labels at or below a
site is one-based there. We use the **last** occupied knot at a tie. This gives
an address to a physical site without making any general-position assumption;
it does not assert that different rank addresses always give different points.
-/

namespace E101
namespace WireBank
open Finset
variable {n m k : ℕ} {aLo aHi bLo bHi cLo cHi : ℝ}
variable (A : WireBank n aLo aHi) (B : WireBank m bLo bHi) (gap : aHi < bLo)
variable (C : WireBank k cLo cHi)

/-- At least one *physical label* has this height. -/
def Hits (z : ℝ × ℝ) : Prop := ∃ i, A.height i z.1 = z.2

theorem countLE_le_size (t y : ℝ) : A.countLE t y ≤ n + 1 := by
  simpa [countLE] using (card_le_card (filter_subset (fun i => A.height i t ≤ y) univ))

theorem countLT_lt_countLE_of_hits {z : ℝ × ℝ} (hz : A.Hits z) :
    A.countLT z.1 z.2 < A.countLE z.1 z.2 := by
  obtain ⟨i, hi⟩ := hz
  obtain ⟨j, hj⟩ := A.exists_Y_eq_height i z.1
  obtain ⟨hl, hu⟩ := (A.Y_eq_iff j z.1 z.2).1 (hj.trans hi)
  exact hl.trans_lt hu

/-- Last zero-based rank at a site, with a totalized value also off the wires. -/
def upperKnot (z : ℝ × ℝ) : Fin (n+1) :=
  ⟨A.countLE z.1 z.2 - 1, by have := A.countLE_le_size z.1 z.2; omega⟩

theorem countLE_eq_upperKnot_add_one {z : ℝ × ℝ} (hz : A.Hits z) :
    A.countLE z.1 z.2 = (A.upperKnot z).val + 1 := by
  have := A.countLT_lt_countLE_of_hits hz
  simp only [upperKnot]; omega

theorem Y_upperKnot {z : ℝ × ℝ} (hz : A.Hits z) : A.Y (A.upperKnot z) z.1 = z.2 := by
  apply (A.Y_eq_iff ..).2
  have := A.countLT_lt_countLE_of_hits hz
  simp only [upperKnot]; omega

/-- Unpadded (slow,fast) integer address of a physical meeting, independent of
which of several tied wire labels was reported. -/
def knotAddress (z : ℝ × ℝ) : ℕ × ℕ := ((A.upperKnot z).val, (B.upperKnot z).val)

theorem meetPoint_knotAddress {z : ℝ × ℝ} (ha : A.Hits z) (hb : B.Hits z) :
    A.meetPoint B gap ((A.knotAddress B z).1, (A.knotAddress B z).2) = z :=
  (A.meetPoint_natCast_eq_iff B gap _ _ _).2 ⟨A.Y_upperKnot ha, B.Y_upperKnot hb⟩

include gap in
theorem knotAddress_injOn : Set.InjOn (A.knotAddress B) {z | A.Hits z ∧ B.Hits z} := by
  intro z hz z' hz' he
  rw [← A.meetPoint_knotAddress B gap hz.1 hz.2, he, A.meetPoint_knotAddress B gap hz'.1 hz'.2]

/-- Count physical middle-bank labels weakly below the common height. -/
def middleCount (r : ℝ × ℝ) : ℕ := C.countLE (A.meetPoint B gap r).1 (A.meetPoint B gap r).2

theorem middleCount_le_size (r : ℝ × ℝ) : A.middleCount B gap C r ≤ k+1 := C.countLE_le_size ..

/-- Regardless of time order, increasing both ranks keeps each label below
the meeting point. The faster bank controls forward time and the slower
bank controls backward time. -/
theorem monotone_middleCount (hAC : aHi ≤ cLo) (hCB : cHi ≤ bLo) :
    Monotone (A.middleCount B gap C) := by
  intro p q h
  let x := A.meetPoint B gap p
  let y := A.meetPoint B gap q
  change C.countLE x.1 x.2 ≤ C.countLE y.1 y.2
  apply card_le_card; apply monotone_filter_right
  intro i _ hi
  rcases le_total x.1 y.1 with ht | ht
  · have hx : B.realY p.2 x.1 = x.2 := A.realY_meetPoint_right B gap p
    have hy : B.realY p.2 y.1 ≤ y.2 := (B.monotone_realY _ h.2).trans_eq (A.realY_meetPoint_right B gap q)
    linarith only [hi,hx,hy,(C.height_secant i ht).2,(B.realY_secant p.2 ht).1,
      mul_le_mul_of_nonneg_right hCB (sub_nonneg.mpr ht)]
  · have hx : A.realY p.1 x.1 = x.2 := rfl
    have hy : A.realY p.1 y.1 ≤ y.2 := A.monotone_realY _ h.1
    linarith only [hi,hx,hy,(C.height_secant i ht).1,(A.realY_secant p.1 ht).2,
      mul_le_mul_of_nonneg_right hAC (sub_nonneg.mpr ht)]
end WireBank

namespace RankBill
/-- Put knot zero at `origin`. Below the knots use knot zero; above them use knot `n`. -/
def clampRank (n origin x : ℕ) : Fin (n+1) := ⟨min (x-origin) n, Nat.lt_succ_of_le (min_le_right ..)⟩

theorem monotone_clampRank (n origin : ℕ) : Monotone (clampRank n origin) :=
  fun _ _ h => min_le_min_right _ (Nat.sub_le_sub_right h origin)

theorem clampRank_of_le {n o x : ℕ} (hx : x ≤ o) : clampRank n o x = 0 := by
  apply Fin.ext; simp [clampRank, Nat.sub_eq_zero_of_le hx]

theorem clampRank_of_last_le {n o x : ℕ} (hx : o+n ≤ x) : clampRank n o x = Fin.last n := by
  apply Fin.ext; simp [clampRank, min_eq_right (show n ≤ x-o by omega)]
end RankBill

namespace WireBank
open RankBill
variable {n m k : ℕ} {aLo aHi bLo bHi cLo cHi : ℝ}
variable (A : WireBank n aLo aHi) (B : WireBank m bLo bHi) (gap : aHi < bLo)
variable (C : WireBank k cLo cHi)

/-- The clamped count on all lower-left-corner addresses. Taking `o=(1,1)`
implements the one-based board of the audit; `(0,0)` keeps Quantile's convention.
The same function gives the value at the extra endpoint of a final forward edge. -/
def paddedCount (o z : ℕ × ℕ) : ℕ :=
  A.middleCount B gap C ((clampRank n o.1 z.1).val, (clampRank m o.2 z.2).val)

theorem monotone_paddedCount (hAC : aHi ≤ cLo) (hCB : cHi ≤ bLo) (o : ℕ × ℕ) :
    Monotone (A.paddedCount B gap C o) := by
  intro z z' hz
  apply A.monotone_middleCount B gap C hAC hCB
  constructor
  · exact Nat.cast_le.mpr (monotone_clampRank n o.1 hz.1)
  · exact Nat.cast_le.mpr (monotone_clampRank m o.2 hz.2)

theorem paddedCount_le_size (o z : ℕ × ℕ) : A.paddedCount B gap C o z ≤ k+1 :=
  A.middleCount_le_size B gap C _
end WireBank
end E101

/-! ## Half-open integer rectangles and forward-edge bills -/
namespace E101.RankBill
open Finset

/-- Absolute endpoints, in `(xLo,xHi,yLo,yHi)` order. Equal endpoints are
allowed; a reversed interval has neither cells nor vertices. -/
structure Rect where
  xLo : ℕ
  xHi : ℕ
  yLo : ℕ
  yHi : ℕ
  deriving DecidableEq, Repr

namespace Rect
def cells (R : Rect) : Finset (ℕ × ℕ) := Ico R.xLo R.xHi ×ˢ Ico R.yLo R.yHi

def vertices (R : Rect) : Finset (ℕ × ℕ) := Icc R.xLo R.xHi ×ˢ Icc R.yLo R.yHi

@[simp] theorem mem_cells {R : Rect} {z : ℕ × ℕ} : z ∈ R.cells ↔
    (R.xLo ≤ z.1 ∧ z.1 < R.xHi) ∧ (R.yLo ≤ z.2 ∧ z.2 < R.yHi) := by simp only [cells, mem_product, mem_Ico]

@[simp] theorem mem_vertices {R : Rect} {z : ℕ × ℕ} : z ∈ R.vertices ↔
    (R.xLo ≤ z.1 ∧ z.1 ≤ R.xHi) ∧ (R.yLo ≤ z.2 ∧ z.2 ≤ R.yHi) := by simp only [vertices, mem_product, mem_Icc]

theorem cells_subset_vertices (R : Rect) : R.cells ⊆ R.vertices := by
  intro z hz
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem_cells.mp hz
  exact mem_vertices.mpr ⟨⟨h₁,h₂.le⟩,h₃,h₄.le⟩

@[simp] theorem card_cells (R : Rect) : R.cells.card = (R.xHi-R.xLo)*(R.yHi-R.yLo) := by
  simp [cells, Nat.card_Ico]

theorem cells_subset {R T : Rect} (hxl : T.xLo ≤ R.xLo) (hxr : R.xHi ≤ T.xHi)
    (hyl : T.yLo ≤ R.yLo) (hyr : R.yHi ≤ T.yHi) : R.cells ⊆ T.cells :=
  product_subset_product (Ico_subset_Ico hxl hxr) (Ico_subset_Ico hyl hyr)

theorem vertices_subset {R T : Rect} (hxl : T.xLo ≤ R.xLo) (hxr : R.xHi ≤ T.xHi)
    (hyl : T.yLo ≤ R.yLo) (hyr : R.yHi ≤ T.yHi) : R.vertices ⊆ T.vertices :=
  product_subset_product (Icc_subset_Icc hxl hxr) (Icc_subset_Icc hyl hyr)

def square (x y side : ℕ) : Rect := ⟨x,x+side,y,y+side⟩

/-- Dilate absolute endpoints, so disjoint half-open tile ranges stay disjoint. -/
def scale (R : Rect) (h : ℕ) : Rect := ⟨R.xLo*h,R.xHi*h,R.yLo*h,R.yHi*h⟩

/-- The whole aligned side-`h` tile, not clipped to the true rank domain. -/
def tile (h : ℕ) (a : ℕ × ℕ) : Rect := (square a.1 a.2 1).scale h

@[simp] theorem card_tile (h : ℕ) (a : ℕ × ℕ) : (tile h a).cells.card = h^2 := by
  simp [tile, square, scale, add_mul, sq]

variable {M : Type*} [AddCommMonoid M]

def mass (R : Rect) (w : ℕ × ℕ → M) : M := ∑ z ∈ R.cells, w z

theorem mass_cols (R : Rect) (w : ℕ × ℕ → M) :
    R.mass w = ∑ x ∈ Ico R.xLo R.xHi, ∑ y ∈ Ico R.yLo R.yHi, w (x,y) := sum_product ..

theorem mass_rows (R : Rect) (w : ℕ × ℕ → M) :
    R.mass w = ∑ y ∈ Ico R.yLo R.yHi, ∑ x ∈ Ico R.xLo R.xHi, w (x,y) := sum_product_right ..

theorem mass_add (R : Rect) (v w : ℕ × ℕ → M) :
    R.mass (fun z => v z + w z) = R.mass v + R.mass w := sum_add_distrib

theorem mass_mono [Preorder M] [AddLeftMono M] {R : Rect} {v w : ℕ × ℕ → M}
    (hw : ∀ z ∈ R.cells, v z ≤ w z) : R.mass v ≤ R.mass w := sum_le_sum hw

@[simp] theorem cast_mass (R : Rect) (w : ℕ × ℕ → ℕ) : ((R.mass w : ℕ) : ℝ) = R.mass (fun z => (w z : ℝ)) :=
  Nat.cast_sum ..

/-- Exact decomposition of a half-open integer interval into full aligned blocks. -/
theorem sum_Ico_blocks (f : ℕ → M) (h a b : ℕ) :
    ∑ x ∈ Ico (a*h) (b*h), f x = ∑ i ∈ Ico a b, ∑ x ∈ Ico (i*h) ((i+1)*h), f x := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [sum_Ico_succ_top hab, ← ih,
        sum_Ico_consecutive f (Nat.mul_le_mul_right h hab) (Nat.mul_le_mul_right h (Nat.le_succ b))]
    · have he : b+1 ≤ a := by omega
      simp only [Ico_eq_empty_of_le he, Ico_eq_empty_of_le (Nat.mul_le_mul_right h he), sum_empty]

/-- Sum the tile bills, with no duplicate boundary cells. -/
theorem mass_scale (R : Rect) (h : ℕ) (w : ℕ × ℕ → M) :
    (R.scale h).mass w = R.mass (fun a => (tile h a).mass w) := by
  simp only [mass_cols, scale, tile, square]
  rw [sum_Ico_blocks _ h R.xLo R.xHi]
  apply sum_congr rfl; intro i _
  simp_rw [sum_Ico_blocks (fun y => w (_,y)) h R.yLo R.yHi]
  rw [sum_comm]
end Rect

/-- The two nonnegative forward differences at a unit cell. The vertex `z+eᵢ`
need not itself be a *cell* of the summation rectangle. -/
def dx (c : ℕ × ℕ → ℕ) (z : ℕ × ℕ) : ℕ := c (z.1+1,z.2) - c z

def dy (c : ℕ × ℕ → ℕ) (z : ℕ × ℕ) : ℕ := c (z.1,z.2+1) - c z

def bill (c : ℕ × ℕ → ℕ) (z : ℕ × ℕ) : ℕ := dx c z + dy c z

/-- Telescoping in `ℕ`, also for an empty or reversed half-open interval. -/
theorem sum_steps {f : ℕ → ℕ} (hf : Monotone f) (a b : ℕ) :
    ∑ i ∈ Ico a b, (f (i+1) - f i) = f b - f a := by
  rcases le_total b a with h | h
  · simp [Ico_eq_empty_of_le h, Nat.sub_eq_zero_of_le (hf h)]
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact sum_range_tsub (f := fun x => f (a+x)) (fun _ _ hxy => hf (Nat.add_le_add_left hxy a)) l

theorem sum_dx {c : ℕ × ℕ → ℕ} (hc : Monotone c) (a b y : ℕ) :
    ∑ x ∈ Ico a b, dx c (x,y) = c (b,y) - c (a,y) :=
  sum_steps (f := fun x => c (x,y)) (fun _ _ h => hc ⟨h,le_rfl⟩) a b

theorem sum_dy {c : ℕ × ℕ → ℕ} (hc : Monotone c) (a b x : ℕ) :
    ∑ y ∈ Ico a b, dy c (x,y) = c (x,b) - c (x,a) :=
  sum_steps (f := fun y => c (x,y)) (fun _ _ h => hc ⟨le_rfl,h⟩) a b

/-- Exact rectangle bill: only the row-end and column-end increments remain. -/
theorem mass_bill_eq {c : ℕ × ℕ → ℕ} (hc : Monotone c) (R : Rect) : R.mass (bill c) =
    (∑ y ∈ Ico R.yLo R.yHi, (c (R.xHi,y) - c (R.xLo,y))) +
      ∑ x ∈ Ico R.xLo R.xHi, (c (x,R.yHi) - c (x,R.yLo)) := by
  change R.mass (fun z => dx c z + dy c z) = _
  rw [Rect.mass_add, Rect.mass_rows _ (dx c), Rect.mass_cols _ (dy c)]
  simp_rw [sum_dx hc, sum_dy hc]

theorem mass_bill_le {c : ℕ × ℕ → ℕ} (hc : Monotone c) {N : ℕ} (hN : ∀ z, c z ≤ N)
    (R : Rect) : R.mass (bill c) ≤ ((R.xHi-R.xLo) + (R.yHi-R.yLo))*N := by
  rw [mass_bill_eq hc]
  calc
    _ ≤ (∑ _ ∈ Ico R.yLo R.yHi, N) + ∑ _ ∈ Ico R.xLo R.xHi, N := add_le_add
      (sum_le_sum fun _ _ => (Nat.sub_le ..).trans (hN _))
      (sum_le_sum fun _ _ => (Nat.sub_le ..).trans (hN _))
    _ = _ := by simp [Nat.card_Ico, add_mul, add_comm]

/-- No power-of-two restriction is needed for the telescoping estimate. -/
theorem mass_square_bill_le {c : ℕ × ℕ → ℕ} (hc : Monotone c) {N : ℕ} (hN : ∀ z, c z ≤ N)
    (x y P : ℕ) : (Rect.square x y P).mass (bill c) ≤ 2 * P * N := by
  simpa [Rect.square, two_mul] using mass_bill_le hc hN (Rect.square x y P)
end E101.RankBill

/-! ## The finite rank board, padded with constant counts and zero site bits -/
namespace E101
open Finset RankBill

/-- A convenient explicit padded side for a population bound `n`. -/
def RankBill.paddedSide (n : ℕ) : ℕ := 2 ^ Nat.clog 2 (n+2)

theorem RankBill.paddedSide_bounds (n : ℕ) : n+2 ≤ paddedSide n ∧ paddedSide n < 2*(n+2) := by
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  have hp := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (x := n+2) (by omega)
  unfold paddedSide
  cases he : Nat.clog 2 (n+2) with
  | zero => simp; omega
  | succ e => rw [he] at hp; rw [pow_succ]; simpa [mul_comm] using Nat.mul_lt_mul_of_pos_right hp (by decide : 0 < 2)

namespace WireBank
variable {n m k : ℕ} {aLo aHi bLo bHi cLo cHi : ℝ}
variable (A : WireBank n aLo aHi) (B : WireBank m bLo bHi) (gap : aHi < bLo)
variable (C : WireBank k cLo cHi)

/-- Address set for designated sites. Unlike the counts, the bits do **not**
replicate along a clamped edge. -/
def paddedSites (o : ℕ × ℕ) (sites : Finset (ℝ × ℝ)) : Finset (ℕ × ℕ) :=
  sites.image fun z => o + A.knotAddress B z

include gap in
theorem card_paddedSites (o : ℕ × ℕ) (sites : Finset (ℝ × ℝ))
    (hs : ∀ z ∈ sites, A.Hits z ∧ B.Hits z) : (A.paddedSites B o sites).card = sites.card := by
  apply card_image_of_injOn
  intro z hz z' hz' he
  exact A.knotAddress_injOn B gap (hs z hz) (hs z' hz') (add_left_cancel he)

theorem paddedSites_subset {o : ℕ × ℕ} {P : ℕ} (hx : o.1+n < P) (hy : o.2+m < P)
    (sites : Finset (ℝ × ℝ)) : A.paddedSites B o sites ⊆ (Rect.square 0 0 P).cells := by
  intro a ha
  obtain ⟨z,_,rfl⟩ := mem_image.mp ha
  have hi := (A.upperKnot z).isLt
  have hj := (B.upperKnot z).isLt
  simp only [Rect.mem_cells, Rect.square, zero_add, Prod.fst_add, Prod.snd_add, knotAddress]; omega

/-- Total forward bill on *all* cells of the padded square, including the last
row and column. `k+1` is the number of physical middle-bank wires. -/
theorem paddedCount_bill_le (hAC : aHi ≤ cLo) (hCB : cHi ≤ bLo) (o : ℕ × ℕ) (P : ℕ) :
    (Rect.square 0 0 P).mass (bill (A.paddedCount B gap C o)) ≤ 2*P*(k+1) :=
  mass_square_bill_le (A.monotone_paddedCount B gap C hAC hCB o) (A.paddedCount_le_size B gap C o) ..
end WireBank
end E101

/-! ## Averaging a path between bracketing cells -/
namespace E101.RankBill
open Finset

/-- Upper density test in **every** side-`h` tile of `T.scale h`. `T` is a
rectangle of tile addresses, not a rectangle in unit-cell coordinates. -/
def TileBound (T : Rect) (h : ℕ) (w : ℕ × ℕ → ℝ) (U : ℝ) : Prop :=
  ∀ a ∈ T.cells, (Rect.tile h a).mass w ≤ U * (h : ℝ)^2

namespace Rect
theorem tile_subset_scale {a : ℕ × ℕ} {T : Rect} (ha : a ∈ T.cells) (h : ℕ) :
    (tile h a).cells ⊆ (T.scale h).cells := by
  obtain ⟨⟨hl,hr⟩,hb,ht⟩ := mem_cells.mp ha
  exact cells_subset (Nat.mul_le_mul_right h hl) (Nat.mul_le_mul_right h hr)
    (Nat.mul_le_mul_right h hb) (Nat.mul_le_mul_right h ht)

/-- The margins actually used by the row-then-column paths: `R` fits in `T`
with one spare tile on the south and east. All endpoints here are tile indices. -/
structure PathMargin (R T : Rect) : Prop where
  left : T.xLo ≤ R.xLo
  right : R.xHi < T.xHi
  bottom : T.yLo < R.yLo
  top : R.yHi ≤ T.yHi
end Rect

namespace TileBound
variable {T R : Rect} {h : ℕ} {w v : ℕ × ℕ → ℝ} {U : ℝ}

theorem restrict (ht : TileBound T h w U) (hsub : R.cells ⊆ T.cells) : TileBound R h w U :=
  fun a ha => ht a (hsub ha)

/-- E.g. discard extra flag tokens from a bill before using the oscillation estimate.
Domination need only hold on the tested unit cells. -/
theorem of_le (ht : TileBound T h w U) (hle : ∀ z ∈ (T.scale h).cells, v z ≤ w z) :
    TileBound T h v U := fun a ha =>
  (Rect.mass_mono fun z hz => hle z (Rect.tile_subset_scale ha h hz)).trans (ht a ha)

theorem mass_scale_le (ht : TileBound T h w U) :
    (T.scale h).mass w ≤ (T.cells.card : ℝ) * (U * (h : ℝ)^2) := by
  rw [Rect.mass_scale]
  exact (sum_le_sum ht).trans_eq (by simp [nsmul_eq_mul])

/-- Average the strip bill over the h parallel slices, along either axis. -/
theorem exists_light_slice {b n : ℕ} {f : ℕ → ℝ} (hh : 0 < h)
    (bound : ∑ i ∈ Ico (b*h) ((b+1)*h), f i ≤ (n:ℝ)*(U*h^2)) :
    ∃ i ∈ Ico (b*h) ((b+1)*h), f i ≤ (n:ℝ)*U*h := by
  apply exists_le_of_sum_le (g := fun _ => (n:ℝ)*U*h)
    ⟨b*h,mem_Ico.mpr ⟨le_rfl,Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self b) hh⟩⟩
  exact bound.trans_eq (by simp [nsmul_eq_mul,Nat.card_Ico,Nat.succ_mul]; ring)
end TileBound

/-- Count change along the horizontal-then-vertical path from `(l,y)` via
`(x,y)` to `(x,t)`. One can pay with the *full* row `[l,r)` and column `[b,t)`;
final vertices may be on an excluded upper edge. -/
theorem corner_path_bill {c : ℕ × ℕ → ℕ} (hc : Monotone c) {l r b t x y : ℕ}
    (hx : l ≤ x ∧ x ≤ r) (hy : b ≤ y ∧ y ≤ t) : c (x,t) - c (l,y) ≤
      (∑ i ∈ Ico l r, bill c (i,y)) + ∑ j ∈ Ico b t, bill c (x,j) := by
  have hrow : (∑ i ∈ Ico l r, dx c (i,y)) ≤ ∑ i ∈ Ico l r, bill c (i,y) :=
    sum_le_sum fun _ _ => Nat.le_add_right ..
  have hcol : (∑ j ∈ Ico b t, dy c (x,j)) ≤ ∑ j ∈ Ico b t, bill c (x,j) :=
    sum_le_sum fun _ _ => Nat.le_add_left ..
  rw [sum_dx hc] at hrow
  rw [sum_dy hc] at hcol
  have h₁ : c (x,y) ≤ c (r,y) := hc ⟨hx.2,le_rfl⟩
  have h₂ : c (x,b) ≤ c (x,y) := hc ⟨le_rfl,hy.1⟩
  omega

/-- Oscillation on a closed rectangular core. Only one spare tile to the south
and one to the east are needed. The constant counts the lengths (in tiles) of
the two strips, *not* the area of the core. -/
theorem oscillation_on_rect {c : ℕ × ℕ → ℕ} (hc : Monotone c) {h : ℕ} (hh : 0 < h)
    {U : ℝ} {R T : Rect} (hm : R.PathMargin T)
    (ht : TileBound T h (fun z => (bill c z : ℝ)) U) {p p' : ℕ × ℕ}
    (hp : p ∈ (R.scale h).vertices) (hp' : p' ∈ (R.scale h).vertices) :
    |(c p : ℝ) - c p'| ≤ (R.xHi - R.xLo + (R.yHi - R.yLo) + 2 : ℕ) * U * h := by
  obtain ⟨⟨pxl,pxr⟩,pyb,pyt⟩ := Rect.mem_vertices.mp hp
  obtain ⟨⟨pxl',pxr'⟩,pyb',pyt'⟩ := Rect.mem_vertices.mp hp'
  simp only [Rect.scale] at pxl pxr pyb pyt pxl' pxr' pyb' pyt'
  have hxr := Nat.le_of_mul_le_mul_right (pxl.trans pxr) hh
  have hyt := Nat.le_of_mul_le_mul_right (pyb.trans pyt) hh
  let b := R.yLo - 1
  have hb : b+1 = R.yLo := by have := hm.bottom; dsimp [b]; omega
  let South : Rect := ⟨R.xLo,R.xHi+1,b,b+1⟩
  let East : Rect := ⟨R.xHi,R.xHi+1,b,R.yHi⟩
  have hbs : T.yLo ≤ b := by have := hm.bottom; omega
  have hs : South.cells ⊆ T.cells := Rect.cells_subset hm.left hm.right hbs (by change b+1 ≤ T.yHi; rw [hb]; exact hyt.trans hm.top)
  have he : East.cells ⊆ T.cells := Rect.cells_subset (hm.left.trans hxr) hm.right hbs hm.top
  have row := (ht.restrict hs).mass_scale_le
  have col := (ht.restrict he).mass_scale_le
  rw [Rect.mass_rows] at row
  rw [Rect.mass_cols] at col
  obtain ⟨y,hy,ry⟩ := TileBound.exists_light_slice (b := b) hh row
  obtain ⟨x,hx,cx⟩ := TileBound.exists_light_slice (b := R.xHi) hh col
  simp only [South,East,Rect.card_cells,Nat.add_sub_cancel_left,Nat.mul_one,Nat.one_mul] at ry cx
  obtain ⟨yb,yt⟩ := mem_Ico.mp hy
  obtain ⟨xl,xr⟩ := mem_Ico.mp hx
  rw [hb] at yt
  have lower (u : ℕ × ℕ) (hu : u ∈ (R.scale h).vertices) : c (R.xLo*h,y) ≤ c u :=
    hc ⟨(Rect.mem_vertices.mp hu).1.1, yt.le.trans (Rect.mem_vertices.mp hu).2.1⟩
  have upper (u : ℕ × ℕ) (hu : u ∈ (R.scale h).vertices) : c u ≤ c (x,R.yHi*h) :=
    hc ⟨(Rect.mem_vertices.mp hu).1.2.trans xl, (Rect.mem_vertices.mp hu).2.2⟩
  have hpath := corner_path_bill hc ⟨pxl.trans (pxr.trans xl),xr.le⟩ ⟨yb,yt.le.trans (pyb.trans pyt)⟩
  have hpath' := Nat.cast_le (α := ℝ) |>.2 hpath
  rw [Nat.cast_sub ((lower p hp).trans (upper p hp)), Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at hpath'
  calc
    _ ≤ (c (x,R.yHi*h) : ℝ) - c (R.xLo*h,y) := abs_sub_le_of_le_of_le
      (Nat.cast_le.mpr (lower p hp)) (Nat.cast_le.mpr (upper p hp))
      (Nat.cast_le.mpr (lower p' hp')) (Nat.cast_le.mpr (upper p' hp'))
    _ ≤ _ := hpath'.trans (add_le_add ry cx)
    _ = _ := by
      have heq : R.xHi+1-R.xLo + (R.yHi-b) = R.xHi-R.xLo + (R.yHi-R.yLo) + 2 := by omega
      rw [← heq, Nat.cast_add]; ring

/-! ## Short oscillation from aligned tile tests -/

namespace Rect
/-- Smallest aligned *closed* rectangle enclosing the pair, in units of `h`.
It can have width zero (e.g. two vertices on the same aligned vertical edge). -/
def coverPair (h : ℕ) (p s : ℕ × ℕ) : Rect :=
  ⟨min p.1 s.1 / h, max p.1 s.1 ⌈/⌉ h, min p.2 s.2 / h, max p.2 s.2 ⌈/⌉ h⟩

private theorem le_ceil_mul {h : ℕ} (hh : 0 < h) (x : ℕ) : x ≤ (x ⌈/⌉ h)*h := by
  simpa only [Nat.mul_comm h] using ((ceilDiv_le_iff_le_mul hh).1 (le_refl (x ⌈/⌉ h)))

theorem mem_coverPair {h : ℕ} (hh : 0 < h) (p s : ℕ × ℕ) :
    p ∈ ((coverPair h p s).scale h).vertices ∧ s ∈ ((coverPair h p s).scale h).vertices := by
  have xlo := Nat.div_mul_le_self (min p.1 s.1) h
  have xhi := le_ceil_mul hh (max p.1 s.1)
  have ylo := Nat.div_mul_le_self (min p.2 s.2) h
  have yhi := le_ceil_mul hh (max p.2 s.2)
  simp only [mem_vertices, coverPair, scale]
  exact ⟨⟨⟨xlo.trans (min_le_left ..), (le_max_left ..).trans xhi⟩,
    ylo.trans (min_le_left ..), (le_max_left ..).trans yhi⟩,
    ⟨xlo.trans (min_le_right ..), (le_max_right ..).trans xhi⟩,
    ylo.trans (min_le_right ..), (le_max_right ..).trans yhi⟩

/-- No need to postulate the existence of bracketing test tiles: taking the
aligned hull of two vertices of `R` preserves its path margins. -/
theorem coverPair_pathMargin {h : ℕ} (hh : 0 < h) {R T : Rect} (hm : R.PathMargin T)
    {p s : ℕ × ℕ} (hp : p ∈ (R.scale h).vertices) (hs : s ∈ (R.scale h).vertices) :
    (coverPair h p s).PathMargin T := by
  have one {l r x y : ℕ} (hx : l*h ≤ x ∧ x ≤ r*h) (hy : l*h ≤ y ∧ y ≤ r*h) :
      l ≤ min x y / h ∧ (max x y ⌈/⌉ h) ≤ r := by
    refine ⟨(Nat.le_div_iff_mul_le hh).2 (le_min hx.1 hy.1), (ceilDiv_le_iff_le_mul hh).2 ?_⟩
    rw [Nat.mul_comm]; exact max_le hx.2 hy.2
  have X := one (mem_vertices.mp hp).1 (mem_vertices.mp hs).1
  have Y := one (mem_vertices.mp hp).2 (mem_vertices.mp hs).2
  exact ⟨hm.left.trans X.1, X.2.trans_lt hm.right, hm.bottom.trans_le Y.1, Y.2.trans hm.top⟩

private theorem ceil_sub_floor_le {h x y d : ℕ} (hh : 0 < h) (hd : Nat.dist x y ≤ d*h) :
    (max x y ⌈/⌉ h) - (min x y / h) ≤ d+1 := by
  rw [Nat.dist_eq_max_sub_min] at hd
  have hlo : min x y < (min x y / h + 1)*h := by
    simpa only [Nat.mul_comm h] using Nat.lt_mul_div_succ (min x y) hh
  have hb : max x y ⌈/⌉ h ≤ min x y / h + (d+1) := (ceilDiv_le_iff_le_mul hh).2 (calc
    max x y ≤ min x y + d*h := by omega
    _ ≤ (min x y / h + 1)*h + d*h := Nat.add_le_add_right hlo.le _
    _ = _ := by ring)
  omega

theorem coverPair_widths {h d : ℕ} (hh : 0 < h) {p s : ℕ × ℕ}
    (hd : max (Nat.dist p.1 s.1) (Nat.dist p.2 s.2) ≤ d*h) :
    (coverPair h p s).xHi - (coverPair h p s).xLo ≤ d+1 ∧
    (coverPair h p s).yHi - (coverPair h p s).yLo ≤ d+1 :=
  ⟨ceil_sub_floor_le hh (max_le_iff.mp hd).1, ceil_sub_floor_le hh (max_le_iff.mp hd).2⟩

/-- In tile units: if `a` is the lower left corner of `3S`, this is `S`.
Consequently the *unit*-side of `S` after `scale h` is `r=q*h`. Specifying `a`
instead of subtracting `r` from a natural origin avoids clipping `3S` at zero. -/
def center (a : ℕ × ℕ) (q : ℕ) : Rect := square (a.1+q) (a.2+q) q

theorem center_pathMargin (a : ℕ × ℕ) {q : ℕ} (hq : 0 < q) :
    (center a q).PathMargin (square a.1 a.2 (3*q)) := by constructor <;> dsimp [center, square] <;> omega
end Rect

/-- Local form for any integer rank rectangle with the indicated margins. For
vertices within `d*h` in sup-norm the constant does not involve the size of `R`. -/
theorem oscillation_near {c : ℕ × ℕ → ℕ} (hc : Monotone c) {h : ℕ} (hh : 0 < h)
    {U : ℝ} (hU : 0 ≤ U) {R T : Rect} (hm : R.PathMargin T)
    (ht : TileBound T h (fun z => (bill c z : ℝ)) U) {p s : ℕ × ℕ}
    (hp : p ∈ (R.scale h).vertices) (hs : s ∈ (R.scale h).vertices) {d : ℕ}
    (hd : max (Nat.dist p.1 s.1) (Nat.dist p.2 s.2) ≤ d*h) :
    |(c p : ℝ) - c s| ≤ (2*d+4 : ℕ)*U*h := by
  obtain ⟨hp',hs'⟩ := Rect.mem_coverPair hh p s
  have H := oscillation_on_rect hc hh (Rect.coverPair_pathMargin hh hm hp hs) ht hp' hs'
  obtain ⟨hw,hh'⟩ := Rect.coverPair_widths hh hd
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg h)
  apply mul_le_mul_of_nonneg_right _ hU
  exact Nat.cast_le.mpr (by omega)

/-- The short oscillation test of the audit, including on the north/east edges
of `S`. Only tile sums are bounded; no per-vertex bill bound is assumed. -/
theorem short_oscillation {c : ℕ × ℕ → ℕ} (hc : Monotone c) {a : ℕ × ℕ} {q h : ℕ}
    (hq : 0 < q) (hh : 0 < h) {U : ℝ} (hU : 0 ≤ U)
    (ht : TileBound (Rect.square a.1 a.2 (3*q)) h (fun z => (bill c z : ℝ)) U) {p s : ℕ × ℕ}
    (hp : p ∈ ((Rect.center a q).scale h).vertices) (hs : s ∈ ((Rect.center a q).scale h).vertices)
    (hd : max (Nat.dist p.1 s.1) (Nat.dist p.2 s.2) ≤ 3*h) :
    |(c p : ℝ) - c s| ≤ 10*U*h := by exact oscillation_near hc hh hU (Rect.center_pathMargin a hq) ht hp hs hd

/-- Full oscillation on the same square: `4 U r`. This follows directly by
averaging two longer strips, so not even a chaining/rounding loss is needed. -/
theorem square_oscillation {c : ℕ × ℕ → ℕ} (hc : Monotone c) {a : ℕ × ℕ} {q h : ℕ}
    (hq : 0 < q) (hh : 0 < h) {U : ℝ} (hU : 0 ≤ U)
    (ht : TileBound (Rect.square a.1 a.2 (3*q)) h (fun z => (bill c z : ℝ)) U) {p s : ℕ × ℕ}
    (hp : p ∈ ((Rect.center a q).scale h).vertices) (hs : s ∈ ((Rect.center a q).scale h).vertices) :
    |(c p : ℝ) - c s| ≤ 4*U*(q*h : ℕ) := by
  have H := oscillation_on_rect hc hh (Rect.center_pathMargin a hq) ht hp hs
  calc
    _ ≤ (q+q+2 : ℕ)*U*h := by simpa only [Rect.center, Rect.square, Nat.add_sub_cancel_left] using H
    _ ≤ (4*q : ℕ)*U*h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hU) (Nat.cast_nonneg h)
    _ = _ := by push_cast; ring
end E101.RankBill
