/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Geometry.RankBill
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public noncomputable section

/-!
# Local rank windows and their designated sites

Unit addresses on the padded board are absolute. `Chart.rank` subtracts the
address of knot zero, in `ℝ`; thus our closed real rectangles are translated,
not rounded. The count at an integer address agrees with `paddedCount`, even
outside the true knot range. A bit must certify a **canonical address of an
actual site**: repeated addresses for the same tied physical point may not be
counted as different sites. There is no restriction on ties away from sites.
-/

namespace E101.RankLocal
open Finset RankBill MeasureTheory
abbrev Addr := ℕ × ℕ

/-- Three finite ordered banks and the padded address of the two zero knots. -/
structure Chart where
  {n m k : ℕ}
  {aLo aHi bLo bHi cLo cHi : ℝ}
  A : WireBank n aLo aHi
  B : WireBank m bLo bHi
  C : WireBank k cLo cHi
  ac : aHi < cLo
  cb : cHi < bLo
  o : Addr

namespace Chart
variable (G : Chart)

theorem ab : G.aHi < G.bLo := (G.ac.trans_le ((G.C.slope_mem 0).1.trans (G.C.slope_mem 0).2)).trans G.cb

def rank (p : Addr) : ℝ × ℝ := ((p.1 : ℝ) - G.o.1, (p.2 : ℝ) - G.o.2)
def point (p : Addr) : ℝ × ℝ := G.A.meetPoint G.B G.ab (G.rank p)
def count := G.A.paddedCount G.B G.ab G.C G.o

theorem count_mono : Monotone G.count := G.A.monotone_paddedCount G.B G.ab G.C G.ac.le G.cb.le G.o

private theorem realY_shift {n : ℕ} {lo hi : ℝ} (P : WireBank n lo hi) (o x : ℕ) (t : ℝ) :
    P.realY ((x : ℝ) - o) t = P.realY (clampRank n o x).val t := by
  rcases le_total x o with h | h
  · rw [clampRank_of_le h, P.realY_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    exact (P.realY_natCast _ _).symm
  · rw [← Nat.cast_sub h]
    by_cases hl : x-o ≤ n
    · simp [clampRank, min_eq_left hl]
    · rw [clampRank_of_last_le (by omega : o+n ≤ x), P.realY_of_last_le (Nat.cast_le.mpr (by omega : n ≤ x-o))]
      exact (P.realY_natCast _ _).symm

/-- Real translation at an integer board address agrees with the clamped
zero-based knots, also at the end knots. -/
theorem point_clamp (p : Addr) : G.A.meetPoint G.B G.ab
    ((clampRank G.n G.o.1 p.1).val,(clampRank G.m G.o.2 p.2).val) = G.point p :=
  (G.A.meetPoint_eq_iff G.B G.ab ..).2
    ⟨(realY_shift ..).symm.trans (G.A.realY_meetPoint_left G.B G.ab (G.rank p)),
     (realY_shift ..).symm.trans (G.A.realY_meetPoint_right G.B G.ab (G.rank p))⟩

theorem count_eq (p : Addr) : G.count p = G.C.countLE (G.point p).1 (G.point p).2 := by
  change G.C.countLE (G.A.meetPoint G.B G.ab _).1 (G.A.meetPoint G.B G.ab _).2 = _
  rw [G.point_clamp]

/-- Per-bit certificate. In particular `paddedSites` of a set of designated
three-port hits supplies this certificate without any general-position lemma. -/
def Site (p : Addr) : Prop := ∃ z : ℝ × ℝ, G.A.Hits z ∧ G.B.Hits z ∧ G.C.Hits z ∧
  G.o + G.A.knotAddress G.B z = p

theorem point_address {z : ℝ × ℝ} (ha : G.A.Hits z) (hb : G.B.Hits z) :
    G.point (G.o + G.A.knotAddress G.B z) = z := by
  simpa [point, rank] using G.A.meetPoint_knotAddress G.B G.ab ha hb

theorem site_spec {p : Addr} (hp : G.Site p) : G.C.Hits (G.point p) ∧
    G.o + G.A.knotAddress G.B (G.point p) = p := by
  obtain ⟨z, ha, hb, hc, rfl⟩ := hp
  rw [G.point_address ha hb]; exact ⟨hc,rfl⟩

def knot (p : Addr) := G.C.upperKnot (G.point p)
theorem count_site {p : Addr} (hp : G.Site p) : G.count p = (G.knot p).val + 1 :=
  (G.count_eq p).trans (G.C.countLE_eq_upperKnot_add_one (G.site_spec hp).1)

theorem middle_site {p : Addr} (hp : G.Site p) :
    G.C.realY (G.knot p).val (G.point p).1 = (G.point p).2 := by
  rw [WireBank.realY_natCast]; exact G.C.Y_upperKnot (G.site_spec hp).1

theorem same_knot {p v : Addr} (hp : G.Site p) (hv : G.Site v) (he : G.count p = G.count v) :
    G.knot p = G.knot v := by
  rw [G.count_site hp, G.count_site hv] at he
  exact Fin.ext (Nat.add_right_cancel he)

theorem site_eq_of_time_eq {p v : Addr} (hp : G.Site p) (hv : G.Site v) (he : G.count p = G.count v)
    (ht : (G.point p).1 = (G.point v).1) : p = v := by
  have h := G.middle_site hp
  rw [ht, G.same_knot hp hv he, G.middle_site hv] at h
  have eqp : G.point p = G.point v := Prod.ext ht h.symm
  rw [← (G.site_spec hp).2, eqp, (G.site_spec hv).2]

theorem site_order {p v : Addr} (hp : G.Site p) (hv : G.Site v) (he : G.count p = G.count v)
    (ht : (G.point p).1 < (G.point v).1) : p.1 < v.1 ∧ v.2 < p.2 := by
  have hm := G.middle_site hp
  rw [G.same_knot hp hv he] at hm
  obtain ⟨hx, hy⟩ := G.A.opposite_ranks_of_middle G.B G.ab G.C G.ac G.cb hm (G.middle_site hv) ht
  simpa only [rank, sub_lt_sub_iff_right, Nat.cast_lt] using And.intro hx hy

theorem site_order_le {p v : Addr} (hp : G.Site p) (hv : G.Site v) (he : G.count p = G.count v)
    (ht : (G.point p).1 ≤ (G.point v).1) : p.1 ≤ v.1 ∧ v.2 ≤ p.2 := by
  rcases ht.eq_or_lt with h | h
  · rw [G.site_eq_of_time_eq hp hv he h]; exact ⟨le_rfl,le_rfl⟩
  · obtain ⟨hx,hy⟩ := G.site_order hp hv he h; exact ⟨hx.le,hy.le⟩

/-- Every row and every column of designated addresses uses a middle rank at
most once. In a single middle fiber, *both* projections are injective. -/
theorem site_eq_of_coord {p v : Addr} (hp : G.Site p) (hv : G.Site v) (he : G.count p = G.count v)
    (h : p.1 = v.1 ∨ p.2 = v.2) : p = v := by
  rcases lt_trichotomy (G.point p).1 (G.point v).1 with ht | ht | ht
  · obtain ⟨hx,hy⟩ := G.site_order hp hv he ht; omega
  · exact G.site_eq_of_time_eq hp hv he ht
  · obtain ⟨hx,hy⟩ := G.site_order hv hp he.symm ht; omega

/-- Closed translated rank rectangle in the physical chart. -/
def box (R : Rect) (hx : R.xLo ≤ R.xHi) (hy : R.yLo ≤ R.yHi) : RankRect :=
  ⟨(R.xLo:ℝ)-G.o.1,(R.xHi:ℝ)-G.o.1,(R.yLo:ℝ)-G.o.2,(R.yHi:ℝ)-G.o.2,
    sub_le_sub_right (Nat.cast_le.mpr hx) _, sub_le_sub_right (Nat.cast_le.mpr hy) _⟩

theorem mem_box {R : Rect} {hx hy} {p : Addr} :
    G.rank p ∈ (G.box R hx hy).carrier ↔ p ∈ R.vertices := by simp [rank, box, RankRect.carrier]; tauto
end Chart

/-- `S` has `q = 4*b` tiles per side. All tests and sums use half-open
rectangles. `central` is the literal middle half in both coordinates. -/
structure Window where
  a : Addr
  b : ℕ
  h : ℕ
  hb : 0 < b
  hh : 0 < h

namespace Window
variable (W : Window)
def q := 4*W.b
def r := W.q*W.h
def triple := Rect.square W.a.1 W.a.2 (3*W.q)
def S := Rect.center W.a W.q
def central := Rect.square (W.S.xLo+W.b) (W.S.yLo+W.b) (2*W.b)

theorem qpos : 0 < W.q := Nat.mul_pos (by decide) W.hb
theorem rpos : 0 < W.r := Nat.mul_pos W.qpos W.hh
end Window

/-- Containment by endpoints, also useful for half-open cells versus vertices. -/
structure Fits (R T : Rect) : Prop where
  xl : T.xLo ≤ R.xLo
  xh : R.xHi ≤ T.xHi
  yl : T.yLo ≤ R.yLo
  yh : R.yHi ≤ T.yHi

namespace Fits
variable {R T H : Rect}
theorem trans (a : Fits R T) (b : Fits T H) : Fits R H :=
  ⟨b.xl.trans a.xl, a.xh.trans b.xh, b.yl.trans a.yl, a.yh.trans b.yh⟩
theorem scale (a : Fits R T) (h : ℕ) : Fits (R.scale h) (T.scale h) :=
  ⟨Nat.mul_le_mul_right h a.xl, Nat.mul_le_mul_right h a.xh,
   Nat.mul_le_mul_right h a.yl, Nat.mul_le_mul_right h a.yh⟩
theorem cells (a : Fits R T) : R.cells ⊆ T.cells := Rect.cells_subset a.xl a.xh a.yl a.yh
theorem vertices (a : Fits R T) : R.vertices ⊆ T.vertices := Rect.vertices_subset a.xl a.xh a.yl a.yh
end Fits

theorem Window.central_fits (W : Window) : Fits W.central W.S := by
  constructor <;> dsimp [Window.central,Window.S,Rect.center,Rect.square,Window.q] <;> omega

theorem Window.S_fits (W : Window) : Fits W.S W.triple := by
  constructor <;> dsimp [Window.S,Window.triple,Rect.center,Rect.square] <;> omega

/-- Local lower bill: count distinct designated integer addresses. -/
def occupied (F : Finset Addr) (R : Rect) := R.cells.filter (· ∈ F)

@[simp] theorem mem_occupied {F : Finset Addr} {R : Rect} {p : Addr} :
    p ∈ occupied F R ↔ p ∈ R.cells ∧ p ∈ F := mem_filter

/-- Both tests on the same complete aligned tiles. The upper test may be
obtained from *any* larger bill using `RankBill.TileBound.of_le`. -/
structure Pass (G : Chart) (W : Window) (F : Finset Addr) (d U : ℝ) : Prop where
  sites : ∀ p ∈ F, G.Site p
  lower : ∀ a ∈ W.triple.cells, d*(W.h:ℝ)^2 ≤ ((occupied F (Rect.tile W.h a)).card:ℝ)
  upper : TileBound W.triple W.h (fun p => (bill G.count p : ℝ)) U

/-! ## Pigeonholing actual central sites, before choosing any physical scale -/
section
/-- Lower bound for *both* rank gaps, as a fraction of the side. It does not
involve the mesh parameter `q`. -/
def spacing (d U : ℝ) := d/(40*U)

/-- Conditions on the number of tiles, **not** on the number of wires or on
`h`. The first absorbs the two inward roundings; the second buys a middle
rank beyond the short-oscillation budget in each extension. -/
structure Fine (W : Window) (d U : ℝ) : Prop where
  hd : 0 < d
  hU : 1 ≤ U
  mesh : 4 ≤ spacing d U * W.q
  long : 10*U+1 < d * (spacing d U * W.q / 2)

namespace Fine
variable {W : Window} {d U : ℝ} (f : Fine W d U)
include f in
theorem spacing_pos : 0 < spacing d U := div_pos f.hd (mul_pos (by norm_num) (zero_lt_one.trans_le f.hU))

include f in
theorem mesh_unit : 4*(W.h:ℝ) ≤ spacing d U * W.r := by
  simpa only [Window.r, Nat.cast_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right f.mesh (Nat.cast_nonneg W.h)
end Fine

variable {G : Chart} {W : Window} {F : Finset Addr} {d U : ℝ}

theorem Pass.mass_lower (H : Pass G W F d U) {R : Rect} (hin : Fits R W.triple) :
    (R.cells.card : ℝ) * (d*(W.h:ℝ)^2) ≤ ((occupied F (R.scale W.h)).card:ℝ) := by
  let bit := fun z : Addr => if z ∈ F then (1:ℝ) else 0
  have hb (T : Rect) : T.mass bit = ((occupied F T).card:ℝ) := sum_boole _ _
  rw [← hb, Rect.mass_scale]
  simpa only [Rect.mass, sum_const, nsmul_eq_mul] using
    sum_le_sum (s := R.cells) (f := fun _ => d*(W.h:ℝ)^2)
      (g := fun a => (Rect.tile W.h a).mass bit) (fun a ha => (H.lower a (hin.cells ha)).trans_eq (hb _).symm)

/-- Closed endpoints, including integer addresses on the upper boundary. -/
theorem Pass.short (H : Pass G W F d U) (hU : 0 ≤ U) {p v : Addr}
    (hp : p ∈ (W.S.scale W.h).vertices) (hv : v ∈ (W.S.scale W.h).vertices)
    (h : max (Nat.dist p.1 v.1) (Nat.dist p.2 v.2) ≤ 3*W.h) :
    |(G.count p:ℝ) - G.count v| ≤ 10*U*W.h :=
  short_oscillation G.count_mono W.qpos W.hh hU H.upper hp hv h

/-- Time-extreme occupied addresses on one common middle knot. The time and
rank orders are strict even when there are ties elsewhere on the board. -/
structure Seed (G : Chart) (W : Window) (F : Finset Addr) (d U : ℝ) (p v : Addr) : Prop where
  early_mem : p ∈ occupied F (W.central.scale W.h)
  late_mem : v ∈ occupied F (W.central.scale W.h)
  common : G.count p = G.count v
  forward : (G.point p).1 < (G.point v).1
  wide : spacing d U * W.r ≤ (v.1:ℝ) - p.1
  tall : spacing d U * W.r ≤ (p.2:ℝ) - v.2

/-- The central half contributes at least `d r²/4` bits; at most `5 U r`
counts can occur. Use the *same* extremizing points for the two projections. -/
theorem Pass.exists_seed (H : Pass G W F d U) (f : Fine W d U) : ∃ p v, Seed G W F d U p v := by
  let D := occupied F (W.central.scale W.h)
  let R := W.S.scale W.h
  let sw : Addr := (R.xLo,R.yLo)
  let ne : Addr := (R.xHi,R.yHi)
  have hx : R.xLo ≤ R.xHi := Nat.mul_le_mul_right W.h (Nat.le_add_right ..)
  have hy : R.yLo ≤ R.yHi := Nat.mul_le_mul_right W.h (Nat.le_add_right ..)
  have hsw : sw ∈ R.vertices := Rect.mem_vertices.mpr ⟨⟨le_rfl,hx⟩,le_rfl,hy⟩
  have hne : ne ∈ R.vertices := Rect.mem_vertices.mpr ⟨⟨hx,le_rfl⟩,hy,le_rfl⟩
  have hin {p} (hp : p ∈ D) : p ∈ R.vertices := (W.central_fits.scale W.h).vertices
    ((W.central.scale W.h).cells_subset_vertices (mem_occupied.mp hp).1)
  have site {p} (hp : p ∈ D) := H.sites p (mem_occupied.mp hp).2
  let I := Icc (G.count sw) (G.count ne)
  have hc : G.count sw ≤ G.count ne := G.count_mono ⟨hx,hy⟩
  have hmap (p) (hp : p ∈ D) : G.count p ∈ I := by
    obtain ⟨⟨a,b⟩,c,e⟩ := Rect.mem_vertices.mp (hin hp)
    exact mem_Icc.mpr ⟨G.count_mono ⟨a,c⟩, G.count_mono ⟨b,e⟩⟩
  have rd : 1 ≤ (W.r:ℝ) := Nat.one_le_cast.mpr W.rpos
  have hu : 0 < U := zero_lt_one.trans_le f.hU
  have hosc := square_oscillation G.count_mono W.qpos W.hh hu.le H.upper hne hsw
  have hcardI : (I.card:ℝ) ≤ 5*U*W.r := by
    rw [show I.card = G.count ne + 1 - G.count sw from Nat.card_Icc ..,
      Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have h := (le_abs_self _).trans hosc
    change (G.count ne:ℝ) - G.count sw ≤ 4*U*W.r at h
    have hur : 1 ≤ U*W.r := by simpa only [one_mul] using mul_le_mul f.hU rd zero_le_one hu.le
    linarith only [h,hur]
  have hbits : d*(W.r:ℝ)^2/4 ≤ (D.card:ℝ) := by
    have hm := H.mass_lower (W.central_fits.trans W.S_fits)
    simp only [Rect.card_cells, Window.central, Rect.square, Nat.add_sub_cancel_left] at hm
    apply le_trans _ hm
    dsimp [Window.r,Window.q]; push_cast; nlinarith only
  let k := spacing d U
  have hk : 0 < k := f.spacing_pos
  have hmass : I.card • (2*k*W.r) ≤ (D.card:ℝ) := by
    rw [nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hcardI (by positivity : 0 ≤ 2*k*W.r)).trans
    apply le_trans _ hbits
    dsimp [k, spacing]; apply le_of_eq; field_simp; ring
  obtain ⟨c,_,hbig⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap
    ⟨_, mem_Icc.mpr ⟨le_rfl,hc⟩⟩ hmass
  let K := D.filter (fun p => G.count p = c)
  change 2*k*W.r ≤ (K.card:ℝ) at hbig
  have hone : 1 ≤ k*W.r := by
    have h := f.mesh_unit
    have hh : 1 ≤ (W.h:ℝ) := Nat.one_le_cast.mpr W.hh
    change 4*(W.h:ℝ) ≤ k*W.r at h; linarith
  have hpos : 0 < (K.card:ℝ) := by linarith only [hbig,hone]
  have hn := card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨p,hp,hmin⟩ := K.exists_min_image (fun z => (G.point z).1) hn
  obtain ⟨v,hv,hmax⟩ := K.exists_max_image (fun z => (G.point z).1) hn
  have spec {z} (hz : z ∈ K) : z ∈ D ∧ G.count z = c := mem_filter.mp hz
  have ord {z z'} (hz : z ∈ K) (hz' : z' ∈ K) :=
    G.site_order_le (site (spec hz).1) (site (spec hz').1) ((spec hz).2.trans (spec hz').2.symm)
  have xmap (z) (hz : z ∈ K) : z.1 ∈ Icc p.1 v.1 :=
    mem_Icc.mpr ⟨(ord hp hz (hmin z hz)).1, (ord hz hv (hmax z hz)).1⟩
  have ymap (z) (hz : z ∈ K) : z.2 ∈ Icc v.2 p.2 :=
    mem_Icc.mpr ⟨(ord hz hv (hmax z hz)).2, (ord hp hz (hmin z hz)).2⟩
  have eqcoord {z z'} (hz : z ∈ K) (hz' : z' ∈ K) :=
    G.site_eq_of_coord (site (spec hz).1) (site (spec hz').1) ((spec hz).2.trans (spec hz').2.symm)
  have xc := card_le_card_of_injOn Prod.fst xmap (fun _ h _ h' he => eqcoord h h' (Or.inl he))
  have yc := card_le_card_of_injOn Prod.snd ymap (fun _ h _ h' he => eqcoord h h' (Or.inr he))
  obtain ⟨hx',hy'⟩ := ord hp hv (hmin v hv)
  have span {l r : ℕ} (hlr : l ≤ r) (h : K.card ≤ (Icc l r).card) : k*W.r ≤ (r:ℝ)-l := by
    have h' := Nat.cast_le (α := ℝ).mpr h
    rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h'
    linarith only [hbig, hone, h']
  have hwide := span hx' xc
  have common := (spec hp).2.trans (spec hv).2.symm
  refine ⟨p,v,(spec hp).1,(spec hv).1,common,(hmin v hv).lt_of_ne ?_,hwide,span hy' yc⟩
  intro eqt
  have eqp := G.site_eq_of_time_eq (site (spec hp).1) (site (spec hv).1) common eqt
  rw [eqp,sub_self] at hwide; linarith only [hone,hwide]
end

/-! ## The time version of the mixed-crossing enlargement -/
def early (R : Rect) : Addr := (R.xLo,R.yHi)
def late (R : Rect) : Addr := (R.xHi,R.yLo)

theorem early_mem {R : Rect} (hx : R.xLo ≤ R.xHi) (hy : R.yLo ≤ R.yHi) : early R ∈ R.vertices :=
  Rect.mem_vertices.mpr ⟨⟨le_rfl,hx⟩,hy,le_rfl⟩
theorem late_mem {R : Rect} (hx : R.xLo ≤ R.xHi) (hy : R.yLo ≤ R.yHi) : late R ∈ R.vertices :=
  Rect.mem_vertices.mpr ⟨⟨hx,le_rfl⟩,le_rfl,hy⟩

namespace Chart
variable (G : Chart)

def span (R : Rect) := (G.point (late R)).1 - (G.point (early R)).1

theorem time_mono {p v : Addr} (hx : p.1 ≤ v.1) (hy : v.2 ≤ p.2) : (G.point p).1 ≤ (G.point v).1 :=
  (G.A.monotone_meetTime_left G.B G.ab (G.rank p).2 (sub_le_sub_right (Nat.cast_le.mpr hx) _)).trans
    (G.A.antitone_meetTime_right G.B G.ab (G.rank v).1 (sub_le_sub_right (Nat.cast_le.mpr hy) _))

theorem span_nonneg {R : Rect} (hx : R.xLo ≤ R.xHi) (hy : R.yLo ≤ R.yHi) : 0 ≤ G.span R :=
  sub_nonneg.mpr (G.time_mono hx hy)

theorem span_le {R T : Rect} (h : Fits R T) : G.span R ≤ G.span T :=
  sub_le_sub (G.time_mono h.xh h.yl) (G.time_mono h.xl h.yh)

/-- At a high corner the selected site's upper knot is strictly *above* the
corner. At a low corner it suffices that its upper knot is weakly below. The
weak comparison permits equality at the top of a whole tied block. -/
theorem high_compare {z p : Addr} (hp : G.Site p) (h : G.count z < G.count p) :
    (G.point z).2 ≤ G.C.realY (G.knot p).val (G.point z).1 := by
  rw [WireBank.realY_natCast]
  apply le_of_lt; apply lt_of_not_ge
  rw [G.C.Y_le_iff, ← G.count_eq]; rw [G.count_site hp] at h; omega

theorem low_compare {z p : Addr} (hp : G.Site p) (h : G.count p ≤ G.count z) :
    G.C.realY (G.knot p).val (G.point z).1 ≤ (G.point z).2 := by
  rw [WireBank.realY_natCast, G.C.Y_le_iff, ← G.count_eq]; rw [G.count_site hp] at h; omega
end Chart

/-- Uniform speed and gap bounds; the growth factor is independent of arity,
rank location, density tests and side. -/
structure Speeds (G : Chart) (V s : ℝ) : Prop where
  one : 1 ≤ V
  pos : 0 < s
  slow : max |G.aLo| |G.aHi| ≤ V
  mid : max |G.cLo| |G.cHi| ≤ V
  fast : max |G.bLo| |G.bHi| ≤ V
  ac : s ≤ G.cLo-G.aHi
  cb : s ≤ G.bLo-G.cHi

def margin (V s : ℝ) := (2*(V+1)/s)*V

namespace Speeds
variable {G : Chart} {V s : ℝ} (v : Speeds G V s)
include v

theorem K_le : max 1 (max |G.aLo| |G.bHi|) ≤ V := max_le v.one
  (max_le ((le_max_left ..).trans v.slow) ((le_max_right ..).trans v.fast))

theorem margin_nonneg : 0 ≤ margin V s := by have := v.one; have := v.pos; unfold margin; positivity

/-- Every *integer vertex* of an old rectangle visits a common ball. This is
an application of the bound for the entire closed image, not a vertex model. -/
theorem visit {R : Rect} (hx : R.xLo ≤ R.xHi) (hy : R.yLo ≤ R.yHi) {p : Addr} (hp : p ∈ R.vertices) :
    G.point p ∈ Metric.closedBall (G.point (early R)) (V * G.span R) := by
  let B := G.box R hx hy
  have hm : G.point p ∈ G.A.rankImage G.B G.ab B := Set.mem_image_of_mem _ (G.mem_box.mpr hp)
  exact Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right v.K_le (G.span_nonneg hx hy))
    (G.A.rankImage_subset_closedBall G.B G.ab B hm)

private theorem factor {g T : ℝ} (hg : s ≤ g) (hT : 0 ≤ T) :
    2*(V+1)/g*(V*T) ≤ margin V s*T := by
  have hv := zero_le_one.trans v.one
  rw [margin,mul_assoc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) v.pos hg) (mul_nonneg hv hT)

/-- A visited `A` curve and the middle knot through a visited site need not
meet *at* their visits. Their mixed crossing time is nevertheless controlled. -/
theorem ac_time {R : Rect} (hx : R.xLo ≤ R.xHi) (hy : R.yLo ≤ R.yHi) {a p : Addr}
    (ha : a ∈ R.vertices) (hp : p ∈ R.vertices) (hs : G.Site p) :
    |G.A.meetTime G.C G.ac (G.rank a).1 (G.knot p).val - (G.point (early R)).1| ≤ margin V s*G.span R :=
  (G.A.mixed_meetTime_le G.C G.ac ((G.rank a).1,(G.knot p).val) v.slow v.mid
    (v.visit hx hy ha) (v.visit hx hy hp) (G.A.realY_meetPoint_left G.B G.ab (G.rank a))
    (G.middle_site hs)).trans (v.factor v.ac (G.span_nonneg hx hy))

/-- Same estimate on a `B` curve, now the *faster* member of the mixed pair. -/
theorem cb_time {R : Rect} (hx : R.xLo ≤ R.xHi) (hy : R.yLo ≤ R.yHi) {a p : Addr}
    (ha : a ∈ R.vertices) (hp : p ∈ R.vertices) (hs : G.Site p) :
    |G.C.meetTime G.B G.cb (G.knot p).val (G.rank a).2 - (G.point (early R)).1| ≤ margin V s*G.span R :=
  (G.C.mixed_meetTime_le G.B G.cb ((G.knot p).val,(G.rank a).2) v.mid v.fast
    (v.visit hx hy hp) (v.visit hx hy ha) (G.middle_site hs)
    (G.A.realY_meetPoint_right G.B G.ab (G.rank a))).trans (v.factor v.cb (G.span_nonneg hx hy))
end Speeds

/-! ## Rounding the endpoint rectangle *inward* to start the strip induction -/
/-- The two long-strip tests needed at any stage, measured in tile units. -/
structure Room (R : Rect) (d U : ℝ) : Prop where
  hx : R.xLo < R.xHi
  hy : R.yLo < R.yHi
  wide : 10*U+1 < d*((R.xHi:ℝ)-R.xLo)
  tall : 10*U+1 < d*((R.yHi:ℝ)-R.yLo)

theorem Room.mono {R T : Rect} {d U : ℝ} (a : Room R d U) (hd : 0 ≤ d) (h : Fits R T) : Room T d U :=
  ⟨h.xl.trans_lt (a.hx.trans_le h.xh), h.yl.trans_lt (a.hy.trans_le h.yh),
   a.wide.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub (Nat.cast_le.mpr h.xh) (Nat.cast_le.mpr h.xl)) hd),
   a.tall.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub (Nat.cast_le.mpr h.yh) (Nat.cast_le.mpr h.yl)) hd)⟩

private theorem align_interval {W : Window} {d U : ℝ} (f : Fine W d U) {lo hi x y : ℕ}
    (hx : lo*W.h ≤ x) (hy : y ≤ hi*W.h) (hw : spacing d U*W.r ≤ (y:ℝ)-x) :
    ∃ l r : ℕ, lo ≤ l ∧ r ≤ hi ∧ x ≤ l*W.h ∧ r*W.h ≤ y ∧ l < r ∧ 10*U+1 < d*((r:ℝ)-l) := by
  let l := x ⌈/⌉ W.h
  let r := y / W.h
  have lh : x ≤ l*W.h := by simpa only [Nat.mul_comm W.h] using (ceilDiv_le_iff_le_mul W.hh).mp (le_refl l)
  have rh : r*W.h ≤ y := Nat.div_mul_le_self ..
  have lu : l ≤ x/W.h + 1 := (ceilDiv_le_iff_le_mul W.hh).mpr (Nat.lt_mul_div_succ x W.hh).le
  have hxl : l*W.h ≤ x+W.h := calc
    _ ≤ (x/W.h+1)*W.h := Nat.mul_le_mul_right _ lu
    _ = x/W.h*W.h+W.h := Nat.succ_mul ..
    _ ≤ _ := Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have hyr : y ≤ r*W.h+W.h := by simpa only [Nat.succ_mul, Nat.mul_comm W.h] using (Nat.lt_mul_div_succ y W.hh).le
  have hmesh := f.mesh_unit
  have hxl' : (l:ℝ)*W.h ≤ x+W.h := by exact_mod_cast hxl
  have hyr' : (y:ℝ) ≤ r*W.h+W.h := by exact_mod_cast hyr
  have hs : spacing d U * W.q / 2 ≤ (r:ℝ)-l := by
    apply le_of_mul_le_mul_right (a := (W.h:ℝ)) _ (Nat.cast_pos.mpr W.hh)
    simp only [Window.r, Nat.cast_mul] at hw hmesh
    linarith only [hw,hmesh,hxl',hyr']
  have hpos : (l:ℝ)<r := by linarith only [hs,f.mesh]
  exact ⟨l,r,Nat.le_of_mul_le_mul_right (hx.trans lh) W.hh, Nat.le_of_mul_le_mul_right (rh.trans hy) W.hh,
    lh,rh,Nat.cast_lt.mp hpos,f.long.trans_le (mul_le_mul_of_nonneg_left hs f.hd.le)⟩

/-- Unit rectangle with the two actual sites as opposite time corners. -/
def endpoints (p v : Addr) : Rect := ⟨p.1,v.1,v.2,p.2⟩

theorem Seed.aligned {G : Chart} {W : Window} {F d U p v} (H : Seed G W F d U p v) (f : Fine W d U) :
    ∃ R, Fits R W.S ∧ Room R d U ∧ Fits (R.scale W.h) (endpoints p v) := by
  have vert {z} (hz : z ∈ occupied F (W.central.scale W.h)) := Rect.mem_vertices.mp
    ((W.central_fits.scale W.h).vertices ((W.central.scale W.h).cells_subset_vertices (mem_occupied.mp hz).1))
  obtain ⟨⟨px,_⟩,_,py⟩ := vert H.early_mem
  obtain ⟨⟨_,vx⟩,vy,_⟩ := vert H.late_mem
  obtain ⟨l,r,h₁,h₂,h₃,h₄,hx,hw⟩ := align_interval f px vx H.wide
  obtain ⟨b,t,e₁,e₂,e₃,e₄,hy,hh⟩ := align_interval f vy py H.tall
  exact ⟨⟨l,r,b,t⟩,⟨h₁,h₂,e₁,e₂⟩,⟨hx,hy,hw,hh⟩,⟨h₃,h₄,e₃,e₄⟩⟩

/-! ## A heavily occupied row (or column) of the last tile strip -/
inductive Axis | row | col
namespace Axis
def put : Axis → ℕ → ℕ → Addr
  | row, x, y => (x,y)
  | col, x, y => (y,x)

def short : Axis → Addr → ℕ
  | row, p => p.2
  | col, p => p.1

/-- Long direction `[l,r)`; short direction `[j,j+1)` (tile units). -/
def strip : Axis → ℕ → ℕ → ℕ → Rect
  | row, l, r, j => ⟨l,r,j,j+1⟩
  | col, l, r, j => ⟨j,j+1,l,r⟩

theorem mem_strip (a : Axis) {l r j h : ℕ} {p : Addr}
    (hp : p ∈ ((a.strip l r j).scale h).cells) :
    a.put (l*h) (j*h) ≤ p ∧ p ≤ a.put (r*h) ((j+1)*h) ∧ a.short p ∈ Ico (j*h) ((j+1)*h) := by
  cases a <;> simp only [Rect.mem_cells, Rect.scale, strip] at hp <;>
    simp only [put, short, Prod.le_def, mem_Ico] <;> omega

theorem close (a : Axis) (x j h : ℕ) :
    let p := a.put x (j*h); let v := a.put x ((j+2)*h)
    max (Nat.dist p.1 v.1) (Nat.dist p.2 v.2) ≤ 3*h := by
  cases a <;> simp [put, Nat.dist_eq_max_sub_min, add_mul] <;> omega
end Axis

variable {G : Chart} {W : Window} {F : Finset Addr} {d U V s : ℝ}

/-- Some single row of the strip has at least `d (r-l) h` sites. Injecting it
into the interval of its middle counts gives the following actual two sites. -/
theorem Pass.strip_spread (H : Pass G W F d U) (f : Fine W d U) (a : Axis) {l r j : ℕ}
    (hl : l ≤ r) (hin : Fits (a.strip l r j) W.S) (hbig : 10*U+1 < d*((r:ℝ)-l)) :
    let D := occupied F ((a.strip l r j).scale W.h)
    ∃ p ∈ D, ∃ v ∈ D, 10*U*W.h < (G.count v:ℝ) - G.count p := by
  intro D
  let I := Ico (j*W.h) ((j+1)*W.h)
  have hI : I.card = W.h := by simp [I,Nat.card_Ico,add_mul]
  have hi : I.Nonempty := card_pos.mp (hI ▸ W.hh)
  have rc : (a.strip l r j).cells.card = r-l := by cases a <;> simp [Axis.strip]
  have hmass := H.mass_lower (hin.trans W.S_fits)
  rw [rc, Nat.cast_sub hl] at hmass
  have hmap (p) (hp : p ∈ D) : a.short p ∈ I := (a.mem_strip (mem_occupied.mp hp).1).2.2
  have hmean : I.card • (d*((r:ℝ)-l)*W.h) ≤ (D.card:ℝ) := by rw [nsmul_eq_mul, hI]; linarith only [hmass]
  obtain ⟨b,_,hb⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap hi hmean
  let K := D.filter (fun p => a.short p = b)
  change d*((r:ℝ)-l)*W.h ≤ (K.card:ℝ) at hb
  have hr : 10*U*W.h+1 < (K.card:ℝ) := by
    have hs := mul_lt_mul_of_pos_right hbig (Nat.cast_pos.mpr W.hh : (0:ℝ)<W.h)
    linarith only [hs,hb,(Nat.one_le_cast.mpr W.hh : (1:ℝ)≤W.h)]
  have hnon : 0 ≤ 10*U*W.h := by have := f.hU; positivity
  have hK : K.Nonempty := card_pos.mp (Nat.cast_pos.mp (by linarith only [hr,hnon] : (0:ℝ)<K.card))
  obtain ⟨p,hp,hmin⟩ := K.exists_min_image G.count hK
  obtain ⟨v,hv,hmax⟩ := K.exists_max_image G.count hK
  have spec {z} (hz : z ∈ K) : z ∈ D ∧ a.short z = b := mem_filter.mp hz
  have site {z} (hz : z ∈ K) := H.sites z (mem_occupied.mp (spec hz).1).2
  have inj : Set.InjOn G.count (K : Set Addr) := by
    intro z hz z' hz' he
    apply G.site_eq_of_coord (site hz) (site hz') he
    have h := (spec hz).2.trans (spec hz').2.symm
    cases a with
    | row => exact Or.inr h
    | col => exact Or.inl h
  have hc := Nat.cast_le (α := ℝ).mpr (card_le_card_of_injOn G.count (t := Icc (G.count p) (G.count v))
    (fun z hz => mem_Icc.mpr ⟨hmin z hz,hmax z hz⟩) inj)
  have hlv := hmin v hv
  rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hc
  exact ⟨p,(spec hp).1,v,(spec hv).1,by linarith only [hr,hc]⟩

/-! ## Grow one aligned strip -/
/-- Absolute tile endpoints. The formulations with successors make it
impossible to silently truncate a strip at coordinate zero. -/
inductive Step : Rect → Rect → Prop
  | north (l r b j : ℕ) : Step ⟨l,r,b,j+1⟩ ⟨l,r,b,j+2⟩
  | south (l r j t : ℕ) : Step ⟨l,r,j+1,t⟩ ⟨l,r,j,t⟩
  | east (j b t l : ℕ) : Step ⟨l,j+1,b,t⟩ ⟨l,j+2,b,t⟩
  | west (j b t r : ℕ) : Step ⟨j+1,r,b,t⟩ ⟨j,r,b,t⟩

theorem Step.fits {R T} (h : Step R T) : Fits R T := by cases h <;> constructor <;> dsimp <;> omega

/-- Both ends of a dense strip control the opposite corner, on either
axis. A single pair of sites witnesses the two estimates. -/
private theorem Pass.corners (H : Pass G W F d U) (f : Fine W d U) {R : Rect} (hr : Fits R W.S)
    (a : Axis) {l r j : ℕ} (strip : Fits (a.strip l r j) R) (hl : l ≤ r)
    (big : 10*U+1 < d*((r:ℝ)-l)) :
    let near (x y : Addr) := max (Nat.dist x.1 y.1) (Nat.dist x.2 y.2) ≤ 3*W.h
    (∀ z ∈ (W.S.scale W.h).vertices, near (a.put (l*W.h) (j*W.h)) z →
      ∃ p ∈ (R.scale W.h).vertices, G.Site p ∧ (G.point z).2 ≤ G.C.realY (G.knot p).val (G.point z).1) ∧
    (∀ z ∈ (W.S.scale W.h).vertices, near z (a.put (r*W.h) ((j+1)*W.h)) →
      ∃ p ∈ (R.scale W.h).vertices, G.Site p ∧ G.C.realY (G.knot p).val (G.point z).1 ≤ (G.point z).2) := by
  have hin := strip.trans hr
  obtain ⟨p,hp,v,hv,gap⟩ := H.strip_spread f a hl hin big
  obtain ⟨cp,fp⟩ := mem_occupied.mp hp
  obtain ⟨cv,fv⟩ := mem_occupied.mp hv
  have hx := Nat.mul_le_mul_right W.h hl
  have ends : a.put (l*W.h) (j*W.h) ∈ ((a.strip l r j).scale W.h).vertices ∧
      a.put (r*W.h) ((j+1)*W.h) ∈ ((a.strip l r j).scale W.h).vertices := by
    cases a <;> simp [Axis.put,Axis.strip,Rect.scale,add_mul,hx]
  constructor <;> intro z hz h
  · refine ⟨v,(strip.scale W.h).vertices (Rect.cells_subset_vertices _ cv),H.sites _ fv,
      G.high_compare (H.sites _ fv) ((Nat.cast_lt (α := ℝ)).mp ?_)⟩
    have mono := Nat.cast_le (α := ℝ).mpr (G.count_mono (a.mem_strip cp).1)
    linarith only [gap,mono,(abs_le.mp (H.short (zero_le_one.trans f.hU) ((hin.scale W.h).vertices ends.1) hz h)).1]
  · refine ⟨p,(strip.scale W.h).vertices (Rect.cells_subset_vertices _ cp),H.sites _ fp,
      G.low_compare (H.sites _ fp) ((Nat.cast_le (α := ℝ)).mp ?_)⟩
    have mono := Nat.cast_le (α := ℝ).mpr (G.count_mono (a.mem_strip cv).2.1)
    linarith only [gap,mono,(abs_le.mp (H.short (zero_le_one.trans f.hU) hz ((hin.scale W.h).vertices ends.2) h)).1]

/-- Growing one side preserves one time endpoint. At the other endpoint,
a mixed crossing bounds the extra span, in either orientation. -/
private theorem growth {R T : Rect} {M t : ℝ} (hR : 0 ≤ G.span R)
    (ht : |t - (G.point (early R)).1| ≤ M * G.span R)
    (h : late T = late R ∧ t ≤ (G.point (early T)).1 ∨
      early T = early R ∧ (G.point (late T)).1 ≤ t) : G.span T ≤ (1+M) * G.span R := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  unfold Chart.span at *
  rcases h with ⟨e,b⟩ | ⟨e,b⟩ <;> rw [e] <;> linarith

/-- Only the old rectangle needs a diameter bound; the hypothesis about the
new one is *rank* containment in the tested square. -/
theorem Pass.step_span (H : Pass G W F d U) (f : Fine W d U) (v : Speeds G V s) {R T : Rect}
    (hs : Step R T) (room : Room R d U) (hin : Fits T W.S) :
    G.span (T.scale W.h) ≤ (1+margin V s) * G.span (R.scale W.h) := by
  have hr := hs.fits.trans hin
  have hx := Nat.mul_le_mul_right W.h room.hx.le
  have hy := Nat.mul_le_mul_right W.h room.hy.le
  have e := early_mem (R := R.scale W.h) hx hy
  have l := late_mem (R := R.scale W.h) hx hy
  have hnn := G.span_nonneg hx hy (R := R.scale W.h)
  have room' := room.mono f.hd.le hs.fits
  have tx := Nat.mul_le_mul_right W.h room'.hx.le
  have ty := Nat.mul_le_mul_right W.h room'.hy.le
  have te := (hin.scale W.h).vertices (early_mem tx ty)
  have tl := (hin.scale W.h).vertices (late_mem tx ty)
  cases hs with
  | north a b c j =>
    have hstrip : Fits (Axis.row.strip a b j) ⟨a,b,c,j+1⟩ :=
      ⟨le_rfl,le_rfl,Nat.le_of_lt_succ room.hy,le_rfl⟩
    obtain ⟨p,hp,hsite,hcmp⟩ := (H.corners f hr .row hstrip room.hx.le room.wide).1 _ te (Axis.close .row _ j W.h)
    refine growth hnn (v.ac_time hx hy e hp hsite) (.inl ⟨rfl,?_⟩)
    exact (G.A.meetTime_le_iff G.C G.ac ..).2 hcmp
  | south a b j t =>
    have hstrip : Fits (Axis.row.strip a b (j+1)) ⟨a,b,j+1,t⟩ := ⟨le_rfl,le_rfl,le_rfl,room.hy⟩
    obtain ⟨p,hp,hsite,hcmp⟩ := (H.corners f hr .row hstrip room.hx.le room.wide).2 _ tl (Axis.close .row _ j W.h)
    refine growth hnn (v.ac_time hx hy l hp hsite) (.inr ⟨rfl,?_⟩)
    exact (G.A.le_meetTime_iff G.C G.ac ..).2 hcmp
  | east j b t a =>
    have hstrip : Fits (Axis.col.strip b t j) ⟨a,j+1,b,t⟩ :=
      ⟨Nat.le_of_lt_succ room.hx,le_rfl,le_rfl,le_rfl⟩
    obtain ⟨p,hp,hsite,hcmp⟩ := (H.corners f hr .col hstrip room.hy.le room.tall).1 _ tl (Axis.close .col _ j W.h)
    refine growth hnn (v.cb_time hx hy l hp hsite) (.inr ⟨rfl,?_⟩)
    apply (G.C.le_meetTime_iff G.B G.cb ..).2
    exact (G.A.realY_meetPoint_right G.B G.ab _).trans_le hcmp
  | west j b t r =>
    have hstrip : Fits (Axis.col.strip b t (j+1)) ⟨j+1,r,b,t⟩ := ⟨le_rfl,room.hx,le_rfl,le_rfl⟩
    obtain ⟨p,hp,hsite,hcmp⟩ := (H.corners f hr .col hstrip room.hy.le room.tall).2 _ te (Axis.close .col _ j W.h)
    refine growth hnn (v.cb_time hx hy e hp hsite) (.inl ⟨rfl,?_⟩)
    apply (G.C.meetTime_le_iff G.B G.cb ..).2
    exact hcmp.trans_eq (G.A.realY_meetPoint_right G.B G.ab _).symm

/-! ## Completing the finite strip sweep -/
private def remaining (R S : Rect) := (R.xLo-S.xLo) + (S.xHi-R.xHi) + (R.yLo-S.yLo) + (S.yHi-R.yHi)

private theorem step_or_done {R S : Rect} (hin : Fits R S) (hx : R.xLo < R.xHi) (hy : R.yLo < R.yHi) :
    R = S ∨ ∃ T, Step R T ∧ Fits T S ∧ remaining T S + 1 = remaining R S := by
  rcases R with ⟨l,r,b,t⟩; rcases S with ⟨L,R,B,T⟩; rcases hin with ⟨hl,hr,hb,ht⟩
  dsimp only at hl hr hb ht hx hy
  by_cases el : l = L
  · by_cases er : r = R
    · by_cases eb : b = B
      · by_cases et : t = T
        · left; congr
        · right; cases t <;> try omega
          refine ⟨_,Step.north ..,⟨hl,hr,hb,?_⟩,?_⟩ <;> dsimp [remaining] <;> omega
      · right; cases b <;> try omega
        refine ⟨_,Step.south ..,⟨hl,hr,?_,ht⟩,?_⟩ <;> dsimp [remaining] <;> omega
    · right; cases r <;> try omega
      refine ⟨_,Step.east ..,⟨hl,?_,hb,ht⟩,?_⟩ <;> dsimp [remaining] <;> omega
  · right; cases l <;> try omega
    refine ⟨_,Step.west ..,⟨?_,hr,hb,ht⟩,?_⟩ <;> dsimp [remaining] <;> omega

private theorem Pass.sweep (H : Pass G W F d U) (f : Fine W d U) (v : Speeds G V s) {R : Rect}
    (room : Room R d U) (hin : Fits R W.S) :
    G.span (W.S.scale W.h) ≤ (1+margin V s)^(remaining R W.S) * G.span (R.scale W.h) := by
  generalize eqn : remaining R W.S = n
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    rcases step_or_done hin room.hx room.hy with rfl | ⟨T,hstep,hT,he⟩
    · simp [← eqn,remaining]
    · have hj : remaining T W.S < n := by omega
      calc
        _ ≤ (1+margin V s)^(remaining T W.S) * G.span (T.scale W.h) :=
          ih _ hj (room.mono f.hd.le hstep.fits) hT rfl
        _ ≤ (1+margin V s)^(remaining T W.S) * ((1+margin V s) * G.span (R.scale W.h)) :=
          mul_le_mul_of_nonneg_left (H.step_span f v hstep room hT) (pow_nonneg (by linarith [v.margin_nonneg]) _)
        _ = _ := by rw [← mul_assoc, ← pow_succ, he, eqn]

/-- The square has at most `2q` missing layers (in particular at most `4q`). -/
theorem Pass.span_from_seed (H : Pass G W F d U) (f : Fine W d U) (v : Speeds G V s) {p z : Addr}
    (h : Seed G W F d U p z) :
    G.span (W.S.scale W.h) ≤ (1+margin V s)^(2*W.q) * ((G.point z).1 - (G.point p).1) := by
  obtain ⟨R,hin,room,hsub⟩ := h.aligned f
  have nsteps : remaining R W.S ≤ 2*W.q := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hin
    have hx := room.hx; have hy := room.hy
    dsimp only [remaining,Window.S,Rect.center,Rect.square] at h₁ h₂ h₃ h₄ ⊢; omega
  apply (H.sweep f v room hin).trans
  change _ ≤ (1+margin V s)^(2*W.q) * G.span (endpoints p z)
  exact mul_le_mul (pow_le_pow_right₀ (by linarith [v.margin_nonneg]) nsteps) (G.span_le hsub)
    (G.span_nonneg (R := R.scale W.h) (Nat.mul_le_mul_right W.h room.hx.le) (Nat.mul_le_mul_right W.h room.hy.le))
    (pow_nonneg (by linarith [v.margin_nonneg]) _)

/-! ## A local fatness test: the diameter upper bound and an actual time witness -/

/-- Uniform choice of sufficiently fine mesh is possible before looking at
any board, even if the resolution must be dyadic. -/
theorem exists_dyadic_resolution {d U : ℝ} (hd : 0 < d) (hU : 1 ≤ U) :
    ∃ e : ℕ, ∀ W : Window, 2^e ≤ W.q → Fine W d U := by
  let k := spacing d U
  have hk : 0 < k := div_pos hd (mul_pos (by norm_num) (zero_lt_one.trans_le hU))
  let threshold := max (4/k) (2*(10*U+2)/(d*k))
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt threshold (by norm_num : (1:ℝ)<2)
  refine ⟨e, fun W hW => ?_⟩
  have hq : threshold ≤ W.q := he.le.trans (by exact_mod_cast hW)
  have h₁ := (div_le_iff₀ hk).mp ((le_max_left ..).trans hq)
  have h₂ := (div_le_iff₀ (mul_pos hd hk)).mp ((le_max_right ..).trans hq)
  exact ⟨hd,hU,by change 4 ≤ k*W.q; linarith only [h₁],by change _ < d*(k*W.q/2); linarith only [h₂]⟩

def factor (V s : ℝ) := max (2*V) (1+margin V s)
def timeFraction (V s : ℝ) (q : ℕ) := (factor V s ^ (4*q))⁻¹

theorem Speeds.one_le_factor (v : Speeds G V s) : 1 ≤ factor V s :=
  (le_add_of_nonneg_right v.margin_nonneg).trans (le_max_right ..)

theorem Speeds.fraction_pos (v : Speeds G V s) (q : ℕ) : 0 < timeFraction V s q :=
  inv_pos.mpr (pow_pos (zero_lt_one.trans_le v.one_le_factor) _)

/-- The closed rank rectangle of `S`, with the address offset undone. -/
def Chart.square (G : Chart) (W : Window) : RankRect := G.box (W.S.scale W.h)
  (Nat.mul_le_mul_right W.h (Nat.le_add_right ..)) (Nat.mul_le_mul_right W.h (Nat.le_add_right ..))

theorem rank_mem_square {p : Addr} (hp : p ∈ occupied F (W.central.scale W.h)) :
    G.rank p ∈ (G.square W).carrier := G.mem_box.mpr ((W.central_fits.scale W.h).vertices
      ((W.central.scale W.h).cells_subset_vertices (mem_occupied.mp hp).1))

/-- The nontrivial direction: an upper bound on the diameter of `S`, not just
on the spanned or rounded-in rectangle. -/
theorem Pass.diam_from_seed (H : Pass G W F d U) (f : Fine W d U) (v : Speeds G V s) {p z : Addr}
    (h : Seed G W F d U p z) : Metric.diam (G.A.rankImage G.B G.ab (G.square W)) ≤
    factor V s ^ (4*W.q) * ((G.point z).1 - (G.point p).1) := by
  let R := W.S.scale W.h
  let T := (G.point z).1 - (G.point p).1
  have ht : 0 ≤ T := sub_nonneg.mpr h.forward.le
  have hx : R.xLo ≤ R.xHi := Nat.mul_le_mul_right W.h (Nat.le_add_right ..)
  have hy : R.yLo ≤ R.yHi := Nat.mul_le_mul_right W.h (Nat.le_add_right ..)
  have hc := zero_le_one.trans v.one_le_factor
  have hm := pow_le_pow_left₀ (by linarith [v.margin_nonneg]) (le_max_right (2*V) (1+margin V s)) (2*W.q)
  calc
    _ ≤ 2*(max 1 (max |G.aLo| |G.bHi|)*G.span R) := G.A.diam_rankImage_le G.B G.ab (G.square W)
    _ ≤ (2*V)*((1+margin V s)^(2*W.q)*T) := by
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left v.K_le (by norm_num)) (H.span_from_seed f v h)
        (G.span_nonneg (R := R) hx hy) (by have := v.one; positivity)
    _ ≤ factor V s * (factor V s ^ (2*W.q)*T) := mul_le_mul (le_max_left ..)
      (mul_le_mul_of_nonneg_right hm ht) (mul_nonneg (pow_nonneg (by linarith [v.margin_nonneg]) _) ht) hc
    _ = factor V s ^ (2*W.q+1) * T := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ v.one_le_factor (by have := W.qpos; omega)) ht

/-- A single pair of designated integer sites witnesses *all* the conclusions.
`early_mem`, `late_mem` include both central-half and site-finset membership;
`wide`, `tall` use signed differences in the indicated opposite directions. -/
structure Witness (G : Chart) (W : Window) (F : Finset Addr) (d U V s : ℝ) (p z : Addr)
    (u : Fin (G.k+1)) : Prop extends Seed G W F d U p z where
  early_hit : G.C.Y u (G.point p).1 = (G.point p).2
  late_hit : G.C.Y u (G.point z).1 = (G.point z).2
  duration : timeFraction V s W.q * Metric.diam (G.A.rankImage G.B G.ab (G.square W)) ≤
    (G.point z).1 - (G.point p).1

theorem Pass.local_witness (H : Pass G W F d U) (f : Fine W d U) (v : Speeds G V s) :
    ∃ p z u, Witness G W F d U V s p z u := by
  obtain ⟨p,z,h⟩ := H.exists_seed f
  have hp := H.sites p (mem_occupied.mp h.early_mem).2
  have hz := H.sites z (mem_occupied.mp h.late_mem).2
  have eqk := G.same_knot hp hz h.common
  refine ⟨p,z,G.knot p,h, G.C.Y_upperKnot (G.site_spec hp).1, ?_, ?_⟩
  · rw [eqk]; exact G.C.Y_upperKnot (G.site_spec hz).1
  · exact (inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le v.one_le_factor) _)).mpr (H.diam_from_seed f v h)

/-- The same pair pays for area, using the already-checked three-bank tent
estimate in its *containing* square. -/
theorem Witness.fatness {p z u} (h : Witness G W F d U V s p z u) (v : Speeds G V s) :
    (s*(timeFraction V s W.q)^2/4) * (Metric.diam (G.A.rankImage G.B G.ab (G.square W)))^2 ≤
      volume.real (G.A.rankImage G.B G.ab (G.square W)) := by
  have harea := G.A.area_rankImage_ge_of_sites G.B G.ab G.C (G.square W)
    (rank_mem_square h.early_mem) (rank_mem_square h.late_mem) u.val v.pos v.ac v.cb
    (by simpa only [WireBank.realY_natCast, Chart.point] using h.early_hit) (by simpa only [WireBank.realY_natCast, Chart.point] using h.late_hit)
    h.forward.le
  have ht := pow_le_pow_left₀ (mul_nonneg (v.fraction_pos _).le Metric.diam_nonneg) h.duration 2
  calc
    _ = s*(timeFraction V s W.q * Metric.diam (G.A.rankImage G.B G.ab (G.square W)))^2/4 := by ring
    _ ≤ s*((G.point z).1 - (G.point p).1)^2/4 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht v.pos.le) (by norm_num)
    _ ≤ _ := harea

/-- Bit version of the lower test, for boards exposing both tests as masses. -/
def siteBit (F : Finset Addr) (p : Addr) : ℝ := if p ∈ F then 1 else 0

theorem mass_siteBit (F : Finset Addr) (R : Rect) : R.mass (siteBit F) = ((occupied F R).card:ℝ) :=
  sum_boole _ _

/-- Adapter for a real tariff on absolute unit addresses. No per-cell cap on
`w` is required. Only local domination on the tested tiles is needed. -/
theorem Pass.of_bills (hs : ∀ p ∈ F, G.Site p) {w : Addr → ℝ}
    (hb : ∀ a ∈ W.triple.cells, d*(W.h:ℝ)^2 ≤ (Rect.tile W.h a).mass (siteBit F))
    (hw : TileBound W.triple W.h w U)
    (hle : ∀ p ∈ (W.triple.scale W.h).cells, (bill G.count p:ℝ) ≤ w p) : Pass G W F d U :=
  ⟨hs,fun a ha => (hb a ha).trans_eq (mass_siteBit ..),hw.of_le hle⟩
end E101.RankLocal
