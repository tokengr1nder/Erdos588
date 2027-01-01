/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Geometry.RankFlags
public import Submission.E101.Geometry.RankHarvest
public import Submission.E101.Geometry.Shield

@[expose] public noncomputable section

/-! # The finite rank table of a ported drawing

Knot 0 is at board address 0 in both coordinates. A bank of `a` distinct
physical labels has **last knot `a-1`**, including when `a = 1`.
No velocity restriction is imposed on unused names in the input diagram.
-/
namespace E101.Restart
open Finset RankTree RankBill RankHarvest
open scoped Classical
section
open RankLocal

-- Bundle the two name types without equating their universe levels.
set_option linter.checkUnivs false in
/-- A member of the input family. Only the selected rows need be finite. -/
structure Source.{u,v} (gap δ : ℝ) where
  W : Type u
  R : Type v
  [finiteW : Fintype W]
  D : FourDiagram W R
  rows : Finset R
  ports : Ports D rows gap
  dense : δ * (Fintype.card W : ℝ)^2 ≤ rows.card

attribute [instance] Source.finiteW

abbrev Source.numW {gap δ} (S : Source gap δ) := Fintype.card S.W

variable {W R : Type*} [Fintype W] {D : FourDiagram W R} {A : Finset R} {gap δ : ℝ}

def names (D : FourDiagram W R) (A : Finset R) (i : Fin 4) := A.image (fun r => D.slot r i)

/-- Enumerate the *distinct* witnesses in this role, not the rows and not
rank curves at a chosen time. -/
def enumNames (hA : A.Nonempty) (i : Fin 4) :
    Fin ((names D A i).card - 1 + 1) ≃ (names D A i) := by
  have hp : 0 < (names D A i).card := (hA.image _).card_pos
  exact (Finset.equivFinOfCardEq (by omega)).symm

def bank (P : Ports D A gap) (hA : A.Nonempty) (i : Fin 4) :
    WireBank ((names D A i).card - 1) (P.lo i) (P.hi i) where
  slope j := D.vel (enumNames hA i j).val
  offset j := D.off (enumNames hA i j).val
  slope_mem j := by
    obtain ⟨r, hr, he⟩ := mem_image.mp (enumNames (D := D) hA i j).property
    rw [← he]; exact P.hits r hr i

def realized (P : Ports D A gap) (hA : A.Nonempty) (i : Fin 4) : (bank P hA i).InDiagram D where
  label := (enumNames hA i).toEmbedding.trans (Function.Embedding.subtype _)
  vel_eq _ := rfl
  off_eq _ := rfl

theorem bank_hits (P : Ports D A gap) (hA : A.Nonempty) (i : Fin 4) (r : R) (hr : r ∈ A) :
    (bank P hA i).Hits (D.pos r) := by
  let w : names D A i := ⟨D.slot r i, mem_image_of_mem _ hr⟩
  refine ⟨(enumNames hA i).symm w, ?_⟩
  simp only [WireBank.height, bank, Equiv.apply_symm_apply, w, add_comm (D.off _)]
  exact D.on_wire r i

/-- The realization maps and the hit certificates refer to the same banks. -/
structure Table (D : FourDiagram W R) (A : Finset R) (gap : ℝ) where
  G : Chart
  origin : G.o = 0
  left : G.A.InDiagram D
  right : G.B.InDiagram D
  middle : G.C.InDiagram D
  hits : ∀ r ∈ A, G.A.Hits (D.pos r) ∧ G.B.Hits (D.pos r) ∧ G.C.Hits (D.pos r)
  speed : Speeds G 1 gap

def tableOfPorts (P : Ports D A gap) (hg : 0 < gap) (hA : A.Nonempty) : Table D A gap := by
  have ac := P.gaps 0 1 (by decide)
  have cb := P.gaps 1 2 (by decide)
  have bound i : max |P.lo i| |P.hi i| ≤ 1 := by
    obtain ⟨lo, ord, hi⟩ := P.bounds i
    exact max_le (abs_le.mpr ⟨lo, ord.trans hi⟩) (abs_le.mpr ⟨lo.trans ord, hi⟩)
  let G : Chart := { A := bank P hA 0, B := bank P hA 2, C := bank P hA 1,
                     ac := by linarith, cb := by linarith, o := 0 }
  exact ⟨G, rfl, realized P hA 0, realized P hA 2, realized P hA 1,
    fun r hr => ⟨bank_hits P hA 0 r hr, bank_hits P hA 2 r hr, bank_hits P hA 1 r hr⟩,
    ⟨le_rfl, hg, bound 0, bound 1, bound 2, by change gap ≤ P.lo 1 - P.hi 0; linarith,
      by change gap ≤ P.lo 2 - P.hi 1; linarith⟩⟩

/-- Choose thresholds using only the density in **original wire arity**. -/
def lower (δ : ℝ) := (δ / 16) / 4
def cap (δ : ℝ) := max 1 (2*3 / lower δ)

def height (n : ℕ) := Nat.clog 2 (n+2)

theorem square_cells (n : ℕ) : (Rect.square 0 0 (paddedSide n)).cells = Jensen.squareBoard (height n) := by
  simp [Rect.square, Rect.cells, Jensen.squareBoard, height, paddedSide, Nat.Ico_zero_eq_range]

theorem board_card (N : ℕ) : (Jensen.squareBoard N).card = (2^N)^2 := by simp [Jensen.squareBoard, sq]

theorem board_nonempty (N : ℕ) : (Jensen.squareBoard N).Nonempty := by rw [← card_pos, board_card]; positivity

namespace Table
variable (T : Table D A gap)

def sites := T.G.A.paddedSites T.G.B T.G.o (A.image D.pos)
def tariff (p : RankLocal.Addr) : ℝ := D.rankTariff T.G.A T.G.B T.G.ab T.G.C T.G.o p

theorem cert (p) (hp : p ∈ T.sites) : T.G.Site p := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
  obtain ⟨ha,hb,hc⟩ := T.hits r hr
  exact ⟨_,ha,hb,hc,rfl⟩

/-- Bits do not replicate beyond the last closed knot. -/
theorem site_extent {p} (hp : p ∈ T.sites) : p.1 ≤ T.G.n ∧ p.2 ≤ T.G.m := by
  obtain ⟨z, _, rfl⟩ := mem_image.mp hp
  rw [T.origin, zero_add]
  exact ⟨Nat.le_of_lt_succ (T.G.A.upperKnot z).isLt,
    Nat.le_of_lt_succ (T.G.B.upperKnot z).isLt⟩

private theorem size_le {n : ℕ} {lo hi : ℝ} {B : WireBank n lo hi} (I : B.InDiagram D) :
    n+1 ≤ Fintype.card W := by simpa using Fintype.card_le_of_embedding I.label

theorem sites_subset : T.sites ⊆ Jensen.squareBoard (height (Fintype.card W)) := by
  rw [← square_cells]
  apply WireBank.paddedSites_subset
  all_goals rw [T.origin]; have := (paddedSide_bounds (Fintype.card W)).1
  · have := size_le T.left; change 0 + T.G.n < _; omega
  · have := size_le T.right; change 0 + T.G.m < _; omega

theorem card_sites : T.sites.card = A.card := by
  rw [sites, WireBank.card_paddedSites _ _ T.G.ab, card_image_of_injective _ D.pos_inj]
  intro z hz
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
  exact ⟨(T.hits r hr).1, (T.hits r hr).2.1⟩

theorem bit_mass : ∑ p ∈ Jensen.squareBoard (height (Fintype.card W)), siteBit T.sites p = (A.card : ℝ) := by
  rw [← T.card_sites]; simp only [siteBit, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr T.sites_subset]

theorem rank_le (p) : (bill T.G.count p : ℝ) ≤ T.tariff p := Nat.cast_le.mpr (Nat.le_add_right ..)

theorem flag_le (p) : (D.flagBill T.G.A T.G.B T.G.o p : ℝ) ≤ T.tariff p :=
  Nat.cast_le.mpr (Nat.le_add_left ..)

theorem tariff_mass : ∑ p ∈ Jensen.squareBoard (height (Fintype.card W)), T.tariff p ≤
    3 * (paddedSide (Fintype.card W) : ℝ)^2 := by
  let n := Fintype.card W
  let P := paddedSide n
  have hn : n ≤ P := (Nat.le_add_right n 2).trans (paddedSide_bounds n).1
  have hc := (size_le T.middle).trans hn
  have bound := D.mass_rankTariff_le T.G.A T.G.B T.G.ab T.G.C T.G.ac.le T.G.cb.le T.G.o P
  have h : (Rect.square 0 0 P).mass (D.rankTariff T.G.A T.G.B T.G.ab T.G.C T.G.o) ≤ 3*P^2 := calc
    _ ≤ _ := bound
    _ ≤ 2*P*P + P*P := Nat.add_le_add (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul hn ((Nat.sub_le ..).trans hn))
    _ = _ := by ring
  rw [← square_cells]
  have hc := (Nat.cast_le (α := ℝ)).mpr h
  push_cast only [Rect.cast_mass, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hc
  exact hc

/-- Jensen input on the entire square, not assumptions on any of its parts. -/
theorem bounds (hδ : 0 < δ) (hn : 2 ≤ Fintype.card W) (dense : δ * (Fintype.card W : ℝ)^2 ≤ A.card) :
    Jensen.Bounds (Jensen.squareBoard (height (Fintype.card W))) (siteBit T.sites) T.tariff (lower δ) (cap δ) := by
  let n := Fintype.card W
  let B := Jensen.squareBoard (height n)
  let P := paddedSide n
  have hcard : (B.card : ℝ) = (P:ℝ)^2 := by exact_mod_cast board_card (height n)
  have pos : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (board_nonempty _).card_pos
  have small : P ≤ 4*n := by have := (paddedSide_bounds n).2; change 2 ≤ n at hn; dsimp [P]; omega
  have sqle : (P:ℝ)^2 ≤ (4*(n:ℝ))^2 := by apply pow_le_pow_left₀ (by positivity); exact_mod_cast small
  apply Jensen.Bounds.of_means (W := 3) (δ := δ/16) (by positivity)
  · intro x _; simp only [siteBit]; split <;> norm_num
  · intro x _; simp only [siteBit]; split <;> norm_num
  · intro x _; exact Nat.cast_nonneg _
  · change δ/16 ≤ (∑ p ∈ B, siteBit T.sites p) / B.card
    rw [le_div_iff₀ pos, hcard, T.bit_mass]
    calc
      _ ≤ δ/16 * (4*(n:ℝ))^2 := mul_le_mul_of_nonneg_left sqle (by positivity)
      _ = δ * (n:ℝ)^2 := by ring
      _ ≤ _ := dense
  · change (∑ p ∈ B, T.tariff p) / B.card ≤ 3
    rw [div_le_iff₀ pos, hcard]; exact T.tariff_mass
end Table
end

/-! ## Fixed bottom, unbounded tops strictly clear of the padded region -/
section
open RankLocal (siteBit)

/-- Width at most `2*h` in each of the two transverse directions. -/
def strips (P h x y : ℕ) : Finset Addr := (Ico (x-h) (x+h) ×ˢ range P) ∪ (range P ×ˢ Ico (y-h) (y+h))

def ban (N J x y : ℕ) : Finset (Finset Addr) :=
  (Jensen.dyadic (Jensen.squareBoard N) J).parts.filter (· ⊆ strips (2^N) (2^J) x y)

theorem ban_area (N J x y : ℕ) : Jensen.area (ban N J x y) ≤ 4 * (2:ℝ)^J * (2:ℝ)^N := by
  let P := 2^N
  let h := 2^J
  have sub : (ban N J x y).biUnion id ⊆ strips P h x y := by
    intro p hp
    obtain ⟨H, hH, hp⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hH).2 hp
  have count : (strips P h x y).card ≤ 4*h*P := calc
    _ ≤ _ := card_union_le ..
    _ ≤ (2*h)*P + P*(2*h) := by
      simp only [card_product, Nat.card_Ico, card_range]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring
  have subparts : ban N J x y ⊆ (Jensen.dyadic (Jensen.squareBoard N) J).parts := filter_subset ..
  rw [Jensen.area_eq_card_union subparts]
  exact_mod_cast (card_le_card sub).trans count

private theorem extent_of_hit {S : Node} {N x y : ℕ}
    (part : S.cells ∈ (Jensen.dyadic (Jensen.squareBoard N) S.lev).parts)
    (free : S.cells ∉ ban N S.lev x y) {p} (hp : p ∈ S.cells) (hx : p.1 ≤ x) (hy : p.2 ≤ y) :
    S.rect.xHi ≤ x ∧ S.rect.yHi ≤ y := by
  by_contra out
  apply free (mem_filter.mpr ⟨part, ?_⟩)
  intro z hz
  have hzB := (Jensen.dyadic _ _).le part hz
  obtain ⟨z₁,z₂⟩ : z.1 < 2^N ∧ z.2 < 2^N := by simpa [Jensen.squareBoard] using hzB
  have pos := Rect.mem_cells.mp hp
  have bp := Rect.mem_cells.mp hz
  simp only [Node.rect, Rect.square] at pos bp out
  change z ∈ strips (2^N) S.side x y
  simp only [strips, mem_union, mem_product, mem_Ico, mem_range]; omega

private theorem exists_hit_of_buffered {sites H : Finset Addr} {w : Addr → ℝ} {d U : ℝ} (hd : 0 < d)
    (buf : Jensen.Buffered H (siteBit sites) w d U) : ∃ p ∈ H, p ∈ sites := by
  by_contra! none
  have zero : Jensen.mean H (siteBit sites) = 0 := by
    unfold Jensen.mean siteBit; rw [sum_eq_zero fun p hp => ite_eq_right (none p hp), zero_div]
  linarith only [zero, buf.1, hd]

/-- Interior extent concerns the **far vertices**, not just the last cells.
Use it on the address returned by `harvest_of_top`. -/
structure GoodTop {W R : Type*} [Fintype W] {D : FourDiagram W R} {A : Finset R} {gap : ℝ}
    (T : Table D A gap) (δ ε : ℝ) (j J : ℕ) (H : Finset Addr) : Prop where
  fits : J ≤ height (Fintype.card W)
  part : H ∈ (Jensen.dyadic (Jensen.squareBoard (height (Fintype.card W))) J).parts
  extent : ∀ a, (Node.mk J a).cells = H →
    (Node.mk J a).rect.xHi ≤ T.G.o.1 + T.G.n ∧ (Node.mk J a).rect.yHi ≤ T.G.o.2 + T.G.m
  buffered : Jensen.Buffered H (siteBit T.sites) T.tariff (lower δ) (cap δ)
  failure : (Jensen.bad (Jensen.dyadic (Jensen.squareBoard (height (Fintype.card W)))) j J H
    (siteBit T.sites) T.tariff (lower δ) (cap δ)).card ≤ ε*H.card

/-- For a *finite* list of requested levels, get one late board on which
both the height and the whole excluded area satisfy the fixed-bottom test. -/
private theorem room (n x y : ℕ → ℕ) (grow : ∀ i, i ≤ n i) {d : ℝ} (hd : 0 < d) (T K : ℕ) :
    ∃ i ≥ K, T ≤ height (n i) ∧ ∀ J ≤ T,
      Jensen.area (ban (height (n i)) J (x i) (y i)) ≤ (d/2)*(Jensen.squareBoard (height (n i))).card := by
  let i := max K (max (2^T) ⌈8*(2:ℝ)^T/d⌉₊)
  let N := height (n i)
  have hi : i ≤ 2^N := (grow i).trans ((Nat.le_add_right _ 2).trans (paddedSide_bounds _).1)
  have hT : 2^T ≤ 2^N := ((le_max_left ..).trans (le_max_right ..)).trans hi
  have hcost : ⌈8*(2:ℝ)^T/d⌉₊ ≤ 2^N := ((le_max_right ..).trans (le_max_right ..)).trans hi
  have h : 8*(2:ℝ)^T ≤ (2:ℝ)^N * d := (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (by exact_mod_cast hcost))
  refine ⟨i, le_max_left .., (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hT, fun J hJ => ?_⟩
  rw [board_card]; push_cast
  calc
    _ ≤ 4 * (2:ℝ)^J * (2:ℝ)^N := ban_area ..
    _ ≤ 4 * (2:ℝ)^T * (2:ℝ)^N := by gcongr; norm_num
    _ ≤ d/2 * ((2:ℝ)^N)^2 := by nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (2:ℝ)^N by positivity)]

variable {gap δ : ℝ}

/-- Choose one bottom exponent, *after* the tolerance. No condition on
spacing of successive arities: the enumerated boards need only dominate
their indices (reindex any unbounded input this way). -/
theorem exists_fixed_top (S : ℕ → Source gap δ) (T : ∀ i, Table (S i).D (S i).rows gap)
    (grow : ∀ i, i+2 ≤ (S i).numW) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, ∀ K : ℕ, ∃ i ≥ K, ∃ J ≥ max (j+1) K, ∃ H, GoodTop (T i) δ ε j J H := by
  have hd : 0 < lower δ := by unfold lower; positivity
  obtain ⟨j, hj⟩ := Jensen.exists_fixed_bottom
    (P := fun i => Jensen.dyadic (Jensen.squareBoard (height (S i).numW)))
    (fun i => Jensen.dyadic_mono _) (fun i => board_nonempty _)
    (fun i => (T i).bounds hδ ((Nat.le_add_left 2 i).trans (grow i)) (S i).dense) hε
    (fun i => height (S i).numW) (fun i J => ban (height (S i).numW) J (T i).G.n (T i).G.m)
    (room _ _ _ (fun i => (Nat.le_add_right i 2).trans (grow i)) hd)
  refine ⟨j, fun K => ?_⟩
  obtain ⟨i, hi, J, hJ, fit, H, part, free, buf, bad⟩ := hj K
  obtain ⟨p, hp, hs⟩ := exists_hit_of_buffered hd buf
  obtain ⟨hx, hy⟩ := (T i).site_extent hs
  refine ⟨i, hi, J, hJ, H, fit, part, fun a he => ?_, buf, bad⟩
  rw [(T i).origin, Prod.fst_zero, Prod.snd_zero, zero_add, zero_add]
  exact extent_of_hit (S := ⟨J,a⟩) (he ▸ part) (he ▸ free) (he ▸ hp) hx hy
end

/-! ## The physical harvest and the wire bill on the same fourfold rows -/
section
variable {W R : Type*} [Fintype W] {D : FourDiagram W R} {A : Finset R} {gap δ ε : ℝ}

/-- All physical conclusions concern one subset of the original rows. In
particular the arity bound counts the fourth port too, not just chart wires. -/
theorem GoodTop.paid_patch {T : Table D A gap} {j l m : ℕ} {H : Finset Addr}
    (good : GoodTop T δ ε j (l+2) H) (room : j+(m+2) ≤ l)
    (res : Resolution m (lower δ) (cap δ)) (tol : (rates m 1 gap).Admits (m+2) ε) :
    ∃ a, (top l a).cells = H ∧ ∃ Z ⊆ A,
      Patch (j+(m+2)) T.G (Node.quarter l a) (rates m 1 gap) 1 D.pos Z ∧
      ((D.witnessWires Z).card : ℝ) ≤ 16 * (ambientCap : ℝ) * cap δ * (2:ℝ)^l := by
  obtain ⟨a, he, F, tree⟩ := harvest_of_top good.fits room good.part good.failure res T.speed tol
    T.cert (fun z _ => T.rank_le z)
  obtain ⟨hc, hf⟩ := rates_pos T.speed m
  obtain ⟨Z, sub, patch⟩ := separated_rows A D.pos D.pos_inj.injOn T.hits tree hc hf zero_lt_one
  exact ⟨a, he, Z, sub, patch, rankCrop_arity_of_top_mean T.G T.left T.right Z (good.extent a he)
    patch.loc (fun z _ => T.flag_le z) (he ▸ good.buffered.2)⟩

/-- Fix resolution, then tolerance, then one bottom. Only then request an
arbitrarily large quarter exponent `l`. No comparable-leaf count, local
fatness, extent, or wire bound is an input. -/
theorem exists_paid_patches (S : ℕ → Source gap δ) (T : ∀ i, Table (S i).D (S i).rows gap)
    (grow : ∀ i, i+2 ≤ (S i).numW) (hδ : 0 < δ) :
    ∃ m j : ℕ, ∀ K : ℕ, ∃ i ≥ K, ∃ l ≥ K, ∃ a, ∃ Z ⊆ (S i).rows,
      Patch (j+(m+2)) (T i).G (Node.quarter l a) (rates m 1 gap) 1 (S i).D.pos Z ∧
      (((S i).D.witnessWires Z).card : ℝ) ≤ 16 * (ambientCap : ℝ) * cap δ * (2:ℝ)^l := by
  have hd : 0 < lower δ := by unfold lower; positivity
  obtain ⟨m, res⟩ := exists_resolution hd (show 1 ≤ cap δ from le_max_left ..)
  obtain ⟨hc, hf⟩ := rates_pos (T 0).speed m
  obtain ⟨ε, hε, tol⟩ := (rates m 1 gap).exists_tolerance hc hf (m+2)
  obtain ⟨j, fixed⟩ := exists_fixed_top S T grow hδ hε
  refine ⟨m, j, fun K => ?_⟩
  obtain ⟨i, hi, J, hJ, H, good⟩ := fixed (max K (j+(m+2)) + 2)
  obtain ⟨l, rfl⟩ : ∃ l, J = l+2 := Nat.exists_eq_add_of_le' (by omega)
  obtain ⟨a, _, Z, sub, patch, arity⟩ := good.paid_patch (by omega) res tol
  exact ⟨i, by omega, l, by omega, a, Z, sub, patch, arity⟩
end

/-! ## From one paid crop to a window in physical mesh units -/
section
open RankLocal (Chart)
variable {W R : Type*} [Fintype W] {D : FourDiagram W R} {A Z : Finset R} {gap : ℝ}

/-- All slots, including the unused-in-the-chart fourth role, are retained.
Translate both physical coordinates by `-o`, then multiply by `m`. -/
abbrev frame (D : FourDiagram W R) (Z : Finset R) (o : ℝ × ℝ) (m : ℝ) (hm : 0 < m) :=
  (D.rankCrop Z).recenterScale o m hm

/-- Exactly the input intervals, not new bins obtained after scaling. -/
def framePorts (P : Ports D A gap) (sub : Z ⊆ A) (o : ℝ × ℝ) {m : ℝ} (hm : 0 < m) :
    Ports (frame D Z o m hm) univ gap where
  lo := P.lo
  hi := P.hi
  bounds := P.bounds
  gaps := P.gaps
  hits r _ j := P.hits r.val (sub r.property) j

/-- In particular no speed bound on the full source alphabet is needed. -/
theorem witness_speed (P : Ports D A gap) (sub : Z ⊆ A) (w : D.witnessWires Z) : |D.vel w.val| ≤ 1 := by
  obtain ⟨r, hr, j, hj⟩ := FourDiagram.mem_witnessWires.mp w.property
  rw [← hj]
  have hit := P.hits r (sub hr) j
  exact abs_le.mpr ⟨(P.bounds j).1.trans hit.1, hit.2.trans (P.bounds j).2.2⟩

/-- Physical length of one unit after the change of frame, measured in the
old drawing. The new side is `L = Q.side`, **not** the old arity. -/
def meshUnit (G : Chart) (Q : Node) := diam G Q / Q.side

theorem meshUnit_pos {G : Chart} {Q : Node} (hd : 0 < diam G Q) : 0 < meshUnit G Q :=
  div_pos hd (Nat.cast_pos.mpr Q.side_pos)

/-- `f` is the now fixed exponent of a bottom leaf. Dividing the harvested
count by `2^(2*f)` is essential for a density in units of `L²`. -/
def meshBounds (f : ℕ) (ρ : Rates) (U : ℝ) (hc : 0 < ρ.c) (hf : 0 < ρ.f) : Shield.Bounds where
  side := 1
  speed := 1
  spacing := 1
  wires := 16 * (ambientCap : ℝ) * U
  density := density ρ 1 / ((2:ℝ)^f)^2
  side_nonneg := zero_le_one
  speed_nonneg := zero_le_one
  spacing_pos := zero_lt_one
  density_pos := div_pos (density_pos hc hf zero_le_one) (by positivity)

/-- Make the visible window for shielding on its *actual* alphabet. The
spacing supplied by the patch in these units is at least `2^f ≥ 1`. -/
theorem visible_of_patch {f : ℕ} {ρ : Rates} {G : Chart} {Q : Node} {U : ℝ}
    (P : Ports D A gap) (sub : Z ⊆ A) (patch : Patch f G Q ρ 1 D.pos Z)
    (paid : ((D.witnessWires Z).card : ℝ) ≤ 16 * (ambientCap : ℝ) * U*Q.side) (hc : 0 < ρ.c) (hf : 0 < ρ.f) :
    ∃ o, (frame D Z o (meshUnit G Q)⁻¹ (inv_pos.mpr (meshUnit_pos patch.diam_pos))).VisibleWindow
      (meshBounds f ρ U hc hf) univ 0 Q.side := by
  let L : ℝ := Q.side
  let u := meshUnit G Q
  have hL : 0 < L := Nat.cast_pos.mpr Q.side_pos
  have hu : 0 < u := meshUnit_pos patch.diam_pos
  have boxScale : u*(L/2) = diam G Q/2 := by
    change (diam G Q/L)*(L/2) = _; rw [← mul_div_assoc, div_mul_cancel₀ _ hL.ne']
  have sepScale : u*1 ≤ 1 * scale f G Q := by
    rw [mul_one, one_mul]; change diam G Q / L ≤ ((2:ℝ)^f/L) * diam G Q
    calc
      _ = (1/L)*diam G Q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hL.le) patch.diam_pos.le
  obtain ⟨o, disk⟩ := patch.disk
  have box : ∀ p ∈ (univ : Finset Z), (D.rankCrop Z).pos p ∈ Metric.closedBall o (u*(L/2)) :=
    fun p _ => boxScale ▸ disk p p.property
  have sep : ((univ : Finset Z) : Set Z).Pairwise fun p q => u*1 ≤ dist ((D.rankCrop Z).pos p) ((D.rankCrop Z).pos q) :=
    fun p _ q _ ne => sepScale.trans (patch.separated p.property q.property (fun he => ne (Subtype.ext he)))
  obtain ⟨box', sep'⟩ := (D.rankCrop Z).normalize_window univ o hu box sep
  refine ⟨o, by exact_mod_cast Q.side_pos, ?_, sep', witness_speed P sub, ?_, ?_⟩
  · simpa only [meshBounds, one_mul] using box'
  · simpa only [Fintype.card_coe, meshBounds] using paid
  · rw [card_univ, Fintype.card_coe]
    change density ρ 1 / ((2:ℝ)^f)^2 * L^2 ≤ _
    calc
      _ = density ρ 1 * (L/(2:ℝ)^f)^2 := by rw [div_pow]; ring
      _ ≤ _ := patch.count
end

/-! ## Shield in the priced alphabet, return a subdrawing on original names -/
section
variable {W R : Type*} [Fintype W] {D : FourDiagram W R} {Z : Finset R}

/-- The input wire bound need hold only on `D.witnessWires Z`. Wires not
used by a successful row are not put back in the final alphabet. -/
theorem shield_subrows {P : Shield.Bounds} {o : ℝ × ℝ} {m η L : ℝ} {hm : 0 < m}
    (H : (frame D Z o m hm).VisibleWindow P univ 0 L) (hη : 0 < η) :
    ∃ T ⊆ Z, (frame D T o m hm).Shielded η univ univ ∧
      (frame D T o m hm).VisibleWindow (P.thinned η) univ 0 L := by
  let E := frame D Z o m hm
  obtain ⟨b, s, sh, count⟩ := E.exists_shielded_crop H hη
  let T : Finset R := s.image Subtype.val
  have size : T.card = s.card := card_image_of_injective _ Subtype.val_injective
  have sub : T ⊆ Z := image_subset_iff.mpr fun r _ => r.property
  let lift (r : T) : Z := ⟨r.val, sub r.property⟩
  have maps (r : T) : lift r ∈ s := by grind
  have mono : D.witnessWires T ⊆ D.witnessWires Z := by
    intro w hw
    obtain ⟨r, hr, j, rfl⟩ := FourDiagram.mem_witnessWires.mp hw
    exact D.slot_mem_witnessWires Z r (sub hr) j
  let wire (w : D.witnessWires T) : D.witnessWires Z := ⟨w.val, mono w.property⟩
  have used (w : D.witnessWires T) : ∃ r : T, ∃ j, (frame D T o m hm).slot r j = w := by
    obtain ⟨r, hr, j, he⟩ := FourDiagram.mem_witnessWires.mp w.property
    exact ⟨⟨r,hr⟩, j, Subtype.ext he⟩
  have live (w : D.witnessWires T) : wire w ∈ b := by
    obtain ⟨r, j, e⟩ := used w
    have he : E.slot (lift r) j = wire w := Subtype.ext (congrArg (fun v : D.witnessWires T => v.val) e)
    exact he ▸ sh.live (lift r) (maps r) j
  refine ⟨T, sub, ⟨fun _ _ _ => mem_univ _, ?_, ?_⟩, ⟨H.one_le, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro w _; obtain ⟨r,j,he⟩ := used w; exact ⟨r,mem_univ _,j,he⟩
  · intro p _ w _ other
    exact sh.guard (lift p) (maps p) (wire w) (live w) (fun j e => other j (Subtype.ext (congrArg (fun v : D.witnessWires Z => v.val) e)))
  · exact fun p _ => H.box (lift p) (mem_univ _)
  · intro p _ q _ ne
    have hne : lift p ≠ lift q := fun e => ne (Subtype.ext (congrArg (fun r : Z => r.val) e))
    exact @H.separated (lift p) (mem_univ _) (lift q) (mem_univ _) hne
  · exact fun w => H.speed (wire w)
  · rw [Fintype.card_coe]
    exact (Nat.cast_le.mpr (card_le_card mono)).trans (by simpa only [Fintype.card_coe, Shield.Bounds.thinned] using H.wires)
  · rw [card_univ, Fintype.card_coe, size]; exact count
end

/-! ## Finite geometric restart from ordered ports -/

/-- Intrinsic statement on the finite *new* drawing; no unused ambient names. -/
structure Restarted {W R : Type*} [Fintype W] [Fintype R] (E : FourDiagram W R)
    (gap c B : ℝ) (L : ℕ) : Prop where
  one_le : 1 ≤ L
  box : ∀ p, E.pos p ∈ Metric.closedBall 0 ((L:ℝ)/2)
  separated : Pairwise fun p q => 1 ≤ dist (E.pos p) (E.pos q)
  speed : ∀ w, |E.vel w| ≤ 1
  wires : (Fintype.card W : ℝ) ≤ B*L
  rows : c*(L:ℝ)^2 ≤ Fintype.card R
  shield : E.Shielded 1 univ univ
  ports : Nonempty (Ports E univ gap)

namespace Restarted
end Restarted

variable {gap δ : ℝ}

/-- A positive-sized input needs no independent nonempty-row assumption. -/
def Source.table (S : Source gap δ) (hg : 0 < gap) (hδ : 0 < δ) (hn : 0 < S.numW) : Table S.D S.rows gap := by
  have many : (0:ℝ) < S.rows.card := (mul_pos hδ (pow_pos (Nat.cast_pos.mpr hn) 2)).trans_le S.dense
  exact tableOfPorts S.ports hg (card_pos.mp (Nat.cast_pos.mp many))

private theorem restarted_of_window {W R : Type*} [Fintype W] [Fintype R] {E : FourDiagram W R}
    {f : ℕ} {ρ : Rates} {U : ℝ} {hc : 0 < ρ.c} {hf : 0 < ρ.f} {L : ℕ}
    (H : E.VisibleWindow ((meshBounds f ρ U hc hf).thinned 1) univ 0 L)
    (sh : E.Shielded 1 univ univ) (ports : Ports E univ gap) :
    Restarted E gap ((meshBounds f ρ U hc hf).keptDensity 1) (16 * (ambientCap : ℝ) * U) L := by
  refine ⟨by exact_mod_cast H.one_le, fun p => ?_, fun p q ne => ?_, H.speed, H.wires, ?_, sh, ⟨ports⟩⟩
  · simpa only [Shield.Bounds.thinned, meshBounds, one_mul] using H.box p (mem_univ p)
  · exact @H.separated p (mem_univ _) q (mem_univ _) ne
  · simpa only [card_univ, Shield.Bounds.thinned] using H.rows

/-- Bundled interface. There is no lower bound on the growth rate of `numW`
and not even a monotonicity hypothesis. The old and new sizes are both at least
the requested threshold. -/
theorem finite_restart (hg : 0 < gap) (hδ : 0 < δ) (S : ℕ → Source gap δ)
    (unbounded : ∀ n : ℕ, ∃ t, n ≤ (S t).numW) :
    ∃ c > 0, ∀ K : ℕ, ∃ L ≥ K, ∃ t, K ≤ (S t).numW ∧
      ∃ Z ⊆ (S t).rows, ∃ (o : ℝ × ℝ) (m : ℝ) (hm : 0 < m),
        Restarted (frame (S t).D Z o m hm) gap c (16 * (ambientCap : ℝ) * cap δ) L := by
  choose pick size using fun i : ℕ => unbounded (i+2)
  let seq i := S (pick i)
  have grow (i : ℕ) : i+2 ≤ (seq i).numW := size i
  let T (i : ℕ) := (seq i).table hg hδ (lt_of_lt_of_le (by omega : 0 < i+2) (grow i))
  obtain ⟨m, j, patches⟩ := exists_paid_patches seq T grow hδ
  obtain ⟨hc, hf⟩ := rates_pos (T 0).speed m
  let P := meshBounds (j+(m+2)) (rates m 1 gap) (cap δ) hc hf
  refine ⟨P.keptDensity 1, P.keptDensity_pos 1, fun K => ?_⟩
  obtain ⟨i, hi, l, hl, a, Z, sub, patch, paid⟩ := patches K
  let Q := Node.quarter l a
  have bill : (((seq i).D.witnessWires Z).card : ℝ) ≤ 16 * (ambientCap : ℝ) * cap δ * Q.side := by
    simpa only [Q, Node.quarter, Node.side, Nat.cast_pow, Nat.cast_ofNat] using paid
  obtain ⟨o, window⟩ := visible_of_patch (seq i).ports sub patch bill hc hf
  obtain ⟨Y, subY, shield, visible⟩ := shield_subrows window zero_lt_one
  let u := meshUnit (T i).G Q
  have hm : 0 < u⁻¹ := inv_pos.mpr (meshUnit_pos patch.diam_pos)
  refine ⟨Q.side, hl.trans (show l < 2^l from Nat.lt_two_pow_self).le, pick i, hi.trans ((Nat.le_add_right i 2).trans (size i)),
    Y, subY.trans sub, o, u⁻¹, hm, ?_⟩
  exact restarted_of_window visible shield (framePorts (seq i).ports (subY.trans sub) o hm)

/-- Unbundled input signature: density is measured in *all* source wires,
ports only on `A i`; no chart, tariff, good window, or field is supplied. -/
theorem finite_restart_of_diagrams {W R : ℕ → Type*} [∀ i, Fintype (W i)]
    (D : ∀ i, FourDiagram (W i) (R i)) (A : ∀ i, Finset (R i))
    (hg : 0 < gap) (hδ : 0 < δ) (ports : ∀ i, Ports (D i) (A i) gap)
    (dense : ∀ i, δ * (Fintype.card (W i) : ℝ)^2 ≤ (A i).card)
    (unbounded : ∀ n : ℕ, ∃ i, n ≤ Fintype.card (W i)) :
    ∃ c > 0, ∀ K : ℕ, ∃ L ≥ K, ∃ i, K ≤ Fintype.card (W i) ∧
      ∃ Z ⊆ A i, ∃ (o : ℝ × ℝ) (m : ℝ) (hm : 0 < m),
        Restarted (frame (D i) Z o m hm) gap c (16 * (ambientCap : ℝ) * cap δ) L := by
  let S (i : ℕ) : Source gap δ := { W := W i, R := R i, D := D i, rows := A i, ports := ports i, dense := dense i }
  exact finite_restart hg hδ S unbounded
end E101.Restart
