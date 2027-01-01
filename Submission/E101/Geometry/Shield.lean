/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Geometry.Basic
public import Mathlib.Data.Finset.Interval

@[expose] public noncomputable section

/-!
# Packing a closed wire strip in a visible crop

Use the sup metric on `(time,height)`. In `(time, signed vertical residual)`
coordinates a bin of side `κ/(V+1)` cannot contain two `κ`-separated rows.
Only the time coordinate ranges over an interval growing with `L`.
-/
namespace E101
open Finset
open scoped Classical

namespace Shield

/-- Coefficient of `L` in the per-wire bound, for square side `C*L`, speed
bound `V`, spacing `κ`, and vertical strip half-width `η`. -/
def stripCoeff (C V κ η : ℝ) : ℝ :=
  let d := κ / (V + 1)
  (C/d + 1) * (2*η/d + 1)

private theorem same_bin {d x y : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (e : ⌊x/d⌋₊ = ⌊y/d⌋₊) : |x-y| < d := by
  have lo (z : ℝ) (hz : 0 ≤ z) := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hz hd.le) : (⌊z/d⌋₊ : ℝ) ≤ z/d)
  have hi (z : ℝ) := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (z/d))
  have lx := lo x hx
  have ux := hi x
  rw [e] at lx ux
  exact abs_lt.mpr ⟨by linarith only [lx, hi y], by linarith only [ux, lo y hy]⟩

/-- Count indices, not just distinct bin addresses. The `+1`'s include the
upper edges of the closed rectangle even when they fall on grid lines. -/
private theorem count_rectangle {X : Type*} (S : Finset X) (u v : X → ℝ) {U T d : ℝ}
    (hU : 0 ≤ U) (hT : 0 ≤ T) (hd : 0 < d)
    (hu : ∀ p ∈ S, u p ∈ Set.Icc 0 U) (hv : ∀ p ∈ S, v p ∈ Set.Icc 0 T)
    (unique : ∀ p ∈ S, ∀ q ∈ S, |u p-u q| < d → |v p-v q| < d → p = q) :
    (S.card : ℝ) ≤ (U/d + 1) * (T/d + 1) := by
  let key (p : X) : ℕ × ℕ := (⌊u p/d⌋₊, ⌊v p/d⌋₊)
  let bins := range (⌊U/d⌋₊ + 1) ×ˢ range (⌊T/d⌋₊ + 1)
  have maps : Set.MapsTo key S bins := by
    intro p hp
    exact mem_product.mpr ⟨mem_range_succ_iff.mpr (Nat.floor_mono (div_le_div_of_nonneg_right (hu p hp).2 hd.le)),
      mem_range_succ_iff.mpr (Nat.floor_mono (div_le_div_of_nonneg_right (hv p hp).2 hd.le))⟩
  have inj : Set.InjOn key S := fun p hp q hq e => unique p hp q hq
    (same_bin hd (hu p hp).1 (hu q hq).1 (congrArg Prod.fst e))
    (same_bin hd (hv p hp).1 (hv q hq).1 (congrArg Prod.snd e))
  have count := card_le_card_of_injOn key maps inj
  simp only [bins, card_product, card_range] at count
  calc
    (S.card : ℝ) ≤ ((⌊U/d⌋₊ : ℝ) + 1) * ((⌊T/d⌋₊ : ℝ) + 1) := by exact_mod_cast count
    _ ≤ _ := by gcongr <;> apply Nat.floor_le <;> positivity

end Shield

namespace FourDiagram
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

/-- Signed height error in the current chart. -/
def residual (p : R) (i : W) : ℝ := (D.pos p).2 - D.vel i * (D.pos p).1 - D.off i

@[simp] theorem residual_slot (p : R) (j : Fin 4) : D.residual p (D.slot p j) = 0 := by
  unfold residual; linarith only [D.on_wire p j]

/-- All nearby *names*, witnesses included. Equality at the threshold is a conflict. -/
def nearNames (η : ℝ) (p : R) : Finset W := univ.filter fun i => |D.residual p i| ≤ η

@[simp] theorem mem_nearNames {η : ℝ} {p : R} {i : W} : i ∈ D.nearNames η p ↔ |D.residual p i| ≤ η := by
  simp [nearNames]

/-- A single wire is near at most `stripCoeff C V κ η * L` of the input rows,
independently of its offset and the location of the square. -/
theorem strip_count (A : Finset R) (o : ℝ × ℝ) {C V κ η L : ℝ}
    (hC : 0 ≤ C) (hκ : 0 < κ) (hη : 0 ≤ η) (hL : 1 ≤ L)
    (box : ∀ p ∈ A, D.pos p ∈ Metric.closedBall o (C*L/2))
    (sep : (A : Set R).Pairwise fun p q => κ ≤ dist (D.pos p) (D.pos q))
    (i : W) (speed : |D.vel i| ≤ V) :
    ((A.filter fun p => |D.residual p i| ≤ η).card : ℝ) ≤ Shield.stripCoeff C V κ η * L := by
  have hV := (abs_nonneg _).trans speed
  let d := κ / (V + 1)
  have hd : 0 < d := div_pos hκ (by linarith)
  have bal : d * (V+1) = κ := div_mul_cancel₀ _ (by linarith)
  have small : d ≤ κ := by nlinarith only [bal, mul_nonneg hV hd.le]
  let S := A.filter fun p => |D.residual p i| ≤ η
  let u (p : R) := (D.pos p).1 - (o.1 - C*L/2)
  let v (p : R) := D.residual p i + η
  have hu (p : R) (hp : p ∈ S) : u p ∈ Set.Icc 0 (C*L) := by
    have bd : max |(D.pos p).1-o.1| |(D.pos p).2-o.2| ≤ C*L/2 := box p (mem_filter.mp hp).1
    obtain ⟨lo, hi⟩ := abs_le.mp ((le_max_left ..).trans bd)
    dsimp [u]; constructor <;> linarith
  have hv (p : R) (hp : p ∈ S) : v p ∈ Set.Icc 0 (2*η) := by grind
  have unique (p : R) (hp : p ∈ S) (q : R) (hq : q ∈ S)
      (ht : |u p-u q| < d) (hr : |v p-v q| < d) : p = q := by
    by_contra ne
    have time : |(D.pos p).1-(D.pos q).1| < d := by simpa [u] using ht
    have err : |D.residual p i-D.residual q i| < d := by simpa [v] using hr
    have height : |(D.pos p).2-(D.pos q).2| < κ := calc
      _ = |D.residual p i - D.residual q i + D.vel i * ((D.pos p).1-(D.pos q).1)| := by
        congr 1; unfold residual; ring
      _ ≤ _ := abs_add_le ..
      _ < d + V*d := by rw [abs_mul]; exact add_lt_add_of_lt_of_le err (mul_le_mul speed time.le (abs_nonneg _) hV)
      _ = κ := by linarith only [bal]
    exact (not_lt_of_ge (sep (mem_filter.mp hp).1 (mem_filter.mp hq).1 ne)) (max_lt (time.trans_le small) height)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  calc
    (S.card : ℝ) ≤ (C*L/d + 1) * (2*η/d + 1) :=
      Shield.count_rectangle S u v (mul_nonneg hC hL0) (by positivity) hd hu hv unique
    _ ≤ ((C/d + 1)*L) * (2*η/d + 1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc C*L/d + 1 = C/d*L + 1 := by ring
           _ ≤ C/d*L + L := add_le_add_right hL _
           _ = _ := by ring
    _ = _ := by unfold Shield.stripCoeff; dsimp [d]; ring

end FourDiagram
end E101

/-! ## Changing physical units without changing the names or the speeds -/
namespace E101.FourDiagram
open Finset
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

/-- Translate `o` to zero and multiply both physical coordinates by `m`. -/
def recenterScale (o : ℝ × ℝ) (m : ℝ) (hm : 0 < m) : FourDiagram W R where
  vel := D.vel
  off i := m * (D.vel i * o.1 + D.off i - o.2)
  pos p := m • (D.pos p - o)
  slot := D.slot
  pos_inj := (smul_right_injective (ℝ × ℝ) hm.ne').comp (sub_left_injective.comp D.pos_inj)
  vel_inj := D.vel_inj
  on_wire p j := by
    change D.vel _ * (m*((D.pos p).1-o.1)) + _ = m*((D.pos p).2-o.2)
    linear_combination m * D.on_wire p j
  cap t y := by
    apply le_trans _ (D.cap (t/m + o.1) (y/m + o.2))
    apply card_le_card
    intro i hi
    obtain ⟨hu, hit⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hu, ?_⟩
    field_simp [hm.ne']; linear_combination hit

@[simp] theorem recenterScale_residual (o : ℝ × ℝ) {m : ℝ} (hm : 0 < m) (p : R) (i : W) :
    (D.recenterScale o m hm).residual p i = m * D.residual p i := by
  change m*((D.pos p).2-o.2) - D.vel i * (m*((D.pos p).1-o.1)) - _ = _
  dsimp [recenterScale, residual]; ring

@[simp] theorem recenterScale_dist (o : ℝ × ℝ) {m : ℝ} (hm : 0 < m) (p q : R) :
    dist ((D.recenterScale o m hm).pos p) ((D.recenterScale o m hm).pos q) = m * dist (D.pos p) (D.pos q) := by
  change dist (m • (D.pos p - o)) (m • (D.pos q - o)) = _
  rw [dist_smul₀, Real.norm_of_nonneg hm.le, dist_sub_right]

/-- In units of `u`, a square of half-side `u*r` becomes a square of
half-side `r` about zero, and spacing `u*κ` becomes spacing `κ`. In
particular `r = C*L/2` gives a crop of diameter at most `C*L`. -/
theorem normalize_window (A : Finset R) (o : ℝ × ℝ) {u r κ : ℝ} (hu : 0 < u)
    (box : ∀ p ∈ A, D.pos p ∈ Metric.closedBall o (u*r))
    (sep : (A : Set R).Pairwise fun p q => u*κ ≤ dist (D.pos p) (D.pos q)) :
    let D' := D.recenterScale o u⁻¹ (inv_pos.mpr hu)
    (∀ p ∈ A, D'.pos p ∈ Metric.closedBall 0 r) ∧
      (A : Set R).Pairwise (fun p q => κ ≤ dist (D'.pos p) (D'.pos q)) := by
  constructor
  · intro p hp
    change u⁻¹ • (D.pos p - o) ∈ Metric.closedBall 0 r
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le), inv_mul_le_iff₀ hu, ← dist_eq_norm]
    exact box p hp
  · intro p hp q hq ne
    rw [recenterScale_dist, le_inv_mul_iff₀ hu]
    exact sep hp hq ne

end E101.FourDiagram

/-! ## Counting light rows and choosing a single live alphabet -/
namespace E101.Shield
open Finset
open scoped Classical

variable {R W : Type*} [Fintype W]

/-- Threshold on list size for row density `a`, wire bound `B`, and
per-wire strip coefficient `K`. In particular it does not depend on `L`. -/
def cutoff (a B K : ℝ) : ℕ := ⌈2*B*K/a⌉₊ + 1

/-- At least half the input rows have lists of size at most `cutoff`.
The only load premise is on the *transposed* incidence lists (one per wire). -/
theorem half_light (A : Finset R) (N : R → Finset W) {a B K L : ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (wires : (Fintype.card W : ℝ) ≤ B*L) (dense : a*L^2 ≤ A.card)
    (strip : ∀ i, ((A.filter fun p => i ∈ N p).card : ℝ) ≤ K*L) :
    A.card ≤ 2 * (A.filter fun p => (N p).card ≤ cutoff a B K).card := by
  let M := cutoff a B K
  let H := A.filter fun p => ¬ (N p).card ≤ M
  let r (p : R) (i : W) := i ∈ N p
  have lo (p : R) (hp : p ∈ H) : (M : ℝ) ≤ (univ.bipartiteAbove r p).card := by
    have eq : univ.bipartiteAbove r p = N p := by ext; simp [r]
    rw [eq, Nat.cast_le]
    exact (lt_of_not_ge (mem_filter.mp hp).2).le
  have hi (i : W) (_ : i ∈ univ) : ((H.bipartiteBelow r i).card : ℝ) ≤ K*L := by
    apply le_trans _ (strip i)
    apply Nat.cast_le.mpr (card_le_card ?_)
    intro p hp
    obtain ⟨hp', near⟩ := (mem_bipartiteBelow r).mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp').1, near⟩
  have count : (H.card : ℝ)*M ≤ (Fintype.card W : ℝ)*(K*L) := by
    simpa only [nsmul_eq_mul, card_univ] using card_nsmul_le_card_nsmul r lo hi
  have cap : 2*B*K ≤ (M : ℝ)*a := by
    apply (div_le_iff₀ ha).mp
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have pay : 2*(H.card : ℝ)*M ≤ (A.card : ℝ)*M := calc
    _ ≤ 2*((Fintype.card W : ℝ)*(K*L)) := by linarith only [count]
    _ ≤ 2*(B*L*(K*L)) := by gcongr
    _ = (2*B*K)*L^2 := by ring
    _ ≤ ((M : ℝ)*a)*L^2 := mul_le_mul_of_nonneg_right cap (sq_nonneg L)
    _ = (a*L^2)*M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right dense (Nat.cast_nonneg _)
  have pos : 0 < (M : ℝ) := by dsimp [M, cutoff]; positivity
  have half : 2*H.card ≤ A.card := by exact_mod_cast le_of_mul_le_mul_right pay pos
  have split : (A.filter fun p => (N p).card ≤ M).card + H.card = A.card := card_filter_add_card_filter_not _
  change A.card ≤ 2 * (A.filter fun p => (N p).card ≤ M).card
  omega

/-- Exact number of masks with prescribed live bits `I` on the closed list `N`.
The other `card W - N.card` bits are free. -/
theorem mask_count {I N : Finset W} (sub : I ⊆ N) :
    ((univ : Finset (Finset W)).filter fun b => b ∩ N = I).card = 2^(Fintype.card W - N.card) := by
  have eq : (univ.filter fun b : Finset W => b ∩ N = I) = Icc I (I ∪ Nᶜ) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_Icc]
    constructor
    · intro e
      refine ⟨e ▸ inter_subset_left, fun i hi => ?_⟩
      by_cases hn : i ∈ N
      · exact mem_union_left _ (e ▸ mem_inter.mpr ⟨hi, hn⟩)
      · exact mem_union_right _ (mem_compl.mpr hn)
    · rintro ⟨lo, hi⟩
      apply Subset.antisymm _ (subset_inter lo sub)
      intro i h
      obtain ⟨hb, hn⟩ := mem_inter.mp h
      exact (mem_union.mp (hi hb)).resolve_right (fun hc => (mem_compl.mp hc) hn)
  have disj : Disjoint I Nᶜ := disjoint_left.mpr fun _ hi hc => (mem_compl.mp hc) (sub hi)
  rw [eq, card_Icc_finset subset_union_left, card_union_of_disjoint disj, card_compl, Nat.add_sub_cancel_left]

/-- For a common uniform mask, each bounded-list row succeeds with probability
at least `2⁻ᴹ`. Double count the successful `(row, mask)` pairs and choose a
maximizing mask. This also works when `M > card W`. -/
theorem exists_live_mask (G : Finset R) (N I : R → Finset W) {M : ℕ}
    (inside : ∀ p ∈ G, I p ⊆ N p) (light : ∀ p ∈ G, (N p).card ≤ M) :
    ∃ b : Finset W, G.card ≤ 2^M * (G.filter fun p => b ∩ N p = I p).card := by
  let r (p : R) (b : Finset W) := b ∩ N p = I p
  let rows (b : Finset W) := G.bipartiteBelow r b
  let n := Fintype.card W
  obtain ⟨b, _, best⟩ := (univ : Finset (Finset W)).exists_max_image (fun b => (rows b).card) univ_nonempty
  have prob (p : R) (hp : p ∈ G) : 2^(n-M) ≤ (univ.bipartiteAbove r p).card := calc
    _ ≤ 2^(n-(N p).card) := Nat.pow_le_pow_right (by decide) (by have := light p hp; omega)
    _ = _ := (mask_count (inside p hp)).symm
  have count : G.card * 2^(n-M) ≤ 2^n * (rows b).card := by
    simpa only [card_univ, Fintype.card_finset] using card_mul_le_card_mul r prob best
  have power : (2 : ℕ)^n ≤ 2^(n-M)*2^M := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨b, Nat.le_of_mul_le_mul_left (c := 2^(n-M)) ?_ (by positivity)⟩
  calc
    _ = G.card * 2^(n-M) := Nat.mul_comm ..
    _ ≤ 2^n * (rows b).card := count
    _ ≤ (2^(n-M)*2^M) * (rows b).card := Nat.mul_le_mul_right _ power
    _ = _ := Nat.mul_assoc ..

end E101.Shield

/-! ## A shielded finite crop of actual fourfolds -/
namespace E101
open Finset
open scoped Classical

namespace Shield
/-- Fixed constants only; the size `L`, square center, and diagram are not parameters of the loss. -/
structure Bounds where
  side : ℝ       -- C: square side at most C*L
  speed : ℝ      -- V: absolute speed bound
  spacing : ℝ    -- κ: sup-metric spacing
  wires : ℝ      -- B: wire count at most B*L
  density : ℝ    -- a: row count at least a*L²
  side_nonneg : 0 ≤ side
  speed_nonneg : 0 ≤ speed
  spacing_pos : 0 < spacing
  density_pos : 0 < density

namespace Bounds
variable (P : Bounds)

def listBound (η : ℝ) := cutoff P.density P.wires (stripCoeff P.side P.speed P.spacing η)
def loss (η : ℝ) : ℕ := 2^(P.listBound η + 1)
def keptDensity (η : ℝ) := P.density / P.loss η

theorem loss_pos (η : ℝ) : 0 < P.loss η := by unfold loss; positivity

theorem keptDensity_pos (η : ℝ) : 0 < P.keptDensity η :=
  div_pos P.density_pos (Nat.cast_pos.mpr (P.loss_pos η))

/-- In the cropped diagram only the lower density coefficient is weakened. -/
def thinned (η : ℝ) : Bounds := { P with density := P.keptDensity η, density_pos := P.keptDensity_pos η }

end Bounds
end Shield

namespace FourDiagram
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

/-- The physical and counting hypotheses before thinning, on the same `A`. -/
structure VisibleWindow (P : Shield.Bounds) (A : Finset R) (o : ℝ × ℝ) (L : ℝ) : Prop where
  one_le : 1 ≤ L
  box : ∀ p ∈ A, D.pos p ∈ Metric.closedBall o (P.side*L/2)
  separated : (A : Set R).Pairwise fun p q => P.spacing ≤ dist (D.pos p) (D.pos q)
  speed : ∀ i, |D.vel i| ≤ P.speed
  wires : (Fintype.card W : ℝ) ≤ P.wires*L
  rows : P.density*L^2 ≤ A.card

/-- The final alphabet consists of actual witnesses. Every other live name is
*strictly* outside the closed vertical strip at each selected row. -/
structure Shielded (η : ℝ) (b : Finset W) (s : Finset R) : Prop where
  live : ∀ p ∈ s, ∀ j, D.slot p j ∈ b
  used : ∀ i ∈ b, ∃ p ∈ s, ∃ j, D.slot p j = i
  guard : ∀ p ∈ s, ∀ i ∈ b, (∀ j, D.slot p j ≠ i) → η < |D.residual p i|

variable {D} {A s : Finset R} {b : Finset W} {o : ℝ × ℝ} {L η : ℝ} {P : Shield.Bounds}

namespace Shielded
variable (h : D.Shielded η b s)
include h

/-- The same crop after changing units; the clearance changes by exactly the positive dilation. -/
theorem recenterScale (o : ℝ × ℝ) {m : ℝ} (hm : 0 < m) :
    (D.recenterScale o m hm).Shielded (m*η) b s := by
  refine ⟨h.live, h.used, fun p hp i hi other => ?_⟩
  rw [recenterScale_residual, abs_mul, abs_of_pos hm]
  exact mul_lt_mul_of_pos_left (h.guard p hp i hi other) hm

end Shielded

/-- Markov on the *actual* lists. No list-size or total-conflict hypothesis. -/
theorem VisibleWindow.half_light (H : D.VisibleWindow P A o L) (hη : 0 ≤ η) :
    A.card ≤ 2 * (A.filter fun p => (D.nearNames η p).card ≤ P.listBound η).card := by
  have hK : 0 ≤ Shield.stripCoeff P.side P.speed P.spacing η := by
    dsimp [Shield.stripCoeff]
    have := P.side_nonneg; have := P.speed_nonneg; have := P.spacing_pos
    positivity
  apply Shield.half_light A (D.nearNames η) P.density_pos hK (zero_le_one.trans H.one_le) H.wires H.rows
  intro i
  simpa only [mem_nearNames] using
    D.strip_count A o P.side_nonneg P.spacing_pos hη H.one_le H.box H.separated i (H.speed i)

/-- The selected rows retain all witnesses and density at least the prescribed fraction. -/
theorem exists_shielded_crop (D : FourDiagram W R) (H : D.VisibleWindow P A o L) (hη : 0 < η) :
    ∃ (b : Finset W) (s : Finset R), D.Shielded η b s ∧ P.keptDensity η * L^2 ≤ s.card := by
  let N := D.nearNames η
  let I (p : R) := univ.map (D.slot p)
  let G := A.filter fun p => (N p).card ≤ P.listBound η
  have inside (p : R) (_ : p ∈ G) : I p ⊆ N p := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact D.mem_nearNames.mpr (by simpa only [residual_slot, abs_zero] using hη.le)
  have light (p : R) (hp : p ∈ G) : (N p).card ≤ P.listBound η := (mem_filter.mp hp).2
  obtain ⟨mask, count⟩ := Shield.exists_live_mask G N I inside light
  let s := G.filter fun p => mask ∩ N p = I p
  let b := s.biUnion I
  have agree (p : R) (hp : p ∈ s) : mask ∩ N p = I p := (mem_filter.mp hp).2
  have live : b ⊆ mask := biUnion_subset.mpr fun p hp => agree p hp ▸ inter_subset_left
  have sh : D.Shielded η b s := by
    constructor
    · intro p hp j
      exact mem_biUnion.mpr ⟨p, hp, mem_map.mpr ⟨j, mem_univ _, rfl⟩⟩
    · intro i hi
      obtain ⟨p, hp, j, _, hj⟩ := by simpa only [b, mem_biUnion, I, mem_map] using hi
      exact ⟨p, hp, j, hj⟩
    · intro p hp i hi other
      by_contra! close
      have hit : i ∈ I p := agree p hp ▸ mem_inter.mpr ⟨live hi, D.mem_nearNames.mpr close⟩
      obtain ⟨j, _, e⟩ := mem_map.mp hit
      exact other j e
  have mass : A.card ≤ P.loss η * s.card := calc
    _ ≤ 2 * G.card := H.half_light hη.le
    _ ≤ 2 * (2^(P.listBound η) * s.card) := Nat.mul_le_mul_left _ count
    _ = _ := by rw [Shield.Bounds.loss, pow_succ]; ring
  refine ⟨b, s, sh, ?_⟩
  rw [Shield.Bounds.keptDensity, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr (P.loss_pos η))]
  exact H.rows.trans (by exact_mod_cast mass.trans_eq (Nat.mul_comm ..))

end FourDiagram
end E101
