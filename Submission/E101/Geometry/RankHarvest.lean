/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Extract.RankTree

@[expose] public noncomputable section

/-!
# One occupied address and one area account per comparable leaf

Write `n = j+e`, `k = 2^n`, `L = Q.side`, `D = diam G Q`, and `σ = kD/L`.
We use the *whole closed physical image* of a leaf as its account. It lies
within `ρ.B * σ` of either local witness, and has area at least
`areaCoeff ρ * σ²`. Distinct accounts are only a.e. disjoint. In particular
`occupancy` counts leaf indices before any identification of physical points.
-/
namespace E101.RankHarvest
open Finset RankTree MeasureTheory
open scoped Classical
section
open RankLocal (Chart)

abbrev region (G : Chart) (S : Node) := G.A.rankImage G.B G.ab (box G S)

def scale (n : ℕ) (G : Chart) (Q : Node) := step n Q * diam G Q

def candidates (n : ℕ) (G : Chart) (Q : Node) (F : Finset Node) (ρ : Rates) :=
  band F n (diam G) (scale n G Q) (ρ.γ/4) ρ.B

def areaCoeff (ρ : Rates) := ρ.f * (ρ.γ/4)^2

/-- Maximum local population at radius `t * σ`, independent of `k,L,D`. -/
def load (ρ : Rates) (t : ℝ) := (2*(t + ρ.B))^2 / areaCoeff ρ

theorem gamma_pos {ρ : Rates} (hc : 0 < ρ.c) : 0 < ρ.γ := by unfold Rates.γ; positivity

theorem bandMax_pos {ρ : Rates} (hc : 0 < ρ.c) (hf : 0 < ρ.f) : 0 < ρ.B := by
  unfold Rates.B Rates.C Rates.γ; positivity

theorem areaCoeff_pos {ρ : Rates} (hc : 0 < ρ.c) (hf : 0 < ρ.f) : 0 < areaCoeff ρ := by
  unfold areaCoeff Rates.γ; positivity

theorem load_pos {ρ : Rates} (hc : 0 < ρ.c) (hf : 0 < ρ.f) {t : ℝ} (ht : 0 ≤ t) :
    0 < load ρ t := by
  have hB := bandMax_pos hc hf
  unfold load
  exact div_pos (sq_pos_of_pos (by positivity)) (areaCoeff_pos hc hf)

theorem scale_pos {G : Chart} {Q : Node} (n : ℕ) (hD : 0 < diam G Q) : 0 < scale n G Q := by
  have hL : (0 : ℝ) < Q.side := Nat.cast_pos.mpr Q.side_pos
  unfold scale step; positivity

theorem mem_candidates {n G Q F ρ S} : S ∈ candidates n G Q F ρ ↔
    S ∈ F ∧ S.lev = n ∧ ρ.γ/4 * scale n G Q ≤ diam G S ∧ diam G S ≤ ρ.B * scale n G Q := mem_filter

theorem candidate_side {n G Q F ρ S} (hs : S ∈ candidates n G Q F ρ) : S.side = 2^n := by
  rw [Node.side, (mem_candidates.mp hs).2.1]

theorem point_mem_region {G : Chart} {S : Node} {a : Addr} (ha : a ∈ S.cells) : G.point a ∈ region G S :=
  Set.mem_image_of_mem _ (G.mem_box.mpr (S.rect.cells_subset_vertices ha))

/-- In the sup metric the compact parent fits in a single ball of *diameter*
`D` (not just radius `D`). The minima in the two coordinates may be attained
at different points; the center need not be a site. -/
theorem parent_disk (G : Chart) (Q : Node) : ∃ o, region G Q ⊆ Metric.closedBall o (diam G Q/2) := by
  let D := diam G Q
  have hc := G.A.isCompact_rankImage G.B G.ab (box G Q)
  have hn : (region G Q).Nonempty := ⟨_, point_mem_region Q.corner_mem⟩
  obtain ⟨a, ha, hmin₁⟩ := hc.exists_isMinOn hn continuous_fst.continuousOn
  obtain ⟨b, hb, hmin₂⟩ := hc.exists_isMinOn hn continuous_snd.continuousOn
  refine ⟨(a.1 + D/2, b.2 + D/2), fun z hz => ?_⟩
  have bound (u) (hu : u ∈ region G Q) : max |z.1-u.1| |z.2-u.2| ≤ D :=
    Metric.dist_le_diam_of_mem hc.isBounded hz hu
  have hx := (abs_le.mp ((le_max_left ..).trans (bound a ha))).2
  have hy := (abs_le.mp ((le_max_right ..).trans (bound b hb))).2
  have lx := isMinOn_iff.mp hmin₁ z hz
  have ly := isMinOn_iff.mp hmin₂ z hz
  change max |z.1-(a.1+D/2)| |z.2-(b.2+D/2)| ≤ D/2
  rw [max_le_iff, abs_le, abs_le]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- A choice only on `K`. Every representative is an input bit in the
half-open central half, not a freely chosen center of a physical rectangle. -/
def Represents (sites : Finset Addr) (K : Finset Node) (p : Node → Addr) : Prop :=
  ∀ S ∈ K, p S ∈ sites ∧ p S ∈ (central S (S.side/4)).cells

theorem Represents.cell {sites K p} (hp : Represents sites K p) {S} (hs : S ∈ K) : p S ∈ S.cells := by
  have fits : RankLocal.Fits (central S (S.side/4)) S.rect := by
    constructor <;> dsimp [central, Node.rect, RankBill.Rect.square] <;> omega
  exact fits.cells (hp S hs).2

variable {e j : ℕ} {G : Chart} {sites : Finset Addr} {w : Addr → ℝ} {d U ε : ℝ}
  {ρ : Rates} {Q : Node} {F : Finset Node}
local notation "K" => candidates (j+e) G Q F ρ
local notation "σ" => scale (j+e) G Q
variable (h : Harvest e j G sites w d U ε ρ Q F)

include h in
/-- Take the early endpoint of the RankLocal pair stored by the harvest. -/
theorem representatives : ∃ p, Represents sites K p := by
  have site (S : Node) (hs : S ∈ K) : ∃ a ∈ sites, a ∈ (central S (S.side/4)).cells := by
    obtain ⟨g, hg, a, ha, _, _, hcent, _⟩ := (h.leaf S (mem_candidates.mp hs).1).pair
    exact ⟨a, ha, by simpa only [hg, Nat.mul_div_cancel_left _ (by decide : 0 < 4)] using hcent⟩
  choose! p hp using site
  exact ⟨p, hp⟩

include h in
theorem rep_injOn {p} (hp : Represents sites K p) : Set.InjOn p K := by
  intro S hs T ht he
  by_contra ne
  have hd := h.tree.partition.disjoint (mem_candidates.mp hs).1 (mem_candidates.mp ht).1 ne
  exact disjoint_left.mp hd (hp.cell hs) (he ▸ hp.cell ht)

include h in
/-- The rank-side upper count has constant one: each candidate uses `k²`
disjoint unit cells of `Q`. No endpoint counting on closed edges. -/
theorem card_candidates_le : ((K).card : ℝ) ≤ ((Q.side : ℝ)/(2:ℝ)^(j+e))^2 := by
  have pay : (K).card * (2^(j+e))^2 ≤ Q.side^2 := calc
    _ = ∑ _S ∈ K, (2^(j+e))^2 := by simp
    _ = ∑ S ∈ K, S.side^2 := sum_congr rfl fun S hs => by rw [candidate_side hs]
    _ ≤ ∑ S ∈ F, S.side^2 := sum_le_sum_of_subset (fun _ hs => (mem_candidates.mp hs).1)
    _ = _ := h.tree.partition.area
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast pay

include h in
/-- One disk for *all* representatives and their area accounts. -/
theorem regions_in_disk : ∃ o, ∀ S ∈ K, region G S ⊆ Metric.closedBall o (diam G Q/2) := by
  obtain ⟨o, ho⟩ := parent_disk G Q
  exact ⟨o, fun _ hs => (Set.image_mono (box_subset G (h.tree.partition.subset (mem_candidates.mp hs).1))).trans ho⟩

include h in
private theorem rank_disjoint : (K : Set Node).PairwiseDisjoint fun S => interior (box G S).carrier :=
  fun _ hs _ ht ne => box_disjoint G (h.tree.partition.disjoint (mem_candidates.mp hs).1 (mem_candidates.mp ht).1 ne)

/-- The account includes its site and stays near it, even at a tie. -/
theorem region_near {p} (hp : Represents sites K p) {S} (hs : S ∈ K) :
    region G S ⊆ Metric.closedBall (G.point (p S)) (ρ.B * σ) := fun _ hz =>
  (Metric.dist_le_diam_of_mem (G.A.isCompact_rankImage G.B G.ab _).isBounded hz
    (point_mem_region (hp.cell hs))).trans (mem_candidates.mp hs).2.2.2

include h in
theorem region_area (hc : 0 < ρ.c) (hf : 0 < ρ.f) {S} (hs : S ∈ K) :
    areaCoeff ρ * σ^2 ≤ volume.real (region G S) := by
  obtain ⟨hF, _, lo, _⟩ := mem_candidates.mp hs
  have hσ := scale_pos (j+e) h.root.diam_pos
  have hγ := gamma_pos hc
  calc
    _ = ρ.f * (ρ.γ/4 * σ)^2 := by rw [mul_pow]; unfold areaCoeff; ring
    _ ≤ ρ.f * (diam G S)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lo 2) hf.le
    _ ≤ _ := (h.leaf S hF).fat

include h in
/-- Number of representatives in *any* closed physical ball at multiplier `t`.
Apply the RankArea a.e.-disjoint packing lemma to just the nearby leaves,
then cancel the positive `σ²` on both sides. -/
theorem occupancy (hc : 0 < ρ.c) (hf : 0 < ρ.f) {p} (hp : Represents sites K p)
    (o : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (((K).filter fun S => dist (G.point (p S)) o ≤ t*σ).card : ℝ) ≤ load ρ t := by
  let N := (K).filter fun S => dist (G.point (p S)) o ≤ t*σ
  have sub : N ⊆ K := filter_subset ..
  have hσ := scale_pos (j+e) h.root.diam_pos
  have bill : (N.card : ℝ) * (areaCoeff ρ * σ^2) ≤ (2*(t*σ + ρ.B*σ))^2 :=
    G.A.card_mul_area_le_of_exposed_in_ball G.B G.ab N (box G) ((rank_disjoint h).subset sub) (region G)
      (fun S _ => (G.A.measurableSet_rankImage G.B G.ab _).nullMeasurableSet) (fun _ _ _ hz => hz)
      (fun S => G.point (p S)) (mul_nonneg ht hσ.le) (mul_nonneg (bandMax_pos hc hf).le hσ.le)
      (fun _ hs => (mem_filter.mp hs).2) (fun _ hs => region_near hp (sub hs))
      (fun _ hs => region_area h hc hf (sub hs))
  apply (le_div_iff₀ (areaCoeff_pos hc hf)).2
  apply le_of_mul_le_mul_right (a := σ^2) _ (sq_pos_of_pos hσ)
  calc
    _ = (N.card : ℝ) * (areaCoeff ρ * σ^2) := mul_assoc ..
    _ ≤ _ := bill
    _ = _ := by ring
end

/-! ## Finite greedy thinning on the original index set -/

variable {ι X : Type*} [PseudoMetricSpace X] (x : ι → X) {r : ℝ}

/-- Keep the new index exactly when no previously kept point is within `r`.
The result covers the input, even when the map of indices to points has ties. -/
theorem greedy_net (hr : 0 ≤ r) (F : Finset ι) :
    ∃ T ⊆ F, (T : Set ι).Pairwise (fun i j => r < dist (x i) (x j)) ∧
      ∀ i ∈ F, ∃ j ∈ T, dist (x i) (x j) ≤ r := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp, by simp⟩
  | @insert a F ha ih =>
    obtain ⟨T, sub, sep, cover⟩ := ih
    by_cases near : ∃ b ∈ T, dist (x a) (x b) ≤ r
    · refine ⟨T, sub.trans (subset_insert ..), sep, fun i hi => ?_⟩
      rcases mem_insert.mp hi with rfl | h
      · exact near
      · exact cover i h
    · refine ⟨insert a T, insert_subset_insert a sub, ?_, fun i hi => ?_⟩
      · rw [coe_insert]; apply sep.insert
        intro b hb _
        have far := lt_of_not_ge (fun h => near ⟨b, hb, h⟩)
        exact ⟨far, dist_comm (x a) (x b) ▸ far⟩
      · rcases mem_insert.mp hi with rfl | h
        · exact ⟨_, mem_insert_self .., (dist_self _).trans_le hr⟩
        · obtain ⟨b, hb, hd⟩ := cover i h
          exact ⟨b, mem_insert_of_mem hb, hd⟩

/-- Each kept point pays for at most `M` original indices. The bound counts
indices, not the cardinality of an image; `x` need not be injective. -/
theorem greedy_thin (hr : 0 ≤ r) (F : Finset ι) {M : ℝ}
    (bound : ∀ o : X, ((F.filter fun i => dist (x i) o ≤ r).card : ℝ) ≤ M) :
    ∃ T ⊆ F, (T : Set ι).Pairwise (fun i j => r < dist (x i) (x j)) ∧ (F.card : ℝ) ≤ T.card * M := by
  obtain ⟨T, sub, sep, cover⟩ := greedy_net x hr F
  let N (j : ι) := F.filter fun i => dist (x i) (x j) ≤ r
  have pays : F ⊆ T.biUnion N := by grind
  refine ⟨T, sub, sep, ?_⟩
  calc
    _ ≤ ∑ j ∈ T, ((N j).card : ℝ) := by exact_mod_cast (card_le_card pays).trans card_biUnion_le
    _ ≤ ∑ _j ∈ T, M := sum_le_sum fun j _ => bound (x j)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-! ## A separated crop of actual sites from one RankTree harvest -/

open RankLocal (Chart Speeds)

/-- RankTree count coefficient divided by the maximum local population. -/
def density (ρ : Rates) (κ : ℝ) := (ρ.γ/(4*ρ.B)) / load ρ κ

theorem density_pos {ρ : Rates} (hc : 0 < ρ.c) (hf : 0 < ρ.f) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < density ρ κ := div_pos (div_pos (gamma_pos hc) (mul_pos (by norm_num) (bandMax_pos hc hf)))
      (load_pos hc hf hκ)

/-- The geometric crop on original names, with the root scale left intact.
`pos` may be `G.point`, the identity on actual physical sites, or (for
example) the position table of a `FourDiagram`. -/
structure Patch {ι : Type*} (n : ℕ) (G : Chart) (Q : Node) (ρ : Rates) (κ : ℝ)
    (pos : ι → ℝ × ℝ) (A : Finset ι) : Prop where
  diam_pos : 0 < diam G Q
  loc : ∀ i ∈ A, G.o + G.A.knotAddress G.B (pos i) ∈ Q.cells
  count : density ρ κ * ((Q.side : ℝ)/(2:ℝ)^n)^2 ≤ A.card
  count_le : (A.card : ℝ) ≤ ((Q.side : ℝ)/(2:ℝ)^n)^2
  separated : (A : Set ι).Pairwise fun i j => κ * scale n G Q ≤ dist (pos i) (pos j)
  disk : ∃ o, ∀ i ∈ A, pos i ∈ Metric.closedBall o (diam G Q/2)

namespace Patch
variable {ι : Type*} {n G Q ρ κ} {pos : ι → ℝ × ℝ} {A : Finset ι}

/-- Read an address crop back in a source name table. No injectivity of the
rank chart away from designated sites is needed. The address image is
*exactly* `A`, so names (and any witnesses attached to them) are not replaced. -/
theorem on_names {A : Finset Addr} (P : Patch n G Q ρ κ G.point A) (rows : Finset ι)
    (pos : ι → ℝ × ℝ) (addr : ι → Addr) (inj : Set.InjOn pos rows)
    (read : ∀ i ∈ rows, G.point (addr i) = pos i) (src : A ⊆ rows.image addr) :
    ∃ T ⊆ rows, Patch n G Q ρ κ pos T := by
  let T := rows.filter fun i => addr i ∈ A
  have sub : T ⊆ rows := filter_subset ..
  have maps {i} (hi : i ∈ T) : addr i ∈ A := (mem_filter.mp hi).2
  have one : Set.InjOn addr T := fun i hi j hj he => inj (sub hi) (sub hj)
    ((read i (sub hi)).symm.trans ((congrArg G.point he).trans (read j (sub hj))))
  have onto : T.image addr = A := by grind
  have card : T.card = A.card := (card_image_of_injOn one).symm.trans (congrArg Finset.card onto)
  refine ⟨T, sub, P.diam_pos, ?_, by rw [card]; exact P.count, by rw [card]; exact P.count_le, ?_, ?_⟩
  · intro i hi; rw [← read i (sub hi)]; exact P.loc _ (maps hi)
  · intro i hi j hj ne; rw [← read i (sub hi), ← read j (sub hj)]
    exact P.separated (maps hi) (maps hj) (fun he => ne (one hi hj he))
  · obtain ⟨o, ho⟩ := P.disk
    exact ⟨o, fun i hi => read i (sub hi) ▸ ho _ (maps hi)⟩
end Patch

variable {e j : ℕ} {G : Chart} {sites : Finset Addr} {w : Addr → ℝ} {d U ε : ℝ}
  {ρ : Rates} {Q : Node} {F : Finset Node} {κ : ℝ}
local notation "K" => candidates (j+e) G Q F ρ

/-- Select a separated set by thinning one representative from each candidate leaf. -/
theorem separated_sites (h : Harvest e j G sites w d U ε ρ Q F) (hc : 0 < ρ.c) (hf : 0 < ρ.f)
    (cert : ∀ a ∈ sites, G.Site a) (hκ : 0 < κ) :
    ∃ A ⊆ sites, Patch (j+e) G Q ρ κ G.point A := by
  obtain ⟨p, hp⟩ := representatives h
  obtain ⟨T, sub, sep, pay⟩ := greedy_thin (fun S => G.point (p S))
    (mul_nonneg hκ.le (scale_pos (j+e) h.root.diam_pos).le) K (fun o => occupancy h hc hf hp o hκ.le)
  have cell {S : Node} (hs : S ∈ T) : p S ∈ Q.cells :=
    h.tree.partition.subset (mem_candidates.mp (sub hs)).1 (hp.cell (sub hs))
  have card : (T.image p).card = T.card := card_image_of_injOn ((rep_injOn h hp).mono sub)
  refine ⟨T.image p, image_subset_iff.mpr fun S hs => (hp S (sub hs)).1,
    h.root.diam_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨S, hs, rfl⟩ := mem_image.mp ha
    rw [(G.site_spec (cert _ (hp S (sub hs)).1)).2]; exact cell hs
  · rw [card]
    unfold density
    rw [div_mul_eq_mul_div, div_le_iff₀ (load_pos hc hf hκ.le)]
    exact h.count.trans pay
  · rw [card]
    exact (Nat.cast_le.mpr (card_le_card sub)).trans (card_candidates_le h)
  · intro a ha b hb ne
    obtain ⟨S, hs, rfl⟩ := mem_image.mp ha
    obtain ⟨S', hs', rfl⟩ := mem_image.mp hb
    exact (sep hs hs' (fun he => ne (congrArg p he))).le
  · obtain ⟨o, ho⟩ := regions_in_disk h
    refine ⟨o, fun a ha => ?_⟩
    obtain ⟨S, hs, rfl⟩ := mem_image.mp ha
    exact ho S (sub hs) (point_mem_region (hp.cell (sub hs)))

/-- Physical source interface, e.g. `pos = D.pos`, `inj = D.pos_inj.injOn`.
The bitset here is RankBill's padded image of the designated positions. Only
the original three hits and the position table are used to read the names. -/
theorem separated_rows {ι : Type*} (rows : Finset ι) (pos : ι → ℝ × ℝ) (inj : Set.InjOn pos rows)
    (hits : ∀ i ∈ rows, G.A.Hits (pos i) ∧ G.B.Hits (pos i) ∧ G.C.Hits (pos i))
    (h : Harvest e j G (G.A.paddedSites G.B G.o (rows.image pos)) w d U ε ρ Q F)
    (hc : 0 < ρ.c) (hf : 0 < ρ.f) (hκ : 0 < κ) :
    ∃ T ⊆ rows, Patch (j+e) G Q ρ κ pos T := by
  let addr (i : ι) := G.o + G.A.knotAddress G.B (pos i)
  have read (i) (hi : i ∈ rows) : G.point (addr i) = pos i :=
    G.point_address (hits i hi).1 (hits i hi).2.1
  have src : G.A.paddedSites G.B G.o (rows.image pos) = rows.image addr := by
    rw [WireBank.paddedSites, image_image]; rfl
  rw [src] at h
  have cert (a) (ha : a ∈ rows.image addr) : G.Site a := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨ha, hb, hc⟩ := hits i hi
    exact ⟨pos i, ha, hb, hc, rfl⟩
  obtain ⟨A, sub, P⟩ := separated_sites h hc hf cert hκ
  exact P.on_names rows pos addr inj read sub
end E101.RankHarvest
