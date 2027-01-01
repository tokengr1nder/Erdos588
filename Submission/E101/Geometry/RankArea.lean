/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Geometry.Intersection
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Submission.E101.Geometry.Quantile
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public noncomputable section

/-!
# Rank rectangles in the physical plane

The source coordinates of `WireBank.meetPoint` are the slow and fast **ranks**;
its target coordinates are **time** and **height**. No injectivity in rank is
assumed. In particular all results about closed rectangles allow tied heights,
zero side lengths, and the clamped rank extension used by `realY`.
-/

namespace E101

open Set MeasureTheory

/-- A closed rectangle with slow index in `[xLo,xHi]` and fast index in `[yLo,yHi]`. -/
structure RankRect where
  xLo : ℝ
  xHi : ℝ
  yLo : ℝ
  yHi : ℝ
  hx : xLo ≤ xHi
  hy : yLo ≤ yHi

namespace RankRect

variable (R : RankRect)

def carrier : Set (ℝ × ℝ) := Icc R.xLo R.xHi ×ˢ Icc R.yLo R.yHi

theorem interior_carrier : interior R.carrier = Ioo R.xLo R.xHi ×ˢ Ioo R.yLo R.yHi := by
  rw [carrier, interior_prod_eq, interior_Icc, interior_Icc]

def early : ℝ × ℝ := (R.xLo, R.yHi)
def late : ℝ × ℝ := (R.xHi, R.yLo)

theorem early_mem : R.early ∈ R.carrier := ⟨⟨le_rfl, R.hx⟩, ⟨R.hy, le_rfl⟩⟩
theorem late_mem : R.late ∈ R.carrier := ⟨⟨R.hx, le_rfl⟩, ⟨le_rfl, R.hy⟩⟩

end RankRect

namespace WireBank

variable {n m : ℕ} {lo hi lo' hi' : ℝ} (P : WireBank n lo hi) (Q : WireBank m lo' hi')
variable (gap : hi < lo')

/-- The common point of the two real-rank quantiles. -/
def meetPoint (r : ℝ × ℝ) : ℝ × ℝ :=
  let t := P.meetTime Q gap r.1 r.2
  (t, P.realY r.1 t)

@[simp] theorem meetPoint_fst (r : ℝ × ℝ) : (P.meetPoint Q gap r).1 = P.meetTime Q gap r.1 r.2 := rfl

theorem realY_meetPoint_left (r : ℝ × ℝ) :
    P.realY r.1 (P.meetPoint Q gap r).1 = (P.meetPoint Q gap r).2 := rfl

theorem realY_meetPoint_right (r : ℝ × ℝ) :
    Q.realY r.2 (P.meetPoint Q gap r).1 = (P.meetPoint Q gap r).2 :=
  (P.realY_meetTime Q gap r.1 r.2).symm

/-- Test a physical point using both height equations (no choice of inverse rank). -/
theorem meetPoint_eq_iff (r z : ℝ × ℝ) : P.meetPoint Q gap r = z ↔
    P.realY r.1 z.1 = z.2 ∧ Q.realY r.2 z.1 = z.2 :=
  meeting_iff (P.realY_eq_iff_eq_meetTime Q gap r.1 r.2) z

/-- At integer addresses these are the sorted heights, not arbitrary labelled curves. -/
theorem meetPoint_natCast_eq_iff (i : Fin (n+1)) (j : Fin (m+1)) (z : ℝ × ℝ) :
    P.meetPoint Q gap (i.val, j.val) = z ↔ P.Y i z.1 = z.2 ∧ Q.Y j z.1 = z.2 := by
  simp only [meetPoint_eq_iff, realY_natCast]

theorem lt_meetTime_iff (x y t : ℝ) :
    t < P.meetTime Q gap x y ↔ Q.realY y t < P.realY x t := by
  simpa only [not_le] using not_congr (P.meetTime_le_iff Q gap x y t)

theorem meetTime_lt_iff (x y t : ℝ) :
    P.meetTime Q gap x y < t ↔ P.realY x t < Q.realY y t := by
  simpa only [not_le] using not_congr (P.le_meetTime_iff Q gap x y t)

/-- Inverse images of time half-lines are strict comparisons at a *fixed* time. -/
theorem continuous_meetTime : Continuous (fun r : ℝ × ℝ => P.meetTime Q gap r.1 r.2) := by
  apply OrderTopology.continuous_iff.mpr
  intro t
  have hP := (P.continuous_realY_rank t).comp (continuous_fst (X := ℝ) (Y := ℝ))
  have hQ := (Q.continuous_realY_rank t).comp (continuous_snd (X := ℝ) (Y := ℝ))
  constructor
  · change IsOpen {r : ℝ × ℝ | t < P.meetTime Q gap r.1 r.2}
    simp only [lt_meetTime_iff]
    exact isOpen_lt hQ hP
  · change IsOpen {r : ℝ × ℝ | P.meetTime Q gap r.1 r.2 < t}
    simp only [meetTime_lt_iff]
    exact isOpen_lt hP hQ

theorem continuous_meetPoint : Continuous (P.meetPoint Q gap) := by
  have ht := P.continuous_meetTime Q gap
  have hp := (continuous_fst (X := ℝ) (Y := ℝ)).prodMk ht
  have hheight := P.continuous_realY.comp hp
  have h := ht.prodMk hheight
  exact h

/-- The physical band of a single bank. -/
def rankBand (u v : ℝ) : Set (ℝ × ℝ) := {z | z.2 ∈ Icc (P.realY u z.1) (P.realY v z.1)}

theorem isClosed_rankBand (u v : ℝ) : IsClosed (P.rankBand u v) :=
  (isClosed_le ((P.continuous_realY_time u).comp continuous_fst) continuous_snd).inter
    (isClosed_le continuous_snd ((P.continuous_realY_time v).comp continuous_fst))

/-- The physical image of the *whole* closed real-rank rectangle, not just the grid sites. -/
def rankImage (R : RankRect) : Set (ℝ × ℝ) := P.meetPoint Q gap '' R.carrier

theorem rankImage_eq_inter (R : RankRect) : P.rankImage Q gap R =
    P.rankBand R.xLo R.xHi ∩ Q.rankBand R.yLo R.yHi := by
  ext z
  constructor
  · rintro ⟨r, hr, e⟩
    obtain ⟨hP, hQ⟩ := (P.meetPoint_eq_iff Q gap r z).mp e
    exact ⟨⟨(P.monotone_realY z.1 hr.1.1).trans_eq hP, hP.ge.trans (P.monotone_realY z.1 hr.1.2)⟩,
      ⟨(Q.monotone_realY z.1 hr.2.1).trans_eq hQ, hQ.ge.trans (Q.monotone_realY z.1 hr.2.2)⟩⟩
  · rintro ⟨hzP, hzQ⟩
    change z.2 ∈ Icc (P.realY R.xLo z.1) (P.realY R.xHi z.1) at hzP
    change z.2 ∈ Icc (Q.realY R.yLo z.1) (Q.realY R.yHi z.1) at hzQ
    obtain ⟨x, hx, ex⟩ := (P.realY_image_Icc R.hx z.1).symm ▸ hzP
    obtain ⟨y, hy, ey⟩ := (Q.realY_image_Icc R.hy z.1).symm ▸ hzQ
    exact ⟨(x,y), ⟨hx, hy⟩, (P.meetPoint_eq_iff Q gap _ z).2 ⟨ex, ey⟩⟩

theorem isCompact_rankImage (R : RankRect) : IsCompact (P.rankImage Q gap R) :=
  (isCompact_Icc.prod isCompact_Icc).image (P.continuous_meetPoint Q gap)

theorem measurableSet_rankImage (R : RankRect) : MeasurableSet (P.rankImage Q gap R) :=
  (P.isCompact_rankImage Q gap R).measurableSet

theorem volume_rankImage_lt_top (R : RankRect) : volume (P.rankImage Q gap R) < ⊤ :=
  (P.isCompact_rankImage Q gap R).measure_lt_top

/-- Every physical slice is a (possibly empty) closed interval. -/
theorem slice_rankImage (R : RankRect) (t : ℝ) : Prod.mk t ⁻¹' P.rankImage Q gap R =
    Icc (max (P.realY R.xLo t) (Q.realY R.yLo t)) (min (P.realY R.xHi t) (Q.realY R.yHi t)) := by
  ext v
  rw [rankImage_eq_inter]
  change (_ ∧ _) ∧ (_ ∧ _) ↔ _ ∧ _
  simp only [max_le_iff, le_min_iff]
  tauto

/-- The time extrema are the `(xLo,yHi)` and `(xHi,yLo)` corners, and all intermediate
    times occur. This formula also holds for a collapsed rectangle. -/
theorem fst_image_rankImage (R : RankRect) : Prod.fst '' P.rankImage Q gap R =
    Icc (P.meetPoint Q gap R.early).1 (P.meetPoint Q gap R.late).1 := by
  ext t
  change (∃ z ∈ P.rankImage Q gap R, z.1 = t) ↔ _
  rw [show (∃ z ∈ P.rankImage Q gap R, z.1 = t) ↔ (Prod.mk t ⁻¹' P.rankImage Q gap R).Nonempty from
    ⟨by rintro ⟨⟨_, v⟩, h, rfl⟩; exact ⟨v, h⟩, fun ⟨v, h⟩ => ⟨(t,v), h, rfl⟩⟩,
    slice_rankImage, nonempty_Icc]
  change _ ↔ P.meetTime Q gap R.xLo R.yHi ≤ t ∧ t ≤ P.meetTime Q gap R.xHi R.yLo
  rw [meetTime_le_iff, le_meetTime_iff]
  simp only [max_le_iff, le_min_iff, P.monotone_realY t R.hx, Q.monotone_realY t R.hy,
    true_and, and_true]
  exact and_comm

theorem time_mem_of_mem_rankImage (R : RankRect) {z : ℝ × ℝ} (hz : z ∈ P.rankImage Q gap R) :
    z.1 ∈ Icc (P.meetPoint Q gap R.early).1 (P.meetPoint Q gap R.late).1 :=
  P.fst_image_rankImage Q gap R ▸ mem_image_of_mem Prod.fst hz

theorem early_le_late (R : RankRect) : (P.meetPoint Q gap R.early).1 ≤ (P.meetPoint Q gap R.late).1 :=
  (P.time_mem_of_mem_rankImage Q gap R (mem_image_of_mem _ R.late_mem)).1

/-- Viewed from the early corner, the entire physical rectangle lies between the
    extreme speed rays of the ports. No lower area bound for two banks is inferred. -/
theorem height_bounds_from_early (R : RankRect) {z : ℝ × ℝ} (hz : z ∈ P.rankImage Q gap R) :
    let e := P.meetPoint Q gap R.early
    lo * (z.1 - e.1) ≤ z.2 - e.2 ∧ z.2 - e.2 ≤ hi' * (z.1 - e.1) := by
  have ht := (P.time_mem_of_mem_rankImage Q gap R hz).1
  rw [rankImage_eq_inter] at hz
  have hP := (P.realY_secant R.xLo ht).1
  have hQ := (Q.realY_secant R.yHi ht).2
  have hPe := P.realY_meetPoint_left Q gap R.early
  have hQe := P.realY_meetPoint_right Q gap R.early
  change P.realY R.xLo _ = _ at hPe
  change Q.realY R.yHi _ = _ at hQe
  rw [hPe] at hP
  rw [hQe] at hQ
  exact ⟨hP.trans (sub_le_sub_right hz.1.1 _), (sub_le_sub_right hz.2.2 _).trans hQ⟩

/-- An explicit enclosing ball in the usual product (sup) metric on `ℝ × ℝ`. -/
theorem rankImage_subset_closedBall (R : RankRect) :
    let e := P.meetPoint Q gap R.early
    let l := P.meetPoint Q gap R.late
    P.rankImage Q gap R ⊆ Metric.closedBall e (max 1 (max |lo| |hi'|) * (l.1 - e.1)) := by
  intro e l z hz
  obtain ⟨ht, ht'⟩ := P.time_mem_of_mem_rankImage Q gap R hz
  have hdt : 0 ≤ z.1 - e.1 := sub_nonneg.mpr ht
  have hT : z.1 - e.1 ≤ l.1 - e.1 := sub_le_sub_right ht' _
  obtain ⟨hl, hu⟩ := P.height_bounds_from_early Q gap R hz
  have hv := abs_le_max_abs_abs hl hu
  change |z.2 - e.2| ≤ max |lo * (z.1 - e.1)| |hi' * (z.1 - e.1)| at hv
  rw [abs_mul, abs_mul, abs_of_nonneg hdt, ← max_mul_of_nonneg _ _ hdt] at hv
  let K := max 1 (max |lo| |hi'|)
  have hk : 1 ≤ K := le_max_left ..
  have hmul := mul_le_mul_of_nonneg_left hT (zero_le_one.trans hk)
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg hdt, max_le_iff]
  exact ⟨(le_mul_of_one_le_left hdt hk).trans hmul,
    hv.trans ((mul_le_mul_of_nonneg_right (le_max_right 1 _) hdt).trans hmul)⟩

/-! ## Boundaries and finite physical-area accounts -/
/-- The physical interior uses strict height inequalities, including at ties. -/
theorem interior_rankBand (u v : ℝ) : interior (P.rankBand u v) =
    {z | z.2 ∈ Ioo (P.realY u z.1) (P.realY v z.1)} := by
  apply Subset.antisymm
  · intro z hz
    have hf : Continuous (Prod.mk z.1 : ℝ → ℝ × ℝ) := Continuous.prodMk_right _
    have h := preimage_interior_subset_interior_preimage (t := P.rankBand u v) hf
      (a := z.2) hz
    change z.2 ∈ interior (Icc (P.realY u z.1) (P.realY v z.1)) at h
    rwa [interior_Icc] at h
  · exact interior_maximal (fun _ h => ⟨h.1.le, h.2.le⟩)
      ((isOpen_lt ((P.continuous_realY_time u).comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd ((P.continuous_realY_time v).comp continuous_fst)))

theorem mem_interior_rankImage_iff (R : RankRect) (z : ℝ × ℝ) :
    z ∈ interior (P.rankImage Q gap R) ↔
      z.2 ∈ Ioo (P.realY R.xLo z.1) (P.realY R.xHi z.1) ∧
      z.2 ∈ Ioo (Q.realY R.yLo z.1) (Q.realY R.yHi z.1) := by
  simp_all [rankImage_eq_inter, interior_inter, interior_rankBand]

/-- A single boundary quantile is a closed graph with singleton vertical sections. -/
theorem volume_rankBand_self (u : ℝ) : volume (P.rankBand u u) = 0 := by
  rw [Measure.volume_eq_prod, Measure.measure_prod_null (P.isClosed_rankBand u u).measurableSet]
  apply Filter.Eventually.of_forall
  intro t
  change volume (Icc (P.realY u t) (P.realY u t)) = 0
  simp

theorem frontier_rankBand_subset (u v : ℝ) : frontier (P.rankBand u v) ⊆
    P.rankBand u u ∪ P.rankBand v v := by
  rw [(P.isClosed_rankBand u v).frontier_eq, interior_rankBand]
  rintro z ⟨⟨hl, hu⟩, hn⟩
  rcases hl.eq_or_lt with he | hs
  · exact Or.inl ⟨hl, he.ge⟩
  · exact Or.inr ⟨le_of_not_gt (fun h => hn ⟨hs, h⟩), hu⟩

theorem volume_frontier_rankBand (u v : ℝ) : volume (frontier (P.rankBand u v)) = 0 :=
  measure_mono_null (P.frontier_rankBand_subset u v)
    (measure_union_null (P.volume_rankBand_self _) (P.volume_rankBand_self _))

theorem volume_frontier_rankImage (R : RankRect) : volume (frontier (P.rankImage Q gap R)) = 0 := by
  rw [rankImage_eq_inter]
  exact measure_mono_null (frontier_inter_subset _ _) (measure_union_null
    (measure_mono_null inter_subset_left (P.volume_frontier_rankBand _ _))
    (measure_mono_null inter_subset_right (Q.volume_frontier_rankBand _ _)))

/-- **Every** preimage of a physical interior point is in the rank interior. The
    converse can fail, for example for repeated wires. -/
theorem mem_interior_carrier_of_meetPoint_mem_interior (R : RankRect) {r : ℝ × ℝ}
    (hr : P.meetPoint Q gap r ∈ interior (P.rankImage Q gap R)) : r ∈ interior R.carrier := by
  have h := (P.mem_interior_rankImage_iff Q gap R _).mp hr
  obtain ⟨hP, hQ⟩ := (P.meetPoint_eq_iff Q gap r _).mp rfl
  rw [R.interior_carrier]
  exact ⟨⟨(P.monotone_realY _).reflect_lt (h.1.1.trans_eq hP.symm),
    (P.monotone_realY _).reflect_lt (hP.trans_lt h.1.2)⟩,
    ⟨(Q.monotone_realY _).reflect_lt (h.2.1.trans_eq hQ.symm),
    (Q.monotone_realY _).reflect_lt (hQ.trans_lt h.2.2)⟩⟩

theorem disjoint_interior_rankImage {R S : RankRect}
    (hd : Disjoint (interior R.carrier) (interior S.carrier)) :
    Disjoint (interior (P.rankImage Q gap R)) (interior (P.rankImage Q gap S)) := by
  apply disjoint_left.mpr
  intro z hR hS
  obtain ⟨r, _, rfl⟩ := (interior_subset hR : z ∈ P.meetPoint Q gap '' R.carrier)
  exact disjoint_left.mp hd (P.mem_interior_carrier_of_meetPoint_mem_interior Q gap R hR)
    (P.mem_interior_carrier_of_meetPoint_mem_interior Q gap S hS)

/-- Closed rectangles with disjoint interiors may share closed edges (or tied
    quantiles), but their physical overlap always has Lebesgue area zero. -/
theorem aedisjoint_rankImage {R S : RankRect}
    (hd : Disjoint (interior R.carrier) (interior S.carrier)) :
    AEDisjoint volume (P.rankImage Q gap R) (P.rankImage Q gap S) :=
  (P.disjoint_interior_rankImage Q gap hd).aedisjoint.congr
    (interior_ae_eq_of_null_frontier (P.volume_frontier_rankImage Q gap R)).symm
    (interior_ae_eq_of_null_frontier (P.volume_frontier_rankImage Q gap S)).symm

/-- Pack any finite family of exposed *pieces* of rank rectangles into a common
    physical window. Only the pieces, not the entire images, need to lie in it.
    Nothing requires the ranks to be integer, the side lengths equal, or the
    collection to cover its parent. -/
theorem sum_area_exposed_le {ι : Type*} (F : Finset ι) (R : ι → RankRect)
    (hd : (F : Set ι).PairwiseDisjoint fun i => interior (R i).carrier)
    (E : ι → Set (ℝ × ℝ)) (hE : ∀ i ∈ F, NullMeasurableSet (E i) volume)
    (hin : ∀ i ∈ F, E i ⊆ P.rankImage Q gap (R i))
    {W : Set (ℝ × ℝ)} (hw : ∀ i ∈ F, E i ⊆ W) (hfin : volume W ≠ ⊤) :
    ∑ i ∈ F, volume.real (E i) ≤ volume.real W := by
  have hd' : (F : Set ι).Pairwise (fun i j => AEDisjoint volume (E i) (E j)) :=
    fun i hi j hj hij => (P.aedisjoint_rankImage Q gap (hd hi hj hij)).mono (hin i hi) (hin j hj)
  rw [← measureReal_biUnion_finset₀ hd' hE (fun i hi => measure_ne_top_of_subset (hw i hi) hfin)]
  exact measureReal_mono (iUnion₂_subset hw) hfin

/-- Full-image version in a parent rank rectangle, directly in real area units. -/
theorem sum_area_rankImage_le {ι : Type*} (F : Finset ι) (R : ι → RankRect)
    (hd : (F : Set ι).PairwiseDisjoint fun i => interior (R i).carrier)
    (S : RankRect) (hin : ∀ i ∈ F, (R i).carrier ⊆ S.carrier) :
    ∑ i ∈ F, volume.real (P.rankImage Q gap (R i)) ≤ volume.real (P.rankImage Q gap S) :=
  P.sum_area_exposed_le Q gap F R hd _
    (fun i _ => (P.measurableSet_rankImage Q gap (R i)).nullMeasurableSet) (fun _ _ => Subset.rfl)
    (fun i hi => image_mono (hin i hi)) (P.volume_rankImage_lt_top Q gap S).ne

/-! ## Quantitative meeting-time bounds -/
/-- Relative height bounds from a contact at either endpoint of a time interval. -/
theorem separation {x y a b s : ℝ} (hs : s ≤ lo' - hi) (ht : a ≤ b) :
    (P.realY x a = Q.realY y a → s * (b-a) ≤ Q.realY y b - P.realY x b) ∧
    (P.realY x b = Q.realY y b → s * (b-a) ≤ P.realY x a - Q.realY y a) := by
  have h := (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr ht)).trans (P.realY_diff_secant Q x y ht)
  constructor <;> intro e <;> linarith only [h, e]

/-- Duration of the entire physical image of a rank rectangle. -/
def timeSpan (R : RankRect) : ℝ := (P.meetPoint Q gap R.late).1 - (P.meetPoint Q gap R.early).1

theorem timeSpan_nonneg (R : RankRect) : 0 ≤ P.timeSpan Q gap R :=
  sub_nonneg.mpr (P.early_le_late Q gap R)

theorem diam_rankImage_le (R : RankRect) : Metric.diam (P.rankImage Q gap R) ≤
    2 * (max 1 (max |lo| |hi'|) * P.timeSpan Q gap R) :=
  Metric.diam_le_of_subset_closedBall
    (mul_nonneg (le_max_of_le_left zero_le_one) (P.timeSpan_nonneg Q gap R))
    (P.rankImage_subset_closedBall Q gap R)

/-- The absolute time error at any reference time is controlled by the height
    discrepancy there, divided by the port gap. -/
theorem meetTime_dist_le (x y t : ℝ) : dist (P.meetTime Q gap x y) t ≤
    dist (P.realY x t) (Q.realY y t) / (lo' - hi) := by
  let a := P.meetTime Q gap x y
  have he : P.realY x a = Q.realY y a := P.realY_meetTime Q gap x y
  apply (le_div_iff₀ (sub_pos.mpr gap)).2
  change |a-t| * (lo'-hi) ≤ |P.realY x t - Q.realY y t|
  rw [mul_comm]
  rcases le_total t a with ht | ht
  · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    exact ((P.separation Q (x := x) (y := y) le_rfl ht).2 he).trans (le_abs_self _)
  · rw [abs_of_nonpos (sub_nonpos.mpr ht), neg_sub, abs_sub_comm]
    exact ((P.separation Q (x := x) (y := y) le_rfl ht).1 he).trans (le_abs_self _)

theorem dist_realY_le_of_speed (x : ℝ) {a b V d : ℝ} (hV : max |lo| |hi| ≤ V) (h : dist a b ≤ d) :
    dist (P.realY x a) (P.realY x b) ≤ V * d := by
  have H := (P.lipschitzWith_realY x).dist_le_mul_of_le h
  simp only [NNReal.coe_max, coe_nnnorm, Real.norm_eq_abs] at H
  exact H.trans (mul_le_mul_of_nonneg_right hV (dist_nonneg.trans h))

/-- A quantile visiting a disk has controlled height at the center time. -/
theorem dist_realY_at_center (x : ℝ) {V d : ℝ} {z o : ℝ × ℝ}
    (hV : max |lo| |hi| ≤ V) (hz : z ∈ Metric.closedBall o d) (he : P.realY x z.1 = z.2) :
    dist (P.realY x o.1) o.2 ≤ (V+1)*d := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hz
  have ht : dist o.1 z.1 ≤ d := (dist_comm ..).trans_le hz.1
  calc
    _ ≤ dist (P.realY x o.1) (P.realY x z.1) + dist (P.realY x z.1) o.2 := dist_triangle ..
    _ ≤ V*d + d := add_le_add (P.dist_realY_le_of_speed x hV ht) (he ▸ hz.2)
    _ = _ := by ring

/-- Localize a mixed meeting using two **independent** visits to the original
    ball. All constants depend only on the speed bound and port gap. -/
theorem mixed_meetTime_le (r : ℝ × ℝ) {V d : ℝ} {z z' o : ℝ × ℝ}
    (hP : max |lo| |hi| ≤ V) (hQ : max |lo'| |hi'| ≤ V)
    (hz : z ∈ Metric.closedBall o d) (hz' : z' ∈ Metric.closedBall o d)
    (he : P.realY r.1 z.1 = z.2) (he' : Q.realY r.2 z'.1 = z'.2) :
    dist (P.meetTime Q gap r.1 r.2) o.1 ≤ 2*(V+1)/(lo'-hi)*d := by
  have a := P.dist_realY_at_center _ hP hz he
  have b := Q.dist_realY_at_center _ hQ hz' he'
  have H : dist (P.realY r.1 o.1) (Q.realY r.2 o.1) ≤ 2*(V+1)*d := calc
    _ ≤ dist (P.realY r.1 o.1) o.2 + dist o.2 (Q.realY r.2 o.1) := dist_triangle ..
    _ ≤ (V+1)*d + (V+1)*d := add_le_add a ((dist_comm ..).trans_le b)
    _ = _ := by ring
  refine (P.meetTime_dist_le Q gap r.1 r.2 o.1).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right H (sub_nonneg.mpr gap.le)
end WireBank

/-! ## The physical area supplied by a third (middle-speed) rank -/
namespace RankArea

/-- Integral of the two-sided time margin. -/
theorem integral_tent {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    (∫ t in Icc a b, s * min (t-a) (b-t)) = s * (b-a)^2 / 4 := by
  let c := (a+b)/2
  have hc : Continuous (fun t : ℝ => min (t-a) (b-t)) := by fun_prop
  have halves : ((∫ t in a..c, min (t-a) (b-t)) = ∫ t in a..c, t-a) ∧
      ((∫ t in c..b, min (t-a) (b-t)) = ∫ t in c..b, b-t) := by
    constructor <;> apply intervalIntegral.integral_congr <;> intro t ht <;>
      rw [uIcc_of_le (by unfold c; linarith)] at ht
    · exact min_eq_left (by linarith only [show t ≤ (a+b)/2 from ht.2])
    · exact min_eq_right (by linarith only [show (a+b)/2 ≤ t from ht.1])
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a c) (hc.intervalIntegrable c b),
    halves.1, halves.2, intervalIntegral.integral_comp_sub_right (fun x : ℝ => x) a,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x) b, integral_id, integral_id]
  dsimp [c]
  ring

/-- Fubini in physical coordinates: pay the tent integral with the open vertical
    sections of a measurable region. The finite-volume conclusion implicit in the
    real-area statement follows from continuity on the compact time interval. -/
theorem area_regionBetween_ge_of_tent {a b s : ℝ} (hab : a ≤ b) (hs : 0 ≤ s)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc a b, s * min (t-a) (b-t) ≤ g t - f t) :
    s * (b-a)^2 / 4 ≤ volume.real (regionBetween f g (Icc a b)) := by
  have hfg (t : ℝ) (ht : t ∈ Icc a b) : f t ≤ g t := sub_nonneg.mp
    ((mul_nonneg hs (le_min (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))).trans (h t ht))
  have hc : Continuous (fun t : ℝ => s * min (t-a) (b-t)) := by fun_prop
  have harea : s * (b-a)^2 / 4 ≤ ∫ t in Icc a b, (g - f) t := by
    rw [← integral_tent hab]
    exact setIntegral_mono_on hc.integrableOn_Icc (hg.integrableOn_Icc.sub hf.integrableOn_Icc)
      measurableSet_Icc h
  rw [Measure.real, Measure.volume_eq_prod,
    volume_regionBetween_eq_integral hf.integrableOn_Icc hg.integrableOn_Icc measurableSet_Icc hfg,
    ENNReal.toReal_ofReal ((by positivity : 0 ≤ s * (b-a)^2 / 4).trans harea)]
  exact harea

end RankArea

namespace WireBank

variable {n m k : ℕ} {lo hi lo' hi' cLo cHi : ℝ}
variable (P : WireBank n lo hi) (Q : WireBank m lo' hi') (gap : hi < lo')

/-- The additional curve is incident to both *physical* time-extreme corners. -/
def ThroughCorners (R : RankRect) (f : ℝ → ℝ) : Prop :=
  f (P.meetPoint Q gap R.early).1 = (P.meetPoint Q gap R.early).2 ∧
  f (P.meetPoint Q gap R.late).1 = (P.meetPoint Q gap R.late).2

def lowerWall (R : RankRect) (t : ℝ) : ℝ := max (P.realY R.xLo t) (Q.realY R.yLo t)
def upperWall (R : RankRect) (t : ℝ) : ℝ := min (P.realY R.xHi t) (Q.realY R.yHi t)

theorem continuous_lowerWall (R : RankRect) : Continuous (P.lowerWall Q R) :=
  (P.continuous_realY_time _).max (Q.continuous_realY_time _)

/-- The exposed part strictly between the lower walls and the additional curve. -/
def belowCurve (R : RankRect) (f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  regionBetween (P.lowerWall Q R) f (Icc (P.meetPoint Q gap R.early).1 (P.meetPoint Q gap R.late).1)

variable (C : WireBank k cLo cHi)

/-- A fixed `C` rank has a tent-shaped clearance from both walls. Notice the
    pairing: the *lower* walls come from different endpoints, as do the upper ones. -/
theorem middle_slice_clearance (R : RankRect) (u : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hPC : s ≤ cLo - hi) (hCQ : s ≤ lo' - cHi)
    (hC : P.ThroughCorners Q gap R (C.realY u)) {t : ℝ}
    (ht : t ∈ Icc (P.meetPoint Q gap R.early).1 (P.meetPoint Q gap R.late).1) :
    let w := s * min (t - (P.meetPoint Q gap R.early).1) ((P.meetPoint Q gap R.late).1 - t)
    w ≤ C.realY u t - P.lowerWall Q R t ∧ w ≤ P.upperWall Q R t - C.realY u t := by
  let e := P.meetPoint Q gap R.early
  let l := P.meetPoint Q gap R.late
  have hPe : P.realY R.xLo e.1 = C.realY u e.1 := (P.realY_meetPoint_left Q gap R.early).trans hC.1.symm
  have hQe : C.realY u e.1 = Q.realY R.yHi e.1 := hC.1.trans (P.realY_meetPoint_right Q gap R.early).symm
  have hPl : P.realY R.xHi l.1 = C.realY u l.1 := (P.realY_meetPoint_left Q gap R.late).trans hC.2.symm
  have hQl : C.realY u l.1 = Q.realY R.yLo l.1 := hC.2.trans (P.realY_meetPoint_right Q gap R.late).symm
  have ha := mul_le_mul_of_nonneg_left (min_le_left (t-e.1) (l.1-t)) hs
  have hb := mul_le_mul_of_nonneg_left (min_le_right (t-e.1) (l.1-t)) hs
  dsimp only
  rw [lowerWall, upperWall, ← min_sub_sub_left, ← min_sub_sub_right]
  exact ⟨le_min (ha.trans ((P.separation C (x := R.xLo) (y := u) hPC ht.1).1 hPe))
                (hb.trans ((C.separation Q (x := u) (y := R.yLo) hCQ ht.2).2 hQl)),
         le_min (hb.trans ((P.separation C (x := R.xHi) (y := u) hPC ht.2).2 hPl))
                (ha.trans ((C.separation Q (x := u) (y := R.yHi) hCQ ht.1).1 hQe))⟩

theorem belowCurve_subset_interior_of_middle (R : RankRect) (u : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hPC : s ≤ cLo - hi) (hCQ : s ≤ lo' - cHi) (hC : P.ThroughCorners Q gap R (C.realY u)) :
    P.belowCurve Q gap R (C.realY u) ⊆ interior (P.rankImage Q gap R) := by
  rintro z ⟨ht, hlow, hhi⟩
  have h := (P.middle_slice_clearance Q gap C R u hs hPC hCQ hC ht).2
  have hu : C.realY u z.1 ≤ P.upperWall Q R z.1 := sub_nonneg.mp
    ((mul_nonneg hs (le_min (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))).trans h)
  apply (P.mem_interior_rankImage_iff Q gap R z).2
  exact ⟨⟨(le_max_left ..).trans_lt hlow, hhi.trans_le (hu.trans (min_le_left ..))⟩,
    ⟨(le_max_right ..).trans_lt hlow, hhi.trans_le (hu.trans (min_le_right ..))⟩⟩

/-- The lower half alone pays the `s/4` bound in physical Lebesgue area. -/
theorem area_belowCurve_ge_of_middle (R : RankRect) (u : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hPC : s ≤ cLo - hi) (hCQ : s ≤ lo' - cHi) (hC : P.ThroughCorners Q gap R (C.realY u)) :
    s * (P.timeSpan Q gap R)^2 / 4 ≤ volume.real (P.belowCurve Q gap R (C.realY u)) :=
  RankArea.area_regionBetween_ge_of_tent (P.early_le_late Q gap R) hs
    (P.continuous_lowerWall Q R) (C.continuous_realY_time u)
    (fun _ ht => (P.middle_slice_clearance Q gap C R u hs hPC hCQ hC ht).1)

/-- Physical-area half of local fatness, for an endpoint rectangle. For strictly
    separated ports take `s = min (cLo-hi) (lo'-cHi) > 0`. -/
theorem area_rankImage_ge_of_middle (R : RankRect) (u : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hPC : s ≤ cLo - hi) (hCQ : s ≤ lo' - cHi) (hC : P.ThroughCorners Q gap R (C.realY u)) :
    s * (P.timeSpan Q gap R)^2 / 4 ≤ volume.real (P.rankImage Q gap R) :=
  (P.area_belowCurve_ge_of_middle Q gap C R u hs hPC hCQ hC).trans <|
    measureReal_mono ((P.belowCurve_subset_interior_of_middle Q gap C R u hs hPC hCQ hC).trans
      interior_subset) (P.volume_rankImage_lt_top Q gap R).ne

/-! ## Area from two sites on a common middle quantile -/
/-- As time increases along one middle rank, consecutive distinct common sites
    have strictly increasing slow and strictly decreasing fast addresses. -/
theorem opposite_ranks_of_middle {r r' : ℝ × ℝ} {u : ℝ}
    (hPC : hi < cLo) (hCQ : cHi < lo')
    (h : C.realY u (P.meetPoint Q gap r).1 = (P.meetPoint Q gap r).2)
    (h' : C.realY u (P.meetPoint Q gap r').1 = (P.meetPoint Q gap r').2)
    (ht : (P.meetPoint Q gap r).1 < (P.meetPoint Q gap r').1) : r.1 < r'.1 ∧ r'.2 < r.2 := by
  have hP := (P.realY_meetPoint_left Q gap r).trans h.symm
  have hQ := h.trans (P.realY_meetPoint_right Q gap r).symm
  have hsP := (P.separation C (x := r.1) (y := u) le_rfl ht.le).1 hP
  have hsQ := (C.separation Q (x := u) (y := r.2) le_rfl ht.le).1 hQ
  have heP := sub_pos.mp ((mul_pos (sub_pos.mpr hPC) (sub_pos.mpr ht)).trans_le hsP)
  have heQ := sub_pos.mp ((mul_pos (sub_pos.mpr hCQ) (sub_pos.mpr ht)).trans_le hsQ)
  exact ⟨(P.monotone_realY _).reflect_lt (heP.trans_eq (h'.trans (P.realY_meetPoint_left Q gap r').symm)),
    (Q.monotone_realY _).reflect_lt (((P.realY_meetPoint_right Q gap r').trans h'.symm).trans_lt heQ)⟩

/-- Any containing rank rectangle gets the area bill of the two sites. No
    hypothesis about the diameter of this larger rectangle is made. -/
theorem area_rankImage_ge_of_sites (R : RankRect) {r r' : ℝ × ℝ} (hr : r ∈ R.carrier)
    (hr' : r' ∈ R.carrier) (u : ℝ) {s : ℝ} (hs : 0 < s)
    (hPC : s ≤ cLo - hi) (hCQ : s ≤ lo' - cHi)
    (h : C.realY u (P.meetPoint Q gap r).1 = (P.meetPoint Q gap r).2)
    (h' : C.realY u (P.meetPoint Q gap r').1 = (P.meetPoint Q gap r').2)
    (ht : (P.meetPoint Q gap r).1 ≤ (P.meetPoint Q gap r').1) :
    s * ((P.meetPoint Q gap r').1 - (P.meetPoint Q gap r).1)^2 / 4 ≤ volume.real (P.rankImage Q gap R) := by
  rcases ht.eq_or_lt with he | ht
  · simp only [he, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div]
    exact ENNReal.toReal_nonneg
  · obtain ⟨hx, hy⟩ := P.opposite_ranks_of_middle Q gap C (sub_pos.mp (hs.trans_le hPC))
      (sub_pos.mp (hs.trans_le hCQ)) h h' ht
    let S : RankRect := ⟨r.1, r'.1, r'.2, r.2, hx.le, hy.le⟩
    have hsub : S.carrier ⊆ R.carrier := fun z hz =>
      ⟨⟨hr.1.1.trans hz.1.1, hz.1.2.trans hr'.1.2⟩, ⟨hr'.2.1.trans hz.2.1, hz.2.2.trans hr.2.2⟩⟩
    exact (P.area_rankImage_ge_of_middle Q gap C S u hs.le hPC hCQ ⟨h,h'⟩).trans
      (measureReal_mono (image_mono hsub) (P.volume_rankImage_lt_top Q gap R).ne)

/-- Area of a physical closed ball in the product metric, i.e. a sup-square. -/
theorem _root_.E101.RankArea.area_closedBall (o : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall o r) = (2*r)^2 := by
  obtain ⟨t,y⟩ := o
  rw [← closedBall_prod_same, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_closedBall hr, Real.volume_real_closedBall hr, sq]

/-- A parent image can pay at most four times its squared diameter in area. -/
theorem area_rankImage_le_sq_diam (R : RankRect) :
    volume.real (P.rankImage Q gap R) ≤ (2 * Metric.diam (P.rankImage Q gap R))^2 := by
  let o := P.meetPoint Q gap R.early
  have ho : o ∈ P.rankImage Q gap R := mem_image_of_mem _ R.early_mem
  have hsub : P.rankImage Q gap R ⊆ Metric.closedBall o (Metric.diam (P.rankImage Q gap R)) :=
    fun _ hz => Metric.dist_le_diam_of_mem (P.isCompact_rankImage Q gap R).isBounded hz ho
  exact (measureReal_mono hsub (isCompact_closedBall _ _).measure_lt_top.ne).trans_eq
    (RankArea.area_closedBall o Metric.diam_nonneg)

/-- Local occupancy bound. Each center in a radius-`r` ball supplies an area of
    at least `A` within distance `d` of itself, from its own rank rectangle.
    The centers need not be injective and the exposed sets need not contain them. -/
theorem card_mul_area_le_of_exposed_in_ball {ι : Type*} (F : Finset ι) (R : ι → RankRect)
    (hd : (F : Set ι).PairwiseDisjoint fun i => interior (R i).carrier)
    (E : ι → Set (ℝ × ℝ)) (hE : ∀ i ∈ F, NullMeasurableSet (E i) volume)
    (hin : ∀ i ∈ F, E i ⊆ P.rankImage Q gap (R i)) (p : ι → ℝ × ℝ)
    {o : ℝ × ℝ} {r d A : ℝ} (hr : 0 ≤ r) (hdist : 0 ≤ d)
    (hnear : ∀ i ∈ F, p i ∈ Metric.closedBall o r)
    (hexp : ∀ i ∈ F, E i ⊆ Metric.closedBall (p i) d)
    (harea : ∀ i ∈ F, A ≤ volume.real (E i)) : (F.card : ℝ) * A ≤ (2*(r+d))^2 := by
  have hwin (i : ι) (hi : i ∈ F) : E i ⊆ Metric.closedBall o (r+d) := by
    intro z hz
    exact (dist_triangle z (p i) o).trans (add_comm d r ▸ add_le_add (hexp i hi hz) (hnear i hi))
  have hpack := P.sum_area_exposed_le Q gap F R hd E hE hin hwin (isCompact_closedBall _ _).measure_lt_top.ne
  have hbill : (F.card : ℝ) * A ≤ volume.real (Metric.closedBall o (r+d)) :=
    (by simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum harea) : (F.card : ℝ) * A ≤ ∑ i ∈ F, volume.real (E i)) |>.trans hpack
  exact hbill.trans_eq (RankArea.area_closedBall o (add_nonneg hr hdist))

end WireBank
end E101
