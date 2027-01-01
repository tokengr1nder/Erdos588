/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Geometry.Basic
public import Submission.DenseSums
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public noncomputable section

/-!
# A common reciprocal chart for comparable speed gaps

Only the *marked rows* need three bounded speeds and six lower gap bounds.
Test poles in `(d+2,d+3)` and `(d+6,d+7)`, both generic for the **full** wire
alphabet. At most one pole can be too close to a row's exceptional speed.
`FourDiagram.exists_gap_gauge` keeps at least half the marks in one chart.
-/

namespace E101
open Finset
namespace Gauge
/-- The chart `x ↦ 1 / (x - β)`. -/
def reciprocal (β : ℝ) : Gauge := ⟨0, 1, 1, -β, by norm_num⟩

@[simp] theorem reciprocal_den (β x : ℝ) : (reciprocal β).den x = x - β := by
  simp [reciprocal, den, sub_eq_add_neg]

theorem reciprocal_act (β x : ℝ) : (reciprocal β).act x = 1 / (x - β) := by
  rw [act, reciprocal_den]; simp [reciprocal]

theorem abs_reciprocal_act (β x : ℝ) : |(reciprocal β).act x| = 1 / |x - β| := by
  rw [reciprocal_act, abs_div, abs_one]

private theorem abs_reciprocal_sub {β x y : ℝ} (hx : (reciprocal β).den x ≠ 0)
    (hy : (reciprocal β).den y ≠ 0) :
    |(reciprocal β).act x - (reciprocal β).act y| = |x - y| / (|x - β| * |y - β|) := by
  rw [(reciprocal β).act_sub hx hy, reciprocal_den, reciprocal_den]
  simp [reciprocal, abs_div, abs_mul, abs_sub_comm y x]
end Gauge

namespace GapPorts
/-- Uniform upper bound for the pole distance of a bounded speed. -/
def scale (d : ℝ) : ℝ := 4 * d + 10

/-- Lower bound on the transformed speed gap, before discretization. -/
def separation (d : ℝ) : ℝ := (1 / d) / (scale d * (2 * scale d))

theorem separation_pos {d : ℝ} (hd : 1 ≤ d) : 0 < separation d := by
  have : 0 < d := zero_lt_one.trans_le hd
  dsimp [separation, scale]
  positivity

private theorem bounded_den {d β x : ℝ} (hd : 1 ≤ d) (hβ : β ∈ Set.Icc (d + 1) (d + 7))
    (hx : |x| ≤ d) : |x - β| ≤ scale d := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hx
  unfold scale; apply abs_le.mpr
  constructor <;> linarith only [hd, hlo, hhi, hβ.1, hβ.2]

/-- With `x` bounded, a distant `y` has reciprocal speed close to zero.
For a nearer `y`, both denominators in the bracket identity are controlled. -/
private theorem separated_left {d β x y : ℝ} (hd : 1 ≤ d)
    (hx : (Gauge.reciprocal β).den x ≠ 0) (hy : (Gauge.reciprocal β).den y ≠ 0)
    (hxb : |x - β| ≤ scale d) (hxy : 1 / d ≤ |x - y|) :
    separation d ≤ |(Gauge.reciprocal β).act x - (Gauge.reciprocal β).act y| := by
  let K := scale d
  have hK : 1 ≤ K := by dsimp [K, scale]; linarith only [hd]
  have hKpos := zero_lt_one.trans_le hK
  have hxpos : 0 < |x - β| := abs_pos.mpr (by simpa only [Gauge.reciprocal_den] using hx)
  have hypos : 0 < |y - β| := abs_pos.mpr (by simpa only [Gauge.reciprocal_den] using hy)
  by_cases hnear : |y - β| ≤ 2 * K
  · rw [Gauge.abs_reciprocal_sub hx hy]
    exact div_le_div₀ (abs_nonneg _) hxy (mul_pos hxpos hypos)
      (mul_le_mul hxb hnear hypos.le hKpos.le)
  · have hxlarge : 1 / K ≤ |(Gauge.reciprocal β).act x| := by
      rw [Gauge.abs_reciprocal_act]; exact one_div_le_one_div_of_le hxpos hxb
    have hysmall : |(Gauge.reciprocal β).act y| ≤ 1 / (2 * K) := by
      rw [Gauge.abs_reciprocal_act]; exact one_div_le_one_div_of_le (by positivity) (le_of_not_ge hnear)
    calc
      separation d ≤ 1 / (2 * K) := div_le_div₀ zero_le_one
        ((div_le_one (zero_lt_one.trans_le hd)).mpr hd) (by positivity)
        (le_mul_of_one_le_left (by positivity) hK)
      _ = 1 / K - 1 / (2 * K) := by rw [div_mul_eq_div_div_swap]; ring
      _ ≤ |(Gauge.reciprocal β).act x| - |(Gauge.reciprocal β).act y| := sub_le_sub hxlarge hysmall
      _ ≤ _ := abs_sub_abs_le_abs_sub _ _

/-- Counting by heads, with no rounding loss and no finiteness assumption on `R`. -/
theorem exists_large_fiber {R T : Type*} [Fintype T] [Nonempty T] [DecidableEq T]
    (A : Finset R) (key : R → T) :
    ∃ q, A.card ≤ Fintype.card T * (A.filter fun r => key r = q).card := by
  obtain ⟨q,_,h⟩ := heavy_fiber A univ univ_nonempty key fun _ _ => mem_univ _
  exact ⟨q,by rwa [card_univ] at h⟩

private theorem exists_exception (p : Fin 4 → Prop) [DecidablePred p] (h : 3 ≤ (univ.filter p).card) :
    ∃ e : Fin 4, ∀ i, i ≠ e → p i := by
  have hc : (univ.filter p)ᶜ.card ≤ 1 := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨e, he⟩ := card_le_one_iff_subset_singleton.mp hc
  refine ⟨e, fun i hi => ?_⟩
  by_contra hn
  exact hi (mem_singleton.mp (he (mem_compl.mpr fun hm => hn (mem_filter.mp hm).2)))
end GapPorts

namespace FourDiagram
open GapPorts
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

private theorem exists_test_pole {a b : ℝ} (hab : a < b) :
    ∃ β ∈ Set.Ioo a b, ∀ w, (Gauge.reciprocal β).den (D.vel w) ≠ 0 := by
  classical
  obtain ⟨β, hI, hβ⟩ := (Set.Ioo_infinite hab).exists_notMem_finset (univ.image D.vel)
  refine ⟨β, hI, fun w => ?_⟩
  rw [Gauge.reciprocal_den, sub_ne_zero]
  intro he
  exact hβ (he ▸ mem_image_of_mem D.vel (mem_univ w))

/-- A single admissible reciprocal gauge bounds and separates the four
*actual slots* at each retained mark. The factor two is on rows, not on wires. -/
theorem exists_gap_gauge (A : Finset R) {d : ℝ} (hd : 1 ≤ d)
    (hthree : ∀ r ∈ A, 3 ≤ (univ.filter fun i => |D.vel (D.slot r i)| ≤ d).card)
    (hgap : ∀ r ∈ A, ∀ i j, i ≠ j → 1 / d ≤ |D.vel (D.slot r i) - D.vel (D.slot r j)|) :
    ∃ (β : ℝ) (hn : ∀ w, (Gauge.reciprocal β).den (D.vel w) ≠ 0) (B : Finset R),
      B ⊆ A ∧ A.card ≤ 2 * B.card ∧
      (∀ r ∈ B, ∀ i, |(D.gauge (Gauge.reciprocal β) hn).vel (D.slot r i)| ≤ 1) ∧
      ∀ r ∈ B, ∀ i j, i ≠ j → separation d ≤
        |(D.gauge (Gauge.reciprocal β) hn).vel (D.slot r i) -
         (D.gauge (Gauge.reciprocal β) hn).vel (D.slot r j)| := by
  classical
  obtain ⟨β₀, h₀, hn₀⟩ := D.exists_test_pole (show d + 2 < d + 3 by linarith)
  obtain ⟨β₁, h₁, hn₁⟩ := D.exists_test_pole (show d + 6 < d + 7 by linarith)
  let β (b : Bool) := if b then β₁ else β₀
  have bounds (b : Bool) : β b ∈ Set.Icc (d + 1) (d + 7) := by
    cases b <;> constructor <;> dsimp [β] <;> linarith only [h₀.1, h₀.2, h₁.1, h₁.2]
  have hn (b : Bool) : ∀ w, (Gauge.reciprocal (β b)).den (D.vel w) ≠ 0 := by
    cases b <;> first | exact hn₀ | exact hn₁
  let x (r : R) (i : Fin 4) := D.vel (D.slot r i)
  have except r (hr : r ∈ A) : ∃ e : Fin 4, ∀ i, i ≠ e → |x r i| ≤ d := exists_exception _ (hthree r hr)
  let safe (b : Bool) (r : R) := ∀ i, 1 ≤ |x r i - β b|
  have cover r (hr : r ∈ A) : safe false r ∨ safe true r := by
    obtain ⟨e, he⟩ := except r hr
    have lift (b : Bool) (h : 1 ≤ |x r e - β b|) : safe b r := by grind
    by_cases h : 1 ≤ |x r e - β₀|
    · exact Or.inl (lift false h)
    · refine Or.inr (lift true ?_)
      change 1 ≤ |x r e - β₁|
      linarith only [(abs_lt.mp (lt_of_not_ge h)).2, h₀.2, h₁.1, neg_le_abs (x r e - β₁)]
  let pick (r : R) := if safe false r then false else true
  have ok r (hr : r ∈ A) : safe (pick r) r := by grind
  obtain ⟨b, hcard⟩ := exists_large_fiber A pick
  let B := A.filter fun r => pick r = b
  have sub : B ⊆ A := filter_subset _ _
  refine ⟨β b, hn b, B, sub, by simpa only [Fintype.card_bool] using hcard, ?_, ?_⟩
  · intro r hr i
    have hh : safe b r := (mem_filter.mp hr).2 ▸ ok r (sub hr)
    change |(Gauge.reciprocal (β b)).act (x r i)| ≤ 1
    rw [Gauge.abs_reciprocal_act]
    exact (div_le_one (zero_lt_one.trans_le (hh i))).mpr (hh i)
  · intro r hr i j hij
    obtain ⟨e, he⟩ := except r (sub hr)
    have sep (a c : Fin 4) (ha : a ≠ e) (hac : a ≠ c) :=
      separated_left hd (hn b (D.slot r a)) (hn b (D.slot r c))
        (bounded_den hd (bounds b) (he a ha)) (hgap r (sub hr) a c hac)
    by_cases hi : i = e
    · rw [abs_sub_comm]; exact sep j i (hi ▸ hij.symm) hij.symm
    · exact sep i j hi hij
end FourDiagram

/-! ## Normalized comparable-gap ports -/

namespace GapPorts
/-- Last bin index; there are `lastBin d + 1` bins of equal positive width. -/
def lastBin (d : ℝ) : ℕ := ⌈8 / separation d⌉₊

/-- Endpoint gap after accounting for both bin widths. -/
def kappa (d : ℝ) : ℝ := separation d / 2

/-- Two test poles and at most `(lastBin d + 1)^4` four-bin signatures. -/
def rowLoss (d : ℝ) : ℕ := 2 * (lastBin d + 1) ^ 4

theorem kappa_pos {d : ℝ} (hd : 1 ≤ d) : 0 < kappa d := half_pos (separation_pos hd)

theorem rowLoss_pos (d : ℝ) : 0 < rowLoss d := by unfold rowLoss; positivity

/-- Left endpoint of a closed cell in the fixed regular grid on `[-1,1]`. -/
def binLo {n : ℕ} (k : Fin (n + 1)) : ℝ := 2 * (k.val : ℝ) / ((n : ℝ) + 1) - 1

/-- Right endpoint, including `1` in the last cell. -/
def binHi {n : ℕ} (k : Fin (n + 1)) : ℝ := 2 * ((k.val : ℝ) + 1) / ((n : ℝ) + 1) - 1

theorem bin_width {n : ℕ} (k : Fin (n + 1)) : binHi k - binLo k = 2 / ((n : ℝ) + 1) := by
  dsimp [binHi, binLo]; ring

theorem bin_bounds {n : ℕ} (k : Fin (n + 1)) :
    -1 ≤ binLo k ∧ binLo k ≤ binHi k ∧ binHi k ≤ 1 := by
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hk : (k.val : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (show k.val + 1 ≤ n + 1 from k.isLt)
  refine ⟨?_, ?_, ?_⟩
  · unfold binLo; rw [le_sub_iff_add_le]; norm_num; positivity
  · rw [← sub_nonneg, bin_width]; positivity
  · rw [binHi, sub_le_iff_le_add, div_le_iff₀ hN]; linarith only [hk]

private theorem width_le {d : ℝ} (hd : 1 ≤ d) :
    2 / ((lastBin d : ℝ) + 1) ≤ separation d / 4 := by
  have h := (div_le_iff₀ (separation_pos hd)).mp (Nat.le_ceil (8 / separation d))
  change 8 ≤ (lastBin d : ℝ) * separation d at h
  rw [div_le_iff₀ (by positivity : 0 < (lastBin d : ℝ) + 1)]
  linarith only [h, separation_pos hd]

/-- Floor binning, clamped at the right endpoint so that `x = 1` needs no extra bin. -/
private def pickBin (n : ℕ) (x : ℝ) : Fin (n + 1) :=
  ⟨min ⌊(x + 1) * ((n : ℝ) + 1) / 2⌋₊ n, Nat.lt_succ_of_le (min_le_right ..)⟩

private theorem mem_pickBin (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    x ∈ Set.Icc (binLo (pickBin n x)) (binHi (pickBin n x)) := by
  let t := (x + 1) * ((n : ℝ) + 1) / 2
  let k := pickBin n x
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (by linarith only [hx.1]) hN.le) (by norm_num)
  have hlo : (k.val : ℝ) ≤ t := (Nat.cast_le.mpr (min_le_left ⌊t⌋₊ n)).trans (Nat.floor_le ht)
  have hhi : t ≤ (k.val : ℝ) + 1 := by
    change t ≤ ((min ⌊t⌋₊ n : ℕ) : ℝ) + 1
    rcases le_total ⌊t⌋₊ n with h | h
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one t).le
    · rw [min_eq_right h]; dsimp [t]
      linarith only [mul_le_mul_of_nonneg_right (show x + 1 ≤ 2 by linarith only [hx.2]) hN.le]
  change binLo k ≤ x ∧ x ≤ binHi k
  constructor
  · rw [binLo, sub_le_iff_le_add, div_le_iff₀ hN]
    dsimp [t] at hlo; linarith only [hlo]
  · rw [binHi, le_sub_iff_add_le, le_div_iff₀ hN]
    dsimp [t] at hhi; linarith only [hhi]

/-- Bin a bounded, pairwise-separated family of quadruples. A row permutation
is free; the ordered tuple of grid cells must be shared by all retained rows. -/
theorem exists_sorted_bins {R : Type*} (B : Finset R) (hB : B.Nonempty) (u : R → Fin 4 → ℝ)
    (n : ℕ) {δ : ℝ} (hw : 2 / ((n : ℝ) + 1) ≤ δ / 4)
    (hbdd : ∀ r ∈ B, ∀ i, |u r i| ≤ 1)
    (hsep : ∀ r ∈ B, ∀ i j, i ≠ j → δ ≤ |u r i - u r j|) :
    ∃ (A' : Finset R) (q : Fin 4 → Fin (n + 1)) (π : R → Equiv.Perm (Fin 4)),
      A' ⊆ B ∧ A'.Nonempty ∧ B.card ≤ (n + 1)^4 * A'.card ∧
      (∀ i j, i < j → binHi (q i) + δ / 2 ≤ binLo (q j)) ∧
      ∀ r ∈ A', ∀ i, u r (π r i) ∈ Set.Icc (binLo (q i)) (binHi (q i)) := by
  classical
  let π (r : R) := Tuple.sort (u r)
  let key (r : R) (i : Fin 4) := pickBin n (u r (π r i))
  obtain ⟨q, hq⟩ := exists_large_fiber B key
  let A' := B.filter fun r => key r = q
  have sub : A' ⊆ B := filter_subset _ _
  have count : B.card ≤ (n + 1)^4 * A'.card := by simpa only [Fintype.card_fun, Fintype.card_fin] using hq
  have ha : A'.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hB.card_pos.trans_le count))
  have hit r (hr : r ∈ A') i : u r (π r i) ∈ Set.Icc (binLo (q i)) (binHi (q i)) := by
    rw [← congrFun (mem_filter.mp hr).2 i]
    exact mem_pickBin n (abs_le.mp (hbdd r (sub hr) _))
  refine ⟨A', q, π, sub, ha, count, ?_, hit⟩
  obtain ⟨r, hr⟩ := ha
  intro i j hij
  have ord : u r (π r i) ≤ u r (π r j) := Tuple.monotone_sort (u r) hij.le
  have dist := hsep r (sub hr) (π r j) (π r i) ((π r).injective.ne hij.ne.symm)
  rw [abs_of_nonneg (sub_nonneg.mpr ord)] at dist
  linarith only [dist, (hit r hr i).1, (hit r hr j).2, bin_width (q i), bin_width (q j), hw]
end GapPorts

namespace FourDiagram
open GapPorts

/-- Normalized comparable-gap branch. For each marked row, only three speeds
must be bounded, but **every** pair must meet the input gap bound. The output
`q` gives explicit rational grid endpoints `lo, hi`; `π r` indexes the
original slots of `r`, not four freely chosen names. The same gauge is valid
on the entire diagram, even on wires not incident to any retained row. -/
theorem exists_gap_ports {W R : Type*} [Fintype W] (D : FourDiagram W R)
    (A : Finset R) (hA : A.Nonempty) {d : ℝ} (hd : 1 ≤ d)
    (hthree : ∀ r ∈ A, 3 ≤ (univ.filter fun i => |D.vel (D.slot r i)| ≤ d).card)
    (hgap : ∀ r ∈ A, ∀ i j, i ≠ j → 1 / d ≤ |D.vel (D.slot r i) - D.vel (D.slot r j)|) :
    ∃ (β : ℝ) (hn : ∀ w, (Gauge.reciprocal β).den (D.vel w) ≠ 0)
      (A' : Finset R) (q : Fin 4 → Fin (lastBin d + 1)) (π : R → Equiv.Perm (Fin 4)),
      let lo := binLo ∘ q
      let hi := binHi ∘ q
      A' ⊆ A ∧ A'.Nonempty ∧ (A.card : ℝ) / (rowLoss d : ℝ) ≤ A'.card ∧
      (∀ i, -1 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 1) ∧
      (∀ i j, i < j → hi i + kappa d ≤ lo j) ∧
      ∀ r ∈ A', ∀ i, (D.gauge (Gauge.reciprocal β) hn).vel (D.slot r (π r i)) ∈
        Set.Icc (lo i) (hi i) := by
  obtain ⟨β, hn, B, hBA, half, hbdd, hsep⟩ := D.exists_gap_gauge A hd hthree hgap
  have hB := card_pos.mp (Nat.pos_of_mul_pos_left (hA.card_pos.trans_le half))
  let u (r : R) (i : Fin 4) := (D.gauge (Gauge.reciprocal β) hn).vel (D.slot r i)
  obtain ⟨A', q, π, sub, ha, count, gaps, hit⟩ :=
    exists_sorted_bins B hB u (lastBin d) (width_le hd) hbdd hsep
  refine ⟨β, hn, A', q, π, sub.trans hBA, ha, ?_, fun i => bin_bounds (q i), gaps, hit⟩
  have hc : A.card ≤ rowLoss d * A'.card := by
    simpa only [rowLoss, Nat.mul_assoc] using half.trans (Nat.mul_le_mul_left 2 count)
  apply (div_le_iff₀ (Nat.cast_pos.mpr (rowLoss_pos d))).mpr
  rw [mul_comm]; exact_mod_cast hc
end FourDiagram
end E101
