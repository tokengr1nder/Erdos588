/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Geometry.CuspPorts

@[expose] public noncomputable section

/-!
# Choosing a closest pair of slots

Minimize over the off-diagonal of the *four slots at one row*, orient the
minimizing pair by velocity, and complete it to a permutation. Ties between
different minimizing pairs do not matter. The resulting root readings are
physical wire names, not ranks in a sorted list of speeds.
-/
namespace E101.FourDiagram
open Finset
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

/-- Speed of an original (unpermuted) slot. -/
abbrev slotSpeed (r : R) (j : Fin 4) : ℝ := D.vel (D.slot r j)

theorem offDiag_nonempty : (univ : Finset (Fin 4)).offDiag.Nonempty := ⟨(0, 1), by decide⟩

/-- The minimum gap over all distinct slots; it is independent of any tie-breaking. -/
def minPairGap (r : R) : ℝ :=
  (univ : Finset (Fin 4)).offDiag.inf' offDiag_nonempty fun ij => |D.slotSpeed r ij.1 - D.slotSpeed r ij.2|

theorem minPairGap_le (r : R) {i j : Fin 4} (hij : i ≠ j) :
    D.minPairGap r ≤ |D.slotSpeed r i - D.slotSpeed r j| :=
  inf'_le (fun ij : Fin 4 × Fin 4 => |D.slotSpeed r ij.1 - D.slotSpeed r ij.2|)
    (show (i,j) ∈ (univ : Finset (Fin 4)).offDiag from mem_offDiag.mpr ⟨mem_univ i, mem_univ j, hij⟩)

/-- In order `f`, slots `0,1` are velocity-increasing and attain the minimum gap. -/
structure ClosestAt (r : R) (f : Equiv.Perm (Fin 4)) : Prop where
  ordered : D.slotSpeed r (f 0) < D.slotSpeed r (f 1)
  gap_eq : D.slotSpeed r (f 1) - D.slotSpeed r (f 0) = D.minPairGap r

theorem ClosestAt.gap_le {D : FourDiagram W R} {r : R} {f : Equiv.Perm (Fin 4)}
    (h : D.ClosestAt r f) {i j : Fin 4} (hij : i ≠ j) :
    D.slotSpeed r (f 1) - D.slotSpeed r (f 0) ≤ |D.slotSpeed r i - D.slotSpeed r j| :=
  h.gap_eq.le.trans (D.minPairGap_le r hij)

-- Put `i` at zero. The second swap then fixes `i` and puts `j` at one.
private theorem complete_pair (i j : Fin 4) (hij : i ≠ j) :
    ∃ f : Equiv.Perm (Fin 4), f 0 = i ∧ f 1 = j := by
  let s := Equiv.swap (0 : Fin 4) i
  have h0 : s 0 = i := Equiv.swap_apply_left ..
  have h1 : i ≠ s 1 := h0 ▸ s.injective.ne (by decide : (0 : Fin 4) ≠ 1)
  exact ⟨s.trans (Equiv.swap (s 1) j), by rw [Equiv.trans_apply, h0, Equiv.swap_apply_of_ne_of_ne h1 hij],
    Equiv.swap_apply_left ..⟩

/-- Existence needs no hypotheses on the other rows and no enumeration of the row type. -/
theorem exists_closestAt (r : R) : ∃ f, D.ClosestAt r f := by
  let v := D.slotSpeed r
  obtain ⟨⟨i,j⟩, hm, hmin⟩ := exists_mem_eq_inf' offDiag_nonempty (fun ij => |v ij.1 - v ij.2|)
  have hij : i ≠ j := (mem_offDiag.mp hm).2.2
  have hgap : D.minPairGap r = |v i - v j| := hmin
  have start {a b : Fin 4} (hab : a ≠ b) (hlt : v a < v b) (eq : v b - v a = D.minPairGap r) :
      ∃ f, D.ClosestAt r f := by
    obtain ⟨f, h0, h1⟩ := complete_pair a b hab
    exact ⟨f, by constructor <;> simpa only [h0, h1]⟩
  rcases lt_or_gt_of_ne (D.vel_inj.ne ((D.slot r).injective.ne hij)) with h | h
  · apply start hij h
    rw [hgap, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h.le)]
  · apply start hij.symm h
    rw [hgap, abs_of_nonneg (sub_nonneg.mpr h.le)]

/-- Default row-dependent root order, useful when the caller has not chosen one. -/
def closestPerm (r : R) : Equiv.Perm (Fin 4) := (D.exists_closestAt r).choose

theorem closestPerm_spec (r : R) : D.ClosestAt r (D.closestPerm r) := (D.exists_closestAt r).choose_spec

variable (f : R → Equiv.Perm (Fin 4))

/-- Any two different positions in a row-dependent permutation still identify the row. -/
theorem perm_pair_inj {i j : Fin 4} (hij : i ≠ j) :
    Function.Injective (fun r => (D.slot r (f r i), D.slot r (f r j))) := (D.permute f).pair_inj i j hij

/-- Left and right root labels are taken *before* comparison with a center. -/
def rootLeft (r : R) : W := D.slot r (f r 0)

def rootRight (r : R) : W := D.slot r (f r 1)

theorem root_ne (r : R) : D.rootLeft f r ≠ D.rootRight f r :=
  (D.slot r).injective.ne ((f r).injective.ne (by decide : (0 : Fin 4) ≠ 1))

theorem rootPair_inj : Function.Injective (fun r => (D.rootLeft f r, D.rootRight f r)) :=
  D.perm_pair_inj f (by decide : (0 : Fin 4) ≠ 1)
end E101.FourDiagram

/-! ## Two named scalar readings about a common center -/
namespace E101
namespace Closest
theorem max_inner_le_gap {a b p : ℝ} (hp : p ∈ Set.Icc a b) :
    max |a - p| |b - p| ≤ b - a := by grind

/-- An outer speed `x` meets the gap test against *both* endpoints. If
`x > a`, the first test already gives `b ≤ x`; the second bounds its distance
from the right endpoint. The left-sided case uses the first test directly. -/
theorem gap_le_outer {a b p x : ℝ} (hp : p ∈ Set.Icc a b)
    (ha : b - a ≤ |x - a|) (hb : b - a ≤ |x - b|) : b - a ≤ |x - p| := by grind
end Closest

namespace FourDiagram
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

/-- A common scalar on the physical wire alphabet. -/
def magnitude (p : ℝ) (w : W) : ℝ := |D.vel w - p|

abbrev slotMag (p : ℝ) (r : R) (j : Fin 4) : ℝ := D.magnitude p (D.slot r j)

def sortPairs (m : Fin 4 → ℝ) (u : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) :=
  let i : Equiv.Perm (Fin 4) := if m (u 0) ≤ m (u 1) then Equiv.refl _ else Equiv.swap 0 1
  let o : Equiv.Perm (Fin 4) := if m (u 2) ≤ m (u 3) then Equiv.refl _ else Equiv.swap 2 3
  (i.trans o).trans u

private theorem sortPairs_spec (m : Fin 4 → ℝ) (u : Equiv.Perm (Fin 4)) :
    let g := sortPairs m u
    (g 0, g 1) = (if m (u 0) ≤ m (u 1) then (u 0, u 1) else (u 1, u 0)) ∧
    (g 2, g 3) = (if m (u 2) ≤ m (u 3) then (u 2, u 3) else (u 3, u 2)) := by
  by_cases hi : m (u 0) ≤ m (u 1) <;> by_cases ho : m (u 2) ≤ m (u 3) <;>
    simp [sortPairs, hi, ho, Equiv.swap_apply_def]

private theorem sorted_pair_eval {α : Type*} (m : α → ℝ) {i j a b : α}
    (h : (i,j) = if m a ≤ m b then (a,b) else (b,a)) :
    m i = min (m a) (m b) ∧ m j = max (m a) (m b) := by grind

variable (f : R → Equiv.Perm (Fin 4)) (p : ℝ)

/-- The permutation reads original slot indices and uses only two independent
within-pair comparisons. It is defined even away from the retained rows. -/
def readingPerm (r : R) : Equiv.Perm (Fin 4) := sortPairs (D.slotMag p r) (f r)

/-- Both pairs survive as sets; a tie in distance preserves the input order. -/
theorem readingPerm_pairs (r : R) :
    let m := D.slotMag p r
    let u := f r
    let g := D.readingPerm f p r
    (g 0, g 1) = (if m (u 0) ≤ m (u 1) then (u 0, u 1) else (u 1, u 0)) ∧
    (g 2, g 3) = (if m (u 2) ≤ m (u 3) then (u 2, u 3) else (u 3, u 2)) := sortPairs_spec _ _

def lowWire (r : R) : W := D.slot r (D.readingPerm f p r 1)
def highWire (r : R) : W := D.slot r (D.readingPerm f p r 2)

def lowReading (r : R) : ℝ := D.magnitude p (D.lowWire f p r)
def highReading (r : R) : ℝ := D.magnitude p (D.highWire f p r)

/-- Injectivity is for the pair of actual names, *not* just the pair of scalar values. -/
theorem readingPair_inj : Function.Injective (fun r => (D.lowWire f p r, D.highWire f p r)) :=
  D.perm_pair_inj (D.readingPerm f p) (by decide : (1 : Fin 4) ≠ 2)

theorem low_eq_max (r : R) :
    D.lowReading f p r = max (D.slotMag p r (f r 0)) (D.slotMag p r (f r 1)) :=
  (sorted_pair_eval _ (D.readingPerm_pairs f p r).1).2

theorem high_eq_min (r : R) :
    D.highReading f p r = min (D.slotMag p r (f r 2)) (D.slotMag p r (f r 3)) :=
  (sorted_pair_eval _ (D.readingPerm_pairs f p r).2).1

theorem readingPerm_order (r : R) :
    D.slotMag p r (D.readingPerm f p r 0) ≤ D.lowReading f p r ∧
    D.highReading f p r ≤ D.slotMag p r (D.readingPerm f p r 3) := by
  have hi := sorted_pair_eval _ (D.readingPerm_pairs f p r).1
  have ho := sorted_pair_eval _ (D.readingPerm_pairs f p r).2
  rw [hi.1, D.low_eq_max, D.high_eq_min, ho.2]
  exact ⟨min_le_max, min_le_max⟩

/-- Even a center hitting one endpoint cannot make the larger distance zero. -/
theorem lowReading_pos (r : R) : 0 < D.lowReading f p r := by
  rw [D.low_eq_max, lt_max_iff]
  by_cases he : D.vel (D.rootLeft f r) = p
  · right
    exact abs_pos.mpr (sub_ne_zero.mpr (he ▸ (D.vel_inj.ne (D.root_ne f r)).symm))
  · exact Or.inl (abs_pos.mpr (sub_ne_zero.mpr he))

/-- Local comparisons needed after the root interval test. -/
structure ReadingBounds (r : R) : Prop where
  low_pos : 0 < D.lowReading f p r
  low_le_gap : D.lowReading f p r ≤ D.minPairGap r
  gap_le_high : D.minPairGap r ≤ D.highReading f p r

theorem ReadingBounds.low_le_high {D : FourDiagram W R} {f : R → Equiv.Perm (Fin 4)}
    {p : ℝ} {r : R} (h : D.ReadingBounds f p r) : D.lowReading f p r ≤ D.highReading f p r :=
  h.low_le_gap.trans h.gap_le_high

theorem readingBounds {r : R} (h : D.ClosestAt r (f r))
    (hp : p ∈ Set.Icc (D.vel (D.rootLeft f r)) (D.vel (D.rootRight f r))) : D.ReadingBounds f p r := by
  refine ⟨D.lowReading_pos f p r, ?_, ?_⟩
  · rw [D.low_eq_max, ← h.gap_eq]
    exact Closest.max_inner_le_gap hp
  · have outer (j : Fin 4) (h0 : j ≠ 0) (h1 : j ≠ 1) :
        D.slotSpeed r (f r 1) - D.slotSpeed r (f r 0) ≤ D.slotMag p r (f r j) :=
      Closest.gap_le_outer hp (h.gap_le ((f r).injective.ne h0)) (h.gap_le ((f r).injective.ne h1))
    rw [D.high_eq_min, ← h.gap_eq]
    exact le_min (outer 2 (by decide) (by decide)) (outer 3 (by decide) (by decide))
end FourDiagram

/-! ## Normalization at a common positive magnitude -/
open Finset
namespace Gauge
/-- The common map `x ↦ (x-p)/M`, with no exceptional wire. -/
def centerScale (p : ℝ) {M : ℝ} (hM : 0 < M) : Gauge := ⟨1, -p, 0, M, by simpa using hM.ne'⟩

@[simp] theorem centerScale_den (p : ℝ) {M : ℝ} (hM : 0 < M) (x : ℝ) :
    (centerScale p hM).den x = M := by simp [centerScale, den]

theorem centerScale_noPole (p : ℝ) {M : ℝ} (hM : 0 < M) (x : ℝ) :
    (centerScale p hM).den x ≠ 0 := by rw [centerScale_den]; exact hM.ne'

@[simp] theorem centerScale_act (p : ℝ) {M : ℝ} (hM : 0 < M) (x : ℝ) :
    (centerScale p hM).act x = (x - p) / M := by simp [act, centerScale, den, sub_eq_add_neg]
end Gauge

namespace FourDiagram
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

/-- Normalize speeds, keeping the same physical wire/row names and slots. -/
def normalizeSpeed (p : ℝ) {M : ℝ} (hM : 0 < M) : FourDiagram W R :=
  D.gauge (Gauge.centerScale p hM) (fun w => Gauge.centerScale_noPole p hM (D.vel w))

@[simp] theorem normalizeSpeed_slot (p : ℝ) {M : ℝ} (hM : 0 < M) :
    (D.normalizeSpeed p hM).slot = D.slot := rfl

@[simp] theorem normalizeSpeed_vel (p : ℝ) {M : ℝ} (hM : 0 < M) (w : W) :
    (D.normalizeSpeed p hM).vel w = (D.vel w - p) / M := Gauge.centerScale_act ..

theorem abs_normalizeSpeed (p : ℝ) {M : ℝ} (hM : 0 < M) (w : W) :
    |(D.normalizeSpeed p hM).vel w| = D.magnitude p w / M := by
  rw [normalizeSpeed_vel, abs_div, abs_of_pos hM, magnitude]

theorem abs_normalizeSpeed_sub (p : ℝ) {M : ℝ} (hM : 0 < M) (u v : W) :
    |(D.normalizeSpeed p hM).vel u - (D.normalizeSpeed p hM).vel v| = |D.vel u - D.vel v| / M := by
  rw [normalizeSpeed_vel, normalizeSpeed_vel, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hM]

-- Count original indices: there is no assertion that the exceptional slot
-- or any of the three bounded slots has a common original index across rows.
private theorem three_of_perm {P : Fin 4 → Prop} [DecidablePred P] (g : Equiv.Perm (Fin 4))
    (h0 : P (g 0)) (h1 : P (g 1)) (h2 : P (g 2)) : 3 ≤ (univ.filter P).card := by
  let s : Finset (Fin 4) := {0, 1, 2}
  have sub : s.map g.toEmbedding ⊆ univ.filter P := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hi
    simp only [s, mem_insert, mem_singleton] at hk
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases hk with rfl | rfl | rfl <;> assumption
  exact (by decide : 3 ≤ s.card).trans (by simpa only [card_map] using card_le_card sub)

/-- Exactly the three-speed and all-pairs hypotheses of the comparable-gap
port construction, in the original slot indices of the normalized diagram.
The only interval consequence needed is `span`; `readingBounds.low_le_gap`
supplies it using the root interval test just on `A`. -/
theorem normalize_comparable (f : R → Equiv.Perm (Fin 4)) (p : ℝ) (A : Finset R)
    {M d : ℝ} (hM : 0 < M) (hd : 1 ≤ d)
    (span : ∀ r ∈ A, D.lowReading f p r ≤ D.minPairGap r)
    (comp : ∀ r ∈ A, D.highReading f p r ≤ d * D.lowReading f p r)
    (scale : ∀ r ∈ A, D.lowReading f p r ≤ M ∧ M ≤ d * D.lowReading f p r) :
    let E := D.normalizeSpeed p hM
    (∀ r ∈ A, 3 ≤ (univ.filter fun i => |E.vel (E.slot r i)| ≤ d).card) ∧
      ∀ r ∈ A, ∀ i j, i ≠ j → 1 / d ≤ |E.vel (E.slot r i) - E.vel (E.slot r j)| := by
  have hdpos := zero_lt_one.trans_le hd
  constructor
  · intro r hr
    have lm := (scale r hr).1
    have low := lm.trans (le_mul_of_one_le_left hM.le hd)
    have high := (comp r hr).trans (mul_le_mul_of_nonneg_left lm hdpos.le)
    have bound (i : Fin 4) (hx : D.slotMag p r i ≤ d * M) : |(D.normalizeSpeed p hM).vel (D.slot r i)| ≤ d := by
      rw [D.abs_normalizeSpeed]; exact (div_le_iff₀ hM).mpr hx
    exact three_of_perm (D.readingPerm f p r) (bound _ ((D.readingPerm_order f p r).1.trans low))
      (bound _ low) (bound _ high)
  · intro r hr i j hij
    have le := (span r hr).trans (D.minPairGap_le r hij)
    have h := (scale r hr).2.trans (mul_le_mul_of_nonneg_left le hdpos.le)
    rw [D.abs_normalizeSpeed_sub, div_le_div_iff₀ hdpos hM]
    simpa only [normalizeSpeed_slot, one_mul, mul_comm d, slotSpeed] using h
end FourDiagram
end E101

/-! ## Closest-pair readings for the two port branches -/
namespace E101.FourDiagram
/-- A common multiplicative gap gives the two cusp ports on the normalized
diagram. No root interval or closestness assumption is needed again: the two
inequalities on the named readings suffice. -/
theorem normalize_cuspRoles {W R : Type*} [Fintype W] (D : FourDiagram W R)
    (f : R → Equiv.Perm (Fin 4)) (p : ℝ) (A : Finset R) {M T : ℝ} (hM : 0 < M) (hT : 0 < T)
    (small : ∀ r ∈ A, D.lowReading f p r ≤ M / T)
    (large : ∀ r ∈ A, T * M ≤ D.highReading f p r) :
    (D.normalizeSpeed p hM).CuspRoles A T (D.readingPerm f p) := by
  intro r hr
  have inner (i : Fin 4) (hi : D.slotMag p r i ≤ D.lowReading f p r) :
      |(D.normalizeSpeed p hM).vel (D.slot r i)| ≤ 1 / T := by
    rw [D.abs_normalizeSpeed, div_le_div_iff₀ hM hT, one_mul]
    exact (le_div_iff₀ hT).mp (hi.trans (small r hr))
  have outer (i : Fin 4) (hi : D.highReading f p r ≤ D.slotMag p r i) :
      T ≤ |(D.normalizeSpeed p hM).vel (D.slot r i)| := by
    rw [D.abs_normalizeSpeed, le_div_iff₀ hM]
    exact (large r hr).trans hi
  have h := D.readingPerm_order f p r
  exact ⟨inner _ h.1, inner _ le_rfl, outer _ le_rfl, outer _ h.2⟩
end E101.FourDiagram
