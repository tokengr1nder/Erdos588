/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.Tactic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Order.Partition.Finpartition

@[expose] public noncomputable section

/-!
# Area-weighted finite Jensen accounts

The atoms of `board` all have mass one; parts need not have equal sizes. `gap H v`
uses *total* rather than normalized area. In a block with bottom partition `P`, take
`v = levelMean P f`, **not** `v = f`. The identity `sum_gaps` then telescopes across
blocks, even if the raw nonnegative bill is very concentrated on a few atoms.
-/

namespace E101.Jensen
open Finset
section
/-- The bounded concave test, only used on nonnegative inputs. -/
def phi (t : ℝ) : ℝ := t / (1 + t)

/-- Tangent at `a` minus the test at `z`. -/
def deficit (a z : ℝ) : ℝ := phi a + (z - a) / (1 + a)^2 - phi z

lemma deficit_eq {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) :
    deficit a z = (z - a)^2 / ((1 + a)^2 * (1 + z)) := by
  have ha' : 1 + a ≠ 0 := by linarith
  have hz' : 1 + z ≠ 0 := by linarith
  unfold deficit phi
  field_simp
  ring

lemma deficit_nonneg {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) : 0 ≤ deficit a z := by
  rw [deficit_eq ha hz]
  positivity

/-- Uniform unit-area price at distance `r` from a top mean bounded by `A`.
The growing factor `1+z` in the tangent formula cannot simply be bounded above:
the descendant mean `z` of the flag bill is unbounded. -/
def price (A r : ℝ) : ℝ := r^2 / ((1+A)^2 * (1+A+r))

lemma price_pos {A r : ℝ} (hA : 0 ≤ A) (hr : 0 < r) : 0 < price A r := by
  unfold price
  positivity

lemma price_le_deficit {a z A r : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A) (hz : 0 ≤ z)
    (hr : 0 ≤ r) (hsep : r ≤ |z-a|) : price A r ≤ deficit a z := by
  let t := |z-a|
  have ht : 0 ≤ t := abs_nonneg _
  have ht' : t^2 = (z-a)^2 := sq_abs _
  have hA := ha.trans ha'
  have hden : (1+a)^2 * (1+z) ≤ (1+A)^2 * (1+A+t) := by
    apply mul_le_mul ((sq_le_sq₀ (by linarith) (by linarith)).2 (by linarith)) _ (by linarith) (sq_nonneg _)
    dsimp only [t]; linarith [le_abs_self (z-a)]
  have hr₂ : r^2 ≤ t^2 := (sq_le_sq₀ hr ht).2 hsep
  have hquot : r^2 * (1+A+t) ≤ t^2 * (1+A+r) := by
    nlinarith only [mul_le_mul_of_nonneg_right hr₂ (show 0 ≤ 1+A by linarith),
      mul_nonneg (mul_nonneg hr ht) (sub_nonneg.mpr hsep)]
  rw [price, deficit_eq ha hz, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    r^2 * ((1+a)^2 * (1+z)) ≤ r^2 * ((1+A)^2 * (1+A+t)) := by gcongr
    _ = (1+A)^2 * (r^2 * (1+A+t)) := by ring
    _ ≤ (1+A)^2 * (t^2 * (1+A+r)) := by gcongr
    _ = _ := by rw [ht']; ring

/-- The two separated-mean tests used in the audit. -/
lemma low_price {a z d : ℝ} (hd : 0 ≤ d) (ha : 2*d ≤ a) (ha' : a ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ d) : price 1 d ≤ deficit a z := by
  apply price_le_deficit (by linarith) ha' hz hd
  rw [abs_of_nonpos (by linarith : z-a ≤ 0)]; linarith

lemma high_price {a z U : ℝ} (hU : 1 ≤ U) (ha : 0 ≤ a) (ha' : a ≤ U/2)
    (hz : U ≤ z) : price (U/2) (U/2) ≤ deficit a z := by
  apply price_le_deficit ha ha' (by linarith) (by linarith)
  rw [abs_of_nonneg (by linarith : 0 ≤ z-a)]; linarith

variable {α : Type*}

/-- Average over atoms. The empty average is zero. -/
def mean (s : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ s, f x) / s.card

lemma card_mul_mean (s : Finset α) (f : α → ℝ) :
    s.card * mean s f = ∑ x ∈ s, f x := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [mean]
  · have h : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
    unfold mean
    field_simp

lemma mean_nonneg {s : Finset α} {f : α → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) :
    0 ≤ mean s f := div_nonneg (sum_nonneg hf) (by positivity)

lemma mean_le_of_le {s : Finset α} {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x ∈ s, f x ≤ c) : mean s f ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [mean] using hc
  · apply (div_le_iff₀ (Nat.cast_pos.mpr hs.card_pos)).2
    simpa [mul_comm, nsmul_eq_mul] using sum_le_sum hf

/-- Within-set Jensen gap, in units of atom area. -/
def gap (s : Finset α) (f : α → ℝ) : ℝ := s.card * phi (mean s f) - ∑ x ∈ s, phi (f x)

/-- Splitting the fine deficit into the cost of the mean and the remaining gap. -/
lemma sum_deficit (s : Finset α) (a : ℝ) (f : α → ℝ) :
    ∑ x ∈ s, deficit a (f x) = s.card * deficit a (mean s f) + gap s f := by
  simp only [deficit, gap, sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul]
  rw [← card_mul_mean s f]
  ring

lemma sum_deficit_mean (s : Finset α) (f : α → ℝ) :
    ∑ x ∈ s, deficit (mean s f) (f x) = gap s f := by
  rw [sum_deficit]
  simp [deficit]

lemma gap_nonneg {s : Finset α} {f : α → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ gap s f := by
  rw [← sum_deficit_mean]
  exact sum_nonneg fun x hx => deficit_nonneg (mean_nonneg hf) (hf x hx)

variable [DecidableEq α] {board S H : Finset α} {P Q : Finpartition board}

/-- Fine parts cannot cut across a coarser part. -/
lemma subset_of_meet (hPQ : P ≤ Q) (hS : S ∈ P.parts) (hH : H ∈ Q.parts)
    (h : ¬ Disjoint S H) : S ⊆ H := by
  obtain ⟨K, hK, hSK⟩ := hPQ hS
  obtain ⟨x, hxS, hxH⟩ := not_disjoint_iff.mp h
  rwa [← Q.eq_of_mem_parts hK hH (hSK hxS) hxH]

/-- Summing over parts with their true atom multiplicities. -/
lemma sum_parts (P : Finpartition board) (f : α → ℝ) :
    ∑ S ∈ P.parts, ∑ x ∈ S, f x = ∑ x ∈ board, f x := by
  simpa only [id_eq, P.biUnion_parts] using (sum_biUnion P.disjoint (f := f)).symm

/-- The raw bill per atom at the part containing `x`. -/
def levelMean (P : Finpartition board) (f : α → ℝ) (x : α) : ℝ := mean (P.part x) f

/-- Averaging on a finer partition does not change the bill in any coarser part. -/
lemma sum_levelMean (hPQ : P ≤ Q) (hH : H ∈ Q.parts) (f : α → ℝ) :
    ∑ x ∈ H, levelMean P f x = ∑ x ∈ H, f x := by
  let T := P.parts.filter (· ⊆ H)
  have hT : T.biUnion id = H := by
    ext x
    constructor
    · intro hx
      obtain ⟨S, hS, hxS⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hS).2 hxS
    · intro hx
      obtain ⟨S, hS, hxS⟩ := P.exists_mem (Q.le hH hx)
      exact mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨hS,
        subset_of_meet hPQ hS hH (not_disjoint_iff.mpr ⟨x, hxS, hx⟩)⟩, hxS⟩
  have hdis : (T : Set (Finset α)).PairwiseDisjoint id :=
    P.disjoint.subset (by intro S hS; exact (mem_filter.mp hS).1)
  rw [← hT, sum_biUnion hdis, sum_biUnion hdis]
  refine sum_congr rfl fun S hS => ?_
  have hs := (mem_filter.mp hS).1
  calc
    ∑ x ∈ S, levelMean P f x = ∑ _x ∈ S, mean S f :=
      sum_congr rfl fun x hx => by rw [levelMean, P.part_eq_of_mem hs hx]
    _ = ∑ x ∈ S, f x := by simp [nsmul_eq_mul, card_mul_mean]

lemma mean_levelMean (hPQ : P ≤ Q) (hH : H ∈ Q.parts) (f : α → ℝ) :
    mean H (levelMean P f) = mean H f := by rw [mean, sum_levelMean hPQ hH]; rfl

/-- Total test potential at a level (divide by `board.card` for the expectation). -/
def energy (P : Finpartition board) (f : α → ℝ) : ℝ := ∑ x ∈ board, phi (levelMean P f x)

lemma energy_parts (P : Finpartition board) (f : α → ℝ) :
    energy P f = ∑ H ∈ P.parts, H.card * phi (mean H f) := by
  rw [energy, ← sum_parts P]
  refine sum_congr rfl fun H hH => ?_
  calc
    ∑ x ∈ H, phi (levelMean P f x) = ∑ _x ∈ H, phi (mean H f) :=
      sum_congr rfl fun x hx => by rw [levelMean, P.part_eq_of_mem hH hx]
    _ = _ := by simp [nsmul_eq_mul]

lemma sum_gaps (hPQ : P ≤ Q) (f : α → ℝ) :
    ∑ H ∈ Q.parts, gap H (levelMean P f) = energy Q f - energy P f := by
  simp only [gap, sum_sub_distrib, sum_parts, energy_parts Q]
  congr 1
  exact sum_congr rfl fun H hH => by rw [mean_levelMean hPQ hH]

lemma levelMean_nonneg (P : Finpartition board) {f : α → ℝ} (hf : ∀ x ∈ board, 0 ≤ f x)
    (x : α) : 0 ≤ levelMean P f x := mean_nonneg fun y hy => hf y (P.part_subset x hy)

lemma energy_bounds (P : Finpartition board) {f : α → ℝ} (hf : ∀ x ∈ board, 0 ≤ f x) :
    0 ≤ energy P f ∧ energy P f ≤ board.card := by
  have h := levelMean_nonneg P hf
  refine ⟨sum_nonneg fun x _ => div_nonneg (h x) (by linarith [h x]), ?_⟩
  calc
    energy P f ≤ ∑ _x ∈ board, (1 : ℝ) := sum_le_sum fun x _ =>
      (div_le_iff₀ (by linarith [h x] : 0 < 1 + levelMean P f x)).2 (by linarith)
    _ = _ := by simp
end

/-! ## The union of all failed descendants costs just one Jensen gap -/
section
variable {α : Type*}

/-- Intersecting members are comparable by inclusion. -/
def Laminar (F : Finset (Finset α)) : Prop := ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B → A ⊆ B ∨ B ⊆ A

lemma Laminar.subfamily {F G : Finset (Finset α)} (h : Laminar F) (hG : G ⊆ F) : Laminar G :=
  fun A hA B hB => h A (hG hA) B (hG hB)

variable [DecidableEq α]

/-- The maximal cover is *constructed* from all failed nodes; no stopping partition
or optional-stopping identity is required of the caller. -/
lemma maximal_cover (F : Finset (Finset α)) (hF : Laminar F) :
    ∃ K ⊆ F, (K : Set (Finset α)).PairwiseDisjoint id ∧ K.biUnion id = F.biUnion id := by
  classical
  let K := F.filter (Maximal (· ∈ F))
  have hK : K ⊆ F := filter_subset _ _
  refine ⟨K, hK, ?_, ?_⟩
  · intro A hA B hB hne
    by_contra hn
    rcases hF A (hK hA) B (hK hB) hn with h | h
    · exact hne (((mem_filter.mp hA).2 : Maximal (· ∈ F) A).eq_of_ge (hK hB) h).symm
    · exact hne (((mem_filter.mp hB).2 : Maximal (· ∈ F) B).eq_of_ge (hK hA) h)
  · ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨A, hK hA, hxA⟩
    · intro hx
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
      obtain ⟨B, hAB, hB⟩ := F.exists_le_maximal hA
      exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hB.1, hB⟩, hAB hxA⟩

/-- Atoms hit at least once, not a sum of the areas of the failures. -/
def failed (F : Finset (Finset α)) (p : Finset α → Prop) : Finset α := by
  classical exact (F.filter p).biUnion id

lemma mem_failed {F : Finset (Finset α)} {p : Finset α → Prop} {x : α} :
    x ∈ failed F p ↔ ∃ S ∈ F, p S ∧ x ∈ S := by classical simp [failed, and_assoc]

/-- Pay for every atom hit by some failure, once. The bill `v` can already be
averaged at a chosen bottom scale. Only the pointwise scalar price at a failing
mean is a hypothesis: disjoint selection, refinement and payment are conclusions. -/
lemma stopped_budget {H : Finset α} {F : Finset (Finset α)} {v : α → ℝ}
    {p : Finset α → Prop} {k : ℝ} (hF : Laminar F) (hin : ∀ S ∈ F, S ⊆ H)
    (hv : ∀ x ∈ H, 0 ≤ v x)
    (price : ∀ S ∈ F, p S → k ≤ deficit (mean H v) (mean S v)) :
    k * (failed F p).card ≤ gap H v := by
  classical
  obtain ⟨K, hK, hdis, hcover⟩ := maximal_cover (F.filter p) (hF.subfamily (filter_subset ..))
  let cost := fun x => deficit (mean H v) (v x)
  have hsub : K.biUnion id ⊆ H := biUnion_subset.mpr fun S hS => hin S (mem_filter.mp (hK hS)).1
  have charge (S) (hS : S ∈ K) : ∑ _x ∈ S, k ≤ ∑ x ∈ S, cost x := by
    obtain ⟨hs, hp⟩ := mem_filter.mp (hK hS)
    rw [sum_const, nsmul_eq_mul]
    calc
      (S.card : ℝ) * k ≤ S.card * deficit (mean H v) (mean S v) := by gcongr; exact price S hs hp
      _ ≤ ∑ x ∈ S, cost x := by
        rw [show ∑ x ∈ S, cost x = _ from sum_deficit S (mean H v) v]
        exact le_add_of_nonneg_right (gap_nonneg fun x hx => hv x (hin S hs hx))
  calc
    k * (failed F p).card = ∑ _x ∈ K.biUnion id, k := by rw [hcover]; simp [failed, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ K.biUnion id, cost x := by simpa only [sum_biUnion hdis, id_eq] using sum_le_sum charge
    _ ≤ ∑ x ∈ H, cost x := sum_le_sum_of_subset_of_nonneg hsub fun x hx _ =>
      deficit_nonneg (mean_nonneg hv) (hv x hx)
    _ = gap H v := sum_deficit_mean H v

variable {board : Finset α}

/-- Nodes inside `H` from a finite interval of levels, fine to coarse. -/
def descendants (P : ℕ → Finpartition board) (j J : ℕ) (H : Finset α) : Finset (Finset α) :=
  ((Icc j J).biUnion fun i => (P i).parts).filter (· ⊆ H)

lemma mem_descendants {P : ℕ → Finpartition board} {j J : ℕ} {S H : Finset α} :
    S ∈ descendants P j J H ↔ (∃ i ∈ Icc j J, S ∈ (P i).parts) ∧ S ⊆ H := by
  simp only [descendants, mem_filter, mem_biUnion]

lemma descendants_laminar {P : ℕ → Finpartition board} (hP : Monotone P)
    (j J : ℕ) (H : Finset α) : Laminar (descendants P j J H) := by
  intro A hA B hB hn
  obtain ⟨⟨i, _, hi⟩, _⟩ := mem_descendants.mp hA
  obtain ⟨⟨l, _, hl⟩, _⟩ := mem_descendants.mp hB
  rcases le_total i l with h | h
  · exact Or.inl (subset_of_meet (hP h) hi hl hn)
  · exact Or.inr (subset_of_meet (hP h) hl hi (fun h' => hn h'.symm))

/-- Lift a scalar failure price to the whole interval of a partition forest.
Means in the hypothesis concern the raw bill. The gap in the conclusion stops at
level `j`, which need not be the finest partition of the atoms. -/
lemma descendant_budget {P : ℕ → Finpartition board} (hP : Monotone P) {j J : ℕ} (hj : j ≤ J)
    {H : Finset α} (hH : H ∈ (P J).parts) {f : α → ℝ} (hf : ∀ x ∈ board, 0 ≤ f x)
    {p : Finset α → Prop} {k : ℝ}
    (cost : ∀ S ∈ descendants P j J H, p S → k ≤ deficit (mean H f) (mean S f)) :
    k * (failed (descendants P j J H) p).card ≤ gap H (levelMean (P j) f) := by
  apply stopped_budget (descendants_laminar hP j J H) (fun _ hs => (mem_descendants.mp hs).2)
    (fun x _ => levelMean_nonneg (P j) hf x)
  intro S hs hp
  obtain ⟨⟨i, hi, hSi⟩, _⟩ := mem_descendants.mp hs
  rw [mean_levelMean (hP hj) hH, mean_levelMean (hP (mem_Icc.mp hi).1) hSi]
  exact cost S hs hp

/-- The safety margins on a candidate top. -/
def Buffered (H : Finset α) (b w : α → ℝ) (d U : ℝ) : Prop := 2*d ≤ mean H b ∧ mean H w ≤ U/2

/-- Common debit per unit failed area for a low-site or high-flag first stop. -/
def rate (d U : ℝ) : ℝ := min (price 1 d) (price (U/2) (U/2))

lemma rate_pos {d U : ℝ} (hd : 0 < d) (hU : 1 ≤ U) : 0 < rate d U := by
  exact lt_min (price_pos zero_le_one hd) (price_pos (by linarith) (by linarith))

/-- The actual failed area: an atom is removed if *any* descendant containing it
fails either test at *any* level from `j` through `J`. -/
def bad (P : ℕ → Finpartition board) (j J : ℕ) (H : Finset α) (b w : α → ℝ) (d U : ℝ) : Finset α :=
  failed (descendants P j J H) (fun S => mean S b < d) ∪
  failed (descendants P j J H) (fun S => U < mean S w)

/-- Pointwise reading of the bad set. Off this set *every* tested mean at the
atom passes; this is stronger than a different exceptional set at each level. -/
lemma mem_bad_iff {P : ℕ → Finpartition board} (hP : Monotone P) {j J : ℕ}
    {H : Finset α} (hH : H ∈ (P J).parts) {x : α} {b w : α → ℝ} {d U : ℝ} :
    x ∈ bad P j J H b w d U ↔ x ∈ H ∧ ∃ i ∈ Icc j J,
      levelMean (P i) b x < d ∨ U < levelMean (P i) w x := by
  have hit (p : Finset α → Prop) : x ∈ failed (descendants P j J H) p ↔
      x ∈ H ∧ ∃ i ∈ Icc j J, p ((P i).part x) := by
    rw [mem_failed]
    constructor
    · rintro ⟨S, hS, hp, hx⟩
      obtain ⟨⟨i, hi, hSi⟩, hSH⟩ := mem_descendants.mp hS
      exact ⟨hSH hx, i, hi, (P i).part_eq_of_mem hSi hx ▸ hp⟩
    · rintro ⟨hx, i, hi, hfail⟩
      have hxB := (P J).le hH hx
      have hSi := (P i).part_mem.mpr hxB
      have hxi := (P i).mem_part hxB
      refine ⟨_, mem_descendants.mpr ⟨⟨i, hi, hSi⟩, ?_⟩, hfail, hxi⟩
      exact subset_of_meet (hP (mem_Icc.mp hi).2) hSi hH (not_disjoint_iff.mpr ⟨x, hxi, hx⟩)
  rw [bad, mem_union, hit, hit]
  unfold levelMean
  constructor
  · rintro (⟨hx, i, hi, hb⟩ | ⟨hx, i, hi, hw⟩)
    · exact ⟨hx, i, hi, Or.inl hb⟩
    · exact ⟨hx, i, hi, Or.inr hw⟩
  · rintro ⟨hx, i, hi, hb | hw⟩
    · exact Or.inl ⟨hx, i, hi, hb⟩
    · exact Or.inr ⟨hx, i, hi, hw⟩

/-- One top, two bills, arbitrarily many tested levels. The right side consists of
just the two endpoint gaps; it does not use the energy at the scale of single atoms. -/
theorem bad_budget {P : ℕ → Finpartition board} (hP : Monotone P) {j J : ℕ} (hj : j ≤ J)
    {H : Finset α} (hH : H ∈ (P J).parts) {b w : α → ℝ} (hb : ∀ x ∈ board, 0 ≤ b x)
    (hb₁ : ∀ x ∈ board, b x ≤ 1) (hw : ∀ x ∈ board, 0 ≤ w x) {d U : ℝ} (hd : 0 < d)
    (hU : 1 ≤ U) (hok : Buffered H b w d U) :
    rate d U * (bad P j J H b w d U).card ≤ gap H (levelMean (P j) b) + gap H (levelMean (P j) w) := by
  let F := descendants P j J H
  have hbH := mean_le_of_le zero_le_one (fun x hx => hb₁ x ((P J).le hH hx))
  have hwH := mean_nonneg (fun x hx => hw x ((P J).le hH hx))
  have low := descendant_budget hP hj hH hb (p := fun S => mean S b < d) (k := rate d U)
    (fun S hs hlow => (min_le_left ..).trans (low_price hd.le hok.1 hbH
      (mean_nonneg fun x hx => hb x ((P J).le hH ((mem_descendants.mp hs).2 hx))) hlow.le))
  have high := descendant_budget hP hj hH hw (p := fun S => U < mean S w) (k := rate d U)
    (fun _ _ hhigh => (min_le_right ..).trans (high_price hU hwH hok.2 hhigh.le))
  unfold bad
  calc
    _ ≤ rate d U * ((failed F (fun S => mean S b < d)).card + (failed F (fun S => U < mean S w)).card) := by
      apply mul_le_mul_of_nonneg_left _ (rate_pos hd hU).le
      exact_mod_cast card_union_le _ _
    _ ≤ _ := by rw [mul_add]; exact add_le_add low high
end

/-! ## Selecting both a level block and a buffered top -/
section
variable {α : Type*} {board : Finset α} {b w : α → ℝ} {d U : ℝ}

/-- Board-scale input, not a hypothesis about the supply of good tops. A site bit
is the special case `b ∈ {0,1}`. If the site mean is at least `δ > 0` and the flag
mean at most `W`, one may use `d = δ/4` and `U = max 1 (2*W/d)`. -/
structure Bounds (board : Finset α) (b w : α → ℝ) (d U : ℝ) : Prop where
  site_nonneg : ∀ x ∈ board, 0 ≤ b x
  site_le_one : ∀ x ∈ board, b x ≤ 1
  flag_nonneg : ∀ x ∈ board, 0 ≤ w x
  density_pos : 0 < d
  one_le_cap : 1 ≤ U
  site_mean : 4*d ≤ mean board b
  flag_mean : mean board w ≤ d*U/2

/-- Fix thresholds from just a lower site density and a finite flag mean. None of
these constants uses the eventual failure tolerance or the depth of the tree. -/
lemma Bounds.of_means {δ W : ℝ} (hδ : 0 < δ) (hb : ∀ x ∈ board, 0 ≤ b x)
    (hb₁ : ∀ x ∈ board, b x ≤ 1) (hw : ∀ x ∈ board, 0 ≤ w x)
    (hs : δ ≤ mean board b) (hf : mean board w ≤ W) :
    Bounds board b w (δ/4) (max 1 (2*W/(δ/4))) := by
  have hd : 0 < δ/4 := by positivity
  refine ⟨hb, hb₁, hw, hd, le_max_left .., by linarith, ?_⟩
  have h := (div_le_iff₀ hd).mp (le_max_right 1 (2*W/(δ/4)))
  linarith

/-- Total area in a family of (normally disjoint) nodes. -/
def area (K : Finset (Finset α)) : ℝ := ∑ H ∈ K, (H.card : ℝ)

variable [DecidableEq α]

/-- For any subfamily at a single level, `area` really counts its covered atoms. -/
lemma area_eq_card_union {Q : Finpartition board} {K : Finset (Finset α)} (hK : K ⊆ Q.parts) :
    area K = (K.biUnion id).card := by
  have hd := Q.disjoint.subset (show (K : Set (Finset α)) ⊆ Q.parts from hK)
  unfold area
  exact_mod_cast (card_biUnion hd).symm

/-- Tops having both safety margins, prior to the test on their descendants. -/
def bufferedTops (Q : Finpartition board) (b w : α → ℝ) (d U : ℝ) : Finset (Finset α) := by
  classical exact Q.parts.filter fun H => Buffered H b w d U

lemma mem_bufferedTops {Q : Finpartition board} {H : Finset α} :
    H ∈ bufferedTops Q b w d U ↔ H ∈ Q.parts ∧ Buffered H b w d U := by classical exact mem_filter

/-- At *each* top level, a fraction at least `d` of the area has both margins.
The flag cost is a first-moment (Markov) estimate, not a bound on cell values. -/
theorem buffered_area (Q : Finpartition board) (h : Bounds board b w d U) :
    d * board.card ≤ area (bufferedTops Q b w d U) := by
  classical
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one h.one_le_cap
  let k : ℝ := 2/U
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have piece (H : Finset α) (hH : H ∈ Q.parts) :
      mean H b ≤ 2*d + mean H w * k + (if Buffered H b w d U then 1 else 0) := by
    have hw := mean_nonneg fun x hx => h.flag_nonneg x (Q.le hH hx)
    have hb := mean_le_of_le zero_le_one fun x hx => h.site_le_one x (Q.le hH hx)
    by_cases hs : 2*d ≤ mean H b
    · by_cases hf : mean H w ≤ U/2
      · rw [ite_eq_left (show Buffered H b w d U from ⟨hs, hf⟩)]
        linarith [mul_nonneg hw hk, h.density_pos]
      · have cost : 1 ≤ mean H w * k := by
          rw [show mean H w * k = (mean H w * 2)/U by dsimp [k]; ring, le_div_iff₀ hU]
          linarith
        rw [ite_eq_right (fun h' : Buffered H b w d U => hf h'.2)]
        linarith [h.density_pos]
    · rw [ite_eq_right (fun h' : Buffered H b w d U => hs h'.1)]
      linarith [mul_nonneg hw hk]
  have htotal (f : α → ℝ) : ∑ H ∈ Q.parts, H.card * mean H f = board.card * mean board f := by
    simp only [card_mul_mean, sum_parts]
  have cards : ∑ H ∈ Q.parts, (H.card : ℝ) = board.card := by exact_mod_cast Q.sum_card_parts
  have hsum : board.card * mean board b ≤
      board.card * (2*d) + board.card * mean board w * k + area (bufferedTops Q b w d U) := calc
    _ = ∑ H ∈ Q.parts, H.card * mean H b := (htotal b).symm
    _ ≤ ∑ H ∈ Q.parts, H.card * (2*d + mean H w * k + (if Buffered H b w d U then 1 else 0)) :=
      sum_le_sum fun H hH => mul_le_mul_of_nonneg_left (piece H hH) (by positivity)
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← mul_assoc, mul_ite, mul_one, mul_zero, ← sum_mul,
        cards, htotal, area, bufferedTops, sum_filter]
  have flag_cost : mean board w * k ≤ d := by
    rw [show mean board w * k = (mean board w * 2)/U by dsimp [k]; ring, div_le_iff₀ hU]
    linarith [h.flag_mean]
  have hf := mul_le_mul_of_nonneg_left flag_cost (Nat.cast_nonneg board.card (α := ℝ))
  have hb := mul_le_mul_of_nonneg_left h.site_mean (Nat.cast_nonneg board.card (α := ℝ))
  linarith only [hsum, hf, hb]

/-- Losing a forbidden family costs at most its area (there is no disjointness
assumption between it and the buffered tops). -/
lemma area_le_sdiff_add (K Z : Finset (Finset α)) : area K ≤ area (K \ Z) + area Z := by
  have heq : area (K \ Z) + area (K ∩ Z) = area K := by
    unfold area
    rw [← sum_union (disjoint_sdiff_inter K Z), sdiff_union_inter]
  have hle : area (K ∩ Z) ≤ area Z := sum_le_sum_of_subset_of_nonneg inter_subset_right
    fun _ _ _ => Nat.cast_nonneg _
  linarith

/-- Total bounded test potential for the two bills together. -/
def bothEnergy (Q : Finpartition board) (b w : α → ℝ) : ℝ := energy Q b + energy Q w

/-- Within a prescribed quiet block, average the within-top budgets over buffered
tops, after discarding an arbitrary family `Z` of small total area. -/
theorem exists_top_of_gap {P : ℕ → Finpartition board} (hP : Monotone P)
    (hs : board.Nonempty) (h : Bounds board b w d U) {j J : ℕ} (hj : j ≤ J)
    {ε : ℝ} (hε : 0 ≤ ε) (Z : Finset (Finset α)) (hZ : area Z ≤ (d/2)*board.card)
    (hgap : bothEnergy (P J) b w - bothEnergy (P j) b w ≤
      (rate d U * ε * (d/2)) * board.card) :
    ∃ H ∈ (P J).parts, H ∉ Z ∧ Buffered H b w d U ∧ (bad P j J H b w d U).card ≤ ε * H.card := by
  let K := bufferedTops (P J) b w d U \ Z
  have hK {H} (hH : H ∈ K) := mem_bufferedTops.mp (mem_sdiff.mp hH).1
  have hKsub : K ⊆ (P J).parts := fun _ hH => (hK hH).1
  have hmass : (d/2)*board.card ≤ area K := by
    have h₁ := area_le_sdiff_add (bufferedTops (P J) b w d U) Z
    have h₂ := buffered_area (P J) h
    dsimp only [K]
    linarith
  have hne : K.Nonempty := by
    have hd := h.density_pos
    have hn : 0 < (board.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hpos : 0 < area K := lt_of_lt_of_le (by positivity) hmass
    rcases K.eq_empty_or_nonempty with h0 | hne
    · simp [h0, area] at hpos
    · exact hne
  let cost := fun H => gap H (levelMean (P j) b) + gap H (levelMean (P j) w)
  have hr := rate_pos h.density_pos h.one_le_cap
  have hsum : ∑ H ∈ K, cost H ≤ ∑ H ∈ K, rate d U * (ε * H.card) := calc
    _ ≤ ∑ H ∈ (P J).parts, cost H :=
      sum_le_sum_of_subset_of_nonneg hKsub fun H _ _ => add_nonneg
        (gap_nonneg fun x _ => levelMean_nonneg (P j) h.site_nonneg x)
        (gap_nonneg fun x _ => levelMean_nonneg (P j) h.flag_nonneg x)
    _ = bothEnergy (P J) b w - bothEnergy (P j) b w := by
      dsimp only [cost, bothEnergy]
      rw [sum_add_distrib, sum_gaps (hP hj), sum_gaps (hP hj)]
      ring
    _ ≤ (rate d U * ε * (d/2)) * board.card := hgap
    _ ≤ (rate d U * ε) * area K := by rw [mul_assoc]; gcongr
    _ = _ := by simp only [area, mul_sum, mul_assoc]
  obtain ⟨H, hH, hc⟩ := exists_le_of_sum_le hne hsum
  obtain ⟨hp, hok⟩ := hK hH
  exact ⟨H, hp, (mem_sdiff.mp hH).2, hok, le_of_mul_le_mul_left
    ((bad_budget hP hj hp h.site_nonneg h.site_le_one h.flag_nonneg h.density_pos h.one_le_cap hok).trans hc) hr⟩

/-- Telescoping over consecutive blocks costs at most `2 * board.card` in total.
No convergence argument nor bound on the largest flag value is used. -/
theorem exists_quiet_block (P : ℕ → Finpartition board) (cut : ℕ → ℕ)
    (hb : ∀ x ∈ board, 0 ≤ b x) (hw : ∀ x ∈ board, 0 ≤ w x) {M : ℕ} {τ : ℝ}
    (hM : 2 ≤ M * τ) : ∃ i < M,
    bothEnergy (P (cut (i+1))) b w - bothEnergy (P (cut i)) b w ≤ τ * board.card := by
  let e := fun i => bothEnergy (P (cut i)) b w
  have h0 : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hM)
  have ht : e M - e 0 ≤ 2 * board.card := by
    dsimp [e, bothEnergy]
    linarith [(energy_bounds (P (cut M)) hb).2, (energy_bounds (P (cut M)) hw).2,
      (energy_bounds (P (cut 0)) hb).1, (energy_bounds (P (cut 0)) hw).1]
  have hsum : ∑ i ∈ range M, (e (i+1) - e i) ≤ ∑ _i ∈ range M, τ * board.card := by
    rw [sum_range_sub, sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_right hM (by positivity))
  obtain ⟨i, hi, he⟩ := exists_le_of_sum_le (show (range M).Nonempty from ⟨0, mem_range.mpr h0⟩) hsum
  exact ⟨i, mem_range.mp hi, he⟩

/-- Joint selection: some block has a single unbanned top with buffered means and
failed fraction at most `ε` over its *entire* interval of descendants. Input concerns
only the board, partitions, endpoints, and area of the forbidden tops. -/
theorem exists_block_top {P : ℕ → Finpartition board} (hP : Monotone P) (hs : board.Nonempty)
    (h : Bounds board b w d U) (cut : ℕ → ℕ) {M : ℕ} (hcut : ∀ i < M, cut i ≤ cut (i+1))
    {ε : ℝ} (hε : 0 ≤ ε) (hM : 2 ≤ M * (rate d U * ε * (d/2)))
    (ban : ℕ → Finset (Finset α)) (hban : ∀ i < M, area (ban (cut (i+1))) ≤ (d/2)*board.card) :
    ∃ i < M, ∃ H ∈ (P (cut (i+1))).parts, H ∉ ban (cut (i+1)) ∧ Buffered H b w d U ∧
      (bad P (cut i) (cut (i+1)) H b w d U).card ≤ ε * H.card := by
  obtain ⟨i, hi, hq⟩ := exists_quiet_block P cut h.site_nonneg h.flag_nonneg hM
  exact ⟨i, hi, exists_top_of_gap hP hs h (hcut i hi) hε _ (hban i hi) hq⟩
end

/-! ## Instantiation on integer dyadic rank boards -/
/-- Group equal keys on an arbitrary finite board, ignoring unused keys. -/
def byKey {α κ : Type*} [DecidableEq α] (board : Finset α) (key : α → κ) : Finpartition board := by
  classical exact Finpartition.ofSetSetoid (Setoid.ker key) board

lemma mem_byKey_part {α κ : Type*} [DecidableEq α] {board : Finset α} {key : α → κ} {x y : α} :
    y ∈ (byKey board key).part x ↔ x ∈ board ∧ y ∈ board ∧ key x = key y := by
  classical exact Finpartition.mem_part_ofSetSetoid_iff_rel board

/-- To prove refinement of key partitions it suffices that the coarser key is
constant on equal finer keys. -/
lemma byKey_le {α κ κ' : Type*} [DecidableEq α] {board : Finset α} {f : α → κ} {g : α → κ'}
    (h : ∀ x ∈ board, ∀ y ∈ board, f x = f y → g x = g y) : byKey board f ≤ byKey board g := by
  intro S hS
  obtain ⟨x, hx⟩ := (byKey board f).nonempty_of_mem_parts hS
  have hx' := (byKey board f).le hS hx
  refine ⟨(byKey board g).part x, (byKey board g).part_mem.mpr hx', ?_⟩
  intro y hy
  have hy' : y ∈ (byKey board f).part x := by rwa [(byKey board f).part_eq_of_mem hS hx]
  obtain ⟨_, hyb, hf⟩ := mem_byKey_part.mp hy'
  exact mem_byKey_part.mpr ⟨hx', hyb, h x hx' y hyb hf⟩

/-- The padded board `[0,2^L) × [0,2^L)` in lower-left-corner coordinates. -/
def squareBoard (L : ℕ) : Finset (ℕ × ℕ) := range (2^L) ×ˢ range (2^L)

/-- Address of the level-`j` square containing a unit cell. -/
def address (j : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (x.1 / 2^j, x.2 / 2^j)

/-- The partition into aligned side-`2^j` squares, intersected with `board`. -/
def dyadic (board : Finset (ℕ × ℕ)) (j : ℕ) : Finpartition board := byKey board (address j)

lemma address_add (j k : ℕ) (x : ℕ × ℕ) : address (j+k) x = address k (address j x) := by
  simp only [address, pow_add, Nat.div_div_eq_div_mul]

lemma dyadic_mono (board : Finset (ℕ × ℕ)) : Monotone (dyadic board) := by
  intro i j hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact byKey_le fun x _ y _ hxy => by rw [address_add, address_add, hxy]

/-- The full side-`2^j` tile with quotient address `a`. -/
def tile (j : ℕ) (a : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  Ico (a.1 * 2^j) (a.1 * 2^j + 2^j) ×ˢ Ico (a.2 * 2^j) (a.2 * 2^j + 2^j)

lemma mem_tile {j : ℕ} {a y : ℕ × ℕ} : y ∈ tile j a ↔ address j y = a := by
  have hs : 0 < 2^j := by positivity
  have coord (t c : ℕ) : (c * 2^j ≤ t ∧ t < c * 2^j + 2^j) ↔ t / 2^j = c := by rw [Nat.div_eq_iff hs]; omega
  simp only [tile, mem_product, mem_Ico, coord, Prod.ext_iff, address]

lemma tile_card (j : ℕ) (a : ℕ × ℕ) : (tile j a).card = (2^j)^2 := by simp [tile, Nat.card_Ico, sq]

lemma mem_squareBoard {L : ℕ} {x : ℕ × ℕ} : x ∈ squareBoard L ↔ address L x = (0,0) := by
  simp_all [squareBoard, mem_product, mem_range, Prod.ext_iff, address]

/-- On the padded board and below its top exponent the parts are *full* squares,
not clipped edge fragments. -/
lemma dyadic_part_eq_tile {j L : ℕ} (hj : j ≤ L) {x : ℕ × ℕ} (hx : x ∈ squareBoard L) :
    (dyadic (squareBoard L) j).part x = tile j (address j x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  ext y
  rw [dyadic, mem_byKey_part, mem_tile]
  refine ⟨fun h => h.2.2.symm, fun hy => ⟨hx, mem_squareBoard.mpr ?_, hy.symm⟩⟩
  rw [address_add, hy, ← address_add]
  exact mem_squareBoard.mp hx

/-! ## From the finite block test to a fixed bottom exponent -/

/-- If one bottom did not work, each bottom would have its own obstructing top
and board-index threshold. Feed exactly these obstructions into the finite test. -/
private lemma fixed_of_blocks {ok : ℕ → ℕ → ℕ → Prop} {M : ℕ}
    (test : ∀ cut : ℕ → ℕ, StrictMono cut → ∀ N, ∃ n ≥ N, ∃ i < M, ok n (cut i) (cut (i+1))) :
    ∃ j, ∀ K, ∃ n ≥ K, ∃ J ≥ max (j+1) K, ok n j J := by
  classical
  by_contra! h
  choose limit hlim using h
  let G := fun j => max (j+1) (limit j)
  let cut := fun i => G^[i] 0
  have next (i) : cut (i+1) = G (cut i) := Function.iterate_succ_apply' ..
  have hc : StrictMono cut := strictMono_nat_of_lt_succ fun i => by
    rw [next]; exact (Nat.lt_succ_self _).trans_le (le_max_left ..)
  obtain ⟨n, hn, i, hi, hok⟩ := test cut hc ((range M).sup fun i => limit (cut i))
  exact hlim (cut i) n ((le_sup (f := fun i => limit (cut i)) (mem_range.mpr hi)).trans hn)
    (cut (i+1)) (next i).ge hok

/-- There is **one** bottom exponent `j` permitting arbitrarily high successful
tops on arbitrarily late boards. `height` can grow as slowly as needed (e.g. to
ensure `2^J = o(board side)`), provided finitely many requested levels fit. -/
theorem exists_fixed_bottom {α : Type*} [DecidableEq α] {board : ℕ → Finset α}
    {P : (n : ℕ) → ℕ → Finpartition (board n)} (hP : ∀ n, Monotone (P n))
    {b w : ℕ → α → ℝ} {d U ε : ℝ} (hs : ∀ n, (board n).Nonempty)
    (bounds : ∀ n, Bounds (board n) (b n) (w n) d U) (hε : 0 < ε)
    (height : ℕ → ℕ) (ban : ℕ → ℕ → Finset (Finset α))
    (room : ∀ T N, ∃ n ≥ N, T ≤ height n ∧ ∀ J ≤ T, area (ban n J) ≤ (d/2)*(board n).card) :
    ∃ j : ℕ, ∀ K : ℕ, ∃ n ≥ K, ∃ J ≥ max (j+1) K, J ≤ height n ∧
      ∃ H ∈ (P n J).parts, H ∉ ban n J ∧ Buffered H (b n) (w n) d U ∧
        (bad (P n) j J H (b n) (w n) d U).card ≤ ε * H.card := by
  let τ := rate d U * ε * (d/2)
  have hd := (bounds 0).density_pos
  have hτ : 0 < τ := by have := rate_pos hd (bounds 0).one_le_cap; dsimp [τ]; positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (2/τ)
  have htest := (div_le_iff₀ hτ).mp hM
  apply fixed_of_blocks (M := M)
  intro cut hc N
  obtain ⟨n, hn, ht, hz⟩ := room (cut M) N
  have room_i (i : ℕ) (hi : i < M) := hc.monotone (Nat.succ_le_of_lt hi)
  obtain ⟨i, hi, good⟩ := exists_block_top (hP n) (hs n) (bounds n) cut
    (fun i _ => hc.monotone (Nat.le_succ i)) hε.le htest (ban n) (fun i hi => hz _ (room_i i hi))
  exact ⟨n, hn, i, hi, (room_i i hi).trans ht, good⟩
end E101.Jensen
