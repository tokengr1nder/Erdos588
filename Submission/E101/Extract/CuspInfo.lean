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
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public noncomputable section

/-!
# Count information on a finite table of rows

Rows, not label pairs, are the equiprobable atoms. Labels need not form a finite type.
The extensive quantities `entropyMass`, `infoMass` include one copy of the log expression
per row. There are no logarithms of empty fibers in these sums. All logs are natural.
-/

namespace E101.CuspInfo
open Finset Real
open scoped Classical
section
variable {ρ α β : Type*}

/-- Rows with a specified reading; for a bit this is a child of the current node. -/
def fiber (s : Finset ρ) (X : ρ → α) (a : α) : Finset ρ := s.filter (X · = a)

@[simp] lemma mem_fiber {s : Finset ρ} {X : ρ → α} {a : α} {r : ρ} :
    r ∈ fiber s X a ↔ r ∈ s ∧ X r = a := mem_filter

lemma fiber_subset (s : Finset ρ) (X : ρ → α) (a : α) : fiber s X a ⊆ s := filter_subset ..

/-- Empirical probability of a label in the uniform row law. Zero on the empty table. -/
def law (s : Finset ρ) (X : ρ → α) (a : α) : ℝ := (fiber s X a).card / (s.card : ℝ)

lemma law_nonneg (s : Finset ρ) (X : ρ → α) (a : α) : 0 ≤ law s X a := by unfold law; positivity

lemma law_le_one (s : Finset ρ) (X : ρ → α) (a : α) : law s X a ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [law]
  · apply (div_le_iff₀ (Nat.cast_pos.mpr hs.card_pos : (0:ℝ) < s.card)).2
    simpa using (Nat.cast_le (α := ℝ)).2 (card_le_card (fiber_subset s X a))

lemma law_pos {s : Finset ρ} {X : ρ → α} {r : ρ} (hr : r ∈ s) : 0 < law s X (X r) :=
  div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨r, mem_fiber.mpr ⟨hr, rfl⟩⟩))
    (Nat.cast_pos.mpr (card_pos.mpr ⟨r, hr⟩))

/-- Average over rows, including repetitions of a label. -/
def rowMean (s : Finset ρ) (f : ρ → ℝ) : ℝ := (∑ r ∈ s, f r) / s.card

lemma sum_law_mul (s : Finset ρ) (X : ρ → α) (A : Finset α) (hA : ∀ r ∈ s, X r ∈ A)
    (f : α → ℝ) : ∑ a ∈ A, law s X a * f a = rowMean s (fun r => f (X r)) := by
  simp only [law, div_mul_eq_mul_div, ← sum_div, rowMean]
  congr 1
  simpa only [fiber, sum_const, nsmul_eq_mul] using sum_fiberwise_of_maps_to' hA f

lemma sum_law {s : Finset ρ} (hs : s.Nonempty) (X : ρ → α) (A : Finset α)
    (hA : ∀ r ∈ s, X r ∈ A) : ∑ a ∈ A, law s X a = 1 := by
  simpa [rowMean, (Nat.cast_ne_zero.mpr hs.card_pos.ne' : (s.card : ℝ) ≠ 0)] using
    sum_law_mul s X A hA (fun _ => 1)

lemma sum_fibers {M : Type*} [AddCommMonoid M] (s : Finset ρ) (X : ρ → α) (A : Finset α)
    (hA : ∀ r ∈ s, X r ∈ A) (f : ρ → M) :
    ∑ a ∈ A, ∑ r ∈ fiber s X a, f r = ∑ r ∈ s, f r := sum_fiberwise_of_maps_to hA f

lemma sum_branches {M : Type*} [AddCommMonoid M] (s : Finset ρ) (T : ρ → Bool) (f : ρ → M) :
    (∑ r ∈ fiber s T false, f r) + (∑ r ∈ fiber s T true, f r) = ∑ r ∈ s, f r := by
  simpa only [Fintype.sum_bool, add_comm] using
    sum_fibers s T univ (fun r _ => mem_univ (T r)) f

lemma card_branches (s : Finset ρ) (T : ρ → Bool) :
    (fiber s T false).card + (fiber s T true).card = s.card := by
  simpa using sum_branches s T (fun _ => (1 : ℕ))

/-- The surprisal of an observed label, in log counts. Only evaluated on `r ∈ s`. -/
def surprise (s : Finset ρ) (X : ρ → α) (r : ρ) : ℝ := log s.card - log (fiber s X (X r)).card

lemma surprise_eq_neg_log_law {s : Finset ρ} (X : ρ → α) {r : ρ} (hr : r ∈ s) :
    surprise s X r = - log (law s X (X r)) := by
  have hf : (fiber s X (X r)).Nonempty := ⟨r, mem_fiber.mpr ⟨hr, rfl⟩⟩
  rw [surprise, law, log_div (Nat.cast_ne_zero.mpr hf.card_pos.ne')
    (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨r, hr⟩).ne')]; ring

def joint (X : ρ → α) (Y : ρ → β) (r : ρ) : α × β := (X r, Y r)

def entropyMass (s : Finset ρ) (X : ρ → α) : ℝ := ∑ r ∈ s, surprise s X r

/-- `#s * I_s(X; Y)` with the natural-log convention. -/
def infoMass (s : Finset ρ) (X : ρ → α) (Y : ρ → β) : ℝ :=
  entropyMass s X + entropyMass s Y - entropyMass s (joint X Y)

def mutualInfo (s : Finset ρ) (X : ρ → α) (Y : ρ → β) : ℝ := infoMass s X Y / s.card

lemma card_mul_mutualInfo (s : Finset ρ) (X : ρ → α) (Y : ρ → β) :
    s.card * mutualInfo s X Y = infoMass s X Y := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [mutualInfo, infoMass, entropyMass]
  · unfold mutualInfo; field_simp [Nat.cast_ne_zero.mpr hs.card_pos.ne']

lemma infoMass_comm (s : Finset ρ) (X : ρ → α) (Y : ρ → β) :
    infoMass s X Y = infoMass s Y X := by
  rw [infoMass, infoMass, add_comm (entropyMass s X)]
  congr 1
  apply sum_congr rfl; intro r _
  have h : fiber s (joint X Y) (joint X Y r) = fiber s (joint Y X) (joint Y X r) := by
    ext i; simp [joint, and_comm]
  simp only [surprise, h]

lemma mutualInfo_comm (s : Finset ρ) (X : ρ → α) (Y : ρ → β) :
    mutualInfo s X Y = mutualInfo s Y X := by rw [mutualInfo, mutualInfo, infoMass_comm]

/-- The bit is a function of this slot **on these rows**; no off-node constraint. -/
def Reads (s : Finset ρ) (X : ρ → α) (T : ρ → Bool) : Prop := ∀ i ∈ s, ∀ j ∈ s, X i = X j → T i = T j

lemma reads_of_function {s : Finset ρ} {X : ρ → α} {T : ρ → Bool} (b : α → Bool)
    (h : ∀ i ∈ s, T i = b (X i)) : Reads s X T := by intro i hi j hj e; rw [h i hi, h j hj, e]

lemma entropyMass_joint_bit (s : Finset ρ) (X : ρ → α) (T : ρ → Bool) :
    entropyMass s (joint X T) = entropyMass s T +
      entropyMass (fiber s T false) X + entropyMass (fiber s T true) X := by
  have side (b : Bool) : (∑ r ∈ fiber s T b, surprise s (joint X T) r) =
      (∑ r ∈ fiber s T b, surprise s T r) + entropyMass (fiber s T b) X := by
    rw [entropyMass, ← sum_add_distrib]
    apply sum_congr rfl; intro r hr
    have hb := (mem_fiber.mp hr).2
    have e : fiber s (joint X T) (joint X T r) = fiber (fiber s T b) X (X r) := by
      ext i; simp [joint, hb, and_assoc, and_comm]
    simp only [surprise, e, hb]; ring
  unfold entropyMass at ⊢
  rw [← sum_branches s T (surprise s (joint X T)), side, side,
    ← sum_branches s T (surprise s T)]
  unfold entropyMass; ring

/-- Parent receiver/bit information is exactly the receiver entropy drop. -/
lemma infoMass_bit (s : Finset ρ) (X : ρ → α) (T : ρ → Bool) :
    infoMass s X T = entropyMass s X - entropyMass (fiber s T false) X -
      entropyMass (fiber s T true) X := by rw [infoMass, entropyMass_joint_bit]; ring

lemma infoMass_of_reads {s : Finset ρ} {X : ρ → α} {T : ρ → Bool} (h : Reads s X T) :
    infoMass s X T = entropyMass s T := by
  have he : entropyMass s (joint X T) = entropyMass s X := by
    apply sum_congr rfl; intro r hr
    have e : fiber s (joint X T) (joint X T r) = fiber s X (X r) := by
      ext i
      simp only [mem_fiber, joint, Prod.mk.injEq]
      exact ⟨fun ⟨hi, hxy⟩ => ⟨hi, hxy.1⟩, fun ⟨hi, hx⟩ => ⟨hi, hx, h i hi r hr hx⟩⟩
    simp only [surprise, e]
  rw [infoMass, he]; ring

/-- `Y` sends: the charge is information about `X`, not information about `Y`. -/
theorem infoMass_cut_right {s : Finset ρ} (X : ρ → α) {Y : ρ → β} {T : ρ → Bool}
    (h : Reads s Y T) : infoMass s X Y = infoMass s X T +
      infoMass (fiber s T false) X Y + infoMass (fiber s T true) X Y := by
  have hj : Reads s (joint X Y) T := fun i hi j hj e => h i hi j hj (congrArg Prod.snd e)
  have hy := infoMass_of_reads h
  have hxy := infoMass_of_reads hj
  rw [infoMass_bit] at hy hxy
  rw [infoMass_bit]; simp only [infoMass]; linarith

theorem infoMass_cut_left {s : Finset ρ} {X : ρ → α} (Y : ρ → β) {T : ρ → Bool}
    (h : Reads s X T) : infoMass s X Y = infoMass s Y T +
      infoMass (fiber s T false) X Y + infoMass (fiber s T true) X Y := by
  simpa only [infoMass_comm _ Y X] using infoMass_cut_right Y h
end

/-! ## The information ledger on an adaptive binary cut tree -/
section
variable {ρ α β : Type*}

inductive Sender | fst | snd

/-- A bit test on rows, with the designated sending slot. Low = `false`. -/
inductive Tree (ρ : Type*)
  | leaf
  | cut (d : Sender) (T : ρ → Bool) (lo hi : Tree ρ)

/-- Mutual information of the *other* slot with this bit in the parent law. -/
def cutInfo (s : Finset ρ) (X : ρ → α) (Y : ρ → β) (d : Sender) (T : ρ → Bool) : ℝ :=
  match d with
  | .fst => mutualInfo s Y T
  | .snd => mutualInfo s X T

def Tree.Readable : Tree ρ → Finset ρ → (ρ → α) → (ρ → β) → Prop
  | .leaf, _, _, _ => True
  | .cut d T lo hi, s, X, Y =>
    (match d with | .fst => Reads s X T | .snd => Reads s Y T) ∧
    lo.Readable (fiber s T false) X Y ∧ hi.Readable (fiber s T true) X Y

def Tree.sumInternal : Tree ρ → Finset ρ → (Finset ρ → Sender → (ρ → Bool) → ℝ) → ℝ
  | .leaf, _, _ => 0
  | .cut d T lo hi, s, f => f s d T + lo.sumInternal (fiber s T false) f +
      hi.sumInternal (fiber s T true) f

def Tree.sumLeaves : Tree ρ → Finset ρ → (Finset ρ → ℝ) → ℝ
  | .leaf, s, f => f s
  | .cut _ T lo hi, s, f => lo.sumLeaves (fiber s T false) f + hi.sumLeaves (fiber s T true) f

/-- `∑_{internal u} (#u / #root) I_u(receiver; T_u)`. -/
def Tree.weightedCost (t : Tree ρ) (s : Finset ρ) (X : ρ → α) (Y : ρ → β) : ℝ :=
  t.sumInternal s (fun u d T => (u.card : ℝ) / s.card * cutInfo u X Y d T)

/-- `∑_{leaf u} (#u / #root) I_u(X; Y)`. -/
def Tree.remainder (t : Tree ρ) (s : Finset ρ) (X : ρ → α) (Y : ρ → β) : ℝ :=
  t.sumLeaves s (fun u => (u.card : ℝ) / s.card * mutualInfo u X Y)

lemma weighted_mutualInfo (s : Finset ρ) (n : ℝ) (X : ρ → α) (Y : ρ → β) :
    (s.card : ℝ) / n * mutualInfo s X Y = infoMass s X Y / n := by rw [← card_mul_mutualInfo]; ring

/-- Conditional chain rule with the actual (possibly zero) branch probabilities. -/
theorem mutualInfo_cut_right {s : Finset ρ} (X : ρ → α) {Y : ρ → β} {T : ρ → Bool}
    (h : Reads s Y T) : mutualInfo s X Y = mutualInfo s X T +
      law s T false * mutualInfo (fiber s T false) X Y +
      law s T true * mutualInfo (fiber s T true) X Y := by
  simp only [law, weighted_mutualInfo]
  rw [mutualInfo, mutualInfo, ← add_div, ← add_div, infoMass_cut_right X h]

private lemma sum_ledger (t : Tree ρ) (s : Finset ρ) (X : ρ → α) (Y : ρ → β)
    (h : t.Readable s X Y) (n : ℝ) :
    t.sumInternal s (fun u d T => (u.card : ℝ) / n * cutInfo u X Y d T) +
    t.sumLeaves s (fun u => (u.card : ℝ) / n * mutualInfo u X Y) = infoMass s X Y / n := by
  induction t generalizing s with
  | leaf => simp only [Tree.sumInternal, Tree.sumLeaves, zero_add, weighted_mutualInfo]
  | cut d T lo hi ih₀ ih₁ =>
    obtain ⟨hs, hl, hr⟩ := h
    specialize ih₀ _ hl
    specialize ih₁ _ hr
    simp only [Tree.sumInternal, Tree.sumLeaves]
    cases d with
    | fst =>
      rw [cutInfo, weighted_mutualInfo, infoMass_cut_left Y hs, add_div, add_div]
      linarith only [ih₀, ih₁]
    | snd =>
      rw [cutInfo, weighted_mutualInfo, infoMass_cut_right X hs, add_div, add_div]
      linarith only [ih₀, ih₁]

/-- Information telescopes on the *unconditioned* uniform root row law. -/
theorem Tree.telescope (t : Tree ρ) (s : Finset ρ) (X : ρ → α) (Y : ρ → β)
    (h : t.Readable s X Y) : t.weightedCost s X Y + t.remainder s X Y = mutualInfo s X Y :=
  sum_ledger t s X Y h s.card
end

/-! ## Finite Gibbs bound and the initial information budget -/
section
variable {ρ α β : Type*}

lemma card_mul_rowMean (s : Finset ρ) (f : ρ → ℝ) : s.card * rowMean s f = ∑ r ∈ s, f r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [rowMean]
  · unfold rowMean; field_simp [Nat.cast_ne_zero.mpr hs.card_pos.ne']

lemma entropyMass_eq_sum_law (s : Finset ρ) (X : ρ → α) (A : Finset α)
    (hA : ∀ r ∈ s, X r ∈ A) : entropyMass s X = s.card * ∑ a ∈ A, negMulLog (law s X a) := by
  simp only [negMulLog, neg_mul, ← mul_neg]
  rw [sum_law_mul s X A hA, card_mul_rowMean]
  exact sum_congr rfl fun _ hr => surprise_eq_neg_log_law X hr

/-- Finite cross-entropy inequality. A comparison law may waste mass on unused labels. -/
lemma entropyMass_le_crossEntropy [DecidableEq α] {s : Finset ρ} (hs : s.Nonempty)
    (X : ρ → α) (q : α → ℝ) (hq : ∀ a ∈ s.image X, 0 < q a) (hqsum : ∑ a ∈ s.image X, q a ≤ 1) :
    entropyMass s X ≤ ∑ r ∈ s, -log (q (X r)) := by
  let A := s.image X
  have hA : ∀ r ∈ s, X r ∈ A := fun _ => mem_image_of_mem X
  have hpoint (a) (ha : a ∈ A) : negMulLog (law s X a) ≤
      law s X a * (-log (q a)) + (q a - law s X a) := by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
    have hp := law_pos (X := X) hr
    have hq' := hq _ (hA _ hr)
    have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hq' hp)) hp.le
    simp only [log_div hq'.ne' hp.ne', sub_mul, div_mul_cancel₀ _ hp.ne', one_mul] at h
    unfold negMulLog; linarith
  have hsum := sum_le_sum hpoint
  rw [sum_add_distrib, sum_sub_distrib, sum_law hs X A hA] at hsum
  have hg : ∑ a ∈ A, negMulLog (law s X a) ≤ ∑ a ∈ A, law s X a * (-log (q a)) := by linarith
  rw [entropyMass_eq_sum_law s X A hA, ← card_mul_rowMean s (fun r => -log (q (X r))),
    ← sum_law_mul s X A hA (fun a => -log (q a))]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

/-- Nonnegativity also on partial tables and tables with repeated joint readings. -/
theorem infoMass_nonneg (s : Finset ρ) (X : ρ → α) (Y : ρ → β) : 0 ≤ infoMass s X Y := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [infoMass, entropyMass]
  let A := s.image X
  let B := s.image Y
  let q := fun z : α × β => law s X z.1 * law s Y z.2
  have hsum : ∑ z ∈ s.image (joint X Y), q z ≤ 1 := calc
    _ ≤ ∑ z ∈ A ×ˢ B, q z := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
        exact mem_product.mpr ⟨mem_image_of_mem X hr, mem_image_of_mem Y hr⟩
      · exact fun z _ _ => mul_nonneg (law_nonneg s X z.1) (law_nonneg s Y z.2)
    _ = (∑ a ∈ A, law s X a) * (∑ b ∈ B, law s Y b) := by rw [sum_product, sum_mul_sum]
    _ = 1 := by rw [sum_law hs X A (fun _ => mem_image_of_mem X),
                    sum_law hs Y B (fun _ => mem_image_of_mem Y), one_mul]
  have hq : ∀ z ∈ s.image (joint X Y), 0 < q z := by
    rintro _ hz; obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
    exact mul_pos (law_pos hr) (law_pos hr)
  apply sub_nonneg.mpr
  calc
    entropyMass s (joint X Y) ≤ _ := entropyMass_le_crossEntropy hs (joint X Y) q hq hsum
    _ = entropyMass s X + entropyMass s Y := by
      rw [entropyMass, entropyMass, ← sum_add_distrib]
      apply sum_congr rfl; intro r hr
      rw [surprise_eq_neg_log_law X hr, surprise_eq_neg_log_law Y hr]
      dsimp only [q, joint]
      rw [log_mul (law_pos hr).ne' (law_pos hr).ne']; ring

theorem mutualInfo_nonneg (s : Finset ρ) (X : ρ → α) (Y : ρ → β) : 0 ≤ mutualInfo s X Y :=
  div_nonneg (infoMass_nonneg s X Y) (by positivity)

lemma entropyMass_le_card_mul_log [DecidableEq α] {s : Finset ρ} (hs : s.Nonempty)
    (X : ρ → α) {n : ℕ} (hn : (s.image X).card ≤ n) : entropyMass s X ≤ s.card * log n := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr ((hs.image X).card_pos.trans_le hn)
  have hsum : ∑ _a ∈ s.image X, (n : ℝ)⁻¹ ≤ 1 := by
    simp only [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    exact (div_le_one hp).mpr (Nat.cast_le.mpr hn)
  simpa [nsmul_eq_mul] using
    entropyMass_le_crossEntropy hs X (fun _ => (n : ℝ)⁻¹) (fun _ _ => inv_pos.mpr hp) hsum

lemma entropyMass_of_injOn {s : Finset ρ} {X : ρ → α} (h : Set.InjOn X s) :
    entropyMass s X = s.card * log s.card := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl; intro r hr
  have hf : fiber s X (X r) = {r} := by
    ext i; simp only [mem_fiber, mem_singleton]
    exact ⟨fun ⟨hi, he⟩ => h hi hr he, by rintro rfl; exact ⟨hr, rfl⟩⟩
  simp [surprise, hf]

/-- A uniform pair-linear table with at most `a,b` labels has joint entropy `log #s`. -/
theorem mutualInfo_le_log_capacity [DecidableEq α] [DecidableEq β] {s : Finset ρ}
    (hs : s.Nonempty) (X : ρ → α) (Y : ρ → β) (hinj : Set.InjOn (joint X Y) s)
    {a b : ℕ} (hx : (s.image X).card ≤ a) (hy : (s.image Y).card ≤ b) :
    mutualInfo s X Y ≤ log ((a : ℝ) * b / s.card) := by
  have ha : (0:ℝ) < a := Nat.cast_pos.mpr ((hs.image X).card_pos.trans_le hx)
  have hb : (0:ℝ) < b := Nat.cast_pos.mpr ((hs.image Y).card_pos.trans_le hy)
  have hm : (0:ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  apply (div_le_iff₀ hm).2
  rw [infoMass, entropyMass_of_injOn hinj, log_div (mul_pos ha hb).ne' hm.ne', log_mul ha.ne' hb.ne']
  linarith only [entropyMass_le_card_mul_log hs X hx, entropyMass_le_card_mul_log hs Y hy]

lemma Tree.sumLeaves_nonneg (t : Tree ρ) (s : Finset ρ) {f : Finset ρ → ℝ} (h : ∀ u, 0 ≤ f u) :
    0 ≤ t.sumLeaves s f := by
  induction t generalizing s with
  | leaf => exact h s
  | cut d T lo hi hl hr => exact add_nonneg (hl _) (hr _)

theorem Tree.weightedCost_le (t : Tree ρ) (s : Finset ρ) (X : ρ → α) (Y : ρ → β)
    (h : t.Readable s X Y) : t.weightedCost s X Y ≤ mutualInfo s X Y := by
  rw [← t.telescope s X Y h, le_add_iff_nonneg_right]
  exact t.sumLeaves_nonneg s fun u => mul_nonneg (by positivity) (mutualInfo_nonneg u X Y)

/-- The common square capacity in the two-bank application. -/
def density (s : Finset ρ) (N : ℕ) : ℝ := s.card / (N : ℝ)^2

theorem Tree.cost_le_log_inv_density [DecidableEq α] [DecidableEq β] (t : Tree ρ)
    {s : Finset ρ} (hs : s.Nonempty) (X : ρ → α) (Y : ρ → β) (h : t.Readable s X Y)
    (hinj : Set.InjOn (joint X Y) s) {N : ℕ} (hx : (s.image X).card ≤ N) (hy : (s.image Y).card ≤ N) :
    t.weightedCost s X Y ≤ log (1 / density s N) := by
  refine (t.weightedCost_le s X Y h).trans ?_
  simpa [density, sq, one_div_div] using mutualInfo_le_log_capacity hs X Y hinj hx hy

/-- Both diagonal cross pairs on one tree, with no independence between the four slots. -/
theorem Tree.diagonal_budget {α' β' : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq α'] [DecidableEq β'] (t : Tree ρ) {s : Finset ρ} (hs : s.Nonempty)
    (X₀ : ρ → α) (Y₀ : ρ → β) (X₁ : ρ → α') (Y₁ : ρ → β')
    (h₀ : t.Readable s X₀ Y₀) (h₁ : t.Readable s X₁ Y₁)
    (i₀ : Set.InjOn (joint X₀ Y₀) s) (i₁ : Set.InjOn (joint X₁ Y₁) s) {N : ℕ}
    (hx₀ : (s.image X₀).card ≤ N) (hy₀ : (s.image Y₀).card ≤ N)
    (hx₁ : (s.image X₁).card ≤ N) (hy₁ : (s.image Y₁).card ≤ N) :
    t.weightedCost s X₀ Y₀ + t.weightedCost s X₁ Y₁ ≤ 2 * log (1 / density s N) := by
  rw [two_mul]; exact add_le_add (t.cost_le_log_inv_density hs X₀ Y₀ h₀ i₀ hx₀ hy₀)
    (t.cost_le_log_inv_density hs X₁ Y₁ h₁ i₁ hx₁ hy₁)
end

/-! ## A bounded receiver statistic costs information -/

variable {ρ α β : Type*}

/-- Strong binary-entropy concavity, including endpoint branch laws. -/
lemma binEntropy_mix {a b p q : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    2*p*q*(a-b)^2 ≤ binEntropy (p*a+q*b) - p*binEntropy a - q*binEntropy b := by
  have hc : ConcaveOn ℝ (Set.Icc 0 1) (fun x : ℝ => binEntropy x + 2*x^2) := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (f' := fun x => log (1-x) - log x + 4*x) (f'' := fun x => -1/(1-x) - x⁻¹ + 4)
    · exact (binEntropy_continuous.add (by fun_prop)).continuousOn
    · intro x hx; rw [interior_Icc] at hx
      have he := (hasDerivAt_binEntropy hx.1.ne' hx.2.ne).add (((hasDerivAt_id x).pow 2).const_mul 2)
      exact (he.congr_deriv (by norm_num; ring)).hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have he := ((((hasDerivAt_id x).const_sub 1).log (sub_pos.mpr hx.2).ne').sub
        (hasDerivAt_log hx.1.ne')).add ((hasDerivAt_id x).const_mul 4)
      exact (he.congr_deriv (by simp)).hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hd := sub_pos.mpr hx.2
      have hx0 : 0 < x := hx.1
      field_simp [hx0, hd]
      nlinarith [sq_nonneg (2*x-1)]
  have h := hc.2 ha hb hp hq hpq
  simp only [smul_eq_mul] at h
  have hv : p*a^2 + q*b^2 - (p*a+q*b)^2 = p*q*(a-b)^2 := by rw [show q = 1-p by linarith]; ring
  linarith only [h, hv]

lemma law_false_add_true {s : Finset ρ} (hs : s.Nonempty) (T : ρ → Bool) :
    law s T false + law s T true = 1 := by
  simpa only [Fintype.sum_bool, add_comm] using sum_law hs T univ (fun _ _ => mem_univ _)

lemma entropyMass_bit (s : Finset ρ) (U : ρ → Bool) :
    entropyMass s U = s.card * binEntropy (law s U true) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [entropyMass]
  rw [entropyMass_eq_sum_law s U univ (fun _ _ => mem_univ _), Fintype.sum_bool,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← eq_sub_of_add_eq (law_false_add_true hs U)]

lemma rowMean_split (s : Finset ρ) (T : ρ → Bool) (f : ρ → ℝ) :
    rowMean s f = law s T false * rowMean (fiber s T false) f +
                  law s T true * rowMean (fiber s T true) f := by
  have w (u : Finset ρ) : (u.card : ℝ) / s.card * rowMean u f = (∑ r ∈ u, f r) / s.card := by
    rw [← card_mul_rowMean]; ring
  rw [law, law, w, w, ← add_div, sum_branches, rowMean]

lemma law_true_eq_mean (s : Finset ρ) (U : ρ → Bool) :
    law s U true = rowMean s (fun r => if U r then 1 else 0) := by
  simpa [Fintype.sum_bool] using
    sum_law_mul s U univ (fun _ _ => mem_univ _) (fun b => if b then 1 else 0)

lemma law_true_split (s : Finset ρ) (T U : ρ → Bool) :
    law s U true = law s T false * law (fiber s T false) U true +
                   law s T true * law (fiber s T true) U true := by
  simpa only [← law_true_eq_mean] using rowMean_split s T (fun r => if U r then 1 else 0)

/-- A two-point receiver: the entropy drop is at least twice the between-side variance. -/
theorem bool_gap_le_mutualInfo (s : Finset ρ) (U T : ρ → Bool) :
    2 * law s T false * law s T true * (law (fiber s T false) U true - law (fiber s T true) U true)^2 ≤
      mutualInfo s U T := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [law, mutualInfo]
  have hm : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have h := binEntropy_mix
    (a := law (fiber s T false) U true) (b := law (fiber s T true) U true)
    ⟨law_nonneg .., law_le_one ..⟩ ⟨law_nonneg .., law_le_one ..⟩
    (law_nonneg s T false) (law_nonneg s T true) (law_false_add_true hs T)
  rw [← law_true_split] at h
  refine h.trans_eq ?_
  rw [mutualInfo, infoMass_bit, entropyMass_bit, entropyMass_bit, entropyMass_bit]
  have w (b : Bool) : law s T b * s.card = (fiber s T b).card := div_mul_cancel₀ _ hm.ne'
  rw [eq_div_iff hm.ne', ← w false, ← w true]; ring

/-- A receiver-readable Boolean test cannot be more informative about `T` than the full receiver. -/
theorem test_le_mutualInfo {s : Finset ρ} {X : ρ → α} {U : ρ → Bool} (T : ρ → Bool)
    (hU : Reads s X U) : mutualInfo s U T ≤ mutualInfo s X T := by
  rw [mutualInfo_comm s X T, mutualInfo_cut_right T hU, mutualInfo_comm s U T]
  linarith only [mul_nonneg (law_nonneg s U false) (mutualInfo_nonneg (fiber s U false) T X),
                 mul_nonneg (law_nonneg s U true) (mutualInfo_nonneg (fiber s U true) T X)]

/-- Signed difference of the two conditional receiver laws, low minus high. -/
def lawDiff (s : Finset ρ) (X : ρ → α) (T : ρ → Bool) (a : α) : ℝ :=
  law (fiber s T false) X a - law (fiber s T true) X a

/-- Total variation of the branch laws; sum over the actual parent support. -/
def branchTV (s : Finset ρ) (X : ρ → α) (T : ρ → Bool) : ℝ := (∑ a ∈ s.image X, |lawDiff s X T a|) / 2

/-- Difference of the two conditional means of a *fixed* score on rows. -/
def branchGap (s : Finset ρ) (T : ρ → Bool) (f : ρ → ℝ) : ℝ :=
  rowMean (fiber s T false) f - rowMean (fiber s T true) f

private lemma mem_parent_image {s : Finset ρ} (X : ρ → α) {T : ρ → Bool} {b : Bool} :
    ∀ r ∈ fiber s T b, X r ∈ s.image X := fun _ hr => mem_image_of_mem X (mem_fiber.mp hr).1

lemma sum_lawDiff {s : Finset ρ} (X : ρ → α) {T : ρ → Bool}
    (hl : (fiber s T false).Nonempty) (hr : (fiber s T true).Nonempty) :
    ∑ a ∈ s.image X, lawDiff s X T a = 0 := by
  simp only [lawDiff, sum_sub_distrib, sum_law hl X _ (mem_parent_image X),
    sum_law hr X _ (mem_parent_image X), sub_self]

lemma branchGap_eq_sum (s : Finset ρ) (X : ρ → α) (T : ρ → Bool) (z : α → ℝ) :
    branchGap s T (fun r => z (X r)) = ∑ a ∈ s.image X, lawDiff s X T a * z a := by
  simp only [branchGap, lawDiff, sub_mul, sum_sub_distrib, sum_law_mul _ X _ (mem_parent_image X)]

/-- Finite Pinsker for a bit on the actual row law. No pair-linearity, rank hypotheses
or lower bound on either branch probability. Both conditional laws must exist. -/
theorem pinsker_cut {s : Finset ρ} (X : ρ → α) {T : ρ → Bool}
    (hl : (fiber s T false).Nonempty) (hr : (fiber s T true).Nonempty) :
    2 * law s T false * law s T true * (branchTV s X T)^2 ≤ mutualInfo s X T := by
  let B := fun a => decide (0 ≤ lawDiff s X T a)
  let U := fun r => B (X r)
  have hU : Reads s X U := reads_of_function B (fun _ _ => rfl)
  have hd : law (fiber s T false) U true - law (fiber s T true) U true = branchTV s X T := calc
    _ = branchGap s T (fun r => if B (X r) then 1 else 0) := by simp only [law_true_eq_mean, branchGap, U]
    _ = ∑ a ∈ s.image X, lawDiff s X T a * (if B a then 1 else 0) :=
      branchGap_eq_sum s X T (fun a => if B a then 1 else 0)
    _ = ∑ a ∈ s.image X, (|lawDiff s X T a| + lawDiff s X T a) / 2 := by grind
    _ = _ := by rw [← sum_div, sum_add_distrib, sum_lawDiff X hl hr, add_zero, branchTV]
  rw [← hd]
  exact (bool_gap_le_mutualInfo s U T).trans (test_le_mutualInfo T hU)

lemma abs_branchGap_le_tv {s : Finset ρ} (X : ρ → α) {T : ρ → Bool} (z : α → ℝ)
    (hz : ∀ r ∈ s, z (X r) ∈ Set.Icc 0 1)
    (hl : (fiber s T false).Nonempty) (hr : (fiber s T true).Nonempty) :
    |branchGap s T (fun r => z (X r))| ≤ branchTV s X T := by
  have hc : ∑ a ∈ s.image X, lawDiff s X T a * (z a-1/2) = ∑ a ∈ s.image X, lawDiff s X T a * z a := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_lawDiff X hl hr, zero_mul, sub_zero]
  rw [branchGap_eq_sum, ← hc, branchTV, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro a ha
  obtain ⟨r, hm, rfl⟩ := mem_image.mp ha
  rw [abs_mul, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  obtain ⟨h₀, h₁⟩ := hz r hm
  rw [abs_le]; constructor <;> linarith

/-- One receiver slot with any normalized rank (or other `[0,1]` score). -/
theorem ranked_gap_cost {s : Finset ρ} (X : ρ → α) {T : ρ → Bool} (z : α → ℝ)
    (hz : ∀ r ∈ s, z (X r) ∈ Set.Icc 0 1)
    (hl : (fiber s T false).Nonempty) (hr : (fiber s T true).Nonempty) :
    2 * law s T false * law s T true * (branchGap s T (fun r => z (X r)))^2 ≤ mutualInfo s X T := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) (law_nonneg ..))
    (law_nonneg ..))) (pinsker_cut X hl hr)
  exact sq_le_sq.mpr ((abs_branchGap_le_tv X z hz hl hr).trans (le_abs_self _))

/-- The receiver in the ordered-cut application has two slots. The score on a row
is rank₁/S minus rank₀/S, not necessarily a function of either receiver slot alone. -/
theorem ranked_pair_cost {s : Finset ρ} {T : ρ → Bool} (X₀ : ρ → α) (X₁ : ρ → β)
    (z₀ : α → ℝ) (z₁ : β → ℝ) (h₀ : ∀ r ∈ s, z₀ (X₀ r) ∈ Set.Icc 0 1)
    (h₁ : ∀ r ∈ s, z₁ (X₁ r) ∈ Set.Icc 0 1)
    (hl : (fiber s T false).Nonempty) (hr : (fiber s T true).Nonempty) :
    law s T false * law s T true * (branchGap s T (fun r => z₁ (X₁ r) - z₀ (X₀ r)))^2 ≤
      mutualInfo s X₀ T + mutualInfo s X₁ T := by
  let g₀ := branchGap s T (fun r => z₀ (X₀ r))
  let g₁ := branchGap s T (fun r => z₁ (X₁ r))
  have he : branchGap s T (fun r => z₁ (X₁ r) - z₀ (X₀ r)) = g₁ - g₀ := by
    simp only [branchGap, g₀, g₁, rowMean, sum_sub_distrib, sub_div]; ring
  have hsq : (g₁-g₀)^2 ≤ 2*g₀^2 + 2*g₁^2 := by nlinarith only [sq_nonneg (g₁+g₀)]
  rw [he]
  calc
    _ ≤ law s T false * law s T true * (2*g₀^2 + 2*g₁^2) :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg (law_nonneg ..) (law_nonneg ..))
    _ = 2 * law s T false * law s T true * g₀^2 + 2 * law s T false * law s T true * g₁^2 := by ring
    _ ≤ _ := add_le_add (ranked_gap_cost X₀ z₀ h₀ hl hr) (ranked_gap_cost X₁ z₁ h₁ hl hr)

/-- Equation (5) from the **mean-gap hypothesis** of (4); the order/counting
argument supplying that hypothesis is separate. The cost is linear in the rarer side. -/
theorem minority_charge {s : Finset ρ} {T : ρ → Bool} (X₀ : ρ → α) (X₁ : ρ → β)
    (z₀ : α → ℝ) (z₁ : β → ℝ) (h₀ : ∀ r ∈ s, z₀ (X₀ r) ∈ Set.Icc 0 1)
    (h₁ : ∀ r ∈ s, z₁ (X₁ r) ∈ Set.Icc 0 1)
    (hl : (fiber s T false).Nonempty) (hr : (fiber s T true).Nonempty) {a : ℝ}
    (hgap : a^2 / 16 ≤ branchGap s T (fun r => z₁ (X₁ r) - z₀ (X₀ r))) :
    a^4 * min (law s T false) (law s T true) / 512 ≤ mutualInfo s X₀ T + mutualInfo s X₁ T := by
  refine le_trans ?_ (ranked_pair_cost X₀ X₁ z₀ z₁ h₀ h₁ hl hr)
  let p := law s T false
  let q := law s T true
  have hp : 0 ≤ p := law_nonneg ..
  have hq : 0 ≤ q := law_nonneg ..
  have hpq : p+q=1 := law_false_add_true (hl.mono (fiber_subset s T false)) T
  have hm : min p q ≤ 2*p*q := by
    rcases le_total p q with h | h
    · rw [min_eq_left h]; nlinarith only [mul_nonneg hp (show 0 ≤ 2*q-1 by linarith)]
    · rw [min_eq_right h]; nlinarith only [mul_nonneg hq (show 0 ≤ 2*p-1 by linarith)]
  have hs := (sq_le_sq₀ (show 0 ≤ a^2/16 by positivity) ((by positivity : 0 ≤ a^2/16).trans hgap)).2 hgap
  calc
    _ ≤ a^4 * (2*p*q) / 512 := by gcongr
    _ = p*q*(a^2/16)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg hp hq)
end E101.CuspInfo
