/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Sweep.Core

@[expose] public noncomputable section

/-! # Cropping a tape by rank bands and boundary-hit epochs

For a fixed band, the epoch of a step is the mass of earlier boundary hits
of that band, divided by `k`. Thus the hit closing an epoch is still charged
to that epoch. A crop consists of the marks in the band at its starting time
together with the entire blocks of that epoch's hits. All steps contribute to
motion, but only the specified rich steps contribute to the density estimate.
-/

namespace E101.Sweep

open Finset
open scoped Classical

private theorem bad_phases_le (k l d : ℕ) (hd : d < k) :
    ((range k).filter (fun s => (l+s)/k ≠ (l+d+s)/k)).card ≤ d := by
  have h0 : 0 < k := by omega
  calc
    _ ≤ (Ico (k-d) k).card := by
      apply card_le_card_of_injOn (fun s => (l+s)%k)
      · intro s hs
        obtain ⟨_,hne⟩ := mem_filter.mp hs
        refine mem_Ico.mpr ⟨?_, Nat.mod_lt _ h0⟩
        have heq : l+d+s = (l+s)+d := by omega
        rw [heq, Nat.add_div (a := l+s) (b := d) h0, Nat.div_eq_of_lt hd, Nat.mod_eq_of_lt hd] at hne
        change k-d ≤ (l+s)%k
        split at hne <;> omega
      · intro s hs u hu he
        exact (Nat.ModEq.add_left_cancel' l he).eq_of_lt_of_lt
          (mem_range.mp (mem_filter.mp hs).1) (mem_range.mp (mem_filter.mp hu).1)
    _ = d := by rw [Nat.card_Ico]; omega

theorem phase_exists {X : Type*} [Fintype X] (D : Tape X) (k : ℕ) (hk : ambientCap ≤ k) :
    ∃ s < k, k * D.mass (D.boundarySteps k s) ≤ (Fintype.card X)^2 := by
  have hk4 := ambientCap_four.trans hk
  have hsum : ∑ s ∈ range k, D.mass (D.boundarySteps k s) ≤ (Fintype.card X)^2 := calc
    _ = ∑ t ∈ range D.len, ((range k).filter fun s =>
        (D.left t+s)/k ≠ (D.left t+((D.block t).card - 1)+s)/k).card * (D.block t).card := by
          simp only [Tape.mass, Tape.boundarySteps, card_filter, sum_filter, sum_mul,
            ite_mul, one_mul, zero_mul]
          rw [sum_comm]
    _ ≤ ∑ t ∈ range D.len, (D.block t).offDiag.card := by
      refine sum_le_sum fun t ht => ?_
      have hm := (D.block_le t (mem_range.mp ht)).trans hk
      have hd : (D.block t).card - 1 < k := by omega
      exact (Nat.mul_le_mul_right (D.block t).card (bad_phases_le k (D.left t) _ hd)).trans_eq
        (by rw [Nat.mul_comm, Nat.mul_sub_one, offDiag_card])
    _ ≤ _ := D.pairs_le
  by_contra! h
  have hn : (range k).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  have hlt := sum_lt_sum_of_nonempty hn (f := fun _ => (Fintype.card X)^2)
    (g := fun s => k * D.mass (D.boundarySteps k s)) fun s hs => h s (mem_range.mp hs)
  simp only [sum_const, card_range, smul_eq_mul, ← mul_sum] at hlt
  exact hlt.not_ge (Nat.mul_le_mul_left k hsum)

variable {X : Type*} [Fintype X]

/-- For an injective numbering, one quotient fiber has at most `k` elements:
within the fiber the remainder recovers the number. -/
private theorem card_div_fiber {α : Type*} (A : Finset α) (f : α → ℕ)
    (hf : Set.InjOn f A) {k : ℕ} (hk : 0 < k) (q : ℕ) :
    (A.filter (fun x => f x / k = q)).card ≤ k := by
  refine le_trans ?_ (card_range k).le
  apply card_le_card_of_injOn (fun x => f x % k)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ hk)
  · intro x hx y hy hmod
    obtain ⟨hxA, hxq⟩ := mem_filter.mp hx
    obtain ⟨hyA, hyq⟩ := mem_filter.mp hy
    exact hf hxA hyA (Nat.ext_div_mod (hxq.trans hyq.symm) hmod)

private abbrev lowBand (D : Tape X) (k s t : ℕ) := (D.left t + s) / k
private abbrev highBand (D : Tape X) (k s t : ℕ) := (D.left t + ((D.block t).card - 1) + s) / k
private abbrev markBand (D : Tape X) (k s t : ℕ) (x : X) := (D.rank t x + s) / k

private def marks (D : Tape X) (k s b t : ℕ) : Finset X := univ.filter fun x => markBand D k s t x = b

private def hits (D : Tape X) (k s b : ℕ) : Finset ℕ :=
  (D.boundarySteps k s).filter fun t => lowBand D k s t = b ∨ highBand D k s t = b

private theorem mem_hits {D : Tape X} {k s b t : ℕ} : t ∈ hits D k s b ↔
    t < D.len ∧ lowBand D k s t ≠ highBand D k s t ∧
      (lowBand D k s t = b ∨ highBand D k s t = b) := by
  simp [hits, Tape.boundarySteps, lowBand, highBand, and_assoc]

/-- Any event window of length at most k meets only its endpoint bands. -/
private theorem window_bands {k s l r m : ℕ} (hk : ambientCap ≤ k)
    (hm : m ≤ ambientCap) (hr : l ≤ r ∧ r < l + m) :
    (r+s)/k = (l+s)/k ∨ (r+s)/k = (l+(m-1)+s)/k := by
  have h₁ : (l+s)/k ≤ (r+s)/k := Nat.div_le_div_right (by omega)
  have h₂ : (r+s)/k ≤ (l+(m-1)+s)/k := Nat.div_le_div_right (by omega)
  have h₃ : (l+(m-1)+s)/k ≤ (l+s)/k + 1 := calc
    _ ≤ (l+s+k)/k := Nat.div_le_div_right (by omega)
    _ = _ := Nat.add_div_right _ (by omega)
  omega

/-- A label seen in band `b` after a step either was there before or belongs
to the block of a hit of `b`. -/
private theorem prev_or_hit {D : Tape X} {k s b t : ℕ} {x : X} (hk : ambientCap ≤ k)
    (ht : t < D.len) (hnew : markBand D k s (t+1) x = b) :
    markBand D k s t x = b ∨ t ∈ hits D k s b ∧ x ∈ D.block t := by
  by_cases hx : x ∈ D.block t
  · have pre : markBand D k s t x = lowBand D k s t ∨
        markBand D k s t x = highBand D k s t := window_bands hk (D.block_le t ht) (D.before t ht x hx)
    have post : markBand D k s (t+1) x = lowBand D k s t ∨
        markBand D k s (t+1) x = highBand D k s t := window_bands hk (D.block_le t ht) (D.after t ht x hx)
    by_cases safe : lowBand D k s t = highBand D k s t
    · rw [← safe, or_self] at pre post
      exact Or.inl (pre.trans (post.symm.trans hnew))
    · refine Or.inr ⟨mem_hits.mpr ⟨ht, safe, ?_⟩, hx⟩
      exact post.elim (fun h => Or.inl (h.symm.trans hnew)) (fun h => Or.inr (h.symm.trans hnew))
  · exact Or.inl (by simpa only [markBand, D.still t ht x hx] using hnew)

private def past (D : Tape X) (H : Finset ℕ) (t : ℕ) := D.mass (H.filter (· < t))
private abbrev epoch (D : Tape X) (H : Finset ℕ) (k t : ℕ) := past D H t / k

private theorem epoch_mono (D : Tape X) (H : Finset ℕ) (k : ℕ) : Monotone (epoch D H k) := by
  intro i j hij
  apply Nat.div_le_div_right
  exact sum_le_sum_of_subset (monotone_filter_right H fun _ _ h => lt_of_lt_of_le h hij)

private def epochHits (D : Tape X) (H : Finset ℕ) (k e : ℕ) := H.filter fun t => epoch D H k t = e

/-- The last hit can overshoot an epoch's mass budget by at most one block. -/
private theorem epoch_mass_le (D : Tape X) (H : Finset ℕ) (hH : H ⊆ range D.len)
    {k : ℕ} (hk : ambientCap ≤ k) (e : ℕ) : D.mass (epochHits D H k e) ≤ 2*k := by
  let G := epochHits D H k e
  change D.mass G ≤ 2*k
  by_cases hG : G.Nonempty
  · let a := G.min' hG
    let b := G.max' hG
    have ha : a ∈ G := G.min'_mem hG
    have hb : b ∈ G := G.max'_mem hG
    have hlo : e*k ≤ past D H a := by
      have h : past D H a / k = e := (mem_filter.mp ha).2
      rw [← h]
      exact Nat.div_mul_le_self ..
    have hhi : past D H b < (e+1)*k := by
      have h : past D H b / k = e := (mem_filter.mp hb).2
      apply (Nat.div_lt_iff_lt_mul (lt_of_lt_of_le (by decide : 0 < 4)
        (ambientCap_four.trans hk))).mp
      exact h.trans_lt (Nat.lt_succ_self _)
    have hcap := (D.block_le b (mem_range.mp (hH (mem_filter.mp hb).1))).trans hk
    let L := H.filter (· < a)
    let R := H.filter (· < b)
    have hd : Disjoint L G := by
      apply disjoint_left.mpr
      intro t ht hg
      exact (G.min'_le t hg).not_gt (mem_filter.mp ht).2
    have sub : L ∪ G ⊆ insert b R := by
      intro t ht
      rcases mem_union.mp ht with h | h
      · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp h).1,
          lt_of_lt_of_le (mem_filter.mp h).2 (G.le_max' a ha)⟩)
      · rcases (G.le_max' t h).eq_or_lt with h' | h'
        · exact mem_insert.mpr (Or.inl h')
        · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp h).1, h'⟩)
    have hsum : past D H a + D.mass G ≤ (D.block b).card + past D H b := by
      change D.mass L + D.mass G ≤ (D.block b).card + D.mass R
      have hn : b ∉ R := by simp [R]
      unfold Tape.mass
      rw [← sum_union hd]
      have bound : (∑ x ∈ L ∪ G, (D.block x).card) ≤ ∑ x ∈ insert b R, (D.block x).card :=
        sum_le_sum_of_subset sub
      rwa [sum_insert hn] at bound
    rw [Nat.add_mul, Nat.one_mul] at hhi
    omega
  · simp [not_nonempty_iff_eq_empty.mp hG, Tape.mass]

private def crop (D : Tape X) (k s b e a : ℕ) : Finset X :=
  marks D k s b a ∪ (epochHits D (hits D k s b) k e).biUnion D.block

private theorem crop_card_le (D : Tape X) {k : ℕ} (s b e a : ℕ) (hk : ambientCap ≤ k)
    (ha : a ≤ D.len) : (crop D k s b e a).card ≤ 5*k := by
  have hk4 := ambientCap_four.trans hk
  have hmarks : (marks D k s b a).card ≤ k :=
    card_div_fiber univ (fun x => D.rank a x + s)
      (fun _ _ _ _ he => D.inj a ha (Nat.add_right_cancel he)) (by omega) b
  let H := hits D k s b
  have hcount := epoch_mass_le D H (fun _ hj => mem_range.mpr (mem_hits.mp hj).1) hk e
  have hblocks : ((epochHits D H k e).biUnion D.block).card ≤ 2*k :=
    (card_biUnion_le (s := epochHits D H k e) (t := D.block)).trans hcount
  exact (card_union_le _ _).trans ((Nat.add_le_add hmarks hblocks).trans (by omega))

/-- Band marks remain supported from `a` through `t` if both times have the
same hit quotient. All intermediate times have that quotient by monotonicity. -/
private theorem marks_subset_crop (D : Tape X) {k s b e a t : ℕ} (hk : ambientCap ≤ k)
    (hat : a ≤ t) (ht : t ≤ D.len) (hae : epoch D (hits D k s b) k a = e)
    (hte : epoch D (hits D k s b) k t = e) : marks D k s b t ⊆ crop D k s b e a := by
  induction t, hat using Nat.le_induction with
  | base => exact subset_union_left
  | succ u hau ih =>
    have hu : u < D.len := by omega
    have hue : epoch D (hits D k s b) k u = e := le_antisymm
      ((epoch_mono D _ k (Nat.le_succ u)).trans hte.le) (hae.ge.trans (epoch_mono D _ k hau))
    intro x hx
    rcases prev_or_hit hk hu (mem_filter.mp hx).2 with hprev | ⟨hhit, hblock⟩
    · exact ih hu.le hue (mem_filter.mpr ⟨mem_univ _, hprev⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨hhit, hue⟩, hblock⟩)

/-- Start the crop at the first of the steps to be covered. At a safe step
assigned to `b`, its old marks are in `b`; at an unsafe step its entire block
is included as a hit, even for a mark on the far side of the boundary. -/
private theorem epoch_cover (D : Tape X) {k s b e : ℕ} (hk : ambientCap ≤ k) (G : Finset ℕ)
    (hne : G.Nonempty) (hG : ∀ t ∈ G, t < D.len ∧ lowBand D k s t = b ∧
      epoch D (hits D k s b) k t = e) :
    ∃ U : Finset X, U.card ≤ 5*k ∧ ∀ t ∈ G, D.block t ⊆ U := by
  let a := G.min' hne
  obtain ⟨ha, _, hae⟩ := hG a (G.min'_mem hne)
  refine ⟨crop D k s b e a, crop_card_le D s b e a hk ha.le, ?_⟩
  intro t ht
  obtain ⟨hlen, hlow, he⟩ := hG t ht
  by_cases safe : lowBand D k s t = highBand D k s t
  · have hm := marks_subset_crop D hk (G.min'_le t ht) hlen.le hae he
    intro x hx
    apply hm
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact (window_bands (s := s) hk (D.block_le t hlen) (D.before t hlen x hx)).elim
      (fun h => h.trans hlow) (fun h => h.trans (safe.symm.trans hlow))
  · have hh : t ∈ hits D k s b := mem_hits.mpr ⟨hlen, safe, Or.inl hlow⟩
    exact fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨hh, he⟩, hx⟩)

private def bandEvents (D : Tape X) (A : Finset ℕ) (k s b : ℕ) := A.filter fun t => lowBand D k s t = b

private theorem band_count (D : Tape X) (A : Finset ℕ) (hA : A ⊆ D.rich) {k s F : ℕ} (hk : ambientCap ≤ k)
    (hlocal : ∀ U : Finset X, U.card ≤ 5*k → (A.filter (fun i => D.block i ⊆ U)).card ≤ F)
    (b : ℕ) : (bandEvents D A k s b).card ≤ (D.mass (hits D k s b) / k + 1) * F := by
  let H := hits D k s b
  let I := range (D.mass H / k + 1)
  suffices (bandEvents D A k s b).card ≤ F * I.card by
    simpa only [I, H, card_range, Nat.mul_comm F] using this
  refine card_le_mul_card_image_of_maps_to (f := epoch D H k) ?_ F ?_
  · intro t _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show past D H t ≤ D.mass H by unfold past Tape.mass; exact sum_le_sum_of_subset (filter_subset ..))))
  · intro e _
    let G := (bandEvents D A k s b).filter fun t => epoch D H k t = e
    change G.card ≤ F
    by_cases hG : G.Nonempty
    · have props {t : ℕ} (ht : t ∈ G) : t ∈ A ∧ lowBand D k s t = b ∧ epoch D H k t = e := by
        obtain ⟨htb, he⟩ := mem_filter.mp ht
        obtain ⟨hr, hb⟩ := mem_filter.mp htb
        exact ⟨hr, hb, he⟩
      obtain ⟨U, hsize, hblock⟩ := epoch_cover D hk G hG (fun _ ht =>
        ⟨mem_range.mp (mem_filter.mp (hA (props ht).1)).1, (props ht).2⟩)
      refine (card_le_card (t := A.filter (fun j => D.block j ⊆ U)) ?_).trans (hlocal U hsize)
      exact fun t ht => mem_filter.mpr ⟨(props ht).1, hblock t ht⟩
    · simp [not_nonempty_iff_eq_empty.mp hG]

/-- Each boundary step contributes at most once through each endpoint band.
No assumption on the left ranks of empty blocks is required. -/
private theorem sum_hits (D : Tape X) (k s : ℕ) (B : Finset ℕ) :
    ∑ b ∈ B, D.mass (hits D k s b) ≤ 2*D.mass (D.boundarySteps k s) := by
  unfold hits Tape.mass
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  apply Nat.mul_le_mul_right
  have sub : (B.filter fun b => lowBand D k s t = b ∨ highBand D k s t = b) ⊆
      {lowBand D k s t, highBand D k s t} := by grind
  exact (card_le_card sub).trans ((card_insert_le ..).trans (by simp))

/-- Count only `A` in the band/epoch fibers. The boundary-hit budget is still
that of the entire tape, including all unselected steps. -/
private theorem crop_count (D : Tape X) (A : Finset ℕ) (hA : A ⊆ D.rich)
    (k s : ℕ) (hk : ambientCap ≤ k) (hkn : k ≤ Fintype.card X)
    (hs : s < k) (hphase : k*D.mass (D.boundarySteps k s) ≤ (Fintype.card X)^2) (F : ℕ)
    (hlocal : ∀ U : Finset X, U.card ≤ 5*k → (A.filter (fun i => D.block i ⊆ U)).card ≤ F) :
    k^2 * A.card ≤ 9 * (Fintype.card X)^2 * F := by
  let n := Fintype.card X
  let B := range ((n+s)/k + 1)
  let N (b : ℕ) := D.mass (hits D k s b) / k + 1
  let E := ∑ b ∈ B, N b
  have maps : Set.MapsTo (lowBand D k s) A B := by
    intro t ht
    obtain ⟨ht', hfour⟩ := mem_filter.mp (hA ht)
    have hlen := mem_range.mp ht'
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (D.block t).card by omega)
    have hl := (D.before t hlen x hx).1.trans (D.rank_lt t hlen.le x).le
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.add_le_add_right hl s)))
  have hrich : A.card ≤ E * F := calc
    _ = ∑ b ∈ B, (bandEvents D A k s b).card := card_eq_sum_card_fiberwise maps
    _ ≤ ∑ b ∈ B, N b * F := sum_le_sum fun b _ => band_count D A hA hk hlocal b
    _ = E * F := (sum_mul ..).symm
  have hbase : B.card*k ≤ 3*n := by
    simp only [B, card_range, Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self (n+s) k
    omega
  have hE : k*E ≤ 2*D.mass (D.boundarySteps k s) + B.card*k := calc
    _ = ∑ b ∈ B, k * N b := mul_sum ..
    _ ≤ ∑ b ∈ B, (D.mass (hits D k s b) + k) := by
      apply sum_le_sum
      intro b _
      simp only [N, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ k) k
    _ = (∑ b ∈ B, D.mass (hits D k s b)) + B.card*k := by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right (sum_hits D k s B) _
  have hscaled : k^2 * E ≤ 9*n^2 := calc
    _ = k * (k*E) := by ring
    _ ≤ k * (2*D.mass (D.boundarySteps k s) + B.card*k) := Nat.mul_le_mul_left k hE
    _ = 2*(k*D.mass (D.boundarySteps k s)) + (B.card*k)*k := by ring
    _ ≤ 2*n^2 + (3*n)*n := Nat.add_le_add
      (Nat.mul_le_mul_left 2 hphase)
      (Nat.mul_le_mul hbase hkn)
    _ = 5*n^2 := by ring
    _ ≤ 9*n^2 := Nat.mul_le_mul_right _ (by decide)
  calc
    k^2 * A.card ≤ k^2 * (E*F) := Nat.mul_le_mul_left _ hrich
    _ = (k^2 * E)*F := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right F hscaled

/-- Some set of at most `5*k` marks carries a dense share of the *selected*
rich steps, with each carried block included in full. -/
theorem exists_crop (D : Tape X) (A : Finset ℕ) (hA : A ⊆ D.rich) {k : ℕ}
    (hk : ambientCap ≤ k) (hkn : k ≤ Fintype.card X) :
    ∃ U : Finset X, U.card ≤ 5*k ∧
      k^2 * A.card ≤ 9 * (Fintype.card X)^2 * (A.filter (fun i => D.block i ⊆ U)).card := by
  let candidates := (univ : Finset (Finset X)).filter fun U => U.card ≤ 5*k
  have nonempty : candidates.Nonempty := ⟨∅, by simp [candidates]⟩
  obtain ⟨U, hU, best⟩ := candidates.exists_max_image
    (fun U => (A.filter (fun i => D.block i ⊆ U)).card) nonempty
  obtain ⟨s, hs, hphase⟩ := phase_exists D k hk
  exact ⟨U, (mem_filter.mp hU).2, crop_count D A hA k s hk hkn hs hphase _
    (fun V hV => best V (mem_filter.mpr ⟨mem_univ _, hV⟩))⟩

end E101.Sweep
