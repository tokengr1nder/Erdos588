/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Geometry.Basic
public import Submission.E101.Sweep.Motion
public import Submission.E101.Sweep.Epoch

@[expose] public noncomputable section

/-!
# Dense crops of selected fourfolds

The sweep enumerates *all* the distinct intersections of the wires. A row
of a `FourDiagram` names one of these intersections, and its block contains
all four named slots. Rows need not exhaust the fourfolds.

`exists_dense_crop_of_rows` counts only a specified row finset, even when
other fourfolds are present. Its witness-membership conclusion is precisely
the argument of `FourDiagram.crop`, so the selected positions and the four
ordered slots survive in the original chart.
-/

namespace E101.FourDiagram
open Finset Sweep
open scoped Classical

variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

/-- Two distinct slots determine the actual sweep vertex of a named row. -/
theorem pos_mem_vertices (r : R) : D.pos r ∈ vertices D.vel D.off := by
  rw [← D.vertex_pos r (by decide : (0 : Fin 4) ≠ 1)]
  exact vertex_mem _ _ ((D.slot r).injective.ne (by decide))

/-- The four named slots persist even at a vertex with further incident wires. -/
theorem slots_subset_hit (r : R) : univ.map (D.slot r) ⊆ hit D.vel D.off (D.pos r) := by
  intro w hw
  obtain ⟨j, _, rfl⟩ := mem_map.mp hw
  exact mem_filter.mpr ⟨mem_univ _, D.on_wire r j⟩

/-- Crop an arbitrary finset `A` of named rows. The row count on the left
is `A.card`, and only rows from that same `A` count on the right. -/
theorem exists_dense_crop_of_rows (A : Finset R) {k : ℕ} (hk : ambientCap ≤ k) (hkn : k ≤ Fintype.card W) :
    ∃ (b : Finset W) (s : Finset R), s ⊆ A ∧ (∀ r ∈ s, ∀ j, D.slot r j ∈ b) ∧
      b.card ≤ 5*k ∧ k^2 * A.card ≤ 9 * (Fintype.card W)^2 * s.card := by
  obtain ⟨T, e, hblock⟩ := real_sweep D.vel D.off D.vel_inj (fun v _ => D.cap v.1 v.2)
  let site (r : R) : ↥(vertices D.vel D.off) := ⟨D.pos r, D.pos_mem_vertices r⟩
  let time (r : R) := e.symm (site r)
  let step : R ↪ ℕ := ⟨fun r => (time r).val, by
    intro p q ht
    have h : time p = time q := Fin.ext ht
    exact D.pos_inj (congrArg Subtype.val (e.symm.injective h))⟩
  have block (r : R) : univ.map (D.slot r) ⊆ T.block (step r) := by
    have h : (e (time r)).val = D.pos r := congrArg Subtype.val (e.apply_symm_apply (site r))
    rw [show T.block (step r) = hit D.vel D.off (D.pos r) from
      (hblock (time r)).trans (by rw [h])]
    exact D.slots_subset_hit r
  have rich : A.map step ⊆ T.rich := by
    intro t ht
    obtain ⟨r, _, rfl⟩ := mem_map.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr (time r).isLt, by simpa using card_le_card (block r)⟩
  obtain ⟨b, hb, hcount⟩ := Sweep.exists_crop T (A.map step) rich hk hkn
  refine ⟨b, A.filter (fun r => T.block (step r) ⊆ b), filter_subset .., ?_, hb, ?_⟩
  · intro r hr j
    apply (mem_filter.mp hr).2
    apply block r
    exact mem_map.mpr ⟨j, mem_univ _, rfl⟩
  · simpa only [filter_map, card_map, Function.comp_def] using hcount

/-- At input density at least `δ > 0`, the retained population grows as `δ k²/9`
while its density on the *actual cropped alphabet* is at least `δ/225`.
This is the arity reduction for the two-bank cusp argument. -/
theorem exists_crop_at_density (A : Finset R) {k : ℕ} (hk : ambientCap ≤ k) (hkn : k ≤ Fintype.card W)
    {δ : ℝ} (hδ : 0 < δ) (dense : δ ≤ (A.card : ℝ) / (Fintype.card W : ℝ)^2) :
    ∃ (b : Finset W) (s : Finset R), s ⊆ A ∧ (∀ r ∈ s, ∀ j, D.slot r j ∈ b) ∧
      b.card ≤ 5*k ∧ δ * (k : ℝ)^2 / 9 ≤ s.card ∧ δ / 225 ≤ (s.card : ℝ) / (b.card : ℝ)^2 := by
  obtain ⟨b, s, sub, cover, size, count⟩ := D.exists_dense_crop_of_rows A hk hkn
  have hk4 := ambientCap_four.trans hk
  have hn : 0 < (Fintype.card W : ℝ)^2 := sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have count' : (k : ℝ)^2 * A.card ≤ 9 * (Fintype.card W : ℝ)^2 * s.card := by exact_mod_cast count
  have mass : δ * (k : ℝ)^2 / 9 ≤ s.card := by
    apply le_of_mul_le_mul_left (a := (Fintype.card W : ℝ)^2) _ hn
    nlinarith only [count', mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mp dense) (sq_nonneg (k : ℝ))]
  have hs : 0 < (s.card : ℝ) := (by positivity : 0 < δ * (k : ℝ)^2 / 9).trans_le mass
  obtain ⟨r, hr⟩ := card_pos.mp (Nat.cast_pos.mp hs)
  have hb : 0 < (b.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨D.slot r 0, cover r hr 0⟩)
  have sq : (b.card : ℝ)^2 ≤ (5 * (k : ℝ))^2 := by exact_mod_cast Nat.pow_le_pow_left size 2
  refine ⟨b, s, sub, cover, size, mass, (le_div_iff₀ (sq_pos_of_pos hb)).mpr ?_⟩
  calc δ / 225 * (b.card : ℝ)^2 ≤ δ / 225 * (5 * (k : ℝ))^2 :=
          mul_le_mul_of_nonneg_left sq (by positivity)
       _ = δ * (k : ℝ)^2 / 9 := by ring
       _ ≤ _ := mass

end E101.FourDiagram
