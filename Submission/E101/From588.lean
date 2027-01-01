/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Geometry.Basic

@[expose] public noncomputable section

/-!
# From a dense E588 configuration to a four-mark wire diagram

Use a shear so that the first coordinates are distinct. Each original
point gives one wire and each rich line gives one site. We mark four
witnesses per site while retaining the ambient bound at every crossing.
-/

section
namespace E101
open Affine EuclideanGeometry Erdos588 Finset
open scoped Classical

namespace From588

private def speed (c : ℝ) (x : ℝ²) : ℝ := x 0 + c * x 1

private theorem shear {S : Set ℝ²} (fin : S.Finite) : ∃ c : ℝ, Set.InjOn (speed c) S := by
  let A := fin.toFinset
  let bad := (A ×ˢ A).image fun p => (p.2 0 - p.1 0) / (p.1 1 - p.2 1)
  obtain ⟨c,hc⟩ := bad.exists_notMem
  refine ⟨c, ?_⟩
  intro x hx y hy h
  unfold speed at h
  by_cases e : x 1 = y 1
  · rw [e] at h
    ext i
    fin_cases i
    · exact add_right_cancel h
    · exact e
  apply False.elim ∘ hc
  refine mem_image.mpr ⟨(x,y), mem_product.mpr ⟨fin.mem_toFinset.mpr hx, fin.mem_toFinset.mpr hy⟩, ?_⟩
  apply (div_eq_iff (sub_ne_zero.mpr e)).mpr
  linear_combination -h

/-- The inverse image of the line with equation `v*t+h=y` in the sheared plane. -/
private def dualLine (c : ℝ) (z : ℝ × ℝ) : AffineSubspace ℝ ℝ² :=
  line[ℝ, (!₂[-c * z.2, z.2] : ℝ²), (!₂[1 - c * (z.2 - z.1), z.2 - z.1] : ℝ²)]

private theorem mem_dualLine (c : ℝ) (z : ℝ × ℝ) (x : ℝ²) :
    x ∈ dualLine c z ↔ speed c x * z.1 + x 1 = z.2 := by
  rw [dualLine, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s,rfl⟩
    simp [speed, AffineMap.lineMap_apply_module]
    ring
  · intro h
    refine ⟨speed c x, ?_⟩
    unfold speed at h ⊢
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module]
    · linear_combination c * h
    · linear_combination -h

private theorem site {S : Set ℝ²} {c : ℝ} (hc : Set.InjOn (speed c) S)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor ambientCap S) :
    ∃ z, L = dualLine c z := by
  obtain ⟨⟨a,ha,b,hb,ne,rfl⟩,_⟩ := hL
  have hd := sub_ne_zero.mpr (show speed c a ≠ speed c b from fun e => ne (hc ha hb e))
  let t := (b 1 - a 1) / (speed c a - speed c b)
  let z := (t, speed c a * t + a 1)
  have h₁ : a ∈ dualLine c z := (mem_dualLine c z a).mpr rfl
  have h₂ : b ∈ dualLine c z := by
    rw [mem_dualLine]
    change speed c b * t + b 1 = speed c a * t + a 1
    have ht : t * (speed c a - speed c b) = b 1 - a 1 := div_mul_cancel₀ _ hd
    linear_combination -ht
  exact ⟨z, affineSpan_pair_eq_of_mem_of_mem_of_ne h₁ h₂ ne⟩

private def enum {α : Type*} {S : Set α} (fin : S.Finite) : Fin S.ncard ≃ S := by
  letI := fin.fintype
  exact (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard S)).symm

private theorem marks {S : Set ℝ²} (fin : S.Finite) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor ambientCap S) :
    ∃ f : Fin 4 ↪ Fin S.ncard, ∀ j, (enum fin (f j)).val ∈ L := by
  let B : Set ℝ² := ↑L ∩ S
  let := (fin.subset (show B ⊆ S from Set.inter_subset_right)).fintype
  obtain ⟨e⟩ : Nonempty (Fin 4 ↪ B) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard, show B.ncard = ambientCap from hL.2]
    exact ambientCap_four)
  let sub : B ↪ S := Set.embeddingOfSubset _ _ Set.inter_subset_right
  refine ⟨(e.trans sub).trans (enum fin).symm.toEmbedding, ?_⟩
  intro j
  change (enum fin ((enum fin).symm (sub (e j)))).val ∈ L
  rw [Equiv.apply_symm_apply]
  exact (e j).property.1

theorem diagram {S : Set ℝ²} (fin : S.Finite) (hA : NonCollinearFor (ambientCap+1) S)
    (fr : (linesWithPointsFor ambientCap S).Finite) :
    Nonempty (FourDiagram (Fin S.ncard) (Fin (linesWithPointsFor ambientCap S).ncard)) := by
  obtain ⟨c,hc⟩ := shear fin
  let w := enum fin
  let rows := enum fr
  choose pos hpos using fun i => site hc (rows i).property
  choose slot hslot using fun i => marks fin (rows i).property
  refine ⟨{
    vel := fun i => speed c (w i).val
    off := fun i => (w i).val 1
    pos := pos
    slot := slot
    pos_inj := ?_
    vel_inj := fun i j h => w.injective (Subtype.ext (hc (w i).property (w j).property h))
    on_wire := ?_
    cap := ?_
  }⟩
  · intro i j h
    apply rows.injective
    apply Subtype.ext
    rw [hpos i, hpos j, h]
  · intro i j
    have hit := hslot i j
    rw [hpos i] at hit
    exact (mem_dualLine c (pos i) _).mp hit
  · intro t y
    by_contra! h
    obtain ⟨B,hB,sz⟩ := Finset.exists_subset_card_eq (show ambientCap + 1 ≤ _ from h)
    apply hA ((Subtype.val ∘ w) '' (B : Set _))
    · rintro _ ⟨i,_,rfl⟩
      exact (w i).property
    · exact B.finite_toSet.image _
    · rw [Set.ncard_image_of_injective _ (Subtype.val_injective.comp w.injective),
        Set.ncard_coe_finset, sz]
    · have col : Collinear ℝ (dualLine c (t,y) : Set ℝ²) := by
        rw [dualLine, collinear_iff_rank_le_one, ← AffineSubspace.direction_eq_vectorSpan,
          direction_affineSpan]
        exact collinear_pair ℝ _ _
      apply col.subset
      rintro _ ⟨i,hi,rfl⟩
      exact (mem_dualLine c (t,y) _).mpr (mem_filter.mp (hB hi)).2

end From588

/-- A strict lower bound for the supremum gives one configuration beating
that bound. Positivity of its line count already ensures finiteness. -/
theorem denseFailure_of_cap (h : denseAtCap ambientCap) : DenseFailure := by
  have many := h.2
  simp only [Asymptotics.isLittleO_iff_nat_mul_le, Real.norm_natCast,
    Filter.eventually_atTop, ← Nat.cast_mul, ← Nat.cast_pow, Nat.cast_le] at many
  push Not at many
  obtain ⟨q,many⟩ := many
  have qp : 0 < q := by
    obtain ⟨n,_,h⟩ := many 0
    exact Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) h)
  have hq : (0:ℝ) < q := by exact_mod_cast qp
  refine ⟨(q:ℝ)⁻¹, inv_pos.mpr hq, ?_⟩
  intro N
  obtain ⟨n,big,high⟩ := many N
  have gt : ¬ numLinesWithPointsMax ambientCap n ≤ n^2/q := by
    rw [Nat.le_div_iff_mul_le qp, Nat.mul_comm]
    exact high.not_ge
  have ex : ∃ S : Set ℝ², S.ncard = n ∧ S.Finite ∧ NonCollinearFor (ambientCap+1) S ∧
      n^2 / q < (linesWithPointsFor ambientCap S).ncard := by
    by_contra! no
    apply gt
    apply csSup_le'
    rintro _ ⟨S,hs,hf,hc,rfl⟩
    exact no S hs hf hc
  obtain ⟨S,rfl,fin,cap,large⟩ := ex
  have fr := Set.finite_of_ncard_pos (lt_of_le_of_lt (Nat.zero_le _) large)
  refine ⟨S.ncard,big,_,?_,From588.diagram fin cap fr⟩
  rw [Nat.div_lt_iff_lt_mul qp] at large
  rw [← div_eq_inv_mul, div_le_iff₀ hq]
  exact_mod_cast large.le

end E101
