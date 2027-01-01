/-
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.OfficialDefs

@[expose] public section

/-! Select a single cap witnessing failure of the claimed little-o bound,
independent of the size of the configuration. -/
noncomputable section
namespace E101
open Erdos588 Filter Asymptotics
open scoped Classical

def denseAtCap (k : ℕ) : Prop :=
  4 ≤ k ∧ ¬ (fun n : ℕ ↦ (numLinesWithPointsMax k n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)^2)

def ambientCap : ℕ :=
  if h : ∃ k, denseAtCap k then Classical.choose h else 4

theorem ambientCap_four : 4 ≤ ambientCap := by
  unfold ambientCap
  split
  · rename_i h
    exact (Classical.choose_spec h).1
  exact le_rfl

theorem ambientCap_of_failure (h : ∃ k, denseAtCap k) : denseAtCap ambientCap := by
  rw [ambientCap, dite_eq_left h]
  exact Classical.choose_spec h

end E101
