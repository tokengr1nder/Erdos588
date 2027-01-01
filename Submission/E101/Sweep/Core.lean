/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Geometry.Intersection
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Algebra.Order.Chebyshev
public import Submission.E101.Cap

@[expose] public noncomputable section

/-! A finite allowable-sequence interface. Ranks are zero-based. A single step
modifies only its event block, and its old and new places are confined to the
same interval of length equal to the size of the block. No assumption of stretchability enters the crop. -/
namespace E101.Sweep
open Finset
open scoped Classical

structure Tape (X : Type*) [Fintype X] where
  len : ℕ
  block : ℕ → Finset X
  rank : ℕ → X → ℕ
  left : ℕ → ℕ
  inj : ∀ t, t ≤ len → Function.Injective (rank t)
  rank_lt : ∀ t, t ≤ len → ∀ x, rank t x < Fintype.card X
  len_le : len ≤ (Fintype.card X)^2
  pairs_le : (∑ t ∈ range len, (block t).offDiag.card) ≤ (Fintype.card X)^2
  block_le : ∀ t, t < len → (block t).card ≤ ambientCap
  still : ∀ t, t < len → ∀ x, x ∉ block t → rank (t+1) x = rank t x
  before : ∀ t, t < len → ∀ x ∈ block t, left t ≤ rank t x ∧ rank t x < left t + (block t).card
  after : ∀ t, t < len → ∀ x ∈ block t, left t ≤ rank (t+1) x ∧ rank (t+1) x < left t + (block t).card

namespace Tape
variable {X : Type*} [Fintype X]
def rich (D : Tape X) := (range D.len).filter fun t => 4 ≤ (D.block t).card

/-- Total number of wire occurrences in a set of steps. -/
def mass (D : Tape X) (H : Finset ℕ) := ∑ t ∈ H, (D.block t).card

/-- At phase `s`, an unsafe event may straddle the boundary of its rank band. -/
def boundarySteps (D : Tape X) (k s : ℕ) :=
  (range D.len).filter fun t => (D.left t+s)/k ≠ (D.left t+((D.block t).card - 1)+s)/k
end Tape

variable {X : Type*}
/-- The intersection of two dual trajectories (on distinct-slope inputs). -/
def vertex (a b : X → ℝ) (x y : X) : ℝ × ℝ :=
  let t := (b y - b x) / (a x - a y)
  (t, a x * t + b x)

/-- The crossing is exactly the common point of wires with distinct slopes. -/
theorem vertex_eq_iff (a b : X → ℝ) {x y : X} (hne : a x ≠ a y) (p : ℝ × ℝ) :
    vertex a b x y = p ↔ a x * p.1 + b x = p.2 ∧ a y * p.1 + b y = p.2 := by
  simpa only [Stationary.crossPoint, vertex, add_comm (b x), add_comm (b y)] using
    Stationary.crossPoint_iff hne (b x) (b y) p

variable [Fintype X]

def vertices (a b : X → ℝ) : Finset (ℝ × ℝ) :=
  ((univ : Finset X).offDiag).image fun p => vertex a b p.1 p.2

def hit (a b : X → ℝ) (v : ℝ × ℝ) : Finset X := univ.filter fun x => a x * v.1 + b x = v.2

theorem vertex_mem (a b : X → ℝ) {x y : X} (hxy : x ≠ y) :
    vertex a b x y ∈ vertices a b :=
  mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hxy⟩, rfl⟩

end E101.Sweep
