/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.Tactic

@[expose] public noncomputable section

namespace E101
/-- Two height functions agreeing at exactly one time determine a unique point. -/
theorem meeting_iff {f g : ℝ → ℝ} {t : ℝ} (h : ∀ s, f s = g s ↔ s = t) (p : ℝ × ℝ) :
    (t, f t) = p ↔ f p.1 = p.2 ∧ g p.1 = p.2 := by
  rcases p with ⟨s,y⟩
  simp only [Prod.mk.injEq]
  grind

namespace Stationary
abbrev CrossPlane := ℝ × ℝ

def crossPoint (v w H H' : ℝ) : CrossPlane :=
  let t := (H' - H) / (v - w)
  (t, H + v * t)

theorem crossPoint_iff {v w : ℝ} (ne : v ≠ w) (a b : ℝ) (p : CrossPlane) :
    crossPoint v w a b = p ↔ a + v*p.1 = p.2 ∧ b + w*p.1 = p.2 := by
  apply meeting_iff (f := fun t => a + v*t) (g := fun t => b + w*t)
  intro s; rw [eq_div_iff (sub_ne_zero.mpr ne)]
  constructor <;> intro h <;> linarith

theorem crossPoint_solves {v w : ℝ} (hne : v ≠ w) (H H' : ℝ) :
    let q := crossPoint v w H H'
    q.2 = H + v*q.1 ∧ q.2 = H' + w*q.1 := by
  obtain ⟨h,h'⟩ := (crossPoint_iff hne H H' _).mp rfl
  exact ⟨h.symm,h'.symm⟩

theorem crossPoint_shift {v w : ℝ} (ne : v ≠ w) (a b s t : ℝ) :
    crossPoint v w (a + v*s - t) (b + w*s - t) = crossPoint v w a b - (s,t) := by
  obtain ⟨h,h'⟩ := crossPoint_solves ne a b
  apply (crossPoint_iff ne ..).mpr
  simp only [Prod.fst_sub, Prod.snd_sub]; constructor <;> linarith
end Stationary
end E101
