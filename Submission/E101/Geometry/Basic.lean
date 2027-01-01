/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Sweep.Core

@[expose] public noncomputable section

/-! Finite true fourfolds with names. `pos` and all the names, not merely the
six pairs in each row, are kept by every crop and every change of chart. -/
namespace E101

open Finset

/-- Wires in implicit abscissa/ordinate coordinates `(v,h)` are drawn as
`y=v*t+h`. Both finite kinds of names can be recoded independently. -/
structure FourDiagram (W R : Type*) [Fintype W] where
  vel : W → ℝ
  off : W → ℝ
  pos : R → ℝ × ℝ
  slot : R → Fin 4 ↪ W
  pos_inj : Function.Injective pos
  vel_inj : Function.Injective vel
  on_wire : ∀ r j, vel (slot r j) * (pos r).1 + off (slot r j) = (pos r).2
  cap : ∀ t y : ℝ, (Finset.univ.filter (fun w => vel w * t + off w = y)).card ≤ ambientCap

namespace FourDiagram
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

theorem vertex_pos (r : R) {i j : Fin 4} (h : i ≠ j) :
    Sweep.vertex D.vel D.off (D.slot r i) (D.slot r j) = D.pos r :=
  (Sweep.vertex_eq_iff D.vel D.off (D.vel_inj.ne ((D.slot r).injective.ne h)) _).mpr
    ⟨D.on_wire r i, D.on_wire r j⟩

/-- Distinct true sites sharing two wires would have the same two coordinates. -/
theorem eq_of_two {p q : R} {a b c d : Fin 4} (hab : a ≠ b)
    (hac : D.slot p a = D.slot q c) (hbd : D.slot p b = D.slot q d) : p = q := by
  apply D.pos_inj
  have hn := (D.slot p).injective.ne hab
  rw [← D.vertex_pos p hab, hac, hbd]
  rw [hac, hbd] at hn
  exact D.vertex_pos q (fun e => hn (congrArg (D.slot q) e))

theorem pair_inj (a b : Fin 4) (hab : a ≠ b) :
    Function.Injective (fun r => (D.slot r a, D.slot r b)) := by
  intro p q he
  exact D.eq_of_two hab (congrArg Prod.fst he) (congrArg Prod.snd he)

/-- Restrict rows and wires jointly, keeping every witness of every retained row. -/
def crop (b : Finset W) (s : Finset R) (hs : ∀ r ∈ s, ∀ j, D.slot r j ∈ b) : FourDiagram b s where
  vel i := D.vel i.val
  off i := D.off i.val
  pos p := D.pos p.val
  slot p := ⟨fun j => ⟨D.slot p.val j, hs p.val p.property j⟩,
    fun _ _ e => (D.slot p.val).injective (congrArg Subtype.val e)⟩
  pos_inj := D.pos_inj.comp Subtype.val_injective
  vel_inj := D.vel_inj.comp Subtype.val_injective
  on_wire p := D.on_wire p.val
  cap t y := by
    classical
    let src := (univ : Finset b).filter fun w => D.vel w.val * t + D.off w.val = y
    let dst := (univ : Finset W).filter fun w => D.vel w * t + D.off w = y
    have hmap : Set.MapsTo Subtype.val (src : Set b) (dst : Set W) := by
      intro x hx
      simp_all [src, dst]
    exact (card_le_card_of_injOn _ hmap Subtype.val_injective.injOn).trans (D.cap t y)

/-- Row order may vary between rows (e.g. sorting the two witnesses by velocity). -/
def permute (f : R → Equiv.Perm (Fin 4)) : FourDiagram W R where
  __ := D
  slot p := (f p).toEmbedding.trans (D.slot p)
  on_wire p j := D.on_wire p (f p j)

end FourDiagram

/-- At least `δ n²` *named true* fourfolds on `n` wires, concurrency at most `ambientCap`
and no repeated velocities in this generic counting chart. -/
def DenseAt (δ : ℝ) (n : ℕ) : Prop :=
  ∃ m : ℕ, (δ * (n:ℝ)^2 ≤ m) ∧ Nonempty (FourDiagram (Fin n) (Fin m))

def DenseFailure : Prop := ∃ δ > 0, ∀ K : ℕ, ∃ n ≥ K, DenseAt δ n

/-- A drawing of the selected rows with four named port intervals, in the
slot order of `D`. -/
structure Ports {W R : Type*} [Fintype W] (D : FourDiagram W R) (A : Finset R) (gap : ℝ) where
  lo : Fin 4 → ℝ
  hi : Fin 4 → ℝ
  bounds : ∀ i, -1 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 1
  gaps : ∀ i j, i < j → hi i + gap ≤ lo j
  hits : ∀ r ∈ A, ∀ i, D.vel (D.slot r i) ∈ Set.Icc (lo i) (hi i)

/-- `(a*x+b)/(c*x+d)`; no division on the projective line is needed when all
retained labels avoid the pole. -/
structure Gauge where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  nonsing : a*d-b*c ≠ 0

namespace Gauge
variable (G H : Gauge)

def den (x : ℝ) : ℝ := G.c*x+G.d
def act (x : ℝ) : ℝ := (G.a*x+G.b)/G.den x
def off (x h : ℝ) : ℝ := h / G.den x

def place (p : ℝ × ℝ) : ℝ × ℝ :=
  ((G.d*p.1+G.c*p.2)/(G.a*G.d-G.b*G.c), (G.b*p.1+G.a*p.2)/(G.a*G.d-G.b*G.c))

def undo (p : ℝ × ℝ) : ℝ × ℝ := (G.a*p.1-G.c*p.2, G.d*p.2-G.b*p.1)

@[simp] theorem undo_place (p : ℝ × ℝ) : G.undo (G.place p) = p := by
  let det := G.a * G.d - G.b * G.c
  have hn : det ≠ 0 := G.nonsing
  apply Prod.ext
  · change G.a*((G.d*p.1+G.c*p.2)/det)-G.c*((G.b*p.1+G.a*p.2)/det)=p.1
    field_simp [hn]; dsimp [det]; ring
  · change G.d*((G.b*p.1+G.a*p.2)/det)-G.b*((G.d*p.1+G.c*p.2)/det)=p.2
    field_simp [hn]; dsimp [det]; ring

theorem place_inj : Function.Injective G.place := Function.LeftInverse.injective G.undo_place

theorem act_sub {x y : ℝ} (hx : G.den x ≠ 0) (hy : G.den y ≠ 0) :
    G.act x - G.act y = (G.a*G.d-G.b*G.c)*(x-y)/(G.den x * G.den y) := by
  dsimp [act]
  field_simp [hx, hy]
  simp only [den]
  ring

theorem act_inj {x y : ℝ} (hx : G.den x ≠ 0) (hy : G.den y ≠ 0)
    (e : G.act x = G.act y) : x = y := by
  have h := (G.act_sub hx hy).symm.trans (sub_eq_zero.mpr e)
  rw [div_eq_zero_iff, mul_eq_zero] at h
  exact sub_eq_zero.mp ((h.resolve_right (mul_ne_zero hx hy)).resolve_left G.nonsing)

theorem hit_iff {x h : ℝ} (hx : G.den x ≠ 0) (p : ℝ × ℝ) :
    G.act x * p.1 + G.off x h = p.2 ↔ x*(G.undo p).1+h=(G.undo p).2 := by
  simp only [act, off, undo]
  field_simp [hx]
  simp only [den]
  constructor <;> intro he <;> linear_combination he

end Gauge

namespace FourDiagram
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

def gauge (G : Gauge) (hn : ∀ w, G.den (D.vel w) ≠ 0) : FourDiagram W R where
  vel i := G.act (D.vel i)
  off i := G.off (D.vel i) (D.off i)
  pos p := G.place (D.pos p)
  slot := D.slot
  pos_inj := G.place_inj.comp D.pos_inj
  vel_inj := fun _ _ h => D.vel_inj (G.act_inj (hn _) (hn _) h)
  on_wire r j := by rw [G.hit_iff (hn _), G.undo_place]; exact D.on_wire r j
  cap t y := by
    have eq : (fun w => G.act (D.vel w) * t + G.off (D.vel w) (D.off w) = y) =
        (fun w => D.vel w * (G.undo (t,y)).1 + D.off w = (G.undo (t,y)).2) :=
      funext fun w => propext (G.hit_iff (hn w) (t,y))
    simpa only [eq] using D.cap (G.undo (t,y)).1 (G.undo (t,y)).2

end FourDiagram
end E101
