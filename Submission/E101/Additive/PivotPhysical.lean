/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Additive.PivotRows

@[expose] public section

/-! Scalar indices on every **marked** cell, at arbitrary starts. The formal
key derivative differentiates the offsets only, not the chosen starts or steps. -/
noncomputable section
namespace E101.Terminal.Pivot
open Role

structure Regular (p : Point ℝ) : Prop where
  z0 : p.z ≠ 0
  z1 : p.z ≠ 1
  h4 : p.h 3 ≠ 0
  levels : ∀ r, Function.Injective fun j => p.eval (level r j)
  axisRank : 157 ≤ (matrix p axis).rank
  packetRank : ∀ r, 20 ≤ (matrix p (packet r)).rank

theorem tag_laws (p : Point ℝ) (b : Bool) (f : Factor) (e : Fin 3) :
    p.eval (tag (out b) f e).val = p.eval (tag A f e).val + p.eval (rho b)*p.eval (tag B f e).val ∧
    p.eval (tag (out b) f e).der = p.eval (tag A f e).der + p.eval (rho b)*p.eval (tag B f e).der +
      p.eval (dq (out b))*p.eval (tag B f e).val := by
  cases b <;> fin_cases f <;> fin_cases e <;>
    constructor <;> norm_num [tag,out,rho,dq,Atom.val,Atom.der,Point.eval,show C ≠ D by decide] <;> ring

theorem tag_separates (p : Point ℝ) (hz : p.z ≠ 0) (h1 : p.z ≠ 1) (r : Role) (f : Factor) (d e : Fin 3)
    (he : tag r f d ≠ tag r f e) : p.eval (tag r f d).val ≠ p.eval (tag r f e).val := by
  cases r <;> fin_cases f <;> fin_cases d <;> fin_cases e <;>
    simp_all [tag,Atom.val,Point.eval] <;> grind

theorem phi_law (p : Point ℝ) (b : Bool) (i : Cell) (f : Factor) :
    p.eval (phi (out b) (slot (out b) i) f) = p.eval (phi A (slot A i) f) +
      p.eval (rho b)*p.eval (phi B (slot B i) f) := by
  simpa only [phi,key_slot] using (tag_laws p b f (digit (word i) f)).1

theorem level_law (p : Point ℝ) (b : Bool) (i : Cell) :
    p.eval (level (out b) (slot (out b) i)) = p.eval (x i) + p.eval (rho b)*p.eval (y i) := by
  have hs : p.eval (start (out b)) = p.s + p.eval (rho b)*p.t := by cases b <;> simp [out,start,rho,Point.eval]
  simp only [level,x,y,levelAt,Point.ev_add,sum5,Point.ev_mul,phi_law,hs]
  change _ = (p.s + _) + _*(p.t + _); ring

theorem deriv_law (p : Point ℝ) (b : Bool) (i : Cell) :
    p.eval (derivKey (out b) (slot (out b) i)) = p.eval (derivKey A (slot A i)) +
      p.eval (rho b)*p.eval (derivKey B (slot B i)) + p.eval (dq (out b))*(p.eval (y i)-p.t) := by
  simp only [derivKey,y,level,levelAt,phi,sum5,Point.ev_mul,Point.ev_add,key_slot,
    (tag_laws p b _ _).2]
  change _ = _+_+_*((p.t+_)-p.t); ring

/-! The five corner displacements in the physical drawing. -/

/-- Cartesian displacements of one corner, before forming any packet key. -/
def corner (z : ℝ) (f : Factor) (d : Fin 3) : ℝ × ℝ :=
  if d=0 then (0,0) else match f.val with
  | 0 => if d=1 then (-1,1) else (-z,1)
  | 1 => if d=1 then (z,-z) else (z,-1)
  | 2 => if d=1 then (z,0) else (0,1)
  | _ => if d=1 then (1,0) else (0,1)

theorem corner_tags (p : Point ℝ) (f : Factor) (d : Fin 3) :
    (p.eval (tag A f d).val,p.eval (tag B f d).val) = corner p.z f d := by
  fin_cases f <;> fin_cases d <;> rfl

theorem physical_site (p : Point ℝ) (i : Cell) :
    let c f := corner p.z f (digit (word i) f)
    p.eval (x i) = p.s + ∑ f, (c f).1 * p.h f ∧ p.eval (y i) = p.t + ∑ f, (c f).2 * p.h f := by
  intro c
  simp [x,y,level,levelAt,sum5,phi,key_slot,Fin.sum_univ_succ,c,← corner_tags,Point.eval,start]
  constructor <;> ring

end E101.Terminal.Pivot
