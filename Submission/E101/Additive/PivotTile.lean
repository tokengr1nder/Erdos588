/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Additive.Certificate
public import Submission.E101.Additive.PivotData

@[expose] public section

/-! The fixed inner core of `A,B,C,D,D`. A word is written in base three,
most significant digit first. Slot names are *formal keys*, not values
obtained by specializing at some convenient ratio. -/
namespace E101.Terminal.Pivot

inductive Role | A | B | C | D deriving Repr, DecidableEq, Inhabited
open Role
instance : Fintype Role := ⟨{A,B,C,D}, by intro r; cases r <;> decide⟩

set_option maxRecDepth 100000

def Role.num : Role → Nat | A => 0 | B => 1 | C => 2 | D => 3
def Role.count : Role → Nat | D => 63 | _ => 45
abbrev Slot (r : Role) := Fin r.count
abbrev Cell := Fin 225
abbrev Factor := Fin 5

def out (b : Bool) : Role := if b then D else C
def digit (w : Nat) (i : Factor) : Fin 3 := Fin.ofNat 3 (w / 3^(4-i.val))

inductive Atom | zero | one | negOne | z | negZ | zm1 | oneMz | zmz2
  deriving Repr, DecidableEq, Inhabited

/-- The coefficients of `x`, `y`, `x+y`, `x+zy` on a factor. -/
def tag (r : Role) (i : Factor) (d : Fin 3) : Atom := Id.run do
  if d = 0 then return .zero
  let first := d == 1
  match r,i.val with
  | A,0 => return if first then .negOne else .negZ
  | A,1 => return .z
  | A,2 => return if first then .z else .zero
  | A,_ => return if first then .one else .zero
  | B,0 => return .one
  | B,1 => return if first then .negZ else .negOne
  | B,_ => return if first then .zero else .one
  | C,0 => return if first then .zero else .oneMz
  | C,1 => return if first then .zero else .zm1
  | C,2 => return if first then .z else .one
  | C,_ => return .one
  | D,0 => return if first then .zm1 else .zero
  | D,1 => return if first then .zmz2 else .zero
  | D,2 => return .z
  | D,_ => return if first then .one else .z

def word (i : Cell) := words[i.val]?.getD 0
def rep (r : Role) (j : Slot r) := (reps[r.num]?.getD #[])[j.val]?.getD 0
set_option Elab.async false

def tileSlotBound (i : Fin 225) : Prop :=
  ∀ r : Role, (slots[r.num]?.getD #[])[i.val]?.getD 0 < r.count

verify_range tileSlotBoundAll for tileSlotBound : 225 by 16 exported

def slot (r : Role) (i : Cell) : Slot r :=
  ⟨(slots[r.num]?.getD #[])[i.val]?.getD 0, tileSlotBoundAll i r⟩
def key (r : Role) (j : Slot r) (a : Factor) := tag r a (digit (rep r j) a)

private def tileKey (i : Fin 225) : Prop :=
  ∀ (r : Role) (a : Factor), key r (slot r i) a = tag r a (digit (word i) a)

verify_range tileKeyAll for tileKey : 225 by 6

theorem key_slot (r : Role) (i : Cell) (a : Factor) :
    key r (slot r i) a = tag r a (digit (word i) a) := tileKeyAll i r a

private def tileWitness (r : Role) (j : Slot r) : Cell × Cell :=
  let p := ((twoSites[r.num]?.getD #[])[j.val]?).getD (0,0)
  (Fin.ofNat 225 p.1, Fin.ofNat 225 p.2)

local instance (r : Role) : NeZero r.count := ⟨by cases r <;> decide⟩

private def stable (r : Role) (i : Slot r) : Prop :=
  let (a,b) := tileWitness r i
  a ≠ b ∧ slot r a = i ∧ slot r b = i

private def distinctKeys (r : Role) (i : Slot r) : Prop :=
  ∀ j : Slot r, List.ofFn (key r i) = List.ofFn (key r j) → i = j

verify_range stableA for stable A : 45 by 10
verify_range stableB for stable B : 45 by 10
verify_range stableC for stable C : 45 by 10
verify_range stableD for stable D : 63 by 10
verify_range injA for distinctKeys A : 45 by 3
verify_range injB for distinctKeys B : 45 by 3
verify_range injC for distinctKeys C : 45 by 3
verify_range injD for distinctKeys D : 63 by 3

theorem core_stable (r : Role) (j : Slot r) : ∃ i k : Cell, i ≠ k ∧ slot r i = j ∧ slot r k = j := by
  have h : ∀ r i, stable r i := by intro r; cases r; exacts [stableA, stableB, stableC, stableD]
  exact ⟨(tileWitness r j).1, (tileWitness r j).2, h r j⟩

theorem key_inj (r : Role) {i j : Slot r} (h : ∀ f, key r i f = key r j f) : i = j := by
  have inj : ∀ r i, distinctKeys r i := by intro r; cases r; exacts [injA, injB, injC, injD]
  exact inj r i j (congrArg List.ofFn (funext h))

def pairSites (b : Bool) (j : Slot (out b)) : Cell × Cell :=
  let p := ((fibers[b.toNat]?.getD #[])[j.val]?).getD (0,0)
  (Fin.ofNat 225 p.1, Fin.ofNat 225 p.2)

private def pairCorrect (b : Bool) (j : Slot (out b)) : Prop :=
  let (u,v) := pairSites b j
  slot (out b) u = j ∧ slot (out b) v = j ∧ slot B u ≠ slot B v

verify_range pairC for pairCorrect false : 45 by 10
verify_range pairD for pairCorrect true : 63 by 10

theorem pairSites_spec (b : Bool) (j : Slot (out b)) :
    let (u,v) := pairSites b j
    slot (out b) u = j ∧ slot (out b) v = j ∧ slot B u ≠ slot B v := by
  cases b; exacts [pairC j, pairD j]

def triple (i : Fin 234) : Bool × Cell × Cell × Cell :=
  let (r,u,v,w) := triples[i.val]?.getD (2,0,0,0)
  (r == 3, Fin.ofNat 225 u, Fin.ofNat 225 v, Fin.ofNat 225 w)

private def tileTriple (i : Fin 234) : Prop :=
  let (b,u,v,w) := triple i
  slot (out b) u = slot (out b) w ∧ slot (out b) v = slot (out b) w

verify_range tileTripleAll for tileTriple : 234 by 12

theorem triple_spec (i : Fin 234) :
    let (b,u,v,w) := triple i
    slot (out b) u = slot (out b) w ∧ slot (out b) v = slot (out b) w := tileTripleAll i

end E101.Terminal.Pivot
