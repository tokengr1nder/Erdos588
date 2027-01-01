/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.Basic.Real.Basic
public meta import Lean

/-! Finite checks in bounded intervals. Each leaf is an ordinary theorem
proved by kernel reduction. The range proof checks that the leaves cover
all indices, regardless of which subdivision the macro chooses. -/

@[expose] public section
namespace E101.Certificate

def On {d : ℕ} (p : Fin d → Prop) (lo hi : ℕ) : Prop :=
  ∀ i : Fin d, lo ≤ i.val → i.val < hi → p i

theorem join {d l m r : ℕ} {p : Fin d → Prop} (a : On p l m) (b : On p m r) :
    On p l r := by
  intro i hl hr
  exact (lt_or_ge i.val m).elim (a i hl) (fun h => b i h hr)

theorem full {d : ℕ} {p : Fin d → Prop} (a : On p 0 d) : ∀ i, p i :=
  fun i => a i (Nat.zero_le _) i.isLt

theorem block {d l r : ℕ} [NeZero d] {p : Fin d → Prop}
    (h : ∀ j : Fin (r-l), p (Fin.ofNat d (l+j.val))) : On p l r := by
  intro i hl hr
  let j : Fin (r-l) := ⟨i.val-l, by omega⟩
  have he : Fin.ofNat d (l+j.val) = i := by
    apply Fin.ext
    change (l+(i.val-l)) % d = i.val
    rw [Nat.add_sub_of_le hl, Nat.mod_eq_of_lt i.isLt]
  exact he ▸ h j

theorem row {d : ℕ} (p : Fin d → Fin d → Prop) (i : Fin d)
    (h : On (p i) 0 d) : On (fun r => ∀ j, p r j) i.val (i.val + 1) := by
  intro r hl hr
  have : r = i := Fin.ext (by omega)
  subst r
  exact full h

open Lean in
private meta partial def combine (leaves : Array Ident) : MacroM Term := do
  if leaves.size == 1 then return leaves[0]!
  let mid := leaves.size / 2
  let l ← combine (leaves.extract 0 mid)
  let r ← combine (leaves.extract mid leaves.size)
  `(join $l $r)

open Lean in
/-- Check a predicate over a positive range, optionally one row at a time.
For matrices the last rows may use smaller blocks of columns. -/
macro "verify_range " result:ident " for " p:ident args:ident* " : " d:num " by " step:num
    mat:(&"rows")? pub:(&"exported")? : command => do
  let test ← `($p $args*)
  let n := d.getNat
  if n == 0 || step.getNat == 0 then Macro.throwError "empty block"
  let mut cmds : Array (TSyntax `command) := #[]
  let mut rows : Array Ident := #[]
  for i in [:if mat.isSome then n else 1] do
    let idx := Syntax.mkNumLit (toString i)
    let pred ← if mat.isSome then `($test $idx) else pure test
    let width := if mat.isSome && i ≥ 145 then 16 else if mat.isSome && i ≥ 100 then 48 else step.getNat
    let mut terms : Array Ident := #[]
    for j in [:n] do
      if j % width != 0 then continue
      let leaf := mkIdent (result.getId.appendAfter s!"_block_{i}_{j}")
      let a := Syntax.mkNumLit (toString j)
      let b := Syntax.mkNumLit (toString (min (j + width) n))
      cmds := cmds.push (← `(command| private theorem $leaf : On $pred $a $b := by
        apply block
        unfold $p
        decide +kernel))
      terms := terms.push leaf
    let h ← combine terms
    if mat.isSome then
      let r := mkIdent (result.getId.appendAfter s!"_row_{i}")
      let next := Syntax.mkNumLit (toString (i+1))
      cmds := cmds.push (← `(command| private theorem $r : On (fun x => ∀ y, $test x y) $idx $next :=
        row $test $idx $h))
      rows := rows.push r
    else
      rows := terms
  let proof ← combine rows
  let ty ← if mat.isSome then `(∀ i j, $test i j) else `(∀ i, $test i)
  if pub.isSome then
    cmds := cmds.push (← `(command| theorem $result : $ty := full $proof))
  else
    cmds := cmds.push (← `(command| private theorem $result : $ty := full $proof))
  return ⟨mkNullNode (cmds.map TSyntax.raw)⟩

end E101.Certificate
