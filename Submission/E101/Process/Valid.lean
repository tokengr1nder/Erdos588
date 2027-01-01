/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Process.OrbitLimit

@[expose] public section

/-! # Closed local laws for named wires

A flag at an empty cell has no name. The shield is weak (`1 ≤ |residual|`),
so equality on its boundary is allowed. A global concurrency cap is **not**
one of these laws: it belongs to the approximating finite diagrams.
-/

namespace E101.Process
open Filter Topology MeasureTheory
namespace Code
/-- Signed vertical error when a wire read at `i` is tested at cell `p`. -/
def residual (x : Code) (p : Cell) (i : Flag) : ℝ := (x.pos p).2 - x.vel i * (x.pos p).1 - x.off i

@[simp] theorem residual_self (x : Code) (i : Flag) : x.residual i.1 i = 0 := sub_self _

@[simp] theorem shift_residual (x : Code) (g p : Cell) (i : Flag) :
    (shift g x).residual p i = x.residual (g + p) (moveFlag g i) := by
  simp only [residual, shift_pos, shift_vel, shift_off, Prod.snd_sub, Prod.fst_sub]
  ring
end Code

/-- Pointwise validity in the current lab coordinates. These laws are meaningful
for any code, without choosing a source or a probability law. -/
structure Valid (gap : ℝ) (x : Code) : Prop where
  refl_iff (i : Flag) : x.same i i = true ↔ x.live i.1 = true
  symm (i j : Flag) : x.same i j = x.same j i
  trans {i j k : Flag} (hij : x.same i j = true) (hjk : x.same j k = true) : x.same i k = true
  same_data {i j : Flag} (h : x.same i j = true) :
    x.live i.1 = true ∧ x.live j.1 = true ∧ x.vel i = x.vel j ∧ x.off i = x.off j
  same_at_live (p : Cell) (hp : x.live p = true) (k l : Role) : x.same (p,k) (p,l) = true ↔ k = l
  cross_vel {i j : Flag} (hi : x.live i.1 = true) (hj : x.live j.1 = true) (ord : i.2 < j.2) :
    x.vel i + gap ≤ x.vel j
  separated {p q : Cell} (hp : x.live p = true) (hq : x.live q = true) (ne : p ≠ q) :
    1 ≤ dist (x.pos p) (x.pos q)
  nonwitness {p : Cell} {i : Flag} (hp : x.live p = true) (hi : x.live i.1 = true)
    (other : ∀ k : Role, x.same (p,k) i = false) :
    1 ≤ |(x.pos p).2 - x.vel i * (x.pos p).1 - x.off i|

namespace Valid
variable {gap : ℝ} {x : Code} (h : Valid gap x)
include h

/-- A common origin change translates sites and shears intercepts; it preserves
wire equality and the signed residual, not the individual intercepts. -/
theorem shift (g : Cell) : Valid gap (Code.shift g x) where
  refl_iff i := h.refl_iff (Code.moveFlag g i)
  symm i j := h.symm (Code.moveFlag g i) (Code.moveFlag g j)
  trans {i j k} := h.trans (i := Code.moveFlag g i) (j := Code.moveFlag g j) (k := Code.moveFlag g k)
  same_data {i j} hij := by
    obtain ⟨hi, hj, hv, ho⟩ := h.same_data (i := Code.moveFlag g i) (j := Code.moveFlag g j) hij
    exact ⟨hi, hj, hv, by simp only [Code.shift_off, hv, ho]⟩
  same_at_live p hp k l := h.same_at_live (g + p) hp k l
  cross_vel {i j} := h.cross_vel (i := Code.moveFlag g i) (j := Code.moveFlag g j)
  separated {p q} hp hq ne := by
    rw [Code.shift_pos, Code.shift_pos, dist_sub_right]
    exact h.separated hp hq (fun e ↦ ne (add_left_cancel e))
  nonwitness {p i} hp hi other := by
    change 1 ≤ |(Code.shift g x).residual p i|
    rw [Code.shift_residual]
    exact h.nonwitness (p := g + p) (i := Code.moveFlag g i) hp hi other

theorem role_of_vel_eq (hg : 0 < gap) {i j : Flag} (hi : x.live i.1 = true)
    (hj : x.live j.1 = true) (hv : x.vel i = x.vel j) : i.2 = j.2 := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with ord | ord
  · linarith only [h.cross_vel hi hj ord, hv, hg]
  · linarith only [h.cross_vel hj hi ord, hv, hg]

theorem role_of_same (hg : 0 < gap) {i j : Flag} (hij : x.same i j = true) : i.2 = j.2 := by
  obtain ⟨hi, hj, hv, _⟩ := h.same_data hij
  exact h.role_of_vel_eq hg hi hj hv

/-- Inside the open shield strip the wire must have a slot at this live site. -/
theorem exists_same_of_residual_lt (p : Cell) (i : Flag) (hp : x.live p = true)
    (hi : x.live i.1 = true) (hlt : |x.residual p i| < 1) : ∃ k : Role, x.same (p,k) i = true := by
  by_contra hn
  exact hlt.not_ge (h.nonwitness hp hi fun k ↦ Bool.eq_false_iff.mpr fun hk ↦ hn ⟨k,hk⟩)

/-- At live flags, the full pair `(velocity, intercept)` identifies the name
provided the ports have positive gap. Equality of velocities *alone* need not. -/
theorem same_iff_vel_off (hg : 0 < gap) {i j : Flag} (hi : x.live i.1 = true)
    (hj : x.live j.1 = true) : x.same i j = true ↔ x.vel i = x.vel j ∧ x.off i = x.off j := by
  refine ⟨fun hij ↦ (h.same_data hij).2.2, ?_⟩
  rintro ⟨hv, ho⟩
  have hz : x.residual i.1 j = 0 := by simpa only [Code.residual, ← hv, ← ho] using x.residual_self i
  obtain ⟨k, hk⟩ := h.exists_same_of_residual_lt i.1 j hi hj (by simp [hz])
  have ek : k = i.2 := (h.role_of_same hg hk).trans (h.role_of_vel_eq hg hi hj hv).symm
  simpa only [ek] using hk
end Valid

/-! ## Validity is closed in the code topology -/

namespace Code
@[fun_prop] theorem continuous_live (p : Cell) : Continuous (fun x : Code ↦ x.live p) := by
  unfold live; fun_prop

@[fun_prop] theorem continuous_same (i j : Flag) : Continuous (fun x : Code ↦ x.same i j) := by
  unfold same; fun_prop

@[fun_prop] theorem continuous_pos (p : Cell) : Continuous (fun x : Code ↦ x.pos p) := by
  unfold pos loc; fun_prop

@[fun_prop] theorem continuous_vel (i : Flag) : Continuous (fun x : Code ↦ x.vel i) := by unfold vel; fun_prop

@[fun_prop] theorem continuous_off (i : Flag) : Continuous (fun x : Code ↦ x.off i) := by unfold off; fun_prop

@[fun_prop] theorem continuous_residual (p : Cell) (i : Flag) : Continuous (fun x : Code ↦ x.residual p i) := by
  unfold residual; fun_prop

theorem eventually_live_eq (x : Code) (p : Cell) : ∀ᶠ y in 𝓝 x, y.live p = x.live p := by
  simpa only [ContinuousAt, nhds_discrete Bool, tendsto_pure] using (continuous_live p).continuousAt (x := x)

theorem eventually_same_eq (x : Code) (i j : Flag) : ∀ᶠ y in 𝓝 x, y.same i j = x.same i j := by
  simpa only [ContinuousAt, nhds_discrete Bool, tendsto_pure] using (continuous_same i j).continuousAt (x := x)
end Code

open Code in
theorem isClosed_valid (gap : ℝ) : IsClosed {x : Code | Valid gap x} := by
  refine isClosed_iff_frequently.2 fun x hx ↦ ?_
  have see {P : Code → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) : ∃ y, Valid gap y ∧ P y :=
    (hx.and_eventually hp).exists
  have pass {P : Code → Prop} (hc : IsClosed {y | P y})
      (hp : ∀ᶠ y in 𝓝 x, Valid gap y → P y) : P x := isClosed_iff_frequently.1 hc x (hx.mp hp)
  constructor
  · intro i
    obtain ⟨y, hy, hs, hl⟩ := see ((eventually_same_eq x i i).and (eventually_live_eq x i.1))
    simpa only [hs, hl] using hy.refl_iff i
  · intro i j
    obtain ⟨y, hy, hij, hji⟩ := see ((eventually_same_eq x i j).and (eventually_same_eq x j i))
    simpa only [hij, hji] using hy.symm i j
  · intro i j k hij hjk
    obtain ⟨y, hy, eij, ejk, eik⟩ := see ((eventually_same_eq x i j).and
      ((eventually_same_eq x j k).and (eventually_same_eq x i k)))
    exact eik ▸ hy.trans (eij.trans hij) (ejk.trans hjk)
  · intro i j hij
    refine pass (IsClosed.and (isClosed_eq (continuous_live i.1) continuous_const) <|
      IsClosed.and (isClosed_eq (continuous_live j.1) continuous_const) <|
      IsClosed.and (isClosed_eq (continuous_vel i) (continuous_vel j)) (isClosed_eq (continuous_off i) (continuous_off j))) ?_
    filter_upwards [eventually_same_eq x i j] with y e hy
    exact hy.same_data (e.trans hij)
  · intro p hp k l
    obtain ⟨y, hy, hs, hl⟩ := see ((eventually_same_eq x (p,k) (p,l)).and (eventually_live_eq x p))
    exact hs ▸ hy.same_at_live p (hl.trans hp) k l
  · intro i j hi hj ord
    refine pass (isClosed_le ((continuous_vel i).add continuous_const) (continuous_vel j)) ?_
    filter_upwards [eventually_live_eq x i.1, eventually_live_eq x j.1] with y ei ej hy
    exact hy.cross_vel (ei.trans hi) (ej.trans hj) ord
  · intro p q hp hq ne
    refine pass (isClosed_le continuous_const ((continuous_pos p).dist (continuous_pos q))) ?_
    filter_upwards [eventually_live_eq x p, eventually_live_eq x q] with y ep eq hy
    exact hy.separated (ep.trans hp) (eq.trans hq) ne
  · intro p i hp hi other
    change 1 ≤ |x.residual p i|
    refine pass (isClosed_le continuous_const (continuous_residual p i).abs) ?_
    have neg : ∀ᶠ y in 𝓝 x, ∀ k : Role, y.same (p,k) i = false :=
      eventually_all.2 fun k ↦ (eventually_same_eq x (p,k) i).mono fun _ e ↦ e.trans (other k)
    filter_upwards [eventually_live_eq x p, eventually_live_eq x i.1, neg] with y ep ei en hy
    exact hy.nonwitness (ep.trans hp) (ei.trans hi) en

/-! ## Simultaneous approximate capped lifts of live patches -/

/-- Metric and discrete agreement of a test code `y` with `x` on a finite
window. Occupancy and all equality bits (even negative bits) agree exactly.
The test makes sense also when some cells in `P` are empty. -/
structure PatchNear (x y : Code) (P : Finset Cell) (ε : ℝ) : Prop where
  live_eq (p : P) : y.live p = x.live p
  pos_lt (p : P) : dist (y.pos p) (x.pos p) < ε
  vel_lt (p : P) (k : Role) : dist (y.vel (p,k)) (x.vel (p,k)) < ε
  off_lt (p : P) (k : Role) : dist (y.off (p,k)) (x.off (p,k)) < ε
  same_eq (p q : P) (k l : Role) : y.same (p,k) (q,l) = x.same (p,k) (q,l)

theorem PatchNear.live_of_live {x y : Code} {P : Finset Cell} {ε : ℝ} (h : PatchNear x y P ε)
    (hP : ∀ p ∈ P, x.live p = true) : ∀ p ∈ P, y.live p = true :=
  fun p hp ↦ (h.live_eq ⟨p,hp⟩).trans (hP p hp)

/-- A *single* neighborhood controls the four-coordinate finite test, including
all pairs of flags. There is no global metric or uniform bound on intercepts
on the whole array involved in this assertion. -/
theorem eventually_patchNear (x : Code) (P : Finset Cell) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, PatchNear x y P ε := by
  have hl : ∀ᶠ y in 𝓝 x, ∀ p : P, y.live p = x.live p :=
    eventually_all.2 fun p ↦ Code.eventually_live_eq x p
  have hp : ∀ᶠ y in 𝓝 x, ∀ p : P, dist (y.pos p) (x.pos p) < ε :=
    eventually_all.2 fun p ↦ Metric.tendsto_nhds.1 (Code.continuous_pos p).continuousAt ε hε
  have hv : ∀ᶠ y in 𝓝 x, ∀ (p : P) (k : Role), dist (y.vel (p,k)) (x.vel (p,k)) < ε :=
    eventually_all.2 fun p ↦ eventually_all.2 fun k ↦
      Metric.tendsto_nhds.1 (Code.continuous_vel (p,k)).continuousAt ε hε
  have ho : ∀ᶠ y in 𝓝 x, ∀ (p : P) (k : Role), dist (y.off (p,k)) (x.off (p,k)) < ε :=
    eventually_all.2 fun p ↦ eventually_all.2 fun k ↦
      Metric.tendsto_nhds.1 (Code.continuous_off (p,k)).continuousAt ε hε
  have hs : ∀ᶠ y in 𝓝 x, ∀ (p q : P) (k l : Role), y.same (p,k) (q,l) = x.same (p,k) (q,l) :=
    eventually_all.2 fun p ↦ eventually_all.2 fun q ↦ eventually_all.2 fun k ↦ eventually_all.2 fun l ↦
      Code.eventually_same_eq x (p,k) (q,l)
  filter_upwards [hl, hp, hv, ho, hs] with y l p v o s
  exact ⟨l, p, v, o, s⟩

/-- The cap is `D.cap` at **every** point `(t,y)` of the plane; the lift does
not just count the slots at the sites. The velocity and intercept tests refer
to the very same drawing and the very same slots as the exact name test. -/
structure ApproxPatchLift (x : Code) (P : Finset Cell) (ε : ℝ) where
  W : Type
  [finW : Fintype W]
  D : FourDiagram W P
  used : ∀ w, ∃ (p : P) (k : Role), D.slot p k = w
  pos_lt : ∀ p : P, dist (D.pos p) (x.pos p) < ε
  vel_lt : ∀ (p : P) (k : Role), dist (D.vel (D.slot p k)) (x.vel (p,k)) < ε
  off_lt : ∀ (p : P) (k : Role), dist (D.off (D.slot p k)) (x.off (p,k)) < ε
  same_iff : ∀ (p q : P) (k l : Role), x.same (p,k) (q,l) = true ↔ D.slot p k = D.slot q l

attribute [instance] ApproxPatchLift.finW

/-- No particular sample, approximating sequence, or probability occurs here. -/
def PatchLiftable (x : Code) : Prop :=
  ∀ (P : Finset Cell), (∀ p ∈ P, x.live p = true) → ∀ ε : ℝ, 0 < ε → Nonempty (ApproxPatchLift x P ε)

namespace ApproxPatchLift
end ApproxPatchLift

/-! ## Validity and patch lifts on the finite-source hull -/

/-- The finite encoder satisfies precisely the weak version of the shield
used in the closed validity law, in every rerooted lab. -/
theorem root_valid {gap c B : ℝ} (S : Restart.Sample gap c B) (g : Cell) : Valid gap (rootCode S g) where
  refl_iff := root_same_refl_iff S g
  symm := root_same_symm S g
  trans := root_same_trans S g
  same_data := root_same_data S g
  same_at_live := root_same_at_live S g
  cross_vel := root_cross_vel S g
  separated := root_separated S g
  nonwitness hp hi other := (root_nonwitness S g hp hi other).le

/-- Keep the one exact joint drawing for `y`; charge only the finite
coordinate errors to the target `x`. In particular no names are identified
in this operation, even for slots at different sites. -/
def ExactPatchLift.approxOfNear {x y : Code} {P : Finset Cell} {ε : ℝ}
    (L : ExactPatchLift y P) (h : PatchNear x y P ε) : ApproxPatchLift x P ε where
  W := L.W
  D := L.D
  used := L.used
  pos_lt p := by rw [L.pos_eq]; exact h.pos_lt p
  vel_lt p k := by rw [L.vel_eq]; exact h.vel_lt p k
  off_lt p k := by rw [L.off_eq]; exact h.off_lt p k
  same_iff p q k l := h.same_eq p q k l ▸ L.same_iff p q k l

variable {gap c B : ℝ} {S : ℕ → Restart.Sample gap c B} {W : ℕ → Finset Cell} {N : ℕ} {x : Code}

/-- Closed validity passes from the actually sampled translates to the entire tail hull. -/
theorem valid_of_mem_orbitTailClosure
    (hx : x ∈ orbitTailClosure Code.shift W (fun n ↦ encode (S n)) N) : Valid gap x := by
  apply closure_minimal (t := {z | Valid gap z}) _ (isClosed_valid gap) hx
  rintro _ ⟨n, _, g, _, rfl⟩
  exact root_valid (S n) g

/-- One root in one sample from this tail passes *all* the metric and name
tests on `P`. This stronger source statement also tests bits on empty cells
if the caller includes them in the window. -/
theorem exists_rootCode_patchNear_of_mem_orbitTailClosure
    (hx : x ∈ orbitTailClosure Code.shift W (fun n ↦ encode (S n)) N)
    (P : Finset Cell) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ N, ∃ g ∈ W n, PatchNear x (rootCode (S n) g) P ε := by
  obtain ⟨_, h, n, hn, g, hg, rfl⟩ :=
    mem_closure_iff_nhds.mp hx {y | PatchNear x y P ε} (eventually_patchNear x P hε)
  exact ⟨n, hn, g, hg, h⟩

/-- Approximate any live finite patch at any positive tolerance by an actual
capped diagram, simultaneously for **all** its sites, slots, and pairs. -/
theorem patchLiftable_of_mem_orbitTailClosure
    (hx : x ∈ orbitTailClosure Code.shift W (fun n ↦ encode (S n)) N) : PatchLiftable x := by
  intro P hP ε hε
  obtain ⟨n, _, g, _, h⟩ := exists_rootCode_patchNear_of_mem_orbitTailClosure hx P hε
  exact ⟨(root_patchLift (S n) g P (h.live_of_live hP)).approxOfNear h⟩

/-- Pointwise endpoint, also for the support inclusions furnished by ergodic selection. -/
theorem valid_patchLiftable_of_mem_orbitTailClosure
    (hx : x ∈ orbitTailClosure Code.shift W (fun n ↦ encode (S n)) N) : Valid gap x ∧ PatchLiftable x :=
  ⟨valid_of_mem_orbitTailClosure hx, patchLiftable_of_mem_orbitTailClosure hx⟩

namespace IsOrbitLimit
variable {hW : ∀ n, (W n).Nonempty} {s : ℕ → ℕ} {μ : ProbabilityMeasure Code}
  (h : IsOrbitLimit Code.shift W hW (fun n ↦ encode (S n)) s μ)
include h

theorem ae_valid_patchLiftable : ∀ᵐ x ∂(μ : Measure Code), Valid gap x ∧ PatchLiftable x :=
  (h.ae_mem_orbitTailClosure 0).mono fun _ hx ↦ valid_patchLiftable_of_mem_orbitTailClosure hx
end IsOrbitLimit
end E101.Process
