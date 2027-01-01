/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.Algebra.AlgebraicCard
public import Submission.E101.Field.Gauge
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

@[expose] public noncomputable section

/-! # Open comparison paths and signed critical periods

An edge keeps its third witness, even when another edge has the same two
endpoints. `ClosedIn` tests precisely `Critical.ComparisonCycle.period`, not
products around simple cycles or just cross-ratios inside a pencil.
-/

namespace E101.Periods
open MeasureTheory Module Submodule Critical Gauge Process Matrix LinearMap
section
/-- The fixed, countable subfield of real algebraic numbers. -/
abbrev k₀ : Subfield ℝ := (algebraicClosure ℚ ℝ).toSubfield

theorem mem_k₀ {a : ℝ} : a ∈ k₀ ↔ IsAlgebraic ℚ a := mem_algebraicClosure_iff

instance : Countable k₀ := by
  change Set.Countable (k₀ : Set ℝ)
  simpa only [show (k₀ : Set ℝ) = {a | IsAlgebraic ℚ a} from Set.ext fun _ => mem_k₀] using
    Algebraic.countable ℚ ℝ

abbrev Edges (W : Type*) := W → W → W → Prop
abbrev Step (W : Type*) := W × W × W
abbrev Path (W : Type*) := List (Step W)
variable {W W' : Type*}

def gain (v : W → ℝ) (i j k : W) : ℝ := (v i - v k) / (v j - v k)

def ClosedIn (K : Subfield ℝ) (E : Edges W) (v : W → ℝ) : Prop :=
  ∀ {n : ℕ} (c : ComparisonCycle W n), (∀ e, E (c.wire e) (c.target e) (c.third e)) →
    c.period v ∈ K

def SymmetricEdges (E : Edges W) : Prop := ∀ ⦃i j k⦄, E i j k → E j i k

def RegularEdges (E : Edges W) (v : W → ℝ) : Prop := ∀ ⦃i j k⦄, E i j k → gain v i j k ≠ 0

namespace Path
/-- A list goes **from** `i` **to** `j`. The empty path is legal only on the diagonal. -/
def On (E : Edges W) (i : W) : Path W → W → Prop
  | [], j => i = j
  | (a,b,k)::p, j => i = a ∧ E a b k ∧ On E b p j

def weight (v : W → ℝ) (p : Path W) : ℝ := (p.map fun (a,b,k) => gain v a b k).prod

@[simp] theorem weight_nil (v : W → ℝ) : weight v [] = 1 := rfl
@[simp] theorem weight_cons (v : W → ℝ) (a b k : W) (p : Path W) :
    weight v ((a,b,k)::p) = gain v a b k * weight v p := rfl
@[simp] theorem weight_append (v : W → ℝ) (p q : Path W) :
    weight v (p ++ q) = weight v p * weight v q := by simp [weight]

variable {E : Edges W} {v : W → ℝ} {p q : Path W} {i j k : W}

theorem single (h : E i j k) : On E i [(i,j,k)] j := ⟨rfl,h,rfl⟩

theorem On.append (hp : On E i p j) (hq : On E j q k) : On E i (p ++ q) k := by
  induction p generalizing i with
  | nil => exact (show i = j from hp) ▸ hq
  | cons e p ih => exact ⟨hp.1,hp.2.1,ih hp.2.2⟩

def back : Path W → Path W
  | [] => []
  | (a,b,k)::p => back p ++ [(b,a,k)]

@[simp] theorem length_back (p : Path W) : p.back.length = p.length := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [back,ih]

theorem On.back (hs : SymmetricEdges E) (hp : On E i p j) : On E j (Path.back p) i := by
  induction p generalizing i with
  | nil => exact (show i = j from hp).symm
  | cons e p ih => exact hp.1 ▸ (ih hp.2.2).append (single (hs hp.2.1))

theorem weight_back (v : W → ℝ) (p : Path W) : weight v (back p) = (weight v p)⁻¹ := by
  induction p with
  | nil => simp [back]
  | cons e p ih => rcases e with ⟨a,b,k⟩; simp [back,ih,gain]

theorem On.weight_ne (hr : RegularEdges E v) (hp : On E i p j) : weight v p ≠ 0 := by
  induction p generalizing i with
  | nil => exact one_ne_zero
  | cons e p ih => exact mul_ne_zero (hr hp.2.1) (ih hp.2.2)

/-- The endpoint equalities, including the seam, are checked *before* invoking the critical theorem. -/
private theorem reads {p : Path W} (hp : On E i p j) (a : Fin p.length) :
    E p[a.val].1 p[a.val].2.1 p[a.val].2.2 ∧
    (a.val = 0 → p[a.val].1 = i) ∧
    (∀ h : a.val + 1 < p.length, p[a.val+1].1 = p[a.val].2.1) ∧
    (a.val + 1 = p.length → j = p[a.val].2.1) := by
  induction p generalizing i with
  | nil => exact a.elim0
  | cons e p ih =>
    rcases a with ⟨_ | n, hn⟩
    · refine ⟨hp.2.1,fun _ => hp.1.symm,?_,?_⟩
      · intro h; exact (ih hp.2.2 ⟨0,by simpa using h⟩).2.1 rfl
      · intro h; cases p with
        | nil => exact hp.2.2.symm
        | cons => simp at h
    · have H := ih hp.2.2 ⟨n,by simpa using hn⟩
      exact ⟨H.1,by simp,fun h => H.2.2.1 (by simpa using h),fun h => H.2.2.2 (by simpa using h)⟩

private theorem rotate_val {n : ℕ} (a : Fin n) :
    (finRotate n a).val = if a.val+1 < n then a.val+1 else 0 := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    rcases a with ⟨a,ha⟩
    by_cases h : a < n
    · simp [finRotate_of_lt h,h]
    · obtain rfl : a = n := by omega
      rw [finRotate_last']; simp

theorem On.closed_weight {K : Subfield ℝ}
    (h : ∀ c : ComparisonCycle W p.length, (∀ e, E (c.wire e) (c.target e) (c.third e)) → c.period v ∈ K) (hp : On E i p i) : weight v p ∈ K := by
  let c : ComparisonCycle W p.length := ⟨fun a => p[a.val].1,fun a => p[a.val].2.2⟩
  have ht (a : Fin p.length) : c.target a = p[a.val].2.1 := by
    by_cases ha : a.val+1 < p.length
    · have e : (finRotate p.length a).val = a.val+1 := by rw [rotate_val,ite_eq_left ha]
      change p[(finRotate p.length a).val].1 = _
      simpa only [e] using (reads hp a).2.2.1 ha
    · have e : (finRotate p.length a).val = 0 := by rw [rotate_val,ite_eq_right ha]
      have ha' := a.isLt
      change p[(finRotate p.length a).val].1 = _
      simpa only [e] using ((reads hp ⟨0,by omega⟩).2.1 rfl).trans ((reads hp a).2.2.2 (by omega))
  have H := h c fun a => ht a ▸ (reads hp a).1
  unfold ComparisonCycle.period ComparisonCycle.gain at H
  simp_rw [ht] at H
  change (∏ a : Fin p.length, gain v p[a.val].1 p[a.val].2.1 p[a.val].2.2) ∈ K at H
  rw [← List.prod_ofFn] at H
  unfold weight
  conv in List.map _ p => arg 2; rw [← List.ofFn_get p]
  rw [List.map_ofFn]; exact H

/-- Reindexing can move every label; a graph map need not preserve its root enumeration. -/
def relabel (f : W → W') (p : Path W) : Path W' := p.map fun (a,b,k) => (f a,f b,f k)

theorem On.relabel {E' : Edges W'} (f : W → W') (hf : ∀ ⦃a b k⦄, E a b k → E' (f a) (f b) (f k))
    (hp : On E i p j) : On E' (f i) (Path.relabel f p) (f j) := by
  induction p generalizing i with
  | nil => exact congrArg f hp
  | cons e p ih => exact ⟨congrArg f hp.1,hf hp.2.1,ih hp.2.2⟩
end Path
end

/-! ## Rooted comparison units -/
section
variable {W : Type*} {E : Edges W} {v u u' : W → ℝ} {K : Subfield ℝ} {i j k : W}

def Connected (E : Edges W) (i j : W) : Prop := ∃ p, Path.On E i p j

theorem Connected.refl (i : W) : Connected E i i := ⟨[],rfl⟩
theorem Connected.edge (h : E i j k) : Connected E i j := ⟨_, Path.single h⟩
theorem Connected.symm (h : Connected E i j) (hs : SymmetricEdges E) : Connected E j i :=
  h.elim fun p hp => ⟨p.back,hp.back hs⟩
theorem Connected.trans (h : Connected E i j) (h' : Connected E j k) : Connected E i k :=
  h.elim fun p hp => h'.elim fun q hq => ⟨p ++ q,hp.append hq⟩

/-- A single injective lab enumeration suffices for wires and for paths. -/
def pathRank (r : W ↪ ℕ) : Path W ↪ ℕ :=
  let e := r.prodMap (r.prodMap r)
  ⟨fun p => Encodable.encode (p.map e), fun _ _ h => List.map_injective_iff.mpr e.injective (Encodable.encode_injective h)⟩

private theorem first_eq {A : Type*} (r : A ↪ ℕ) (s : Set A) (hs : s.Nonempty) (a : A) :
    Function.argminOn r s hs = a ↔ a ∈ s ∧ ∀ b ∈ s, r a ≤ r b := by
  constructor
  · rintro rfl; exact ⟨Function.argminOn_mem ..,fun _ hb => Function.argminOn_le _ _ hb⟩
  · rintro ⟨ha,h⟩; exact r.injective (le_antisymm (Function.argminOn_le _ _ ha) (h _ (Function.argminOn_mem ..)))

def root (r : W ↪ ℕ) (E : Edges W) (i : W) : W :=
  Function.argminOn r {a | Connected E a i} ⟨i,Connected.refl i⟩

theorem root_connected (r : W ↪ ℕ) (E : Edges W) (i : W) : Connected E (root r E i) i :=
  Function.argminOn_mem r {a | Connected E a i} _

theorem root_eq_iff (r : W ↪ ℕ) (E : Edges W) (i a : W) : root r E i = a ↔
    Connected E a i ∧ ∀ b, Connected E b i → r a ≤ r b := first_eq ..

theorem root_eq_of_connected (r : W ↪ ℕ) (hs : SymmetricEdges E) (h : Connected E i j) :
    root r E i = root r E j := by
  apply (root_eq_iff ..).2
  exact ⟨(root_connected ..).trans (h.symm hs),fun b hb => ((root_eq_iff r E j _).1 rfl).2 b (hb.trans h)⟩

open Classical in
def path (r : W ↪ ℕ) (E : Edges W) (i : W) : Path W :=
  if root r E i = i then [] else Function.argminOn (pathRank r) {p | Path.On E (root r E i) p i} (root_connected r E i)

theorem path_on (r : W ↪ ℕ) (E : Edges W) (i : W) : Path.On E (root r E i) (path r E i) i := by
  unfold path; split
  · assumption
  · exact Function.argminOn_mem (pathRank r) {p | Path.On E (root r E i) p i} _

def unit (r : W ↪ ℕ) (E : Edges W) (v : W → ℝ) (i : W) : ℝ := |(path r E i).weight v|

theorem unit_pos (r : W ↪ ℕ) (hr : RegularEdges E v) (i : W) : 0 < unit r E v i :=
  abs_pos.mpr ((path_on ..).weight_ne hr)

/-- Both interpolation coefficients use this orientation: a column at the
source is expressed using the target, not the other way around. -/
def coeff (v u : W → ℝ) (i j k : W) : ℝ := gain v i j k * u i / u j

def Normalized (K : Subfield ℝ) (E : Edges W) (v u : W → ℝ) : Prop :=
  ∀ ⦃i j k⦄, E i j k → coeff v u i j k ∈ K

theorem coeff_ne (hr : RegularEdges E v) (hu : ∀ i, u i ≠ 0) (h : E i j k) : coeff v u i j k ≠ 0 :=
  div_ne_zero (mul_ne_zero (hr h) (hu i)) (hu j)

theorem abs_mem_iff (K : Subfield ℝ) (a : ℝ) : |a| ∈ K ↔ a ∈ K := by
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h,neg_mem_iff]

/-- Fundamental loop: root → i, then i → j with the reported witness,
then **backwards** from j to the very same root. No global spanning tree or
bound on component diameter. Also works with any specified pair of paths. -/
theorem normalized_of_paths {a : W} {p q : Path W} (hp : Path.On E a p i) (hq : Path.On E a q j)
    (h : E i j k) (hs : SymmetricEdges E)
    (test : ∀ {n : ℕ}, n ≤ p.length + 1 + q.length → ∀ c : Critical.ComparisonCycle W n,
      (∀ e, E (c.wire e) (c.target e) (c.third e)) → c.period v ∈ K) :
    gain v i j k * |p.weight v| / |q.weight v| ∈ K := by
  have loop := ((hp.append (Path.single h)).append (hq.back hs)).closed_weight (test (by simp; omega))
  have eqn : abs (gain v i j k * |p.weight v| / |q.weight v|) = |(p ++ [(i,j,k)] ++ q.back).weight v| := by
    simp [Path.weight_back,abs_mul,div_eq_mul_inv]; ring
  exact (abs_mem_iff ..).mp (eqn ▸ (abs_mem_iff ..).mpr loop)

theorem normalized_unit (r : W ↪ ℕ) (hs : SymmetricEdges E) (hc : ClosedIn K E v) :
    Normalized K E v (unit r E v) := by
  intro i j k h
  have hi := path_on r E i
  have hj := path_on r E j
  rw [← root_eq_of_connected r hs (.edge h)] at hj
  exact normalized_of_paths hi hj h hs (fun _ => hc)

/-- The ratio of two successful normalizations is constant in `ℝˣ/Kˣ`
along the component. This applies also to a pullback along a relabelling. -/
theorem ratio_mem (h : Connected E i j) (hr : RegularEdges E v)
    (hu : ∀ a, u a ≠ 0) (hu' : ∀ a, u' a ≠ 0) (a : Normalized K E v u) (b : Normalized K E v u') :
    (u' j / u j) / (u' i / u i) ∈ K := by
  obtain ⟨p,hp⟩ := h
  induction p generalizing i with
  | nil => obtain rfl : i = j := hp; simp [hu,hu']
  | cons e p ih =>
    obtain ⟨s,t,k⟩ := e
    obtain ⟨rfl,he,hp⟩ := hp
    have h := K.mul_mem (ih hp) (K.div_mem (a he) (b he))
    convert h using 1
    unfold coeff; field_simp [hu,hu',hr he]

section Borel
variable {Ω : Type*} [MeasurableSpace Ω] [Countable W] {G : Ω → Edges W}
    (hG : ∀ a b k, Measurable fun ω => G ω a b k)
include hG

omit [Countable W] in
theorem measurable_on (i : W) (p : Path W) (j : W) : Measurable fun ω => Path.On (G ω) i p j := by
  induction p generalizing i with
  | nil => exact measurable_const
  | cons e p ih => exact measurable_const.and ((hG ..).and (ih _))

theorem measurable_connected (i j : W) : Measurable fun ω => Connected (G ω) i j :=
  .exists fun p => measurable_on hG i p j

theorem measurable_root [MeasurableSpace W] (r : W ↪ ℕ) (i : W) : Measurable fun ω => root r (G ω) i := by
  apply measurable_to_countable'; intro j
  change MeasurableSet {ω | root r (G ω) i = j}; simp_rw [root_eq_iff]
  exact ((measurable_connected hG ..).and (.forall fun b => (measurable_connected hG b i).imp measurable_const)).setOf

/-- The chosen path is specified by countably many finite path tests; no
projection over real weights, no measurable selection of a spanning forest. -/
theorem measurable_path_eq (r : W ↪ ℕ) (i : W) (p : Path W) : Measurable fun ω => path r (G ω) i = p := by
  let : MeasurableSpace W := ⊤
  let : MeasurableSingletonClass W := ⟨fun _ => trivial⟩
  have ht (q : Path W) : Measurable fun ω => Path.On (G ω) (root r (G ω) i) q i :=
    (measurable_from_prod_countable_left (f := fun t : Ω × W => Path.On (G t.1) t.2 q i) fun j => measurable_on hG j q i).comp
      (measurable_id.prodMk (measurable_root hG r i))
  classical
  have test (ω) : path r (G ω) i = p ↔
      (root r (G ω) i = i ∧ [] = p) ∨ (root r (G ω) i ≠ i ∧ Path.On (G ω) (root r (G ω) i) p i ∧
        ∀ q, Path.On (G ω) (root r (G ω) i) q i → pathRank r p ≤ pathRank r q) := by
    by_cases h : root r (G ω) i = i
    · simp [path,h]
    · simpa only [path,ite_false, h,ne_eq,not_false_eq_true,true_and,false_and,false_or,Set.mem_ofPred_eq] using
        first_eq (pathRank r) {p | Path.On (G ω) (root r (G ω) i) p i} (root_connected r (G ω) i) p
  simp_rw [test]; have m := (measurable_root hG r i).eq_const i
  exact (m.and measurable_const).or (m.not.and ((ht p).and (.forall fun q => (ht q).imp measurable_const)))

omit hG [Countable W] in
theorem measurable_weight {v : Ω → W → ℝ} (hv : ∀ i, Measurable fun ω => v ω i) (p : Path W) :
    Measurable fun ω => p.weight (v ω) := by
  induction p with
  | nil => exact measurable_const
  | cons e p ih => exact (((hv _).sub (hv _)).div ((hv _).sub (hv _))).mul ih

theorem measurable_unit (r : W ↪ ℕ) {v : Ω → W → ℝ} (hv : ∀ i, Measurable fun ω => v ω i) (i : W) :
    Measurable fun ω => unit r (G ω) (v ω) i := by
  intro s hs
  have eqn : (fun ω => unit r (G ω) (v ω) i) ⁻¹' s = ⋃ p : Path W,
      {ω | path r (G ω) i = p} ∩ {ω | |p.weight (v ω)| ∈ s} := by
    ext ω; exact ⟨fun h => Set.mem_iUnion.mpr ⟨_,rfl,h⟩, fun h => by
      obtain ⟨p,hp,hval⟩ := Set.mem_iUnion.mp h; change path r (G ω) i = p at hp
      change |(path r (G ω) i).weight (v ω)| ∈ s; rwa [hp]⟩
  rw [eqn]; exact .iUnion fun p => (measurable_path_eq hG r i p).setOf.inter ((measurable_weight hv p).abs hs)
end Borel
end

/-! ## Named true fourfolds and the Borel comparison graph -/
section
open Stationary
variable {W S : Type*}

def rowEdges (L : S → Fin 4 → W) : Edges W := fun i j k => ∃ p a b d,
  a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ L p a = i ∧ L p b = j ∧ L p d = k

theorem rowEdges_symm (L : S → Fin 4 → W) : SymmetricEdges (rowEdges L) := by
  rintro i j k ⟨p,a,b,d,hab,had,hbd,ei,ej,ek⟩; exact ⟨p,b,a,d,hab.symm,hbd,had,ej,ei,ek⟩

theorem rowEdges_regular {L : S → Fin 4 → W} {v : W → ℝ} (h : ∀ p, Function.Injective (v ∘ L p)) :
    RegularEdges (rowEdges L) v := by
  rintro i j k ⟨p,a,b,d,_,had,hbd,rfl,rfl,rfl⟩
  exact div_ne_zero (sub_ne_zero.mpr ((h p).ne had)) (sub_ne_zero.mpr ((h p).ne hbd))

abbrev drawingEdges (D : Drawing W S) := rowEdges fun p => D.wire p

namespace CodeGraph
abbrev Base := Code × Keep.Bits
abbrev Site (z : Base) := {p : Cell // z.1.live p = true ∧ z.2 p = true}
abbrev label (x : Code) (p : Cell) (a : Role) : Flag := repOf x (p,a)

def edges (z : Base) := rowEdges fun p : Site z => label z.1 p.val

def reroot (g : Cell) (z : Base) : Base := (Code.shift g z.1, Keep.shift g z.2)
abbrev ref (z : Base) := root flagRank.toEmbedding (edges z)
abbrev u (z : Base) := unit flagRank.toEmbedding (edges z) z.1.vel
abbrev kept (z : Base) : Set (CodeLab.Live z.1) := {p | z.2 p.val = true}

theorem edges_iff (z : Base) (i j k : Flag) : edges z i j k ↔ ∃ p : Cell,
    z.1.live p = true ∧ z.2 p = true ∧ ∃ a b d : Role, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
    label z.1 p a = i ∧ label z.1 p b = j ∧ label z.1 p d = k := by
  constructor
  · rintro ⟨p,h⟩; exact ⟨p.val,p.property.1,p.property.2,h⟩
  · rintro ⟨p,hp,hb,h⟩; exact ⟨⟨p,hp,hb⟩,h⟩

theorem measurable_edge (i j k : Flag) : Measurable fun z => edges z i j k := by
  simp_rw [edges_iff]; refine .exists fun p => ?_
  have hb : Measurable fun z : Base => z.2 p := (measurable_pi_apply p).comp measurable_snd
  refine (((Code.continuous_live p).measurable.comp measurable_fst).eq_const true).and
    ((hb.eq_const true).and (.exists fun a => .exists fun b => .exists fun d => ?_))
  exact measurable_const.and (measurable_const.and (measurable_const.and (
    (((measurable_repOf (p,a)).comp measurable_fst).eq_const i).and (
    (((measurable_repOf (p,b)).comp measurable_fst).eq_const j).and (((measurable_repOf (p,d)).comp measurable_fst).eq_const k)))))

theorem measurable_ref (i : Flag) : Measurable fun z => ref z i := measurable_root measurable_edge ..
theorem measurable_u (i : Flag) : Measurable fun z => u z i :=
  measurable_unit measurable_edge _ (fun a => (Code.continuous_vel a).measurable.comp measurable_fst) i

/-- A Borel reading at a *role*, including the base-dependent name lookup. -/
theorem measurable_at_label {α : Type*} [MeasurableSpace α] (f : Base → Flag → α)
    (hf : ∀ i, Measurable fun z => f z i) (p : Cell) (a : Role) : Measurable fun z => f z (label z.1 p a) :=
  (measurable_from_prod_countable_left (f := fun t : Base × Flag => f t.1 t.2) hf).comp
    (measurable_id.prodMk ((measurable_repOf (p,a)).comp measurable_fst))

@[fun_prop] theorem measurable_reroot (g : Cell) : Measurable (reroot g) :=
  ((Code.continuous_shift g).measurable.comp measurable_fst).prodMk ((Keep.continuous_shift g).measurable.comp measurable_snd)

variable {z : Base} {gap : ℝ}

theorem names {x : Code} (V : Valid gap x) : NameLaw x := ⟨V.refl_iff,V.symm,@V.trans,@V.same_data⟩

theorem regular (V : Valid gap z.1) (hg : 0 < gap) : RegularEdges (edges z) z.1.vel := by
  apply rowEdges_regular; intro p a b he
  have e (c : Role) := (names V).same_data ((names V).same_repOf (i := (p.val,c)) p.property.1)
  exact V.role_of_vel_eq hg p.property.1 p.property.1 ((e a).2.2.1.trans (he.trans (e b).2.2.1.symm))

/-- Lift the actually visited indices of a critical cycle to parent names;
there are no conditions on unused indices (even on the empty code). -/
theorem closed_of_critical (V : Valid gap z.1) (hg : 0 < gap)
    (hc : ∀ {n} (c : ComparisonCycle (Rep z.1) n), ((CodeLab.drawing V hg).restrict (kept z)).CycleOn c →
      IsAlgebraic ℚ (c.period fun l => z.1.vel l)) : ClosedIn k₀ (edges z) z.1.vel := by
  intro n c H
  have rep (p : Site z) (a : Role) : isRep z.1 (label z.1 p a) := (names V).isRep_repOf p.property.1
  have hw (e) : isRep z.1 (c.wire e) := by obtain ⟨p,a,b,d,_,_,_,h,_,_⟩ := H e; exact h ▸ rep p a
  have ht (e) : isRep z.1 (c.third e) := by obtain ⟨p,a,b,d,_,_,_,_,_,h⟩ := H e; exact h ▸ rep p d
  let c' : ComparisonCycle (Rep z.1) n := ⟨fun e => ⟨_,hw e⟩, fun e => ⟨_,ht e⟩⟩
  apply mem_k₀.mpr (hc c' _); intro e
  obtain ⟨p,a,b,d,hab,had,hbd,hi,hj,hk⟩ := H e
  exact ⟨⟨⟨p.val,p.property.1⟩,p.property.2⟩,a,b,d,hab,had,hbd,Subtype.ext hi,Subtype.ext hj,Subtype.ext hk⟩

/-- New-lab name to old-lab name. The fallback on padded non-names is used
only for total readings; it imposes no equality on two unused components. -/
def old (g : Cell) (x : Code) (i : Flag) : Flag :=
  if isRep (Code.shift g x) i then repOf x (Code.moveFlag g i) else Code.moveFlag g i

theorem old_label {x : Code} (V : NameLaw x) (g : Cell) (p : Cell) (a : Role) (hp : x.live (g+p) = true) :
    old g x (label (Code.shift g x) p a) = label x (g+p) a := by
  rw [old,ite_eq_left ((V.shift g).isRep_repOf (i := (p,a)) hp)]; exact V.repOf_moveFlag_repOf g hp

theorem old_vel {x : Code} (V : NameLaw x) (g : Cell) (i : Flag) : x.vel (old g x i) = (Code.shift g x).vel i := by
  unfold old; split
  next h => exact (V.shiftRepEquiv_vel g ⟨i,h⟩).symm
  next => rfl

theorem old_off {x : Code} (V : NameLaw x) (g : Cell) (i : Flag) : (Code.shift g x).off i =
    x.off (old g x i) + x.vel (old g x i) * (g.1 : ℝ) - (g.2 : ℝ) := by
  unfold old; split
  next h => exact V.shiftRepEquiv_off g ⟨i,h⟩
  next => exact Code.shift_off ..

theorem old_edge (V : NameLaw z.1) (g : Cell) : ∀ ⦃i j k⦄, edges (reroot g z) i j k →
    edges z (old g z.1 i) (old g z.1 j) (old g z.1 k) := by
  rintro i j k ⟨p,a,b,d,hab,had,hbd,rfl,rfl,rfl⟩
  exact ⟨⟨g+p.val,p.property⟩,a,b,d,hab,had,hbd,(old_label V g _ a p.property.1).symm,
    (old_label V g _ b p.property.1).symm,(old_label V g _ d p.property.1).symm⟩

theorem old_connected (V : NameLaw z.1) (g : Cell) {i j : Flag} (h : Connected (edges (reroot g z)) i j) :
    Connected (edges z) (old g z.1 i) (old g z.1 j) := h.elim fun _ hp => ⟨_,hp.relabel _ (old_edge V g)⟩

theorem reroot_add (g h : Cell) (z : Base) : reroot g (reroot h z) = reroot (g+h) z :=
  Prod.ext (Code.shift_add ..).symm (add_vadd g h z.2).symm

/-- Equivalence of the components on genuine representatives, not equality
of the two labs' least indices. -/
theorem old_connected_iff (V : NameLaw z.1) (g : Cell) (i j : Rep (Code.shift g z.1)) :
    Connected (edges z) (old g z.1 i) (old g z.1 j) ↔ Connected (edges (reroot g z)) i.val j.val := by
  refine ⟨fun h => ?_,old_connected V g⟩
  have back (l : Rep (Code.shift g z.1)) : old (-g) (Code.shift g z.1) (old g z.1 l) = l := by
    have he : old g z.1 l = (V.shiftRepEquiv g l : Flag) := ite_eq_left l.property
    rw [he]
    have hr := (V.shiftRepEquiv g l).property
    rw [old,ite_eq_left (by simpa only [← Code.shift_add,neg_add_cancel,Code.shift_zero] using hr)]
    exact congrArg Subtype.val ((V.shiftRepEquiv g).symm_apply_apply l)
  have e : reroot (-g) (reroot g z) = z := by rw [reroot_add,neg_add_cancel]; exact Prod.ext (Code.shift_zero _) (zero_vadd Cell _)
  have hh := old_connected (z := reroot g z) (V.shift g) (-g) (i := old g z.1 i) (j := old g z.1 j) (e.symm ▸ h)
  change Connected _ (old (-g) (Code.shift g z.1) (old g z.1 i)) (old (-g) (Code.shift g z.1) (old g z.1 j)) at hh
  rwa [back,back] at hh

variable {K : Subfield ℝ}

theorem closed_reroot (V : NameLaw z.1) (g : Cell) (hc : ClosedIn K (edges z) z.1.vel) :
    ClosedIn K (edges (reroot g z)) (Code.shift g z.1).vel := by
  intro n c h
  let c' : ComparisonCycle Flag n := ⟨old g z.1 ∘ c.wire, old g z.1 ∘ c.third⟩
  simpa only [ComparisonCycle.period,ComparisonCycle.gain,ComparisonCycle.target,c',Function.comp_apply,old_vel V] using
    hc c' (fun e => old_edge V g (h e))

/-- Use `a` as reference for comparing the two normalizations. The same
positive real factor works for **every** wire in its (new-lab) component.
The remaining ratios are individual nonzero elements of the public field. -/
def factor (g : Cell) (z : Base) (a : Flag) : ℝ := u (reroot g z) a / u z (old g z.1 a)

theorem factor_pos (V : Valid gap z.1) (hg : 0 < gap) (g : Cell) (a : Flag) : 0 < factor g z a :=
  div_pos (unit_pos _ (regular (z := reroot g z) (V.shift g) hg) _) (unit_pos _ (regular V hg) _)

theorem factor_ratio (V : Valid gap z.1) (hg : 0 < gap) (hc : ClosedIn K (edges z) z.1.vel)
    (g : Cell) {a i : Flag} (h : Connected (edges (reroot g z)) a i) : factor g z i / factor g z a ∈ K := by
  have A : Normalized K (edges z) z.1.vel (u z) := normalized_unit _ (rowEdges_symm _) hc
  have B := normalized_unit flagRank.toEmbedding (rowEdges_symm _) (closed_reroot (names V) g hc)
  apply ratio_mem (u := u z ∘ old g z.1) (u' := u (reroot g z)) h (regular (z := reroot g z) (V.shift g) hg)
    (fun i => (unit_pos _ (regular V hg) _).ne') (fun i => (unit_pos _ (regular (z := reroot g z) (V.shift g) hg) i).ne') _ B
  intro i j k he
  simpa only [coeff,gain,old_vel (names V),Function.comp_apply,reroot] using A (old_edge (names V) g he)
end CodeGraph
end

/-! ## The homogeneous handoff, in the actual lab -/
section
variable {W S : Type*} {K : Subfield ℝ} {D : Drawing W S}

abbrev Col := Fin 3 → ℝ

def labCol (v h : W → ℝ) (i : W) : Col := ![1,v i,h i]
def column (v h u : W → ℝ) (i : W) : Col := u i • labCol v h i

/-- A single normalization for a drawing. Further restrictions may use
these very same units, without choosing paths in the new, smaller graph. -/
structure Scale (K : Subfield ℝ) (D : Drawing W S) where
  u : W → ℝ
  pos : ∀ i, 0 < u i
  normalized : Normalized K (drawingEdges D) D.v u

namespace Scale
def rooted (D : Drawing W S) (r : W ↪ ℕ) (hc : ClosedIn K (drawingEdges D) D.v) : Scale K D :=
  ⟨unit r _ D.v, unit_pos r (rowEdges_regular D.transverse),normalized_unit r (rowEdges_symm _) hc⟩

variable (N : Scale K D)
abbrev C (i : W) := column D.v D.h N.u i

/-- The normalized signed comparison as an actual unit of the public field. -/
def coeffUnit {i j k : W} (e : drawingEdges D i j k) : Kˣ :=
  Units.mk0 ⟨coeff D.v N.u i j k,N.normalized e⟩ fun h =>
    coeff_ne (rowEdges_regular D.transverse) (fun l => (N.pos l).ne') e (congrArg Subtype.val h)

@[simp] theorem val_coeffUnit {i j k : W} (e : drawingEdges D i j k) :
    ((N.coeffUnit e : K) : ℝ) = coeff D.v N.u i j k := rfl

theorem rowEdge (p : S) {a b d : Fin 4} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    drawingEdges D (D.wire p a) (D.wire p b) (D.wire p d) := ⟨p,a,b,d,hab,had,hbd,rfl,rfl,rfl⟩

/-- The unscaled equality includes *all three* coordinates, in particular the
moving lab intercept. This checks the sign of the second coefficient too. -/
theorem lab_row (D : Drawing W S) (p : S) (a b d : Fin 4) (hbd : b ≠ d) :
    labCol D.v D.h (D.wire p a) = gain D.v (D.wire p a) (D.wire p b) (D.wire p d) • labCol D.v D.h (D.wire p b) +
      gain D.v (D.wire p a) (D.wire p d) (D.wire p b) • labCol D.v D.h (D.wire p d) := by
  have hd := sub_ne_zero.mpr ((D.transverse p).ne hbd)
  have hb := sub_ne_zero.mpr ((D.transverse p).ne hbd.symm)
  have H (j) : D.h (D.wire p j) = (D.pos p).2 - D.v (D.wire p j) * (D.pos p).1 := by linarith only [D.inc p j]
  funext t; fin_cases t <;> simp [labCol,gain,H] <;> field_simp [hd,hb] <;> ring

/-- Any ordered base pair on the pencil. The *same* wire units work in all rows. -/
theorem row (p : S) (a b d : Fin 4) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    N.C (D.wire p a) = (N.coeffUnit (rowEdge p hab had hbd) : K) • N.C (D.wire p b) +
      (N.coeffUnit (rowEdge p had hab hbd.symm) : K) • N.C (D.wire p d) := by
  simp only [C,column,Subfield.smul_def,val_coeffUnit,smul_smul,coeff,div_mul_cancel₀ _ (N.pos _).ne']
  rw [lab_row D p a b d hbd,smul_add,smul_smul,smul_smul,mul_comm (N.u _) (gain ..),mul_comm (N.u _) (gain ..)]

/-- Two tests at each fourfold, with common base roles 0 and 1. -/
def output (o : Fin 2) : Fin 4 := ![2,3] o

theorem output_ne_zero (o : Fin 2) : output o ≠ 0 := by fin_cases o <;> decide
theorem output_ne_one (o : Fin 2) : output o ≠ 1 := by fin_cases o <;> decide

def left (p : S) (o : Fin 2) : Kˣ := N.coeffUnit (rowEdge p (output_ne_zero o) (output_ne_one o) (by decide))
def right (p : S) (o : Fin 2) : Kˣ := N.coeffUnit (rowEdge p (output_ne_one o) (output_ne_zero o) (by decide))

theorem laws (p : S) (o : Fin 2) : N.C (D.wire p (output o)) =
    (N.left p o : K) • N.C (D.wire p 0) + (N.right p o : K) • N.C (D.wire p 1) :=
  N.row p _ _ _ (output_ne_zero o) (output_ne_one o) (by decide)
end Scale

/-- Basis chart on the actual name span (also valid before the finite-rank pass). -/
abbrev NameSpan (K : Subfield ℝ) (X : W → Col) := span K (Set.range X)

variable {I : Type*} {X : W → Col}

namespace CodeGraph
open Process Stationary
variable {z : Base} {gap : ℝ}

/-- The version on a fixed ambient set of indices, with no edges on padding. -/
def drawing (V : Valid gap z.1) (hg : 0 < gap) : Drawing Flag (Site z) where
  wire p := ((CodeLab.drawing V hg).wire ⟨p.val,p.property.1⟩).trans (Function.Embedding.subtype _)
  v := z.1.vel
  h := z.1.off
  pos p := z.1.pos p
  inc p := (CodeLab.drawing V hg).inc ⟨p.val,p.property.1⟩
  transverse p := (CodeLab.drawing V hg).transverse ⟨p.val,p.property.1⟩

def scale (V : Valid gap z.1) (hg : 0 < gap) (hc : ClosedIn K (edges z) z.1.vel) : Scale K (drawing V hg) :=
  Scale.rooted _ flagRank.toEmbedding hc

abbrev C (z : Base) := column z.1.vel z.1.off (u z)

theorem measurable_C (i : Flag) : Measurable fun z => C z i := by
  apply Measurable.of_eval; intro a
  fin_cases a
  · exact (measurable_u i).mul measurable_const
  · exact (measurable_u i).mul ((Code.continuous_vel i).measurable.comp measurable_fst)
  · exact (measurable_u i).mul ((Code.continuous_off i).measurable.comp measurable_fst)
end CodeGraph
end

/-! ## One camera and its change of lab -/
section
variable {W S I : Type*} {K : Subfield ℝ} {D : Drawing W S} {X : W → Col}

/-- Homogeneous lab translation; the constant `−g_y` multiplies coordinate 0. -/
def shear (t y : ℝ) : Col ≃ₗ[ℝ] Col where
  toFun x := ![x 0,x 1,x 2 + x 1*t - x 0*y]
  invFun x := ![x 0,x 1,x 2 - x 1*t + x 0*y]
  left_inv x := by funext d; fin_cases d <;> simp; ring
  right_inv x := by funext d; fin_cases d <;> simp; ring
  map_add' x z := by funext d; fin_cases d <;> simp; ring
  map_smul' c x := by funext d; fin_cases d <;> simp; ring

theorem span_rescale {A : Type*} [AddCommGroup A] [Module K A] (c : I → Kˣ) (x : I → A) :
    span K (Set.range fun j => (c j : K) • x j) = span K (Set.range x) := by
  apply le_antisymm <;> apply span_le.mpr <;> rintro _ ⟨j,rfl⟩
  · exact smul_mem _ _ (subset_span ⟨j,rfl⟩)
  · have h := smul_mem (span K (Set.range fun j => (c j : K) • x j)) (((c j)⁻¹ : Kˣ) : K) (subset_span ⟨j,rfl⟩)
    change x j ∈ span K _
    simpa only [smul_smul,Units.inv_mul,one_smul] using h

namespace CodeGraph
variable {z : Base} {gap : ℝ}

theorem shear_lab (V : NameLaw z.1) (g : Cell) (i : Flag) :
    shear (g.1 : ℝ) (g.2 : ℝ) (labCol z.1.vel z.1.off (old g z.1 i)) = labCol (Code.shift g z.1).vel (Code.shift g z.1).off i := by
  funext d; fin_cases d <;> simp [shear,labCol,old_off V,← old_vel V]

/-- The bit/name pullback changes both the path units and the lab intercept. -/
theorem shift_column (V : Valid gap z.1) (hg : 0 < gap) (g : Cell) (i : Flag) :
    C (reroot g z) i = factor g z i • shear (g.1 : ℝ) (g.2 : ℝ) (C z (old g z.1 i)) := by
  unfold C column; rw [map_smul,shear_lab (names V),smul_smul, factor,div_mul_cancel₀ _ (unit_pos _ (regular V hg) _).ne']; rfl

/-- Real lab shear times **one** common positive real factor. Restriction of
scalars here is linear over `K`, never semilinear. -/
def transport (V : Valid gap z.1) (hg : 0 < gap) (g : Cell) (a : Flag) : Col ≃ₗ[K] Col :=
  ((shear (g.1 : ℝ) (g.2 : ℝ)).trans (LinearEquiv.smulOfUnit (Units.mk0 _ (factor_pos V hg g a).ne'))).restrictScalars K

theorem transport_column (V : Valid gap z.1) (hg : 0 < gap) (hc : ClosedIn K (edges z) z.1.vel)
    (g : Cell) {a i : Flag} (hi : Connected (edges (reroot g z)) a i) :
    ∃ c : Kˣ, C (reroot g z) i = (c : K) • transport (K := K) V hg g a (C z (old g z.1 i)) := by
  let f := factor g z
  have h : f i / f a ≠ 0 := div_ne_zero (factor_pos V hg g i).ne' (factor_pos V hg g a).ne'
  let c : K := ⟨_,factor_ratio V hg hc g hi⟩
  refine ⟨Units.mk0 c (fun he => h (congrArg Subtype.val he)),?_⟩
  change _ = (f i / f a) • (f a • shear _ _ _)
  rw [smul_smul,div_mul_cancel₀ _ (factor_pos V hg g a).ne',shift_column V hg]

/-- This is equality of the full `K`-spans under the *same* map, even for
infinite lists or a later subrecord disconnected by deleting rows. -/
theorem map_nameSpan (V : Valid gap z.1) (hg : 0 < gap) (hc : ClosedIn K (edges z) z.1.vel)
    (g : Cell) (a : Flag) (l : I → Flag) (hl : ∀ j, Connected (edges (reroot g z)) a (l j)) :
    (NameSpan K (fun j => C z (old g z.1 (l j)))).map (transport V hg g a).toLinearMap =
      NameSpan K (C (reroot g z) ∘ l) := by
  choose c h using fun j => transport_column V hg hc g (hl j)
  simp only [NameSpan,Submodule.map_span,← Set.range_comp,Function.comp_def,fun j => h j,span_rescale]
  rfl
end CodeGraph
end

/-! ## First descent rank: the public interpolation system -/
section
variable {W S A : Type*} {D : Drawing W S} {K : Subfield ℝ} (N : Scale K D)

namespace Scale
/-- The scalar matrix on normalized numerators; it is *not* the motion matrix. -/
def interp : Matrix (S × Fin 2) W K := by
  classical exact fun (p,o) => Pi.single (D.wire p (output o)) 1 - Pi.single (D.wire p 0) (N.left p o : K) -
    Pi.single (D.wire p 1) (N.right p o : K)

variable [Fintype W]

theorem mem_ker_interp (x : W → K) : x ∈ ker N.interp.mulVecLin ↔ ∀ p o,
    x (D.wire p (output o)) = (N.left p o : K) * x (D.wire p 0) + (N.right p o : K) * x (D.wire p 1) := by
  classical
  change N.interp *ᵥ x = 0 ↔ _
  simp only [funext_iff,Prod.forall,mulVec,interp,sub_dotProduct,single_dotProduct,one_mul,Pi.zero_apply]
  exact forall₂_congr fun _ _ => by rw [sub_sub,sub_eq_zero]

/-- Linear injection into the offset slots (the angular slots are zero). -/
def offsetLift : (W → ℝ) →ₗ[ℝ] (W × Fin 2 → ℝ) where
  toFun x t := if t.2 = 0 then x t.1 / N.u t.1 else 0
  map_add' x y := by funext t; by_cases h : t.2 = 0 <;> simp [add_div,h]
  map_smul' a x := by funext t; by_cases h : t.2 = 0 <;> simp [mul_div_assoc,h]

omit [Fintype W] in
theorem offsetLift_injective : Function.Injective N.offsetLift := by
  intro x y e; funext i
  exact (div_left_inj' (N.pos i).ne').mp (congrFun e (i,0))

private theorem affine_of_two (v m : Fin 4 → ℝ) (hv : v 0 ≠ v 1)
    (H : ∀ o, m (output o) = gain v (output o) 0 1 * m 0 + gain v (output o) 1 0 * m 1) :
    ∃ b a : ℝ, ∀ j, m j = b + a*v j := by
  let a := (m 1-m 0)/(v 1-v 0)
  refine ⟨m 0-a*v 0,a,fun j => ?_⟩
  have f (o : Fin 2) : m (output o) = m 0 - a*v 0 + a*v (output o) := by
    rw [H]; dsimp only [a,gain]; field_simp [sub_ne_zero.mpr hv,sub_ne_zero.mpr hv.symm]; ring
  fin_cases j
  · change m 0 = m 0 - a*v 0 + a*v 0; ring
  · change m 1 = m 0 - a*v 0 + a*v 1; dsimp only [a]; field_simp [sub_ne_zero.mpr hv.symm]; ring
  · exact f 0
  · exact f 1

/-- Real scalar extension of the two laws, not four independent copies of
the incidence equations. Unscaling cancels the *target* units. -/
theorem offsetLift_mem {x : W → ℝ} (H : ∀ p o, x (D.wire p (output o)) =
    ((N.left p o : K) : ℝ)*x (D.wire p 0) + ((N.right p o : K) : ℝ)*x (D.wire p 1)) :
    N.offsetLift x ∈ ker (Gram.fourJacobian D.wire D.v (fun p => (D.pos p).1)).mulVecLin := by
  apply (Gram.mem_ker_fourJacobian_iff _ _ _ _ (fun p => (D.transverse p).ne (by decide))).2
  intro p
  let m (a : Fin 4) := x (D.wire p a) / N.u (D.wire p a)
  obtain ⟨b,a,ha⟩ := affine_of_two (D.v ∘ D.wire p) m ((D.transverse p).ne (by decide)) (by
    intro o; dsimp only [m]; rw [H p o]
    change (coeff D.v N.u _ _ _ * _ + coeff D.v N.u _ _ _ * _) / _ = _
    simp only [coeff,gain,Function.comp_apply]
    field_simp [fun i => (N.pos i).ne'])
  exact ⟨b,a,fun j => by simpa [offsetLift,m] using ha j⟩

/-- Independence of a scalar solution basis survives realification in the
finite wire coordinates. An injective real test map thus bounds the public
nullity (without identifying `K`-rank with rank of the real camera). -/
theorem interp_nullity_le_of_lift {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : (W → ℝ) →ₗ[ℝ] V) (inj : Function.Injective F) (J : Submodule ℝ V) [FiniteDimensional ℝ J]
    (lifted : ∀ x : W → ℝ, (∀ p o, x (D.wire p (output o)) = ((N.left p o : K) : ℝ)*x (D.wire p 0) +
      ((N.right p o : K) : ℝ)*x (D.wire p 1)) → F x ∈ J) : finrank K (ker N.interp.mulVecLin) ≤ finrank ℝ J := by
  let U := ker N.interp.mulVecLin
  let B := finBasis K U
  let f j := algebraMap K ℝ ∘ (B j).val
  have ind : LinearIndependent ℝ f := linearIndependent_algebraMap_comp_iff.mpr
    (B.linearIndependent.map' U.subtype U.ker_subtype)
  have mem (j) : F (f j) ∈ J := by
    apply lifted; intro p o
    exact congrArg (algebraMap K ℝ) ((N.mem_ker_interp _).1 (B j).property p o) |>.trans (by simp [f]; rfl)
  let z j : J := ⟨_,mem j⟩
  have li : LinearIndependent ℝ z := LinearIndependent.of_comp (f := J.subtype)
    (ind.map' F (ker_eq_bot.mpr inj))
  simpa only [Fintype.card_fin] using li.fintype_card_le_finrank

/-- Zero angular motions in the ordinary physical lab. -/
theorem interp_nullity_le : finrank K (ker N.interp.mulVecLin) ≤
    Gram.nullity (Gram.fourJacobian D.wire D.v fun p => (D.pos p).1) :=
  N.interp_nullity_le_of_lift N.offsetLift N.offsetLift_injective _ fun _ => N.offsetLift_mem

variable [AddCommGroup A] [Module K A]

/-- Vector-valued elimination over `K`: evaluation on all columns injects
the dual of their `K`-span into the scalar interpolation kernel. -/
theorem span_le_interp (X : W → A) (laws : ∀ p o, X (D.wire p (output o)) =
    (N.left p o : K) • X (D.wire p 0) + (N.right p o : K) • X (D.wire p 1)) :
    finrank K (span K (Set.range X)) ≤ finrank K (ker N.interp.mulVecLin) := by
  let U := span K (Set.range X)
  let x i : U := ⟨X i,subset_span ⟨i,rfl⟩⟩
  let f : Module.Dual K U →ₗ[K] (W → K) := LinearMap.pi fun i => LinearMap.applyₗ (R := K) (x i)
  have mem (φ : Module.Dual K U) : f φ ∈ ker N.interp.mulVecLin := by
    apply (N.mem_ker_interp _).2; intro p o
    have e : x (D.wire p (output o)) = (N.left p o : K) • x (D.wire p 0) + (N.right p o : K) • x (D.wire p 1) := Subtype.ext (laws p o)
    exact congrArg φ e |>.trans (by rw [map_add,map_smul,map_smul]; rfl)
  have inj : Function.Injective f := ker_eq_bot.mp (ker_eq_bot'.mpr (by
    intro φ h; ext v
    obtain ⟨v,hv⟩ := v
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun K).mp hv
    have he : ∑ i, c i • x i = (⟨v,hv⟩ : U) := Subtype.ext (by simpa [x] using hc)
    rw [← he,map_sum]; simp only [map_smul,show ∀ i, φ (x i) = 0 from congrFun h,smul_zero,Finset.sum_const_zero]; rfl))
  have le := finrank_le_finrank_of_injective (f := f.codRestrict _ mem) (fun _ _ e => inj (congrArg Subtype.val e))
  simpa only [Subspace.dual_finrank_eq] using le

/-- The actual normalized homogeneous columns, not just their real span. -/
theorem nameSpan_le_nullity : finrank K (NameSpan K N.C) ≤ Gram.nullity (Gram.fourJacobian D.wire D.v fun p => (D.pos p).1) :=
  (N.span_le_interp N.C N.laws).trans N.interp_nullity_le
end Scale
end

/-! ## Apply descent to an actual peeled incidence template -/
section
variable {W S I T : Type*} {K : Subfield ℝ}

/-- Pull a table back along its *actual* site and wire names. -/
def pullDrawing (D : Drawing W S) (s : T → S) (w : I → W) (L : T → Fin 4 ↪ I)
    (role : ∀ p j, w (L p j) = D.wire (s p) j) : Drawing I T where
  wire := L
  v := D.v ∘ w
  h := D.h ∘ w
  pos := D.pos ∘ s
  inc p j := by simpa only [Function.comp_apply,role] using D.inc (s p) j
  transverse p := by simpa only [Function.comp_def,role] using D.transverse (s p)

def Scale.pull {D : Drawing W S} (N : Scale K D) (s : T → S) (w : I → W) (L : T → Fin 4 ↪ I) (role) :
    Scale K (pullDrawing D s w L role) where
  u := N.u ∘ w
  pos i := N.pos (w i)
  normalized := by
    rintro i j k ⟨p,a,b,d,hab,had,hbd,rfl,rfl,rfl⟩
    change coeff D.v N.u (w (L p a)) (w (L p b)) (w (L p d)) ∈ K
    rw [role,role,role]; exact N.normalized (Scale.rowEdge _ hab had hbd)

theorem role_connected (D : Drawing W S) (p : S) (a b : Fin 4) :
    Connected (drawingEdges D) (D.wire p a) (D.wire p b) := by
  by_cases e : a = b; · exact e ▸ Connected.refl _
  have aux : ∀ i j : Fin 4, ∃ k : Fin 4, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k,hk,hl⟩ := aux a b; exact .edge (Scale.rowEdge p e hk hl)

/-- If the color of a wire is constant on every *whole* pencil, independently
varying the offsets by color costs that many dimensions in the actual lab. -/
theorem colors_le_nullity {J : Type*} [Fintype W] [Fintype J] (D : Drawing W S) (f : W → J)
    (onto : Function.Surjective f) (mono : ∀ p j, f (D.wire p j) = f (D.wire p 0)) :
    Fintype.card J ≤ Gram.nullity (Gram.fourJacobian D.wire D.v fun p => (D.pos p).1) := by
  let F : (J → ℝ) →ₗ[ℝ] (W × Fin 2 → ℝ) :=
    { toFun := fun x t => if t.2 = 0 then x (f t.1) else 0
      map_add' := fun x y => by funext t; by_cases h : t.2 = 0 <;> simp [h]
      map_smul' := fun a x => by funext t; by_cases h : t.2 = 0 <;> simp [h] }
  let U := ker (Gram.fourJacobian D.wire D.v (fun p => (D.pos p).1)).mulVecLin
  have mem (x : J → ℝ) : F x ∈ U := by
    apply (Gram.mem_ker_fourJacobian_iff _ _ _ _ (fun p => (D.transverse p).ne (by decide))).2
    exact fun p => ⟨x (f (D.wire p 0)),0,fun j => by simp [F,mono]⟩
  have inj : Function.Injective (F.codRestrict U mem) := by
    intro x y e; funext j; obtain ⟨i,rfl⟩ := onto j
    exact congrFun (congrArg Subtype.val e) (i,0)
  simpa only [Module.finrank_pi] using finrank_le_finrank_of_injective inj

namespace Crop
open CodeGraph

/-- The already post-critical record. Any later keep bits select rows *of*
this parent, not a graph on which we recompute the normalizations. -/
abbrev parent (x : Code) : Base := (x, fun _ => true)
abbrev read (x : Code) (i : Flag) := C (parent x) (repOf x i)
abbrev color (x : Code) (p : Cell) := ref (parent x) (label x p 0)

variable {x : Code} {n : ℕ} {S₀ : Finset Cell} {gap B θ : ℝ}

abbrev Wire (n : ℕ) (x : Code) (S₀ : Finset Cell) := ↥(Core.names (Core.table n x) S₀)

def tableDrawing (V : Valid gap x) (hg : 0 < gap) (hS : S₀ ⊆ Core.liveRows n x) : Drawing (Wire n x S₀) S₀ :=
  pullDrawing (drawing (z := parent x) V hg) (fun p => ⟨p.val,(Core.mem_liveRows.mp (hS p.property)).2,rfl⟩)
    Subtype.val (Core.label V hS) (fun _ _ => rfl)

def tableScale (V : Valid gap x) (hg : 0 < gap) (hc : ClosedIn K (edges (parent x)) x.vel)
    (hS : S₀ ⊆ Core.liveRows n x) : Scale K (tableDrawing V hg hS) :=
  (scale V hg hc).pull _ _ _ (fun _ _ => rfl)

/-- Rank of this one *finite* physical Jacobian, not of the full-flag system. -/
theorem gram_bound (h : Core.Pass gap B θ n x) (hg : 0 < gap) (hB : 0 < B) (hθ : 0 < θ) :
    let D := tableDrawing h.1 hg (Core.crop_sub hθ.le n x (gap := gap) (B := B))
    Gram.nullity (Gram.fourJacobian D.wire D.v fun p => (D.pos p).1) ≤ Core.rankBound gap B θ := by
  let hs := Core.crop_sub hθ.le n x (gap := gap) (B := B)
  let C := Core.flagCore h.1 hs 0
  have ht : C.time = fun p : Core.crop gap B θ n x => (x.pos p).1 := by
    funext p; simp [C,Motion.FlagCore.time,Core.flagCore]
  have H := Core.translated_nullity h hg hB hθ 0
  dsimp only at H
  rw [ht, funext (Core.core_speed h.1 hs 0)] at H
  exact H

theorem finite_list (V : Valid gap x) (hg : 0 < gap) (hc : ClosedIn K (edges (parent x)) x.vel)
    (hB : 0 < B) (hθ : 0 < θ) (l : I → Flag) (hl : ∀ j, (l j).1 ∈ Core.crop gap B θ n x) :
    finrank K (NameSpan K (read x ∘ l)) ≤ Core.rankBound gap B θ := by
  classical
  by_cases h : Core.Pass gap B θ n x
  · let S₀ := Core.crop gap B θ n x
    have hS : S₀ ⊆ Core.liveRows n x := Core.crop_sub hθ.le ..
    let N := tableScale V hg hc hS
    let pick (j : I) := Core.label V hS ⟨(l j).1,hl j⟩ (l j).2
    have hr : NameSpan K (read x ∘ l) ≤ NameSpan K N.C := span_mono fun _ ⟨j,hj⟩ => ⟨pick j,hj⟩
    have := Module.Finite.span_of_finite K (Set.finite_range N.C)
    exact (finrank_mono hr).trans (N.nameSpan_le_nullity.trans (gram_bound h hg hB hθ))
  · have : IsEmpty I := ⟨fun j => Finset.notMem_empty _ (Core.crop_of_fail h ▸ hl j)⟩
    unfold NameSpan; rw [Set.range_eq_empty,span_empty,finrank_bot]; exact Nat.zero_le _

theorem ref_role (V : Valid gap x) (hg : 0 < gap) {p : Cell} (hp : x.live p = true) (a : Role) :
    ref (parent x) (label x p a) = color x p := root_eq_of_connected _ (rowEdges_symm _)
      (role_connected (drawing (z := parent x) V hg) ⟨p,hp,rfl⟩ a 0)

theorem color_count (hg : 0 < gap) (hB : 0 < B) (hθ : 0 < θ) (n : ℕ) (x : Code) :
    ((Core.crop gap B θ n x).image (color x)).card ≤ Core.rankBound gap B θ := by
  classical
  by_cases h : Core.Pass gap B θ n x
  · let S₀ := Core.crop gap B θ n x
    have hS : S₀ ⊆ Core.liveRows n x := Core.crop_sub hθ.le ..
    let D := tableDrawing h.1 hg hS
    let c (i : Wire n x S₀) := ref (parent x) i.val
    let f (i : Wire n x S₀) : Set.range c := ⟨_,Set.mem_range_self i⟩
    have mono (p : S₀) (a : Role) : f (D.wire p a) = f (D.wire p 0) :=
      Subtype.ext (ref_role h.1 hg (Core.mem_liveRows.mp (hS p.property)).2 a)
    have H := colors_le_nullity D f (fun ⟨_,i,hi⟩ => ⟨i,Subtype.ext hi⟩) mono
    have incl (i : S₀.image (color x)) : i.val ∈ Set.range c := by
      obtain ⟨p,hp,e⟩ := Finset.mem_image.mp i.property; exact ⟨D.wire ⟨p,hp⟩ 0,e⟩
    let emb (i : S₀.image (color x)) : Set.range c := ⟨_,incl i⟩
    have hc := Fintype.card_le_of_injective emb (fun i j e => Subtype.ext (congrArg (fun a : Set.range c => a.val) e))
    rw [Fintype.card_coe] at hc; exact hc.trans (H.trans (gram_bound h hg hB hθ))
  · simp [Core.crop_of_fail h]
end Crop
end

/-! ## Countable public-field rank tests -/

variable {I Ω : Type*} {K : Subfield ℝ}

variable {k : Subfield ℝ} {m : ℕ}

/-- An ordered basis *from the names*. The padded zero cannot occur in a
nonempty independent tuple. -/
def BasisTest (k : Subfield ℝ) (x : I → Col) (b : Fin m → I) : Prop :=
  LinearIndependent k (x ∘ b) ∧ ∀ i, ∃ c : Fin m → k, Fintype.linearCombination k (x ∘ b) c = x i

theorem basisTest_iff (x : I → Col) : (∃ b : Fin m → I, BasisTest k x b) ↔
    FiniteDimensional k (NameSpan k x) ∧ finrank k (NameSpan k x) = m := by
  rw [Motion.basis_criterion]
  simp only [BasisTest,← Set.range_comp,mem_span_range_iff_exists_fun,Fintype.linearCombination_apply]

section
variable [MeasurableSpace Ω] [Countable k] {X : Ω → I → Col}

omit [Countable k] in
theorem measurable_combination {B : Ω → Fin m → Col} (hB : ∀ j, Measurable fun z => B z j) (c : Fin m → k) :
    Measurable fun z => Fintype.linearCombination k (B z) c := by
  simp only [Fintype.linearCombination_apply]
  exact Finset.measurable_sum _ fun j _ => (hB j).const_smul (c j : ℝ)

theorem measurable_basisTest [Countable I] (hX : ∀ i, Measurable fun z => X z i) (b : Fin m → I) :
    Measurable fun z => BasisTest k (X z) b := by
  let S z := Fintype.linearCombination k (X z ∘ b)
  have ms c : Measurable fun z => S z c := measurable_combination (fun j => hX (b j)) c
  simp only [BasisTest,linearIndependent_iff_injective_fintypeLinearCombination,Function.Injective]
  exact (Measurable.forall fun a => .forall fun c => ((ms a).eq (ms c)).imp measurable_const).and
    (.forall fun i => .exists fun c => (ms c).eq (hX i))
end

def Spanned (K : Subfield ℝ) (r : ℕ) (X : I → Col) : Prop := ∃ m ≤ r, ∃ b : Fin m → I, BasisTest K X b

theorem spanned_iff (r : ℕ) (X : I → Col) : Spanned K r X ↔
    FiniteDimensional K (NameSpan K X) ∧ finrank K (NameSpan K X) ≤ r := by
  simp only [Spanned,basisTest_iff]
  exact ⟨fun ⟨_,h,hf,e⟩ => ⟨hf,e.trans_le h⟩,fun ⟨hf,h⟩ => ⟨_,h,hf,rfl⟩⟩

theorem measurable_spanned [Countable I] [Countable K] [MeasurableSpace Ω] (r : ℕ) {X : Ω → I → Col}
    (hX : ∀ i, Measurable fun ω => X ω i) : Measurable fun ω => Spanned K r (X ω) :=
  .exists fun _ => measurable_const.and (.exists fun b => measurable_basisTest hX b)
end E101.Periods
