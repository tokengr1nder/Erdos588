/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Field.PeriodsTests

@[expose] public noncomputable section

/-! # Borel single-component crops and their translated tests

Find the first parent color carrying at least `1/(rankBound+1)` of the
*one* passing core. No equivariance of this finite selection is needed.
In the translated lab the reference name and path for every wire may
change. Transfer rank using the single-component span isomorphism.
-/
namespace E101.Periods.Crop
section
open Process CodeGraph Module MeasureTheory Finset
variable {gap B θ : ℝ} {K : Subfield ℝ}

private theorem measurable_parent : Measurable parent := measurable_id.prodMk measurable_const

theorem measurable_read (i : Flag) : Measurable fun x => read x i :=
  (measurable_at_label C measurable_C i.1 i.2).comp measurable_parent

theorem measurable_color (p : Cell) : Measurable fun x => color x p :=
  (measurable_at_label ref measurable_ref p 0).comp measurable_parent

def fiber (n : ℕ) (x : Code) (c : Flag) : Finset Cell :=
  (Core.crop gap B θ n x).filter fun p => color x p = c

theorem measurable_fiber (n : ℕ) (c : Flag) : Measurable (fun x => fiber (gap := gap) (B := B) (θ := θ) n x c) := by
  apply measurable_finset_iff.mpr; intro p; simp only [fiber,mem_filter]
  exact ((measurable_finset_iff.mp (Core.measurable_crop gap B θ n)) p).and ((measurable_color p).eq_const c)

theorem exists_heavy (hg : 0 < gap) (hB : 0 < B) (hθ : 0 < θ) (n : ℕ) (x : Code) : ∃ k : ℕ,
    (Core.crop gap B θ n x).card ≤ (Core.rankBound gap B θ + 1)*(fiber (gap := gap) (B := B) (θ := θ) n x (flagRank.symm k)).card := by
  classical
  let s := Core.crop gap B θ n x
  let t := s.image (color x)
  by_cases h : s.Nonempty
  · obtain ⟨c,_,hm⟩ := heavy_fiber s t (h.image _) (color x) fun p hp => mem_image_of_mem _ hp
    refine ⟨flagRank c,?_⟩; rw [flagRank.symm_apply_apply]
    exact hm.trans (Nat.mul_le_mul_right _ ((color_count hg hB hθ n x).trans (Nat.le_succ _)))
  · exact ⟨0,by change s.card ≤ _; simp [not_nonempty_iff_eq_empty.mp h]⟩

variable (hg : 0 < gap) (hB : 0 < B) (hθ : 0 < θ)

def heavy (n : ℕ) (x : Code) : Flag := flagRank.symm (Nat.find (exists_heavy hg hB hθ n x))

def selected (n : ℕ) (x : Code) : Finset Cell := fiber (gap := gap) (B := B) (θ := θ) n x (heavy hg hB hθ n x)

theorem selected_size (n : ℕ) (x : Code) : (Core.crop gap B θ n x).card ≤
    (Core.rankBound gap B θ + 1)*(selected hg hB hθ n x).card := Nat.find_spec (exists_heavy hg hB hθ n x)

theorem selected_sub (n : ℕ) (x : Code) : selected hg hB hθ n x ⊆ Core.crop gap B θ n x := filter_subset ..

theorem measurable_heavy (n : ℕ) : Measurable (heavy hg hB hθ n) := by
  apply (measurable_of_countable flagRank.symm).comp
  apply measurable_find (exists_heavy hg hB hθ n); intro k
  exact measurableSet_le ((measurable_of_countable Finset.card).comp (Core.measurable_crop ..))
    (measurable_const.mul ((measurable_of_countable Finset.card).comp (measurable_fiber n (flagRank.symm k))))

theorem measurable_selected (n : ℕ) : Measurable (selected hg hB hθ n) := by
  apply measurable_finset_iff.mpr; intro p; simp only [selected,fiber,mem_filter]
  exact ((measurable_finset_iff.mp (Core.measurable_crop ..)) p).and ((measurable_color p).eq (measurable_heavy hg hB hθ n))

abbrev Test := (m : ℕ) × (Fin m → Flag)
def cells (q : Test) := List.ofFn fun i => (q.2 i).1

def Good (K : Subfield ℝ) (r : ℕ) (q : Test) (x : Code) : Prop :=
  (∀ i j, ref (parent x) (repOf x (q.2 i)) = ref (parent x) (repOf x (q.2 j))) ∧ Spanned K r (read x ∘ q.2)

theorem measurable_good [Countable K] (r : ℕ) (q : Test) : Measurable (Good K r q) := by
  have m (i : Flag) : Measurable fun x => ref (parent x) (repOf x i) :=
    (measurable_at_label ref measurable_ref i.1 i.2).comp measurable_parent
  exact (Measurable.forall fun i => .forall fun j => (m (q.2 i)).eq (m (q.2 j))).and
    (measurable_spanned r (fun j => measurable_read (q.2 j)))

private theorem connected_of_ref {z : Base} {i j : Flag} (e : ref z i = ref z j) : Connected (edges z) i j :=
  ((root_connected _ _ i).symm (rowEdges_symm _)).trans (show Connected (edges z) (ref z i) j by rw [e]; exact root_connected ..)

theorem translated {x : Code} (V : Valid gap x) (hc : ClosedIn K (edges (parent x)) x.vel)
    (n : ℕ) (g : Cell) (q : Test) (hl : ∀ p ∈ cells q, g+p ∈ selected hg hB hθ n x) :
    Good K (Core.rankBound gap B θ) q (Code.shift g x) := by
  let z := parent x
  let z' := reroot g z
  let l (j : Fin q.1) := repOf z'.1 (q.2 j)
  let v (j : Fin q.1) := Code.moveFlag g (q.2 j)
  have hs (j) : (v j).1 ∈ selected hg hB hθ n x := hl _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  have hcrop (j) := selected_sub hg hB hθ n x (hs j)
  have hlive (j) := (Core.mem_liveRows.mp (Core.crop_sub hθ.le n x (hcrop j))).2
  have hold (j) : old g x (l j) = repOf x (v j) := old_label V.nameLaw g _ _ (hlive j)
  have href (j) : ref z (old g x (l j)) = heavy hg hB hθ n x := by
    rw [hold,ref_role V hg (hlive j) (v j).2]; exact (mem_filter.mp (hs j)).2
  have hconn (i j) : Connected (edges z') (l i) (l j) :=
    (old_connected_iff (z := z) V.nameLaw g ⟨l i,(V.nameLaw.shift g).isRep_repOf (hlive i)⟩
      ⟨l j,(V.nameLaw.shift g).isRep_repOf (hlive j)⟩).1 (connected_of_ref ((href i).trans (href j).symm))
  refine ⟨fun i j => root_eq_of_connected _ (rowEdges_symm _) (hconn i j),(spanned_iff ..).2 ⟨Module.Finite.span_of_finite _ (Set.finite_range _),?_⟩⟩
  cases isEmpty_or_nonempty (Fin q.1) with
  | inl h => unfold NameSpan; rw [Set.range_eq_empty,Submodule.span_empty,finrank_bot]; exact Nat.zero_le _
  | inr h =>
    let a := l h.some
    have he := map_nameSpan (z := z) V hg hc g a l (fun j => hconn h.some j)
    change finrank K (NameSpan K (C z' ∘ l)) ≤ _
    rw [← he,LinearEquiv.finrank_map_eq]
    change finrank K (NameSpan K (fun j => C z (old g x (l j)))) ≤ _
    have eqn : (fun j => C z (old g x (l j))) = read x ∘ v := funext fun j => congrArg (C z) (hold j)
    rw [eqn]; exact finite_list V hg hc hB hθ v hcrop

end

/-! ## Promote the first descent rank with fixed-marginal keep bits -/
open CodeGraph Process Stationary MeasureTheory Filter Module Gauge Matrix Finset
variable {K : Subfield ℝ} {z : Base} {gap : ℝ}

/-- Distinct **parent names** used at the final retained true rows. -/
abbrev Used (z : Base) := {i : Flag // ∃ (p : Site z) (a : Role), label z.1 p a = i}

def retainedWire (V : Valid gap z.1) (hg : 0 < gap) (p : Site z) : Fin 4 ↪ Used z where
  toFun a := ⟨_,p,a,rfl⟩
  inj' _ _ e := ((drawing V hg).wire p).injective (congrArg (fun i : Used z => i.val) e)

def retainedDrawing (V : Valid gap z.1) (hg : 0 < gap) : Drawing (Used z) (Site z) :=
  pullDrawing (drawing (z := parent z.1) V hg) (fun p => ⟨p.val,p.property.1,rfl⟩)
    Subtype.val (retainedWire V hg) (fun _ _ => rfl)

def retainedScale (V : Valid gap z.1) (hg : 0 < gap) (hc : ClosedIn K (edges (parent z.1)) z.1.vel) :
    Scale K (retainedDrawing (z := z) V hg) := (scale (z := parent z.1) V hg hc).pull _ _ _ (fun _ _ => rfl)

abbrev usedCol (z : Base) (i : Used z) := C (parent z.1) i

/-- The name model lives in the *actual* common span. The clauses concern
one sample (the span of an empty retained table is zero). -/
structure Ranked (K : Subfield ℝ) (r : ℕ) (z : Base) : Prop where
  component (i j : Used z) : Connected (edges (parent z.1)) i.val j.val
  finite : FiniteDimensional K (NameSpan K (usedCol z))
  bound : finrank K (NameSpan K (usedCol z)) ≤ r

theorem ranked_of_good {r : ℕ} (h : ∀ q : Test, (∀ p ∈ cells q, z.2 p = true) → Good K r q z.1) : Ranked K r z := by
  choose site role he using fun i : Used z => i.property
  let occ (i : Used z) : Flag := ((site i).val,role i)
  have tests {m : ℕ} (l : Fin m → Used z) := h ⟨m,occ ∘ l⟩ ((List.forall_mem_ofFn_iff (P := fun p => z.2 p = true)).mpr
    fun j => (site (l j)).property.2)
  have read_eq {m : ℕ} (l : Fin m → Used z) : read z.1 ∘ (occ ∘ l) = usedCol z ∘ l :=
    funext fun j => congrArg (C (parent z.1)) (he _)
  obtain ⟨hf,hr⟩ := Motion.finite_of_lists K (usedCol z) (r := r) (fun m l => by
    have hs := (spanned_iff ..).mp (tests l).2; rw [← read_eq l]; exact hs.2)
  refine ⟨fun i j => ?_,hf,hr⟩
  have e := (tests ![i,j]).1 0 1
  change ref (parent z.1) (label z.1 (site i) (role i)) = ref (parent z.1) (label z.1 (site j) (role j)) at e
  rw [he,he] at e
  exact ((root_connected _ _ i.val).symm (rowEdges_symm _)).trans
    (show Connected (edges (parent z.1)) (ref (parent z.1) i) j by rw [e]; exact root_connected ..)

/-- A real camera can have a kernel on scalar extension, but not an
identification of two distinct retained lab rays of a valid record. -/
theorem used_eq_of_proportional (V : Valid gap z.1) (hg : 0 < gap) (i j : Used z) {c : ℝ}
    (proportional : usedCol z i = c • usedCol z j) : i = j := by
  have hi (l : Used z) : isRep z.1 l.val := by
    obtain ⟨p,a,e⟩ := l.property; exact e ▸ V.nameLaw.isRep_repOf (i := (p.val,a)) p.property.1
  have h0 : u (parent z.1) i.val = c*u (parent z.1) j.val := by
    simpa [usedCol,C,column,labCol] using congrFun proportional 0
  have eqn {a b : ℝ} (h : u (parent z.1) i.val * a = c*(u (parent z.1) j.val*b)) : a = b := by
    apply mul_left_cancel₀ (unit_pos _ (regular (z := parent z.1) V hg) i.val).ne'
    change u (parent z.1) i.val * a = u (parent z.1) i.val * b
    rw [h,h0,mul_assoc]
  have bit := (V.same_iff_vel_off hg (hi i).1 (hi j).1).2 ⟨eqn (congrFun proportional 1),eqn (congrFun proportional 2)⟩
  exact Subtype.ext (V.nameLaw.eq_of_isRep_same (hi i) (hi j) bit)

section Extension
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Code} (D : IsDrawing μ gap X) (hg : 0 < gap)
include D hg

/-- Under the usual active crop hypotheses, the output is a positive ergodic
extension over the **unchanged parent**, with a uniform finite name dimension
and just one parent component. The field can be any fixed countable real
subfield with these periods; the critical specialization is `k₀`. -/
theorem exists_ranked_thinning [Countable K] (periods : ∀ᵐ ω ∂μ, ClosedIn K (edges (parent (X ω))) (X ω).vel) :
    ∃ r : ℕ, ∃ ν : ProbabilityMeasure (Ω × Keep.Bits), MeasurePreserving Prod.fst (ν : Measure (Ω × Keep.Bits)) μ ∧
      IsDrawing (ν : Measure (Ω × Keep.Bits)) gap (X ∘ Prod.fst) ∧ 0 < ∫ z, Keep.score z.2 ∂(ν : Measure (Ω × Keep.Bits)) ∧
      ∀ᵐ z ∂(ν : Measure (Ω × Keep.Bits)), (∀ p, z.2 p = true → (X z.1).live p = true) ∧ Ranked K r (X z.1,z.2) := by
  obtain ⟨Q⟩ := Core.exists_source D hg
  let T (n : ℕ) (ω : Ω) := selected hg Q.B_pos Q.θ_pos n (X ω)
  have mT (n) : Measurable (T n) := (measurable_selected hg Q.B_pos Q.θ_pos n).comp D.measurable
  have sub (n ω) : T n ω ⊆ Q.cells n ω := selected_sub ..
  have loss (n : ℕ) : ∀ᵐ z ∂μ, ((Q.cells n z).card : ℝ) ≤
      (∫ z, liveAtZero (X z) ∂μ)*n^2 + ((Q.rank:ℝ)+1)*((T n z).card:ℝ) := by
    have pos := D.active
    refine .of_forall fun z => le_add_of_nonneg_of_le (by positivity) ?_
    exact_mod_cast (show (Q.cells n z).card ≤ (Q.rank+1)*(T n z).card from selected_size ..)
  obtain ⟨ν,hπ,parent,pos,good⟩ := Q.extension mT sub (by positivity : 0 < (Q.rank:ℝ)+1) loss
    (P := cells) (G := fun q => {ω | Good K Q.rank q (X ω)}) (fun q => ((measurable_good _ q).comp D.measurable).setOf)
    (fun q n g => by
      filter_upwards [D.valid,periods,D.equivariant g] with ω V hp he
      intro hl; rw [he]
      exact translated hg Q.B_pos Q.θ_pos V hp n g q hl)
  exact ⟨Q.rank,ν,hπ,parent,pos,good.mono fun _ h => ⟨h.1,ranked_of_good h.2⟩⟩

end Extension
end E101.Periods.Crop

/-! ## From signed critical periods to a public-field name model -/
namespace E101.Periods
open Gauge Critical Process MeasureTheory Stationary Matrix Module Submodule
variable {W S : Type*}

/-- The period assumption in terms of the actual input name type and true
fourfolds, as returned by the critical theorem. -/
def AlgebraicPeriods {gap : ℝ} (x : Code) (V : Valid gap x) (hg : 0 < gap) : Prop :=
  ∀ {n} (c : ComparisonCycle (Rep x) n), (CodeLab.drawing V hg).CycleOn c → IsAlgebraic ℚ (c.period fun l => x.vel l)

theorem closed_parent {gap : ℝ} {x : Code} {V : Valid gap x} {hg : 0 < gap} (hc : AlgebraicPeriods x V hg) :
    ClosedIn k₀ (CodeGraph.edges (Crop.parent x)) x.vel := by
  apply CodeGraph.closed_of_critical V hg
  intro n c h; apply hc c; intro e
  obtain ⟨p,rest⟩ := h e; exact ⟨p.val,rest⟩

/-- Simultaneous pathwise data for using the finite algebraic chart after the
positive thinning. Keep the post-critical parent `x` even though the output
code `x.mask b` can have more components on its surviving sites. -/
structure Handoff (r : ℕ) {gap : ℝ} (hg : 0 < gap) (z : CodeGraph.Base) : Prop where
  valid : Valid gap z.1
  periods : AlgebraicPeriods z.1 valid hg
  ranked : Crop.Ranked k₀ r z
  kept_live (p : Cell) : z.2 p = true → z.1.live p = true

/-- End-to-end stationary handoff. Use `H.ranked.camera H.valid hg
(closed_parent H.periods)` for the finite chart of the actual output. -/
theorem postCritical_thinning {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω]
    [MeasurableConstVAdd Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
    (D : IsDrawing μ gap X) (hg : 0 < gap)
    (periods : ∀ᵐ ω ∂μ, ∀ V : Valid gap (X ω), AlgebraicPeriods (X ω) V hg) :
    ∃ r : ℕ, ∃ ν : ProbabilityMeasure (Ω × Keep.Bits), MeasurePreserving Prod.fst (ν : Measure (Ω × Keep.Bits)) μ ∧
      IsDrawing (ν : Measure (Ω × Keep.Bits)) gap (fun z => (X z.1).mask z.2) ∧
      ∀ᵐ z ∂(ν : Measure (Ω × Keep.Bits)), Handoff r hg (X z.1,z.2) := by
  obtain ⟨r,ν,hπ,draw,score,good⟩ := Crop.exists_ranked_thinning D hg ((D.valid.and periods).mono fun _ h => closed_parent (h.2 h.1))
  refine ⟨r,ν,hπ,draw.mask measurable_snd (fun _ => .of_forall fun _ => rfl) (good.mono fun _ h => h.1) score,?_⟩
  filter_upwards [draw.valid,good,hπ.quasiMeasurePreserving.tendsto_ae periods] with z V h hc
  exact ⟨V,hc V,h.2,h.1⟩

end E101.Periods
