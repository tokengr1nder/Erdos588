/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Weld.Arithmetic
public import Submission.E101.Camera.BreadthCamera

@[expose] public noncomputable section

/-! # The actual, translated physical tile and its entire intercept strip

The canonical representatives need not lie anywhere near the tile. Cell
locations can equal 1; floor-address the physical point, not its cell. -/
namespace E101.Bridge.Local
open Camera Process Weld MeasureTheory Filter Finset Stationary Arithmetic
open scoped Classical ENNReal Topology
def corner (s : ℕ) (u : Weld.Tile) : Cell := (u.1*s,u.2*s)

/-- `∅` is used only to totalize an infinite list. All actual-list lemmas
below identify the set on the simultaneous locally finite locus. -/
def collect {I : Type*} (S : Set I) : Finset I := if h : S.Finite then h.toFinset else ∅

theorem mem_collect {I : Type*} {S : Set I} (h : S.Finite) (i : I) : i ∈ collect S ↔ i ∈ S := by simp [collect,h]
theorem of_mem_collect {I : Type*} {S : Set I} {i : I} (h : i ∈ collect S) : i ∈ S := by
  by_cases hf : S.Finite; exact (mem_collect hf _).1 h; simp [collect,hf] at h

theorem measurable_collect {Ω I : Type*} [MeasurableSpace Ω] [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {S : Ω → Set I} (h : ∀ i, Measurable fun z => i ∈ S z) : Measurable fun z => collect (S z) := by
  have mf : Measurable fun z => (S z).Finite := by
    have e (z) : (S z).Finite ↔ ∃ T : Finset I, ∀ i, i ∈ S z ↔ i ∈ T :=
      ⟨fun f => ⟨f.toFinset,fun _ => f.mem_toFinset.symm⟩,fun ⟨T,hT⟩ => T.finite_toSet.subset fun i hi => (hT i).mp hi⟩
    simp only [e]; exact Measurable.exists fun T => Measurable.forall fun i => (h i).iff measurable_const
  apply measurable_finset_iff.mpr; intro i
  have e (z) : i ∈ collect (S z) ↔ (S z).Finite ∧ i ∈ S z := by by_cases hf : (S z).Finite <;> simp [collect,hf]
  simp only [e]; exact mf.and (h i)

abbrev LocallyFinite (x : Code) := ∀ M : ℝ, {i : Flag | isRep x i ∧ |x.off i| < M}.Finite

def strip (w : ℝ) (x : Code) := collect {i : Flag | isRep x i ∧ |x.off i| ≤ w}

def wires (A : ℝ) (s : ℕ) (u : Weld.Tile) (x : Code) := collect
  {i : Flag | isRep x i ∧ |x.off i + x.vel i*((u.1:ℝ)*s) - (u.2:ℝ)*s| ≤ A*s}

theorem mem_strip {x : Code} (hf : LocallyFinite x) (w : ℝ) (i : Flag) :
    i ∈ strip w x ↔ isRep x i ∧ |x.off i| ≤ w :=
  mem_collect ((hf (w+1)).subset fun _ h => ⟨h.1,by linarith [h.2]⟩) _

theorem mem_wires {x : Code} (hf : LocallyFinite x) (A : ℝ) (s : ℕ) (u : Weld.Tile) (i : Flag) :
    i ∈ wires A s u x ↔ isRep x i ∧ |x.off i + x.vel i*((u.1:ℝ)*s) - (u.2:ℝ)*s| ≤ A*s :=
  mem_collect (finite_offset_list _ hf ..) _

theorem measurable_strip (w : ℝ) : Measurable (strip w) :=
  measurable_collect fun i => (measurable_isRep i).and (measurableSet_le (Code.measurable_off i).abs measurable_const).mem

theorem addr_iff {s : ℕ} (hs : 0 < s) (u : Weld.Tile) (q : CrossPlane) :
    addr s q = u ↔ (q.1 - ((corner s u).1:ℝ),q.2 - ((corner s u).2:ℝ)) ∈ crossSquare s := by
  have pos : (0:ℝ) < s := Nat.cast_pos.mpr hs
  obtain ⟨i,j⟩ := u
  simp only [addr,Prod.mk.injEq,Int.floor_eq_iff,le_div_iff₀ pos,div_lt_iff₀ pos,crossSquare,
    Set.mem_prod,Set.mem_Ico,corner,Int.cast_mul,Int.cast_natCast]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

def rows (s : ℕ) (u : Weld.Tile) (x : Code) := collect {p : Cell | x.live p = true ∧ addr s (x.pos p) = u}

theorem mem_rows {s : ℕ} (hs : 0 < s) (u : Weld.Tile) (x : Code) (p : Cell) :
    p ∈ rows s u x ↔ x.live p = true ∧ addr s (x.pos p) = u := by
  apply mem_collect
  let g := corner s u
  apply ((Set.finite_Icc (g.1-1) (g.1+s)).prod (Set.finite_Icc (g.2-1) (g.2+s))).subset
  rintro q ⟨_,hq⟩; obtain ⟨⟨l,r⟩,b,t⟩ := (addr_iff hs u _).mp hq
  have bound {i j : ℤ} {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (lo : 0 ≤ (i:ℝ) + v - j) (up : (i:ℝ)+v-j < s) :
      j-1 ≤ i ∧ i ≤ j+s := by constructor <;> apply (Int.cast_le (R := ℝ)).mp <;> push_cast <;> linarith [hv.1,hv.2]
  exact ⟨bound ((x.1 q).2.1.1).property l r,bound ((x.1 q).2.1.2).property b t⟩

theorem measurable_rows (s : ℕ) (u : Weld.Tile) : Measurable (rows s u) :=
  measurable_collect fun p => ((Code.continuous_live p).measurable.eq_const true).and
    (((measurable_addr _).comp (Code.continuous_pos p).measurable).eq_const u)

theorem rows_shift {s : ℕ} (hs : 0 < s) (u : Weld.Tile) (x : Code) :
    (rows s (0,0) (Code.shift (corner s u) x)).image (corner s u + ·) = rows s u x := by
  let g := corner s u
  have eqn p : p ∈ rows s (0,0) (Code.shift g x) ↔ g+p ∈ rows s u x := by
    simp only [mem_rows hs,Code.shift_live,Code.shift_pos,addr_iff hs,corner,Int.zero_mul,Int.cast_zero,sub_zero,
      Prod.fst_sub,Prod.snd_sub,g]
  ext p; constructor
  · intro hp; obtain ⟨q,hq,rfl⟩ := mem_image.mp hp; exact (eqn q).1 hq
  · intro hp; exact mem_image.mpr ⟨-g+p,(eqn _).2 (by simpa using hp),by simp [g]⟩

/-- The inverse reindexing: old canonical whole-wire name to receiving
canonical name, not merely translation of the old representative flag. -/
def receive (g : Cell) (x : Code) (i : Flag) := repOf (Code.shift g x) (Code.moveFlag (-g) i)

theorem strip_receive {x : Code} (h : NameLaw x) (hf : LocallyFinite x) {A : ℝ} {s : ℕ} (u : Weld.Tile)
    (newFin : LocallyFinite (Code.shift (corner s u) x)) :
    Set.BijOn (receive (corner s u) x) (wires A s u x) (strip (A*s) (Code.shift (corner s u) x)) := by
  let g := corner s u
  let e := h.shiftRepEquiv g
  have eqn (i : Rep (Code.shift g x)) : (i:Flag) ∈ strip (A*s) (Code.shift g x) ↔ (e i : Flag) ∈ wires A s u x := by
    rw [mem_strip newFin,mem_wires hf,h.shiftRepEquiv_off]
    rw [and_iff_right i.property,and_iff_right (e i).property]; simp [e,g,corner]
  have ret (i : Rep x) : receive g x i = (e.symm i : Flag) := rfl
  refine ⟨?_,?_,?_⟩
  · intro i hi; let j : Rep x := ⟨i,((mem_wires hf _ _ _ _).mp hi).1⟩
    change receive g x j ∈ _; rw [ret]; exact (eqn _).2 (by simpa using hi)
  · intro i hi j hj same
    let p : Rep x := ⟨i,((mem_wires hf _ _ _ _).mp hi).1⟩
    let q : Rep x := ⟨j,((mem_wires hf _ _ _ _).mp hj).1⟩
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext (show receive g x p = receive g x q from same)))
  · intro j hj; let i : Rep (Code.shift g x) := ⟨j,((mem_strip newFin _ _).mp hj).1⟩
    exact ⟨e i,(eqn i).1 hj,(ret (e i)).trans (congrArg Subtype.val (e.symm_apply_apply i))⟩

/-! ## The literal full-list camera mark -/
section
variable {k : Subfield ℝ} {m : ℕ}

def literal (U : Finset Flag) (q : Flag → V k m) : ListMark k m :=
  ⟨U.card,fun j => q (U.equivFin.symm j)⟩

def number (U : Finset Flag) (i : Flag) : ℕ := if h : i ∈ U then (U.equivFin ⟨i,h⟩).val else 0

theorem number_bij (U : Finset Flag) : Set.BijOn (number U) U (range U.card) := by
  refine ⟨?_,?_,fun n hn => ?_⟩
  · intro i hi; change i ∈ U at hi; apply mem_range.mpr; rw [number,dite_eq_left hi]; exact (U.equivFin _).isLt
  · intro i hi j hj eqn; change i ∈ U at hi; change j ∈ U at hj
    simp only [number,dite_eq_left hi,dite_eq_left hj] at eqn
    exact congrArg Subtype.val (U.equivFin.injective (Fin.ext eqn))
  · let j : Fin U.card := ⟨n,mem_range.mp hn⟩; let i := U.equivFin.symm j
    refine ⟨i,i.property,?_⟩; rw [number,dite_eq_left i.property]; exact congrArg Fin.val (U.equivFin.apply_symm_apply j)

theorem literal_read {U : Finset Flag} (q : Flag → V k m) {i : Flag} (hi : i ∈ U) :
    entry (literal U q) (number U i) = q i := by
  simp only [number,dite_eq_left hi,entry_at,literal,Equiv.symm_apply_apply]

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} [Countable k] (L : Law k μ gap X m)

def rootKey (A : ℝ) (s : ℕ) (z : Ω) := literal (strip (A*s) (X z)) (L.view z).q

theorem measurable_rootKey (A : ℝ) (s : ℕ) : @Measurable _ _ _ ⊤ (rootKey L A s) := by
  let _ : MeasurableSpace (ListMark k m) := ⊤
  let f (U : Finset Flag) (z : Ω) := literal U (L.view z).q
  have meas (U) : Measurable (f U) :=
    (measurable_of_countable (fun v : Fin U.card → V k m => (⟨U.card,v⟩ : ListMark k m))).comp
      (Measurable.of_eval fun j => L.measurable_q (U.equivFin.symm j))
  have mf : Measurable (Function.uncurry f) := measurable_from_prod_countable_right meas
  exact mf.comp (((measurable_strip _).comp L.drawing.measurable).prodMk measurable_id)

theorem measurable_fiber (A : ℝ) (s : ℕ) (t : ListMark k m) : MeasurableSet {z | rootKey L A s z = t} :=
  (measurable_rootKey L A s) (t := {t}) trivial

/-- A proper slice tests slots *with multiplicity*. `floor(εs)` is a
natural upper bound, with no need to round the tolerance up. -/
theorem rootKey_cap {A ε : ℝ} {s : ℕ} (hs : 0 < s) {z : Ω}
    (clear : z ∉ Breadth.Heavy (Breadth.ofChart L) univ ((A+1)*s) (ε*s) (m-1)) :
    Residue.HyperplaneCap k (range (rootKey L A s z).1) (entry (rootKey L A s z)) ⌊ε*s⌋₊ := by
  let U := strip (A*s) (X z); let q := (L.view z).q
  have cap : Residue.HyperplaneCap k U q ⌊ε*s⌋₊ := by
    intro f hf
    apply Nat.le_floor; apply le_of_lt; apply lt_of_not_ge; intro many
    apply clear; refine Breadth.heavy_of_covector _ _ _ _ _ f hf _ many fun i hi => ?_
    obtain ⟨hi,zero⟩ := (@Finset.mem_filter Flag (fun i => f (q i) = 0) (fun _ => Classical.propDecidable _) U i).mp hi
    obtain ⟨rep,small⟩ := of_mem_collect (S := {i : Flag | isRep (X z) i ∧ |(X z).off i| ≤ A*s}) hi
    exact ⟨rep,by linarith only [small,(show (0:ℝ) < s from Nat.cast_pos.mpr hs)],mem_univ _,zero⟩
  choose! pick mem right using fun n (hn : n ∈ range U.card) => (number_bij U).surjOn hn
  refine cap.pull pick (fun i hi => mem i hi) ?_ LinearMap.id Function.surjective_id ?_
  · exact fun i hi j hj e => (right i hi).symm.trans ((congrArg (number U) e).trans (right j hj))
  · intro n hn; refine ⟨1,?_⟩; rw [one_smul]; change q (pick n) = entry (literal U q) n
    exact (literal_read q (mem n hn)).symm.trans (congrArg (entry (literal U q)) (right n hn))

def key (A : ℝ) (s : ℕ) (z : Ω) (u : Weld.Tile) := rootKey L A s (corner s u +ᵥ z)

def num (X : Ω → Code) (A : ℝ) (s : ℕ) (z : Ω) (u : Weld.Tile) (i : Flag) :=
  number (strip (A*s) (X (corner s u +ᵥ z))) (receive (corner s u) (X z) i)

def frame (s : ℕ) (z : Ω) (u : Weld.Tile) : GLab k m := (L.lift (corner s u) z)⁻¹

variable [MeasurableConstVAdd Cell Ω]

/-- The column in the translated literal template is the actual display
reading; its image in the root display uses the **one inverse lift** for
the tile, not a matrix chosen after seeing the wire. -/
theorem chart_tiles (A : ℝ) (s : ℕ) : ∀ᵐ z ∂μ, ∀ u : Weld.Tile,
    Set.BijOn (num X A s z u) (wires A s u (X z)) (range (key L A s z u).1) ∧
    (∀ i ∈ wires A s u (X z), entry (key L A s z u) (num X A s z u i) =
      (L.view (corner s u +ᵥ z)).q (receive (corner s u) (X z) i)) ∧
    ∀ i ∈ wires A s u (X z), ∃ c : k, c ≠ 0 ∧ (L.view z).q i =
      c • (frame L s z u : Matrix (Fin m) (Fin m) k).mulVec (entry (key L A s z u) (num X A s z u i)) := by
  apply ae_all_iff.mpr; intro u; let g := corner s u
  filter_upwards [L.drawing.valid,L.drawing.locallyFinite,L.drawing.equivariant g,L.geometry,L.motion g,
    (L.drawing.erg.preserving g).quasiMeasurePreserving.tendsto_ae L.drawing.locallyFinite] with z v loc eqn geom motion newLoc
  let U := strip (A*s) (X (g +ᵥ z))
  have re : Set.BijOn (receive g (X z)) (wires A s u (X z)) U := by dsimp [U]; rw [eqn]; exact strip_receive v.nameLaw loc u (eqn ▸ newLoc)
  have read (i) (hi : i ∈ wires A s u (X z)) : entry (key L A s z u) (num X A s z u i) =
      (L.view (g +ᵥ z)).q (receive g (X z) i) := literal_read (L.view (g +ᵥ z)).q (re.mapsTo hi)
  refine ⟨(number_bij U).comp re,read,?_⟩; intro i hi
  have rep := ((mem_wires loc _ _ _ _).mp hi).1
  let j : Process.Rep (X z) := ⟨i,rep⟩
  let e := v.nameLaw.shiftRepEquiv g
  have same := v.nameLaw.shiftRepEquiv_same g (e.symm j)
  change (X z).same (Code.moveFlag g (receive g (X z) i)) (e (e.symm j)) = true at same
  rw [Equiv.apply_symm_apply] at same
  obtain ⟨c,hc⟩ := motion (receive g (X z) i)
  rw [geom.named same] at hc
  refine ⟨(c⁻¹:kˣ),c⁻¹.ne_zero,?_⟩
  rw [read i hi,hc]
  change (L.view z).q i = ((c⁻¹ : kˣ) : k) • glEquiv (L.lift g z)⁻¹ ((c:k) • (L.lift g z • (L.view z).q i))
  rw [map_smul,gl_apply,inv_smul_smul,smul_smul]; simp
end

/-! ## Measurable, untruncated, uncolored physical crossing costs -/
section
def pairPoint (x : Code) (pq : Cell × Cell) := crossPoint (x.vel (pq.1,0)) (x.vel (pq.2,1)) (x.off (pq.1,0)) (x.off (pq.2,1))

def pairSet (s : ℕ) (u : Weld.Tile) (x : Code) : Set (Cell × Cell) :=
  {pq | isRep x (pq.1,0) ∧ isRep x (pq.2,1) ∧ addr s (pairPoint x pq) = u}

def pairMass (s : ℕ) (u : Weld.Tile) (x : Code) : ℝ≥0∞ := ∑' pq, if pq ∈ pairSet s u x then 1 else 0

/-- The audited cost per bad tile, including a unit for just being bad. -/
def bill (s : ℕ) (u : Weld.Tile) (x : Code) : ℝ := 1 + (pairMass s u x).toReal / (s:ℝ)^2

theorem one_le_bill (s : ℕ) (u : Weld.Tile) (x : Code) : 1 ≤ bill s u x := by unfold bill; exact le_add_of_nonneg_right (by positivity)

/-- Every complete or incomplete physical subbank pays no more than the
full pair process. Only bona fide names of the indicated roles are used. -/
theorem contacts_le_pairMass {x : Code} (P : Patch Flag Cell) (role : P.role = Prod.snd) (off : P.off = x.off)
    (vel : P.vel = x.vel) (rep : ∀ i ∈ P.bank, isRep x i) (s : ℕ) (u : Weld.Tile) :
    ((P.contacts s u).card:ℝ≥0∞) ≤ pairMass s u x := by
  let F := P.contacts s u
  let ij (t : F) : Cell × Cell := (t.val.1.1,t.val.2.1)
  have info (t : F) : t.val.1 = ((ij t).1,0) ∧ t.val.2 = ((ij t).2,1) ∧ ij t ∈ pairSet s u x := by
    obtain ⟨hp,addr⟩ := mem_filter.mp t.property
    obtain ⟨h₀,h₁⟩ := mem_product.mp hp
    obtain ⟨b₀,r₀⟩ := mem_filter.mp h₀; obtain ⟨b₁,r₁⟩ := mem_filter.mp h₁
    rw [role] at r₀ r₁
    have e₀ : t.val.1 = ((ij t).1,0) := Prod.ext rfl r₀; have e₁ : t.val.2 = ((ij t).2,1) := Prod.ext rfl r₁
    refine ⟨e₀,e₁,e₀ ▸ rep _ b₀,e₁ ▸ rep _ b₁,?_⟩
    simpa only [Patch.cross,off,vel,e₀,e₁,pairPoint] using addr
  have inj : Function.Injective ij := by
    intro t t' e; apply Subtype.ext; apply Prod.ext
    · exact (info t).1.trans ((congrArg (fun p : Cell × Cell => (p.1,(0:Role))) e).trans (info t').1.symm)
    · exact (info t).2.1.trans ((congrArg (fun p : Cell × Cell => (p.2,(1:Role))) e).trans (info t').2.1.symm)
  simpa only [ite_true,(info _).2.2,tsum_fintype,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,F,pairMass] using
    ENNReal.tsum_comp_le_tsum_of_injective inj (fun pq => if pq ∈ pairSet s u x then (1:ℝ≥0∞) else 0)

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
  (D : IsDrawing μ gap X) {Z : Role → Type} [∀ j, MeasurableSpace (Z j)] (M : StaticMarks μ X Z)

/-- Atom-for-atom identification, before taking `toReal`. -/
theorem pairMass_eq : ∀ᵐ z ∂μ, ∀ s u, pairMass s u (X z) =
    crossing (M.speed 0) (M.speed 1) (M.kernel D 0 z) (M.kernel D 1 z) (physicalTile s u ×ˢ Set.univ) := by
  filter_upwards [M.speed_eq] with z hs s u
  let T (j : Role) := {p : Cell | isRep (X z) (p,j)}
  let hit (p : Cell × Cell) : ℝ≥0∞ := if addr s (pairPoint (X z) p) = u then 1 else 0
  let e := Equiv.Set.prod (T 0) (T 1)
  have hm : MeasurableSet (physicalTile s u ×ˢ (Set.univ : Set (Z 0 × Z 1))) := (measurableSet_physicalTile s u).prod (MeasurableSet.univ (α := Z 0 × Z 1))
  rw [M.kernel_apply,M.kernel_apply,crossing_sum_dirac (M.measurable_speed _) (M.measurable_speed _),Measure.sum_apply _ hm]
  calc _ = ∑' p, ((T 0) ×ˢ (T 1)).indicator hit p := by
          apply tsum_congr; intro p; by_cases h : p ∈ (T 0) ×ˢ (T 1)
          · have h₀ : isRep (X z) (p.1,0) := h.1; have h₁ : isRep (X z) (p.2,1) := h.2
            rw [Set.indicator_of_mem h]; simp only [pairSet,Set.mem_ofPred_eq,h₀,h₁,true_and,hit]
          · rw [Set.indicator_of_notMem h]; exact ite_eq_right fun hp => h ⟨hp.1,hp.2.1⟩
       _ = ∑' p : ↥((T 0) ×ˢ (T 1)), hit p := (_root_.tsum_subtype _ hit).symm
       _ = ∑' p : RoleRep (X z) 0 × RoleRep (X z) 1, hit (p.1,p.2) := e.tsum_eq (fun p => hit (p.1,p.2))
       _ = _ := by
         apply tsum_congr; intro p; rw [Measure.dirac_apply' _ hm]
         simp only [Set.indicator_apply,Set.mem_prod,Set.mem_univ,and_true,physicalTile,Set.mem_preimage,Set.mem_singleton_iff,
           crossMap,hs _ 0 p.1.property.1,hs _ 1 p.2.property.1,Pi.one_apply,hit,pairPoint]
         split
         · rename_i h; exact ite_eq_left h
         · rename_i h; exact ite_eq_right h
end

/-! ## Rerooting the physical bill and paying it using the crossing L¹ law -/
section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
  (D : IsDrawing μ gap X) {Z : Role → Type} [∀ j, MeasurableSpace (Z j)] (M : StaticMarks μ X Z)
variable [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

/-- A measure-level grid identity. Kept separate so the proof does not
expand either of the concrete enumerated kernels during a change of lab. -/
private theorem grid_measure {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {s : ℕ} (hs : 0 < s) (u : Weld.Tile) {F F' : Measure (MarkedCross A B)}
    (move : F' = F.map (crossShift (corner s u))) :
    F' (physicalTile s (0,0) ×ˢ Set.univ) = F (physicalTile s u ×ˢ Set.univ) := by
  have eqset : crossShift (A := A) (B := B) (corner s u) ⁻¹' (crossSquare s ×ˢ Set.univ) = physicalTile s u ×ˢ Set.univ := by
    ext p; exact and_congr (addr_iff hs u p.1).symm Iff.rfl
  rw [physicalTile_zero hs,move,Measure.map_apply (measurable_crossShift _) ((measurableSet_crossSquare _).prod MeasurableSet.univ),eqset]

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
private theorem grid_count {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (F : Ω → Measure (MarkedCross A B)) (J : Weld.Tile → Ω → ℝ≥0∞) {s : ℕ} (hs : 0 < s) (u : Weld.Tile)
    (pres : MeasurePreserving (fun z : Ω => corner s u +ᵥ z) μ μ)
    (eqn : ∀ᵐ z ∂μ, ∀ u, J u z = F z (physicalTile s u ×ˢ Set.univ))
    (move : ∀ᵐ z ∂μ, F (corner s u +ᵥ z) = (F z).map (crossShift (corner s u)))
    (fin : ∀ᵐ z ∂μ, F z (physicalTile s (0,0) ×ˢ Set.univ) < ∞) :
    ∀ᵐ z ∂μ, J u z = J (0,0) (corner s u +ᵥ z) ∧ J u z < ∞ := by
  filter_upwards [eqn,pres.quasiMeasurePreserving.tendsto_ae eqn,move,pres.quasiMeasurePreserving.tendsto_ae fin] with z h₁ h₂ hm hf
  have e := (h₁ u).trans (grid_measure hs u hm).symm
  exact ⟨e.trans (h₂ (0,0)).symm,e.trans_lt hf⟩

include M D in
omit [IsProbabilityMeasure μ] in
theorem pairMass_reroot (s : ℕ) (hs : 0 < s) : ∀ᵐ z ∂μ, ∀ u : Weld.Tile,
    pairMass s u (X z) = pairMass s (0,0) (X (corner s u +ᵥ z)) ∧ pairMass s u (X z) < ∞ := by
  let F z := crossing (M.speed 0) (M.speed 1) (M.kernel D 0 z) (M.kernel D 1 z)
  have K := M.isStripKernel D 0; have H := M.isStripKernel D 1
  have sep := M.transverse 0 1 (by decide)
  apply ae_all_iff.mpr; intro u
  apply grid_count F (fun u z => pairMass s u (X z)) hs u (D.erg.preserving _)
    ((pairMass_eq D M).mono fun _ eqn => eqn s) (K.ae_crossShift H sep _)
  rw [physicalTile_zero hs]; exact (K.ae_square_finite H sep).mono fun _ fin => fin _ _

include D M in
theorem integrable_bill (s : ℕ) (hs : 0 < s) : Integrable (fun z => bill s (0,0) (X z)) μ := by
  have K := M.isStripKernel D 0; have H := M.isStripKernel D 1
  obtain ⟨r,hr⟩ := crossSquare_bounded s
  have hi := K.integrable_local_crossings H (M.transverse 0 1 (by decide)) D.erg
    ((measurableSet_crossSquare (s:ℝ)).prod (MeasurableSet.univ (α := Z 0 × Z 1)))
    (D := r) (fun p hp => (hr _ hp.1).le)
  apply (integrable_const _).add
  apply Integrable.div_const; apply hi.congr
  filter_upwards [pairMass_eq D M] with z hz; simp [hz,physicalTile_zero hs,measureReal_def]

include M D in
/-- Uniform over *all* chart-dependent exceptional events. The rate is
fixed before the error and before the side. -/
theorem bill_rate : ∃ c ≥ (1:ℝ), ∀ γ > (0:ℝ), ∀ᶠ s : ℕ in atTop, ∀ E : Set Ω,
    ∫ z in E, bill s (0,0) (X z) ∂μ ≤ c*μ.real E + γ := by
  have K := M.isStripKernel D 0; have H := M.isStripKernel D 1
  refine ⟨1+(crossIntensity (M.speed 0) (M.speed 1) (M.rho D 0) (M.rho D 1)).real Set.univ,le_add_of_nonneg_right measureReal_nonneg,fun γ hγ => ?_⟩
  filter_upwards [eventually_bad_crossing_bill K H (M.transverse 0 1 (by decide)) D.erg hγ,eventually_ge_atTop 1] with s bound hs E
  apply le_trans _ (bound E); apply le_of_eq; apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (μ := μ) (pairMass_eq D M)] with z hz
  simp only [bill,hz,physicalTile_zero hs,measureReal_def,sq,div_eq_inv_mul]
end

/-! ## Width and true-site density before either tolerance -/
section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem small_deviation {F : ℕ → Ω → ℝ} {c : ℝ} (hi : ∀ n, Integrable (F n) μ)
    (h : Tendsto (fun n => ∫ z, |F n z - c| ∂μ) atTop (𝓝 0)) {t δ : ℝ} (ht : 0 < t) (hd : 0 < δ) :
    ∀ᶠ n in atTop, μ.real {z | t ≤ |F n z - c|} < δ := by
  filter_upwards [h.eventually_lt_const (mul_pos ht hd)] with n hn
  apply lt_of_mul_lt_mul_left (a := t) _ ht.le
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (((hi n).sub (integrable_const c)).abs) t).trans_lt hn

theorem real_mono_ae {S T : Set Ω} (h : S ≤ᵐ[μ] T) : μ.real S ≤ μ.real T := ENNReal.toReal_mono (measure_ne_top _ _) h.measure_le

omit [IsProbabilityMeasure μ] in
theorem fail_union {S T : Set Ω} {a b : ℝ} (hs : μ.real S ≤ a) (ht : μ.real T ≤ b) :
    μ.real (S ∪ T) ≤ a+b := (measureReal_union_le S T).trans (add_le_add hs ht)

theorem radius_le_side {s : ℕ} (hs : 0 < s) (R : ℕ) : R ≤ side s R :=
  (show R ≤ 2*R+1 by omega).trans (Nat.le_mul_of_pos_right _ hs)

theorem side_tendsto {s : ℕ} (hs : 0 < s) : Tendsto (side s) atTop atTop :=
  tendsto_atTop_mono (radius_le_side hs) tendsto_id

variable [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {gap : ℝ} {X : Ω → Code} (D : IsDrawing μ gap X)
  {Z : Role → Type} [∀ j, MeasurableSpace (Z j)] (M : StaticMarks μ X Z)

include M D in
/-- Uniform width constant, **not** a Markov cutoff depending on the desired
failure probability. The same assertion at `n = side s R` bounds the
one central strip needed for arity in a growing crop. -/
theorem width_rate (A : ℝ) (hA : 0 ≤ A) : ∃ B > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    μ.real {z | B*n < ((strip (A*n) (X z)).card:ℝ)} < δ := by
  let C (j : Role) := (M.isStripKernel D j).counts (w := fun _ => 1) measurable_const ENNReal.one_lt_top fun _ => le_rfl
  let a := -(A+1); let b := A+1
  let c (j : Role) := (b-a)*(C j).mean
  let B := ∑ j, (|c j|+1)
  refine ⟨B,sum_pos (fun _ _ => by positivity) univ_nonempty,fun δ hδ => ?_⟩
  let E (n : ℕ) (j : Role) := {z | 1 ≤ |(C j).scaled a b n z - c j|}
  have bad (j : Role) : ∀ᶠ n : ℕ in atTop, μ.real (E n j) < δ/4 :=
    small_deviation (fun n => (C j).integrable_scaled a b n)
      (((C j).tendsto_scaled D.erg (by dsimp [a,b]; linarith : a ≤ b)).comp tendsto_natCast_atTop_atTop) zero_lt_one (by positivity)
  filter_upwards [eventually_all.mpr bad,eventually_ge_atTop 1] with n probs hn
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have sub : {z | B*n < ((strip (A*n) (X z)).card:ℝ)} ≤ᵐ[μ] ⋃ j, E n j := by
    filter_upwards [ae_all_iff.mpr (fun j => (C j).ae_lt_top (a*n) (b*n))] with z hf big
    by_contra avoid
    let U := strip (A*n) (X z)
    let S (j : Role) := U.filter (fun i => i.2 = j)
    have count (j : Role) : ((S j).card:ℝ≥0∞) ≤ (C j).mass (a*n) (b*n) z := by
      change ((S j).card:ℝ≥0∞) ≤ stripMass (M.kernel D j z) (fun _ => 1) (a*n) (b*n)
      rw [M.stripMass_kernel D j _ measurable_const,wireStrip,wireSum_eq_tsum]
      apply le_trans _ (ENNReal.sum_le_tsum (S j))
      calc _ = ∑ _i ∈ S j, (1:ℝ≥0∞) := by simp
           _ ≤ _ := by
             apply sum_le_sum; intro i hi; obtain ⟨hu,role⟩ := mem_filter.mp hi
             obtain ⟨rep,inside⟩ : isRep (X z) i ∧ |(X z).off i| ≤ A*n := of_mem_collect (S := {i : Flag | isRep (X z) i ∧ |(X z).off i| ≤ A*n}) hu
             have off : (X z).off i ∈ Set.Ico (a*n) (b*n) := by
               dsimp [a,b]; obtain ⟨lo,up⟩ := abs_le.mp inside; exact ⟨by linarith,by linarith⟩
             simp [rep,off,role]
    have card (j : Role) : ((S j).card:ℝ) ≤ (|c j|+1)*n := by
      have prob : |(C j).scaled a b n z - c j| < 1 := lt_of_not_ge fun h => avoid (Set.mem_iUnion.mpr ⟨j,h⟩)
      have le : (C j).count (a*n) (b*n) z / n ≤ |c j|+1 := by
        change |(C j).count (a*n) (b*n) z / n - c j| < 1 at prob; linarith [(abs_lt.mp prob).2,le_abs_self (c j)]
      exact (show ((S j).card:ℝ) ≤ (C j).count (a*n) (b*n) z by simpa [StripCounts.count] using ENNReal.toReal_mono (hf j).ne (count j)).trans ((div_le_iff₀ pos).mp le)
    have tot : U.card = ∑ j, (S j).card := card_eq_sum_card_fiberwise fun i _ => mem_univ i.2
    exact (not_lt_of_ge (show ((U.card):ℝ) ≤ B*n by rw [tot,Nat.cast_sum,show B * (n:ℝ) = _ from sum_mul ..]; exact sum_le_sum fun j _ => card j)) big
  exact (real_mono_ae sub).trans_lt (Camera.Breadth.role_union (E n) probs)

include D in
/-- Physical sites, not flags in a nominal lower-left cell square. -/
theorem density_rate : ∃ a > (0:ℝ), ∀ δ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
    μ.real {z | ((rows s (0,0) (X z)).card:ℝ) < 2*a*s^2} < δ := by
  let f (z : Ω) := liveAtZero (X z)
  let ρ := ∫ z, f z ∂μ
  have hρ : 0 < ρ := D.active
  have hi : Integrable f μ := Integrable.of_bound (continuous_liveAtZero.measurable.comp D.measurable).aestronglyMeasurable 1
    (ae_of_all _ fun z => by dsimp [f,liveAtZero]; split <;> norm_num)
  let F (s : ℕ) := latticeBoxMean f 0 (s-1) (s-1)
  have intg (s) : Integrable (F s) μ := D.erg.toPairInvariant.integrable_latticeBoxMean hi ..
  have lim := D.erg.tendsto_latticeBoxMean hi (fun _ : ℕ => 0) (tendsto_sub_atTop_nat 1) (tendsto_sub_atTop_nat 1)
  refine ⟨ρ/16,by positivity,fun δ hδ => ?_⟩
  filter_upwards [small_deviation intg lim (half_pos hρ) hδ,eventually_ge_atTop 2] with s prob hs
  apply lt_of_le_of_lt (real_mono_ae ?_) prob
  filter_upwards [ae_all_iff.mpr D.equivariant] with z shift sparse
  let n := s-1
  let S := ((range n) ×ˢ (range n)).filter fun p => (X z).live ((p.1:ℤ),(p.2:ℤ)) = true
  have ene : (n:ℝ) = (s:ℝ)-1 := by simp [n,Nat.cast_sub (show 1 ≤ s by omega)]
  have big : n ≤ s := by omega
  have npos : 0 < n := by omega
  have inside : S.card ≤ (rows s (0,0) (X z)).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => ((p.1:ℤ),(p.2:ℤ)))
    · intro p hp; obtain ⟨hp,live⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      have axis (i : ℕ) (h : i < n) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : (i:ℝ)+t ∈ Set.Ico (0:ℝ) s := by
        have ub : i+1 < s := by omega
        exact ⟨add_nonneg (Nat.cast_nonneg _) ht.1,(add_le_add_right ht.2 (i:ℝ)).trans_lt (by exact_mod_cast ub)⟩
      apply (mem_rows (by omega) _ _ _).2; refine ⟨live,(addr_iff (by omega) _ _).2 ?_⟩
      simpa only [corner,Int.zero_mul,Int.cast_zero,sub_zero,Code.pos,Code.loc,crossSquare,Set.mem_prod,Int.cast_natCast] using
        And.intro (axis _ (mem_range.mp ha) _ ((X z).1 ((p.1:ℤ),(p.2:ℤ))).2.1.1.property)
          (axis _ (mem_range.mp hb) _ ((X z).1 ((p.1:ℤ),(p.2:ℤ))).2.1.2.property)
    · intro i _ j _ e; exact Prod.ext (Int.ofNat.inj (congrArg Prod.fst e)) (Int.ofNat.inj (congrArg Prod.snd e))
  have eqn : F s z = ((n:ℝ)*n)⁻¹ * S.card := by
    change latticeBoxMean f 0 n n z = _
    rw [latticeBoxMean_eq_sum,show ((S.card:ℕ):ℝ) = _ from Finset.natCast_card_filter ..,sum_product]
    simp only [f,zero_add,liveAtZero,shift,Code.shift_live,add_zero,n]
  by_contra low
  have ge : ρ/2 ≤ F s z := by change ¬ ρ/2 ≤ |F s z-ρ| at low; linarith [(abs_lt.mp (lt_of_not_ge low)).1]
  have nn : (0:ℝ) < n := Nat.cast_pos.mpr npos
  have lb := mul_le_mul_of_nonneg_left ge (mul_pos nn nn).le
  rw [eqn,← mul_assoc,mul_inv_cancel₀ (mul_pos nn nn).ne',one_mul] at lb
  have side : (s:ℝ)^2 ≤ 4*(n:ℝ)^2 := by
    have le : (s:ℝ) ≤ 2*n := by
      rw [ene]
      have h2 : (2:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    nlinarith only [mul_self_le_mul_self (Nat.cast_nonneg (α := ℝ) s) le]
  change ((rows s (0,0) (X z)).card:ℝ) < 2*(ρ/16)*s^2 at sparse
  linarith only [mul_le_mul_of_nonneg_right side hρ.le,lb,Nat.cast_le (α := ℝ) |>.mpr inside,sparse]
end

/-! ## Fixed-side finite local data for either pass -/
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} {m : ℕ} {k : Subfield ℝ} [Countable k] {L : Law k μ gap X m}
  {A a B ε β : ℝ} {s : ℕ}
section
variable (L)

structure Data (L : Law k μ gap X m) (A a B ε β : ℝ) (s : ℕ) where
  hs : 0 < s
  hA : 2 ≤ A
  b : ℕ
  b_eq : b = ⌊ε*s⌋₊
  few : (b:ℝ) ≤ ε*s
  menu : Finset (ListMark k m)
  broad : (listCatalogue menu).Broad b
  pass : Set Ω
  measurable_pass : MeasurableSet pass
  regular : ∀ z ∈ pass, Valid gap (X z) ∧ LocallyFinite (X z) ∧ Geometry (X z) (L.view z)
  member : ∀ z ∈ pass, rootKey L A s z ∈ menu
  realized : ∀ t ∈ menu, ∃ z ∈ pass, rootKey L A s z = t
  width : ∀ z ∈ pass, ((strip (A*s) (X z)).card:ℝ) ≤ B*s
  density : ∀ z ∈ pass, 2*a*s^2 ≤ ((rows s (0,0) (X z)).card:ℝ)
  integrable : Integrable (fun z => bill s (0,0) (X z)) μ
  badCost : ∫ z in passᶜ, bill s (0,0) (X z) ∂μ ≤ β
  reroot : ∀ᵐ z ∂μ, ∀ u, pairMass s u (X z) = pairMass s (0,0) (X (corner s u +ᵥ z)) ∧ pairMass s u (X z) < ∞
  largeStrip : ∀ γ > (0:ℝ), ∀ᶠ n : ℕ in atTop, μ.real {z | B*n < ((strip (A*n) (X z)).card:ℝ)} < γ

variable [MeasurableConstVAdd Cell Ω]

/-- The order of the dependent choices is part of the conclusion. In
particular polylogarithmic or tolerance-dependent width rates do not suffice. -/
theorem exists_data (hg : 0 < gap) (hb : Breadth.Broad (Breadth.ofChart L) (m-1)) {A : ℝ} (hA : 2 ≤ A) :
    ∃ a > (0:ℝ), ∃ B > (0:ℝ), ∀ ε > (0:ℝ), ∀ β > (0:ℝ), ∀ᶠ s : ℕ in atTop, Nonempty (Data L A a B ε β s) := by
  let D := L.drawing
  obtain ⟨P,allP⟩ := D.full_speedPorts hg
  let M := P.staticMarks D allP
  obtain ⟨a,ha,den⟩ := density_rate D
  obtain ⟨B,hB,wid⟩ := width_rate D M A (by linarith)
  obtain ⟨c,hc,rate⟩ := bill_rate D M
  refine ⟨a,ha,B,hB,fun ε hε β hβ => ?_⟩
  have pc : 0 < c := by linarith
  let γ := β/(8*c)
  have hγ : 0 < γ := div_pos hβ (by positivity)
  filter_upwards [den γ hγ,wid γ hγ,hb (A+1) ε γ (by linarith) hε hγ,rate (β/2) (half_pos hβ),eventually_ge_atTop 1]
    with s hd hw hh hrate hs
  let W := {z | B*s < ((strip (A*s) (X z)).card:ℝ)}
  let R := {z | ((rows s (0,0) (X z)).card:ℝ) < 2*a*s^2}
  let H := Breadth.Heavy (Breadth.ofChart L) univ ((A+1)*s) (ε*s) (m-1)
  let K := rootKey L A s
  have mW : MeasurableSet W := measurableSet_lt measurable_const ((measurable_of_countable (fun U : Finset Flag => (U.card:ℝ))).comp ((measurable_strip _).comp D.measurable))
  have mR : MeasurableSet R := measurableSet_lt ((measurable_of_countable (fun U : Finset Cell => (U.card:ℝ))).comp ((measurable_rows _ _).comp D.measurable)) measurable_const
  have mH : MeasurableSet H := Breadth.measurableSet_heavy ..
  obtain ⟨T,hT⟩ := trim_catalogue K (measurable_fiber L A s) (integrable_const (μ := μ) (1:ℝ)) hγ
  let out := {z | K z ∉ T}
  have mo : MeasurableSet out := (measurable_rootKey L A s) (t := (T:Set (ListMark k m))ᶜ) trivial
  have po : μ.real out < γ := by simpa only [setIntegral_const,smul_eq_mul,mul_one] using hT
  -- Remove a Borel null superset of the exceptional locus. In particular
  -- every menu entry has an actual *valid, locally finite* realizing root.
  have regular : ∀ᵐ z ∂μ, Valid gap (X z) ∧ LocallyFinite (X z) ∧ Geometry (X z) (L.view z) :=
    D.valid.and (D.locallyFinite.and L.geometry)
  obtain ⟨junk,subJ,mJ,pJ⟩ := exists_measurable_superset_of_null (ae_iff.mp regular)
  let tail := out ∪ junk
  have pt : μ.real tail < γ := by
    have pj : μ.real junk = 0 := by rw [measureReal_def,pJ,ENNReal.toReal_zero]
    exact (measureReal_union_le (μ := μ) out junk).trans_lt (by linarith)
  let fail := ((W ∪ R) ∪ H) ∪ tail
  have mf : MeasurableSet fail := ((mW.union mR).union mH).union (mo.union mJ)
  let menu := T.filter (fun t => ∃ z ∈ failᶜ, K z = t)
  have mem z (hz : z ∈ failᶜ) : K z ∈ menu := mem_filter.mpr ⟨of_not_not fun hn => hz (Or.inr (Or.inl hn)),z,hz,rfl⟩
  refine ⟨{
    hs := hs
    hA := hA
    b := ⌊ε*s⌋₊
    b_eq := rfl
    few := Nat.floor_le (by positivity)
    menu := menu
    pass := failᶜ
    measurable_pass := mf.compl
    regular := fun z hz => of_not_not fun h => hz (Or.inr (Or.inr (subJ h)))
    member := mem
    realized := fun t ht => (mem_filter.mp ht).2
    width := fun _ hz => le_of_not_gt fun h => hz (Or.inl (Or.inl (Or.inl h)))
    density := fun _ hz => le_of_not_gt fun h => hz (Or.inl (Or.inl (Or.inr h)))
    broad := ?_
    integrable := integrable_bill D M _ hs
    badCost := ?_
    reroot := pairMass_reroot D M s hs
    largeStrip := wid }⟩
  · intro t ht; obtain ⟨z,hz,rfl⟩ := (mem_filter.mp ht).2
    exact rootKey_cap L hs (fun h => hz (Or.inl (Or.inr h)))
  · rw [compl_compl]; apply (hrate fail).trans
    have pf : μ.real fail ≤ 4*γ := (fail_union (fail_union (fail_union hw.le hd.le) hh.le) pt.le).trans_eq (by ring)
    have eqn : c*(4*γ) = β/2 := by dsimp [γ]; field_simp; ring
    linarith only [mul_le_mul_of_nonneg_left pf pc.le,eqn]
end

/-! ## The same local data at every translated tile -/
section
namespace Data
variable (d : Data L A a B ε β s)

abbrev cat := listCatalogue d.menu

-- Explicit `d` arguments allow field notation and fix the side and strip.
abbrev key (_d : Data L A a B ε β s) := Local.key L A s
abbrev num (_d : Data L A a B ε β s) := Local.num X A s
abbrev frame (_d : Data L A a B ε β s) := Local.frame L s

def G (z : Ω) (u : Weld.Tile) : Bool := decide (corner s u +ᵥ z ∈ d.pass)

def Y (u : Weld.Tile) (z : Ω) : ℝ := d.passᶜ.indicator (fun y => bill s (0,0) (X y)) (corner s u +ᵥ z)

theorem good_iff (z : Ω) (u : Weld.Tile) : d.G z u = true ↔ corner s u +ᵥ z ∈ d.pass := by simp [G]

theorem member_at {z : Ω} {u : Weld.Tile} (hu : d.G z u = true) : d.key z u ∈ d.menu := d.member _ ((d.good_iff z u).1 hu)

variable [MeasurableConstVAdd Cell Ω]

theorem integrable_Y (u : Weld.Tile) : Integrable (d.Y u) μ := by
  exact (L.drawing.erg.preserving (corner s u)).integrable_comp_of_integrable (d.integrable.indicator d.measurable_pass.compl)

theorem mean_Y (u : Weld.Tile) : ∫ z, d.Y u z ∂μ ≤ β := by
  unfold Y; rw [(L.drawing.erg.preserving (corner s u)).integral_comp (MeasurableEquiv.vadd _).measurableEmbedding,
    integral_indicator d.measurable_pass.compl]; exact d.badCost

omit [MeasurableConstVAdd Cell Ω] in
theorem Y_nonneg (u : Weld.Tile) (z : Ω) : 0 ≤ d.Y u z := by
  apply Set.indicator_nonneg; exact fun _ _ => zero_le_one.trans (one_le_bill ..)

/-- Valid on a common conull set. Slot bijectivity refers to *every* wire
in the full translated physical strip, whether or not witnessed in a row. -/
structure At (d : Data L A a B ε β s) (z : Ω) : Prop where
  valid : Valid gap (X z)
  loc : LocallyFinite (X z)
  geom : Geometry (X z) (L.view z)
  slots : ∀ u, Set.BijOn (d.num z u) (wires A s u (X z)) (range (d.key z u).1)
  literal : ∀ u, ∀ i ∈ wires A s u (X z), entry (d.key z u) (d.num z u i) =
    (L.view (corner s u +ᵥ z)).q (receive (corner s u) (X z) i)
  placed : ∀ u, ∀ i ∈ wires A s u (X z), ∃ c : k, c ≠ 0 ∧ (L.view z).q i =
    c • (d.frame z u : Matrix (Fin m) (Fin m) k).mulVec (entry (d.key z u) (d.num z u i))
  width : ∀ u, d.G z u = true → ((wires A s u (X z)).card:ℝ) ≤ B*s
  density : ∀ u, d.G z u = true → 2*a*s^2 ≤ ((rows s u (X z)).card:ℝ)
  finiteMass : ∀ u, pairMass s u (X z) < ∞
  cost_eq : ∀ u, d.Y u z = if d.G z u then 0 else bill s u (X z)

theorem ae_tiles : ∀ᵐ z ∂μ, d.At z := by
  filter_upwards [L.drawing.valid,L.drawing.locallyFinite,L.geometry,chart_tiles L A s,d.reroot,ae_all_iff.mpr L.drawing.equivariant]
    with z v loc geom charts reroot shift
  refine ⟨v,loc,geom,fun u => (charts u).1,fun u => (charts u).2.1,fun u => (charts u).2.2,?_,?_,fun u => (reroot u).2,?_⟩
  · intro u hu
    have eqn := (charts u).1.ncard_eq
    simp only [Set.ncard_coe_finset,card_range] at eqn
    rw [eqn]; exact d.width _ ((d.good_iff _ _).1 hu)
  · intro u hu; have h := d.density _ ((d.good_iff _ _).1 hu)
    rw [shift] at h
    rwa [← rows_shift d.hs,card_image_of_injective _ (add_right_injective _)]
  · intro u; by_cases h : corner s u +ᵥ z ∈ d.pass
    · simp [Y,G,h]
    · simp [Y,G,h,bill,(reroot u).1]

include d in
/-- The strip for the **whole central crop** grows linearly with physical
side. Uniform over deterministic centers, with the same `B` as at a tile.
This is not a sum of local arities. -/
theorem central_strip {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ R : ℕ in atTop, ∀ o : Weld.Tile,
    μ.real {z | B*(side s R) < ((wires (2*(2*(R:ℝ)+1)) s o (X z)).card:ℝ)} < γ := by
  filter_upwards [(side_tendsto d.hs).eventually (d.largeStrip γ hγ)] with R hR o
  let g := corner s o; let n := side s R
  let E := {z | B*(n:ℝ) < ((strip (A*n) (X z)).card:ℝ)}
  have mE : MeasurableSet E := measurableSet_lt measurable_const ((measurable_of_countable (fun U : Finset Flag => (U.card:ℝ))).comp ((measurable_strip _).comp L.drawing.measurable))
  apply lt_of_le_of_lt (b := μ.real ((g +ᵥ ·) ⁻¹' E)) _ ((L.drawing.erg.preserving g).measureReal_preimage mE.nullMeasurableSet ▸ hR)
  apply real_mono_ae; filter_upwards [L.drawing.valid,L.drawing.locallyFinite,L.drawing.equivariant g,
    (L.drawing.erg.preserving g).quasiMeasurePreserving.tendsto_ae L.drawing.locallyFinite] with z valid loc hx newLoc h
  change LocallyFinite (X (g +ᵥ z)) at newLoc
  let width := 2*(2*(R:ℝ)+1)
  have eqn := (strip_receive (A := width) valid.nameLaw loc o (hx ▸ newLoc)).ncard_eq
  simp only [Set.ncard_coe_finset] at eqn
  change (wires width s o (X z)).card = (strip (width*s) (Code.shift g (X z))).card at eqn
  rw [← hx] at eqn
  have mono : strip (width*s) (X (g +ᵥ z)) ⊆ strip (A*n) (X (g +ᵥ z)) := by
    intro i hi; obtain ⟨rep,small⟩ := (mem_strip newLoc _ _).mp hi
    have le : width*s ≤ A*n := by
      have := mul_le_mul_of_nonneg_right d.hA (Nat.cast_nonneg (α := ℝ) n)
      simpa [n,side,width,mul_assoc] using this
    exact (mem_strip newLoc _ _).mpr ⟨rep,small.trans le⟩
  change B*(n:ℝ) < ((wires width s o (X z)).card:ℝ) at h
  exact h.trans_le (Nat.cast_le.mpr (eqn.le.trans (card_le_card mono)))
end Data
end

/-! ## Finite complete crops and actual frame placements -/
section
/-- Exact geometric data inherited from `Weld.complete_crop`. -/
structure Complete (x : Code) (gap A : ℝ) (s : ℕ) (H : Finset Weld.Tile) (P : Patch Flag Cell) : Prop where
  pos : P.pos = x.pos
  vel : P.vel = x.vel
  off : P.off = x.off
  role : P.role = Prod.snd
  slot : ∀ p j, P.slot p j = repOf x (p,j)
  portGap : ∀ d : ℕ, 4 ≤ (d:ℝ)*gap → P.PortGap d
  rep : ∀ i ∈ P.bank, isRep x i
  rows_eq : ∀ u ∈ H, P.rows s u = rows s u x
  wires_eq : ∀ u ∈ H, P.wires A s u = wires A s u x

theorem exists_complete {x : Code} {gap : ℝ} (valid : Valid gap x) (hg : 0 < gap) (loc : LocallyFinite x)
    (A : ℝ) {s : ℕ} (hs : 0 < s) (H : Finset Weld.Tile) : ∃ P, Complete x gap A s H P := by
  obtain ⟨P,pos,vel,off,role,slot,gap,rep,full⟩ := complete_crop valid hg loc A hs H
  refine ⟨P,pos,vel,off,role,slot,gap,rep,?_,?_⟩
  · intro u hu; ext p; exact (Set.ext_iff.mp (full _ hu).1 p).trans (mem_rows hs u x p).symm
  · intro u hu; ext i; exact (Set.ext_iff.mp (full _ hu).2 i).trans (mem_wires loc A s u i).symm

variable {d : Data L A a B ε β s} {z : Ω} {H : Finset Weld.Tile} {P : Patch Flag Cell}

namespace Data
def cut (d : Data L A a B ε β s) (H : Finset Weld.Tile) (z : Ω) (u : Weld.Tile) : Bool :=
  decide (u ∈ H) && d.G z u

theorem cut_iff (u : Weld.Tile) : d.cut H z u = true ↔ u ∈ H ∧ d.G z u = true := by simp [cut]

abbrev r (_d : Data L A a B ε β s) := ⌈a*(s:ℝ)^2⌉₊
abbrev N (_d : Data L A a B ε β s) := ⌊B*s⌋₊
abbrev e (d : Data L A a B ε β s) := m*d.b

/-- Labels are the actual local list key and slot number; no post-hoc
permutation matching the menus of two tiles is required. -/
def At.labeling (hz : d.At z) (C : Complete (X z) gap A s H P) : Labeling P A s (d.cut H z) d.cat where
  key := d.key z
  num := d.num z
  member u hu := d.member_at ((cut_iff u).1 hu).2
  maps u hu := by rw [C.wires_eq _ ((cut_iff u).1 hu).1]; exact (hz.slots u).mapsTo
  inj u hu := by rw [C.wires_eq _ ((cut_iff u).1 hu).1]; exact (hz.slots u).injOn

def At.atlas (hz : d.At z) (C : Complete (X z) gap A s H P) : Weld.Atlas P A s (d.cut H z) d.cat (RingHom.id k) :=
  Weld.Atlas.ofFrames _ (hz.labeling C) (d.frame z) (L.view z).q
    (fun i hi => hz.geom.nonzero (C.rep i hi).1)
    (fun u hu i hi => hz.placed u i ((C.wires_eq _ ((cut_iff u).1 hu).1) ▸ hi))

theorem At.atlas_read (hz : d.At z) (C : Complete (X z) gap A s H P) (w : Weld.Tile) (i : Flag) :
    (hz.atlas C).read w i = (L.lift (corner s w) z : Matrix (Fin m) (Fin m) k).mulVec ((L.view z).q i) := by
  change ((↑(((L.lift _ z)⁻¹)⁻¹) : Matrix (Fin m) (Fin m) k)).mulVec _ = _
  rw [inv_inv]

theorem At.quality (hz : d.At z) (C : Complete (X z) gap A s H P) (ha : 0 ≤ a) (paidNames : (m:ℝ)*ε ≤ a) :
    P.Quality A s (d.cut H z) d.r d.N d.e := by
  refine ⟨d.hA,d.hs,?_,?_⟩
  · intro u hu; obtain ⟨inH,good⟩ := (cut_iff u).1 hu
    rw [C.rows_eq _ inH,← Nat.ceil_add_natCast (mul_nonneg ha (sq_nonneg (s:ℝ))),Nat.ceil_le]
    have sl : (d.e:ℝ) ≤ a*s := calc
      _ = (m:ℝ)*d.b := Nat.cast_mul ..
      _ ≤ (m:ℝ)*(ε*s) := mul_le_mul_of_nonneg_left d.few (Nat.cast_nonneg _)
      _ ≤ a*s := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right paidNames (Nat.cast_nonneg _)
    rw [Nat.cast_mul d.e s]; linarith only [hz.density u good,mul_le_mul_of_nonneg_right sl (Nat.cast_nonneg (α := ℝ) s)]
  · intro u hu; obtain ⟨inH,good⟩ := (cut_iff u).1 hu; rw [C.wires_eq _ inH]; exact Nat.le_floor (hz.width _ good)

theorem At.run (hz : d.At z) (C : Complete (X z) gap A s H P) (ha : 0 ≤ a) (hB : 0 ≤ B)
    {D R : ℕ} {η : ℝ} (port : 4 ≤ (D:ℝ)*gap) (hr : 0 < R) (pos : 0 < η) (cutoff : η ≤ 1/32)
    (paidNames : (m:ℝ)*ε ≤ a) (slack : (Patch.areaFactor D:ℝ)*(B*(m*ε)+η) < a^2*((1-η)/64)) :
    P.Run A s (d.cut H z) d.r d.N d.e D R η := by
  refine ⟨hz.quality C ha paidNames,C.portGap _ port,hr,pos,cutoff,Patch.slack_of_rates d.hs ha (by linarith)
    (Nat.le_ceil _) (Nat.floor_le (mul_nonneg hB (Nat.cast_nonneg s))) ?_ slack⟩
  change ((m*d.b:ℕ):ℝ) ≤ _; push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left d.few (Nat.cast_nonneg _)

theorem At.weight_le (hz : d.At z) (C : Complete (X z) gap A s H P) {u : Weld.Tile} (hu : u ∈ H) :
    P.weight s (d.cut H z) u ≤ d.Y u z := by
  rw [hz.cost_eq]; simp only [Patch.weight,cut,decide_eq_true hu,Bool.true_and]
  split <;> first | exact le_rfl | skip
  unfold bill; apply add_le_add_right; apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono (hz.finiteMass u).ne (contacts_le_pairMass P C.role C.off C.vel C.rep s u)

variable [MeasurableConstVAdd Cell Ω]

/-- Both physical grids pay from the same sum of translated costs. It suffices
to bound that sum on the conull set of tiles with valid geometric data. -/
theorem from_sum (d : Data L A a B ε β s) (H : Finset Weld.Tile) {t δ : ℝ} (ht : 0 < t)
    (budget : H.card*β ≤ δ*t) {Q : Ω → Prop}
    (pass : ∀ z, d.At z → ∑ u ∈ H, d.Y u z ≤ t → Q z) : μ.real {z | ¬ Q z} ≤ δ := by
  let F (z : Ω) := ∑ u ∈ H, d.Y u z
  have hi := fun u (_ : u ∈ H) => d.integrable_Y u
  have nn : 0 ≤ᵐ[μ] F := ae_of_all _ fun z => sum_nonneg fun u _ => d.Y_nonneg u z
  have cost : ∫ z, F z ∂μ ≤ H.card*β := by
    dsimp [F]; rw [integral_finsetSum H hi]; exact (sum_le_sum (fun u _ => d.mean_Y u)).trans_eq (by simp)
  apply le_of_mul_le_mul_left _ ht
  rw [mul_comm t δ]; apply le_trans _ (cost.trans budget)
  apply le_trans _ (mul_meas_ge_le_integral_of_nonneg nn (integrable_finsetSum H hi) t)
  apply mul_le_mul_of_nonneg_left _ ht.le; apply real_mono_ae
  filter_upwards [d.ae_tiles] with z hz fail using le_of_not_ge fun h => fail (pass z hz h)
end Data
end

/-! ## The cheap second physical cover -/
section
/-- Each half-open unit square has at most one true point. Thus the full
bad-tile row loss is at most one tile area, also for boundary offset 1. -/
theorem rows_card_le {x : Code} {gap : ℝ} (v : Valid gap x) {s : ℕ} (hs : 0 < s) (u : Weld.Tile) :
    (rows s u x).card ≤ s^2 := by
  let g := corner s u
  let bins := Ico g.1 (g.1+s) ×ˢ Ico g.2 (g.2+s)
  let f (p : Cell) : Cell := (⌊(x.pos p).1⌋,⌊(x.pos p).2⌋)
  have maps : Set.MapsTo f (rows s u x) bins := by
    intro p hp; obtain ⟨⟨l,r⟩,b,t⟩ := (addr_iff hs u _).mp ((mem_rows hs u x p).mp hp).2
    have ax {t : ℝ} {z : ℤ} (lo : 0 ≤ t-z) (up : t-z < s) : ⌊t⌋ ∈ Ico z (z+s) :=
      mem_Ico.mpr ⟨Int.le_floor.mpr (by linarith),Int.floor_lt.mpr (by push_cast; linarith)⟩
    exact mem_product.mpr ⟨ax l r,ax b t⟩
  have inj : Set.InjOn f (rows s u x) := by
    intro p hp q hq eqn; by_contra ne
    have sep := v.separated ((mem_rows hs u x p).mp hp).1 ((mem_rows hs u x q).mp hq).1 ne
    exact sep.not_gt (dist_lt_one_of_cell_eq eqn)
  apply (card_le_card_of_injOn f maps inj).trans; simp [bins,sq]

namespace Data
variable (d : Data L A a B ε β s)

def goodTiles (H : Finset Weld.Tile) (z : Ω) := H.filter fun u => d.G z u = true

def miss (H : Finset Weld.Tile) (z : Ω) := (H.filter fun u => d.G z u = false).biUnion fun u => rows s u (X z)

theorem covered (H : Finset Weld.Tile) (z : Ω) : H.biUnion (fun u => rows s u (X z)) ⊆
    d.miss H z ∪ (d.goodTiles H z).biUnion (fun u => rows s u (X z)) := by
  intro p hp; obtain ⟨u,hu,hp⟩ := mem_biUnion.mp hp
  cases h : d.G z u with
  | false => exact mem_union_left _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,h⟩,hp⟩)
  | true => exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,h⟩,hp⟩)

variable {d} {z : Ω}

theorem At.miss_bound (hz : d.At z) (H : Finset Weld.Tile) :
    ((d.miss H z).card:ℝ) ≤ (s:ℝ)^2 * ∑ u ∈ H, d.Y u z := by
  let F := H.filter fun u => d.G z u = false
  calc _ ≤ ∑ u ∈ F, ((rows s u (X z)).card:ℝ) := by exact_mod_cast (card_biUnion_le (s := F) (t := fun u => rows s u (X z)))
       _ ≤ ∑ u ∈ F, (s:ℝ)^2 * d.Y u z := by
          apply sum_le_sum; intro u hu
          have one : 1 ≤ d.Y u z := by rw [hz.cost_eq,(mem_filter.mp hu).2]; exact one_le_bill ..
          calc _ ≤ (s:ℝ)^2 := by exact_mod_cast rows_card_le hz.valid d.hs u
               _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) one
       _ ≤ ∑ u ∈ H, (s:ℝ)^2 * d.Y u z := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => mul_nonneg (sq_nonneg _) (d.Y_nonneg ..)
       _ = _ := (mul_sum ..).symm

/-- All four true names of a physical row are listed. The load uses the
actual canonical names, so applies to any subchunk cut out on the first pass. -/
theorem At.cover_load (hz : d.At z) (hg : 0 < gap) (u : Weld.Tile) :
    (∀ p ∈ rows s u (X z), ∀ j, repOf (X z) (p,j) ∈ wires A s u (X z)) ∧
    ∀ (U : Finset Cell), U ⊆ rows s u (X z) → ∀ i ∈ wires A s u (X z),
      (U.filter (fun p => ∃ j, repOf (X z) (p,j) = i)).card ≤ s := by
  obtain ⟨P,C⟩ := exists_complete hz.valid hg hz.loc A d.hs {u}
  have h := mem_singleton_self u
  rw [← C.rows_eq u h,← C.wires_eq u h]
  refine ⟨fun p hp j => C.slot p j ▸ P.slot_listed d.hA d.hs hp j,?_⟩
  intro U sub i hi
  let F := U.filter fun p => ∃ j, repOf (X z) (p,j) = i
  have rows (p) (hp : p ∈ F) := sub (mem_filter.mp hp).1
  have b := P.wire_load (F := F) (z := u) (n := 0) d.hs (mem_filter.mp hi).1 (fun p hp => (mem_filter.mp (rows _ hp)).1)
    (fun p hp => by rw [(mem_filter.mp (rows p hp)).2]; simp) (fun p hp => by
      obtain ⟨j,eqn⟩ := (mem_filter.mp hp).2; rw [← eqn,← C.slot]; exact P.onWire p (mem_filter.mp (rows p hp)).1 j)
  simpa only [side,Nat.mul_zero,Nat.zero_add,Nat.one_mul] using b

end Data
end

/-! ## Reading the local data in the downstream interfaces -/
section
open Weld.Arithmetic

/-- Local evidence for `Catalogue.descend` at the concrete public field;
no global algebra or field instance is installed. -/
theorem algebraic_k₀ : Algebra.IsAlgebraic ℚ Periods.k₀ :=
  ⟨fun x => (isAlgebraic_algebraMap_iff (R := ℚ) (A := ℝ) (S := Periods.k₀) (algebraMap Periods.k₀ ℝ).injective).mp (Periods.mem_k₀.mp x.property)⟩

variable {z : Ω} {d : Data L A a B ε β s}
  {P : Patch Flag Cell} {H : Finset Weld.Tile}

namespace Data
abbrev descent (d : Data L A a B ε β s) [Algebra.IsAlgebraic ℚ k] : Descent d.cat := d.cat.descend

def k₀Descent {L₀ : Law Periods.k₀ μ gap X m} (d₀ : Data L₀ A a B ε β s) : Descent d₀.cat := by
  let _ := algebraic_k₀; exact d₀.descent

/-- The four marked row names and their two actual interpolations in a
single target. Applies in particular to `U = Arithmetic.keptRows ...`. -/
theorem At.marked (hz : d.At z) (C : Complete (X z) gap A s H P) (w : Weld.Tile) {U : Finset Cell}
    (live : ∀ p ∈ U, (X z).live p = true) : Marked P ((hz.atlas C).read w) U := by
  let T := glEquiv (L.lift (corner s w) z)
  intro p hp; have hl := live p hp
  have read (j : Role) : (hz.atlas C).read w (P.slot p j) = T ((L.view z).q (p,j)) := by
    rw [hz.atlas_read,C.slot,← hz.geom.named (hz.valid.nameLaw.same_repOf (i := (p,j)) hl)]; rfl
  simp only [read]
  constructor
  · have independent := (hz.geom.pair_independent hz.valid hl (by decide : (0:Role) ≠ 1)).map' T.toLinearMap T.ker
    have eqn : (fun j => T ((L.view z).q (p,inRole j))) = T.toLinearMap ∘ ![(L.view z).q (p,0),(L.view z).q (p,1)] := by funext j; fin_cases j <;> rfl
    rw [eqn]; exact independent
  · intro j; obtain ⟨c,e,eqn⟩ := hz.geom.pencil p hl (outRole j) 0 1 (by fin_cases j <;> decide) (by fin_cases j <;> decide) (by decide)
    refine ⟨![c,e],?_⟩; rw [eqn,map_add,map_smul,map_smul,Fin.sum_univ_two]; rfl

variable [MeasurableConstVAdd Cell Ω]

/-- Event for the second input arity. It controls every subbank/selection
of rows on the central square, even if the crop was constructed for a
smaller local strip. No sum of local arities enters the bound. -/
theorem central_event (d : Data L A a B ε β s) {γ : ℝ} (hγ : 0 < γ) : ∀ᶠ R : ℕ in atTop, ∀ o : Weld.Tile,
    μ.real {z | ¬ ∀ (H : Finset Weld.Tile) (P : Patch Flag Cell), Complete (X z) gap A s H P → ∀ Z ⊆ square o R,
      ((P.used (Z.biUnion (P.rows s))).card:ℝ) ≤ B*side s R} ≤ γ := by
  filter_upwards [d.central_strip hγ] with R rate o
  apply le_trans _ (rate o).le; apply real_mono_ae
  filter_upwards [L.drawing.locallyFinite] with z loc fail
  apply lt_of_not_ge; intro pass; apply fail; intro H P C Z hZ
  have eqn : Z.biUnion (P.rows s) = @Finset.biUnion _ _ (fun _ _ => Classical.propDecidable _) Z (P.rows s) := by ext; simp only [mem_biUnion]
  rw [eqn]; apply P.used_le_of_strip (B := B) d.hs hZ
  apply le_trans _ pass; apply Nat.cast_le.mpr; apply card_le_card
  intro i hi; obtain ⟨hb,off⟩ := mem_filter.mp hi; rw [C.off,C.vel] at off
  exact (mem_wires loc _ s o i).mpr ⟨C.rep _ hb,off⟩
end Data
end

/-! ## A second grid can cross the first grid -/

def coverRadius (n s : ℕ) := ⌈(n:ℝ)/s⌉₊

theorem cover_area {n s : ℕ} (hs : 0 < s) (hn : s ≤ n) :
    (s:ℝ)^2 * (square (0,0) (coverRadius n s)).card ≤ 25*(n:ℝ)^2 := by
  have pos : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have le : ((coverRadius n s):ℝ)*s ≤ (n:ℝ)+s := by
    have ceil := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg (α := ℝ) n) pos.le)).le pos.le
    rw [add_mul,div_mul_cancel₀ _ pos.ne',one_mul] at ceil; exact ceil
  have scaled : (2*(coverRadius n s:ℝ)+1)*s ≤ 5*(n:ℝ) := by linarith [Nat.cast_le (α := ℝ) |>.mpr hn]
  rw [card_square]; push_cast; nlinarith only [mul_self_le_mul_self (by positivity) scaled]

theorem first_inside_second (x : Code) {t s : ℕ} (ht : 0 < t) (hs : 0 < s) (R : ℕ) :
    (square (0,0) R).biUnion (fun u => rows t u x) ⊆
    (square (0,0) (coverRadius (side t R) s)).biUnion (fun u => rows s u x) := by
  intro p hp; obtain ⟨u,hu,hp⟩ := mem_biUnion.mp hp
  obtain ⟨live,eqn⟩ := (mem_rows ht u x p).mp hp
  let n := side t R; let K := coverRadius n s
  have bound := within ht (eqn ▸ hu : addr t (x.pos p) ∈ square (0,0) R)
  have pos : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have size : (n:ℝ)/s ≤ K := Nat.le_ceil _
  have axis {r : ℝ} (h : |r| ≤ n) : (0:ℤ)-K ≤ ⌊r/s⌋ ∧ ⌊r/s⌋ ≤ (0:ℤ)+K := by
    have l := (div_le_div_of_nonneg_right (abs_le.mp h).2 pos.le).trans size
    have b : -(K:ℝ) ≤ r/s := by have := div_le_div_of_nonneg_right (abs_le.mp h).1 pos.le; rw [neg_div] at this; linarith
    exact ⟨Int.le_floor.mpr (by simpa using b),Int.cast_le (R := ℝ) |>.mp (by simpa using (Int.floor_le _).trans l)⟩
  have addr : addr s (x.pos p) ∈ square (0,0) K := by
    exact mem_square.mpr ⟨axis (by simpa using bound.1),axis (by simpa using bound.2)⟩
  exact mem_biUnion.mpr ⟨_,addr,(mem_rows hs _ _ _).mpr ⟨live,rfl⟩⟩

variable [MeasurableConstVAdd Cell Ω]
namespace Data
/-- On this one event the miss plus the maximum load charge for `places`
exceptional slices per second tile is small in units of the **first** crop
area. The rows to be retained by a first weld may be chosen on this event. -/
theorem second_event (d : Data L A a B ε β s) {t R : ℕ} (ht : 0 < t) (big : s ≤ side t R) (places : ℕ)
    {γ : ℝ} (hγ : 0 < γ) :
    let n := side t R
    let H := square (0,0) (coverRadius n s)
    μ.real {z | ¬ (d.At z ∧
      (square (0,0) R).biUnion (fun u => rows t u (X z)) ⊆ d.miss H z ∪ (d.goodTiles H z).biUnion (fun u => rows s u (X z)) ∧
      ((d.miss H z).card:ℝ) + (d.goodTiles H z).card * ((places:ℝ)*d.b*s) ≤ 25*(γ+places*ε)*(n:ℝ)^2)} ≤ β/γ := by
  intro n H
  have pos : (0:ℝ) < H.card := Nat.cast_pos.mpr (card_square_pos ..)
  apply d.from_sum H (mul_pos hγ pos) (by rw [← mul_assoc,div_mul_cancel₀ _ hγ.ne',mul_comm])
  intro z hz le
  have miss := (hz.miss_bound H).trans (mul_le_mul_of_nonneg_left le (sq_nonneg _))
  refine ⟨hz,(first_inside_second _ ht d.hs R).trans (d.covered H z),?_⟩
  have sPos : (0:ℝ) < s := Nat.cast_pos.mpr d.hs
  have ePos : 0 ≤ ε := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg (α := ℝ) d.b).trans d.few) sPos
  have coeff : 0 ≤ γ+places*ε := add_nonneg hγ.le (mul_nonneg (Nat.cast_nonneg _) ePos)
  have cells : ((d.goodTiles H z).card:ℝ) ≤ H.card := Nat.cast_le.mpr (card_filter_le ..)
  have price : (places:ℝ)*d.b*s ≤ (places:ℝ)*ε*s^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d.few (Nat.cast_nonneg (α := ℝ) places)) sPos.le]
  have area := cover_area d.hs big
  change (s:ℝ)^2 * H.card ≤ 25*(n:ℝ)^2 at area
  linarith only [miss,mul_le_mul cells price (by positivity) (Nat.cast_nonneg (α := ℝ) H.card),mul_le_mul_of_nonneg_left area coeff]
end Data

/-! # Choosing the first paid run from the same fixed-rate entrance

The slack and the halo expectation are paid *before* choosing `s` or the
finite catalogue. Nothing in the choices refers to a field, prime or crop.
The endpoint is reusable for every deterministic radius and center. -/

structure FirstRates (m : ℕ) (gap a B loss : ℝ) where
  D : ℕ
  port : 4 ≤ (D:ℝ)*gap
  ε : ℝ
  ε_pos : 0 < ε
  β : ℝ
  β_pos : 0 < β
  η : ℝ
  η_pos : 0 < η
  cutoff : η ≤ 1/32
  names : (m:ℝ)*ε ≤ a
  slack : (Patch.areaFactor D:ℝ)*(B*(m*ε)+η) < a^2*((1-η)/64)
  budget : 9*(Patch.haloFactor D:ℝ)*β ≤ η*loss^2

def firstRates (m : ℕ) {gap a B loss : ℝ} (hg : 0 < gap) (ha : 0 < a) (hB : 0 ≤ B) (hl : 0 < loss) :
    FirstRates m gap a B loss := by
  apply Classical.choice
  let D := ⌈4/gap⌉₊; have port : 4 ≤ (D:ℝ)*gap := (div_le_iff₀ hg).mp (Nat.le_ceil _)
  obtain ⟨w,hw,η,hη,cutoff,slack⟩ := Patch.exists_slack_rates (B := B) ha D
  let ε := min a w / ((m:ℝ)+1)
  have hε : 0 < ε := div_pos (lt_min ha hw) (by positivity)
  have small : (m:ℝ)*ε ≤ min a w := calc
    _ ≤ ((m:ℝ)+1)*ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
    _ = _ := by dsimp [ε]; field_simp
  let β := η*loss^2/(9*(Patch.haloFactor D:ℝ))
  have pos : (0:ℝ) < 9*(Patch.haloFactor D:ℝ) := by simp [Patch.haloFactor]; positivity
  refine ⟨⟨D,port,ε,hε,β,div_pos (mul_pos hη (pow_pos hl _)) pos,η,hη,cutoff,
    small.trans (min_le_left ..),?_,?_⟩⟩
  · apply lt_of_le_of_lt _ slack; gcongr; exact small.trans (min_le_right ..)
  · dsimp [β]; rw [mul_div_cancel₀ _ pos.ne']

variable {loss : ℝ}

/-- Off a set of probability at most `loss` there is a paid complete crop
in the actual sample. Its atlas is `hz.atlas C`, with exactly the matrix
and readout specified by `hz.atlas_read`. -/
theorem FirstRates.event (t : FirstRates m gap a B loss) (d : Data L A a B t.ε t.β s) (hg : 0 < gap)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hl : 0 < loss) (o : Weld.Tile) {R : ℕ} (hr : 0 < R) :
    let H := square o (R+Patch.halo t.D R)
    μ.real {z | ¬ (d.At z ∧ ∃ P, Complete (X z) gap A s H P ∧
      P.Run A s (d.cut H z) d.r d.N d.e t.D R t.η ∧ P.Paid s (d.cut H z) o R t.D t.η loss)} ≤ loss := by
  intro H
  let n : ℝ := (square o R).card
  have pos : 0 < n := Nat.cast_pos.mpr (card_square_pos ..)
  have area : (H.card:ℝ) ≤ (Patch.haloFactor t.D:ℝ)*n := by dsimp [H,n]; exact_mod_cast Patch.halo_area o R t.D
  apply d.from_sum H (div_pos (mul_pos t.η_pos (mul_pos hl pos)) (by norm_num : (0:ℝ) < 9))
  · linarith only [mul_le_mul_of_nonneg_right area t.β_pos.le,mul_le_mul_of_nonneg_right t.budget pos.le]
  intro z hz le; obtain ⟨P,C⟩ := exists_complete hz.valid hg hz.loc A d.hs H
  refine ⟨hz,P,C,hz.run C ha hB t.port hr t.η_pos t.cutoff t.names t.slack,?_⟩
  exact (mul_le_mul_of_nonneg_left (sum_le_sum (fun _ hu => hz.weight_le C hu)) (by norm_num : (0:ℝ) ≤ 9)).trans
    (by dsimp only [n] at le; linarith only [le])

/-- First side and finite catalogue; `exists_data` with the same rates can
then be used again with *new* tolerances for the second catalogue. -/
theorem first_and_reuse (L : Law k μ gap X m) (hg : 0 < gap) (hb : Breadth.Broad (Breadth.ofChart L) (m-1))
    (hA : 2 ≤ A) (hl : 0 < loss) : ∃ a > (0:ℝ), ∃ B > (0:ℝ),
    (∀ ε > (0:ℝ), ∀ β > (0:ℝ), ∀ᶠ s : ℕ in atTop, Nonempty (Data L A a B ε β s)) ∧
    ∃ t : FirstRates m gap a B loss, ∀ᶠ s : ℕ in atTop, Nonempty (Data L A a B t.ε t.β s) := by
  obtain ⟨a,ha,B,hB,prod⟩ := exists_data L hg hb hA
  let t := firstRates m hg ha hB.le hl
  exact ⟨a,ha,B,hB,prod,t,prod _ t.ε_pos _ t.β_pos⟩

end E101.Bridge.Local
