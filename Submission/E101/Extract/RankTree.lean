/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Extract.Jensen
public import Submission.E101.Geometry.RankLocal

@[expose] public noncomputable section

/-!
# Dyadic squares with half-open bills and closed rank vertices

`lev` is the *absolute* exponent (larger is coarser), `a` the quotient
address on the Jensen board. A `Partition` covers unit cells exactly once.
The one-sided clipping in `halo` is inactive inside the quarter top.
-/
namespace E101.RankTree
open Finset RankBill RankLocal MeasureTheory

abbrev Addr := ℕ × ℕ

structure Node where
  lev : ℕ
  a : Addr
  deriving DecidableEq, Inhabited, Repr

namespace Node
def side (S : Node) : ℕ := 2 ^ S.lev
def x (S : Node) := S.a.1 * S.side
def y (S : Node) := S.a.2 * S.side
def rect (S : Node) := Rect.square S.x S.y S.side
abbrev cells (S : Node) := S.rect.cells

theorem side_pos (S : Node) : 0 < S.side := Nat.two_pow_pos _
@[simp] theorem card_cells (S : Node) : S.cells.card = S.side^2 := Jensen.tile_card ..
theorem mem_cells {S : Node} {p : Addr} : p ∈ S.cells ↔ Jensen.address S.lev p = S.a := Jensen.mem_tile

theorem corner_mem (S : Node) : (S.x,S.y) ∈ S.cells := by
  have := S.side_pos; simp only [Rect.mem_cells,rect,Rect.square]; omega

/-- Recover endpoint containment from a statement about half-open atoms. -/
theorem fits_of_cells {S : Node} {R : Rect} (h : S.cells ⊆ R.cells) : Fits S.rect R := by
  have := S.side_pos
  have lo := Rect.mem_cells.mp (h S.corner_mem)
  have ht : (S.x+S.side-1,S.y+S.side-1) ∈ S.cells := by simp only [Rect.mem_cells,rect,Rect.square]; omega
  have hi := Rect.mem_cells.mp (h ht)
  constructor <;> dsimp only [rect,Rect.square] <;> omega

/-- Intersecting dyadic squares nest, including on quotient-address boundaries. -/
theorem subset_of_overlap {T M : Node} (hl : T.lev ≤ M.lev) (h : ¬ Disjoint T.cells M.cells) :
    T.cells ⊆ M.cells := by
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp h
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hl
  intro z hz; apply mem_cells.mpr
  rw [← mem_cells.mp hp',hn,Jensen.address_add,Jensen.address_add,mem_cells.mp hp,mem_cells.mp hz]

theorem eq_of_overlap {T M : Node} (hl : T.lev = M.lev) (h : ¬ Disjoint T.cells M.cells) : T = M := by
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp h
  have ha := (mem_cells.mp hp).symm.trans (hl.symm ▸ mem_cells.mp hp')
  cases T; cases M; congr

/-- `m` side-lengths on each side of the square. -/
def halo (S : Node) (m : ℕ) : Rect := ⟨S.x-m*S.side,S.x+S.side+m*S.side,S.y-m*S.side,S.y+S.side+m*S.side⟩

theorem halo_mono {T M : Node} (h : T.cells ⊆ M.cells) (m : ℕ) : (T.halo m).cells ⊆ (M.halo m).cells := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fits_of_cells h
  dsimp only [rect,Rect.square] at h₁ h₂ h₃ h₄
  have hm := Nat.mul_le_mul_left m (show T.side ≤ M.side by omega)
  apply Rect.cells_subset <;> dsimp only [halo] <;> omega

theorem card_halo_le (S : Node) (m : ℕ) : (S.halo m).cells.card ≤ (2*m+1)^2 * S.side^2 := by
  rw [Rect.card_cells]
  dsimp only [halo]
  calc
    _ ≤ (S.side+2*(m*S.side))*(S.side+2*(m*S.side)) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

/-- Designated quarter of `H`: address `(1,1)` in its 4-by-4 array. -/
def quarter (l : ℕ) (a : Addr) : Node := ⟨l,(4*a.1+1,4*a.2+1)⟩

theorem quarter_margin (l : ℕ) (a : Addr) : ((quarter l a).halo 1).cells ⊆ (mk (l+2) a).cells := by
  apply Rect.cells_subset <;>
    simp [quarter,rect,Rect.square,halo,x,y,side,pow_add,add_mul] <;> ring_nf <;> omega

def Child (C S : Node) : Prop := C.lev+1 = S.lev ∧ C.a ∈ Jensen.tile 1 S.a

theorem Child.sub {C S : Node} (h : Child C S) : C.cells ⊆ S.cells := by
  intro z hz; apply mem_cells.mpr
  rw [← h.1,Jensen.address_add,mem_cells.mp hz,Jensen.mem_tile.mp h.2]
end Node

/-- A partition of rank cells, not the false assertion that *closed* squares
are disjoint on their shared edges. -/
structure Partition (F : Finset Node) (Q : Node) : Prop where
  disjoint : (F : Set Node).PairwiseDisjoint Node.cells
  cover : F.biUnion Node.cells = Q.cells

namespace Partition
variable {F : Finset Node} {Q : Node}

theorem subset (h : Partition F Q) {S} (hs : S ∈ F) : S.cells ⊆ Q.cells :=
  h.cover ▸ subset_biUnion_of_mem Node.cells hs

theorem area (h : Partition F Q) : ∑ S ∈ F, S.side^2 = Q.side^2 := by
  simp only [← Node.card_cells, ← card_biUnion h.disjoint, h.cover]
end Partition

/-! ## The four-child stopping tree -/

inductive Stopped (P : Node → Prop) (bottom : ℕ) : Node → Finset Node → Prop
  | leaf (S : Node) (pass : P S) (floor : bottom ≤ S.lev)
      (reason : S.lev = bottom ∨ ∃ C, C.Child S ∧ ¬ P C) : Stopped P bottom S {S}
  | split (l : ℕ) (a : Addr) (pass : P ⟨l+1,a⟩) (above : bottom ≤ l) (F : Addr → Finset Node)
      (children : ∀ b ∈ Jensen.tile 1 a, Stopped P bottom ⟨l,b⟩ (F b)) :
      Stopped P bottom ⟨l+1,a⟩ ((Jensen.tile 1 a).biUnion F)

variable {P : Node → Prop} {bottom : ℕ} {Q : Node} {F : Finset Node}

theorem exists_stopped (h : bottom ≤ Q.lev) (hp : P Q) : ∃ F, Stopped P bottom Q F := by
  classical
  obtain ⟨l,a⟩ := Q; change bottom ≤ l at h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction n generalizing a with
  | zero => exact ⟨_,.leaf _ hp le_rfl (Or.inl rfl)⟩
  | succ n ih =>
    by_cases hc : ∀ b ∈ Jensen.tile 1 a, P ⟨bottom+n,b⟩
    · have aux (b) (hb : b ∈ Jensen.tile 1 a) := ih b (hc _ hb)
      choose! f hf using aux
      exact ⟨_,.split (bottom+n) _ hp (Nat.le_add_right ..) f hf⟩
    · push Not at hc
      obtain ⟨b,hb,hp'⟩ := hc
      exact ⟨_,.leaf _ hp (by dsimp; omega) (Or.inr ⟨_,⟨rfl,hb⟩,hp'⟩)⟩

namespace Stopped
theorem pass (h : Stopped P bottom Q F) : P Q := by cases h <;> assumption

theorem terminal (h : Stopped P bottom Q F) {S : Node} (hs : S ∈ F) :
    P S ∧ bottom ≤ S.lev ∧ S.lev ≤ Q.lev ∧ (S.lev = bottom ∨ ∃ C, C.Child S ∧ ¬ P C) := by
  induction h with
  | leaf T hp floor reason => simpa only [mem_singleton.mp hs] using And.intro hp ⟨floor,le_rfl,reason⟩
  | split l a _ _ _ _ ih =>
    obtain ⟨b,hb,hs⟩ := mem_biUnion.mp hs
    obtain ⟨hp,floor,hi,reason⟩ := ih b hb hs
    exact ⟨hp,floor,hi.trans (Nat.le_succ l),reason⟩

theorem partition (h : Stopped P bottom Q F) : Partition F Q := by
  classical
  induction h with
  | leaf S _ _ _ => exact ⟨by simp, by simp⟩
  | split l a _ _ f _ ih =>
    let B := Jensen.tile 1 a
    have sub (b) (hb : b ∈ B) {S} (hs : S ∈ f b) : S.cells ⊆ (Node.mk l b).cells := (ih b hb).subset hs
    constructor
    · intro S hs T ht hne
      obtain ⟨b,hb,hs⟩ := mem_biUnion.mp hs
      obtain ⟨c,hc,ht⟩ := mem_biUnion.mp ht
      by_cases he : b = c
      · subst c; exact (ih b hb).disjoint hs ht hne
      · apply disjoint_left.mpr; intro z hz hz'
        exact he ((Node.mem_cells.mp (sub b hb hs hz)).symm.trans (Node.mem_cells.mp (sub c hc ht hz')))
    · ext z; constructor
      · intro hz; obtain ⟨S,hs,hz⟩ := mem_biUnion.mp hz
        obtain ⟨b,hb,hs⟩ := mem_biUnion.mp hs
        exact Node.Child.sub (C := ⟨l,b⟩) (S := ⟨l+1,a⟩) ⟨rfl,hb⟩ (sub b hb hs hz)
      · intro hz
        have hb : Jensen.address l z ∈ B := Jensen.mem_tile.mpr ((Jensen.address_add l 1 z) ▸ Node.mem_cells.mp hz)
        have hm : z ∈ (f (Jensen.address l z)).biUnion Node.cells := by
          rw [(ih _ hb).cover]; exact Node.mem_cells.mpr rfl
        obtain ⟨S,hs,hz'⟩ := mem_biUnion.mp hm
        exact mem_biUnion.mpr ⟨S,mem_biUnion.mpr ⟨_,hb,hs⟩,hz'⟩
end Stopped

/-! ## A finite dyadic-neighbor maximal estimate -/

private theorem maximal_tiles (W : Finset Node) :
    ∃ K ⊆ W, (K : Set Node).PairwiseDisjoint Node.cells ∧
      ∀ T ∈ W, ∃ M ∈ K, T.cells ⊆ M.cells := by
  classical
  let K := W.filter fun T => ∀ M ∈ W, T.cells ⊆ M.cells → M.lev ≤ T.lev
  refine ⟨K,filter_subset ..,?_,?_⟩
  · intro T hT M hM hne
    by_contra hmeet
    obtain ⟨ht,mt⟩ := mem_filter.mp hT
    obtain ⟨hm,mm⟩ := mem_filter.mp hM
    rcases le_total T.lev M.lev with h | h
    · exact hne (Node.eq_of_overlap (h.antisymm (mt _ hm (Node.subset_of_overlap h hmeet))) hmeet)
    · have hd := fun h' : Disjoint M.cells T.cells => hmeet h'.symm
      exact hne (Node.eq_of_overlap ((mm _ ht (Node.subset_of_overlap h hd)).antisymm h) hmeet)
  · intro T ht
    let A := W.filter fun M => T.cells ⊆ M.cells
    obtain ⟨M,hm,hmax⟩ := A.exists_max_image Node.lev ⟨T,mem_filter.mpr ⟨ht,Subset.rfl⟩⟩
    obtain ⟨hm',hTM⟩ := mem_filter.mp hm
    exact ⟨M,mem_filter.mpr ⟨hm',fun N hn hMN => hmax N (mem_filter.mpr ⟨hn,hTM.trans hMN⟩)⟩,hTM⟩

/-- If disjoint leaves lie in `m`-neighbor enlargements of entirely bad
dyadic tiles, their total area is at most `(2m+1)² |Bad|`. -/
theorem neighbor_charge {F : Finset Node} {Bad : Finset Addr} {m : ℕ}
    (hd : (F : Set Node).PairwiseDisjoint Node.cells)
    (witness : ∀ S ∈ F, ∃ T : Node, T.cells ⊆ Bad ∧ S.cells ⊆ (T.halo m).cells) :
    ∑ S ∈ F, S.side^2 ≤ (2*m+1)^2 * Bad.card := by
  classical
  choose! w hbad hnear using witness
  obtain ⟨K,hK,hdis,hcov⟩ := maximal_tiles (F.image w)
  have bad : K.biUnion Node.cells ⊆ Bad := by grind
  have cover : F.biUnion Node.cells ⊆ K.biUnion (fun M => (M.halo m).cells) := by
    apply biUnion_subset.mpr; intro S hs
    obtain ⟨M,hm,hTM⟩ := hcov _ (mem_image_of_mem _ hs)
    exact ((hnear S hs).trans (Node.halo_mono hTM m)).trans (subset_biUnion_of_mem (fun M : Node => (M.halo m).cells) hm)
  calc
    ∑ S ∈ F, S.side^2 = (F.biUnion Node.cells).card := by simp only [card_biUnion hd, Node.card_cells]
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ M ∈ K, (M.halo m).cells.card := card_biUnion_le
    _ ≤ ∑ M ∈ K, (2*m+1)^2 * M.side^2 := sum_le_sum fun M _ => M.card_halo_le m
    _ = (2*m+1)^2 * (K.biUnion Node.cells).card := by simp only [card_biUnion hdis,Node.card_cells,mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card bad)

/-- A side-`r/(2q)` tile inside `3S` is within `4q` of the whole leaf in
units of the *test tile's* side. -/
theorem reverse_halo {T S : Node} {q : ℕ} (h : T.cells ⊆ (S.halo 1).cells)
    (ratio : S.side = 2*q*T.side) : S.cells ⊆ (T.halo (4*q)).cells := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Node.fits_of_cells h
  have e : 4*q*T.side = 2*S.side := by rw [ratio]; ring
  simp only [Node.halo,Node.rect,Rect.square,one_mul] at h₁ h₂ h₃ h₄
  apply Rect.cells_subset <;> dsimp only [Node.halo,Node.rect,Rect.square] <;> rw [e] <;> omega

/-! ## From a Jensen top to one disjoint passing partition -/
section
abbrev top (l : ℕ) (a : Addr) : Node := ⟨l+2,a⟩
abbrev mesh (S : Node) (e : ℕ) (a : Addr) : Node := ⟨S.lev-e,a⟩

theorem side_mesh {S : Node} {e : ℕ} (he : e ≤ S.lev) (a : Addr) : S.side = 2^e * (mesh S e a).side := by
  simp only [Node.side, ← pow_add, Nat.add_sub_of_le he]

/-- Test both densities on **every** aligned mesh cell of the triple. -/
def Passes (e : ℕ) (b w : Addr → ℝ) (d U : ℝ) (S : Node) : Prop :=
  ∀ a, (mesh S e a).cells ⊆ (S.halo 1).cells →
    d ≤ Jensen.mean (mesh S e a).cells b ∧ Jensen.mean (mesh S e a).cells w ≤ U

abbrev Bad (N j l : ℕ) (a : Addr) (b w : Addr → ℝ) (d U : ℝ) :=
  Jensen.bad (Jensen.dyadic (Jensen.squareBoard N)) j (l+2) (top l a).cells b w d U

/-- The only part of a buffered Jensen top needed below. -/
structure Budget (N j l : ℕ) (a : Addr) (b w : Addr → ℝ) (d U ε : ℝ) : Prop where
  height : l+2 ≤ N
  part : (top l a).cells ∈ (Jensen.dyadic (Jensen.squareBoard N) (l+2)).parts
  bad : ((Bad N j l a b w d U).card : ℝ) ≤ ε * (top l a).cells.card

/-- Recover the full square, with its address, from Jensen's part-valued output. -/
theorem budget_of_part {N j l : ℕ} {H : Finset Addr} {b w : Addr → ℝ} {d U ε : ℝ}
    (hN : l+2 ≤ N) (hH : H ∈ (Jensen.dyadic (Jensen.squareBoard N) (l+2)).parts)
    (hbad : (Jensen.bad (Jensen.dyadic (Jensen.squareBoard N)) j (l+2) H b w d U).card ≤ ε * H.card) :
    ∃ a, (top l a).cells = H ∧ Budget N j l a b w d U ε := by
  obtain ⟨p,hp⟩ := (Jensen.dyadic _ _).nonempty_of_mem_parts hH
  have eqn := (Jensen.dyadic_part_eq_tile hN ((Jensen.dyadic _ _).le hH hp)).symm
  rw [(Jensen.dyadic _ _).part_eq_of_mem hH hp] at eqn
  subst H
  exact ⟨_,rfl,hN,hH,hbad⟩

variable {N j l e : ℕ} {a : Addr} {b w : Addr → ℝ} {d U ε : ℝ}

/-- Why this test cell failed and where all its unit atoms were charged. -/
structure FailedCell (e : ℕ) (b w : Addr → ℝ) (d U : ℝ) (bad : Finset Addr) (S : Node) (t : Addr) : Prop where
  triple : (mesh S e t).cells ⊆ (S.halo 1).cells
  fails : Jensen.mean (mesh S e t).cells b < d ∨ U < Jensen.mean (mesh S e t).cells w
  charged : (mesh S e t).cells ⊆ bad

/-- Every test in the subtree has its *entire* halo in the top. -/
theorem halo_in_top {S : Node} (hs : S.cells ⊆ (Node.quarter l a).cells) :
    (S.halo 1).cells ⊆ (top l a).cells := (Node.halo_mono hs 1).trans (Node.quarter_margin l a)

/-- Failure produces a *whole* aligned mesh tile in the actual Jensen bad
union. `inside` checks the halo, not merely the tested square. -/
theorem Budget.witness (h : Budget N j l a b w d U ε) {S : Node}
    (lo : j+e ≤ S.lev) (hi : S.lev ≤ l+2) (inside : (S.halo 1).cells ⊆ (top l a).cells)
    (fail : ¬ Passes e b w d U S) : ∃ t, FailedCell e b w d U (Bad N j l a b w d U) S t := by
  classical
  unfold Passes at fail; push Not at fail
  obtain ⟨t,ht,hfail⟩ := fail
  have price : Jensen.mean (mesh S e t).cells b < d ∨ U < Jensen.mean (mesh S e t).cells w := by grind
  refine ⟨t,ht,price,fun z hz => (Jensen.mem_bad_iff (Jensen.dyadic_mono _) h.part).2 ?_⟩
  have hzH := inside (ht hz)
  refine ⟨hzH,S.lev-e,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  have hzB := (Jensen.dyadic _ _).le h.part hzH
  simp only [Jensen.levelMean,Jensen.dyadic_part_eq_tile (show S.lev-e ≤ N by have := h.height; omega) hzB,
    Node.mem_cells.mp hz]
  exact price

private theorem top_side (l : ℕ) (a : Addr) : (top l a).side = 4*(Node.quarter l a).side := by
  simp [Node.side,Node.quarter,pow_add,mul_comm]

/-- One failed tile of the root already exceeds the allowed area. -/
theorem Budget.quarter_passes (h : Budget N j l a b w d U ε) (room : j+e ≤ l)
    (small : 16*(2^e : ℝ)^2*ε < 1) : Passes e b w d U (Node.quarter l a) := by
  by_contra hf
  let Q := Node.quarter l a
  obtain ⟨t,ht⟩ := h.witness (S := Q) room (Nat.le_add_right ..) (Node.quarter_margin l a) hf
  let T := mesh Q e t
  have charge : (T.side : ℝ)^2 ≤ ε * ((top l a).side:ℝ)^2 := by
    simpa only [Node.card_cells,Nat.cast_pow] using (show (T.cells.card:ℝ) ≤ _ from
      (Nat.cast_le.mpr (card_le_card ht.charged)).trans h.bad)
  have eQ : (Q.side:ℝ) = (2:ℝ)^e * T.side := by exact_mod_cast side_mesh (S := Q) (by dsimp [Q,Node.quarter]; omega : e ≤ Q.lev) t
  have eH : ((top l a).side:ℝ) = 4*Q.side := by exact_mod_cast top_side l a
  rw [eH,eQ] at charge
  have hp : (0:ℝ) < T.side := Nat.cast_pos.mpr T.side_pos
  nlinarith only [mul_lt_mul_of_pos_right small (sq_pos_of_pos hp),charge]

/-- Upper bound for the fraction of the quarter in leaves strictly above the floor. -/
def loss (e : ℕ) (ε : ℝ) : ℝ := (36*(2:ℝ)^e)^2 * ε

structure Cover (e j : ℕ) (b w : Addr → ℝ) (d U ε : ℝ) (Q : Node) (F : Finset Node) : Prop where
  tree : Stopped (Passes e b w d U) (j+e) Q F
  large : ∑ S ∈ F.filter (fun S => j+e < S.lev), (S.side:ℝ)^2 ≤ loss e ε * (Q.side:ℝ)^2

/-- An above-floor leaf passes; it is its *child* that has a failing tile.
The tile may be outside the leaf. Its side is exactly `r_S/(2q)` and its
`4q`-neighbor enlargement contains the whole leaf. -/
theorem Budget.large_witness (h : Budget N j l a b w d U ε) {F : Finset Node} {S : Node}
    (tree : Stopped (Passes e b w d U) (j+e) (Node.quarter l a) F) (hs : S ∈ F) (above : j+e < S.lev) :
    ∃ C t, C.Child S ∧ FailedCell e b w d U (Bad N j l a b w d U) C t ∧
      S.side = 2*2^e*(mesh C e t).side ∧ S.cells ⊆ ((mesh C e t).halo (4*2^e)).cells := by
  obtain ⟨_,_,hlev,reason⟩ := tree.terminal hs
  obtain ⟨C,hC,fail⟩ := reason.resolve_left (Nat.ne_of_gt above)
  have lev := hC.1
  have lo : j+e ≤ C.lev := by omega
  have hi : C.lev ≤ l+2 := by change S.lev ≤ l at hlev; omega
  obtain ⟨t,ht⟩ := h.witness lo hi (halo_in_top (hC.sub.trans (tree.partition.subset hs))) fail
  have ratio : S.side = 2*2^e*(mesh C e t).side := by
    have ep : S.side = C.side*2 := by simp only [Node.side,← lev,pow_succ]
    rw [ep,side_mesh (S := C) (by omega : e ≤ C.lev) t]; ring
  exact ⟨C,t,hC,ht,ratio,reverse_halo (ht.triple.trans (Node.halo_mono hC.sub 1)) ratio⟩

/-- A single tree: every leaf passes, leaves partition `Q`, and above-floor
leaves occupy at most `1296 q² ε` of `Q`. All failed-child tests lie in `H`. -/
theorem Budget.cover (h : Budget N j l a b w d U ε) (room : j+e ≤ l)
    (small : 16*(2^e : ℝ)^2*ε < 1) : ∃ F, Cover e j b w d U ε (Node.quarter l a) F := by
  classical
  let Q := Node.quarter l a
  obtain ⟨F,tree⟩ := exists_stopped (Q := Q) room (h.quarter_passes room small)
  refine ⟨F,tree,?_⟩
  let A := F.filter fun S => j+e < S.lev
  let q : ℕ := 2^e
  have ch : ∑ S ∈ A, S.side^2 ≤ (2*(4*q)+1)^2 * (Bad N j l a b w d U).card := by
    apply neighbor_charge (tree.partition.disjoint.subset (by exact_mod_cast filter_subset ..))
    intro S hs
    obtain ⟨hs,above⟩ := mem_filter.mp hs
    obtain ⟨C,t,_,ht,_,near⟩ := h.large_witness tree hs above
    exact ⟨mesh C e t,ht.charged,near⟩
  have qpos : 0 < q := Nat.two_pow_pos _
  have coef : (2*(4*q)+1)^2 ≤ (9*q)^2 := Nat.pow_le_pow_left (by omega) 2
  have bound := ch.trans (Nat.mul_le_mul_right _ coef)
  have bound' : ∑ S ∈ A, (S.side:ℝ)^2 ≤ (9*(2:ℝ)^e)^2 * (Bad N j l a b w d U).card := by exact_mod_cast bound
  have hbudget := h.bad
  rw [Node.card_cells,Nat.cast_pow,top_side,Nat.cast_mul,Nat.cast_ofNat] at hbudget
  exact bound'.trans ((mul_le_mul_of_nonneg_left hbudget (sq_nonneg _)).trans_eq (by unfold loss; ring))
end

/-! ## The time bill on finite rank-coordinate L-paths -/

/-- Exactly the order of meeting time in the slow and fast rank indices. -/
def TimeOrder (t : Addr → ℝ) : Prop := ∀ ⦃p z : Addr⦄, p.1 ≤ z.1 → z.2 ≤ p.2 → t p ≤ t z

/-- It suffices to bound differences on the closed integer vertices. In
particular a diameter of the full real-rank image is an admissible bound. -/
def OscBound (t : Addr → ℝ) (S : Node) (v : ℝ) : Prop :=
  ∀ p ∈ S.rect.vertices, ∀ z ∈ S.rect.vertices, t z - t p ≤ v

/-- When `4*g = S.side` this is the central half (in absolute unit coordinates). -/
def central (S : Node) (g : ℕ) := Rect.square (S.x+g) (S.y+g) (2*g)

private def east (t : Addr → ℝ) (p : Addr) := t (p.1+1,p.2) - t p
private def south (t : Addr → ℝ) (p : Addr) := t p - t (p.1,p.2+1)
private def rays (t : Addr → ℝ) (S : Node) (i : ℕ) :=
  (t (S.x+S.side,S.y+i) - t (S.x,S.y+i)) + (t (S.x+i,S.y) - t (S.x+i,S.y+S.side))

private theorem rays_nonneg {t} (ht : TimeOrder t) (S : Node) (i : ℕ) : 0 ≤ rays t S i :=
  add_nonneg (sub_nonneg.mpr (ht (Nat.le_add_right ..) le_rfl))
    (sub_nonneg.mpr (ht le_rfl (Nat.le_add_right ..)))

private theorem mass_rays (t : Addr → ℝ) (S : Node) :
    S.rect.mass (east t + south t) = ∑ i ∈ range S.side, rays t S i := by
  have row (y : ℕ) : (∑ x ∈ Ico S.x (S.x+S.side), east t (x,y)) =
      t (S.x+S.side,y) - t (S.x,y) := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    simpa only [east,Nat.add_assoc,Nat.add_zero] using sum_range_sub (fun i => t (S.x+i,y)) S.side
  have col (x : ℕ) : (∑ y ∈ Ico S.y (S.y+S.side), south t (x,y)) =
      t (x,S.y) - t (x,S.y+S.side) := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    simpa only [south,Nat.add_assoc,Nat.add_zero] using sum_range_sub' (fun i => t (x,S.y+i)) S.side
  change S.rect.mass (fun p => east t p + south t p) = _
  rw [Rect.mass_add,Rect.mass_rows _ (east t),Rect.mass_cols _ (south t)]
  simp only [Node.rect,Rect.square,row,col,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,rays,sum_add_distrib]

private theorem upper {t S v} (h : OscBound t S v) :
    S.rect.mass (east t + south t) ≤ 2 * (S.side * v) := by
  rw [mass_rays]
  calc
    _ ≤ ∑ _i ∈ range S.side, (v+v) := by
      apply sum_le_sum; intro i hi; have := mem_range.mp hi
      apply add_le_add <;> apply h <;> simp only [Rect.mem_vertices,Node.rect,Rect.square] <;> omega
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem lower {t S g p z} (ht : TimeOrder t) (hg : S.side = 4*g)
    (hp : p ∈ (central S g).vertices) (hz : z ∈ (central S g).vertices) :
    g * (t z - t p) ≤ S.rect.mass (east t + south t) := by
  rw [mass_rays]
  simp only [central,Rect.square,Rect.mem_vertices] at hp hz
  calc
    _ = ∑ _i ∈ Ico (3*g) (4*g), (t z - t p) := by
      simp [nsmul_eq_mul,Nat.card_Ico,show 4*g-3*g = g by omega,mul_sub]
    _ ≤ ∑ i ∈ Ico (3*g) (4*g), rays t S i := by
      apply sum_le_sum; intro i hi; obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
      have ha : t (S.x,S.y+i) ≤ t p := ht (by omega) (by dsimp; omega)
      have hb : t z ≤ t (S.x+i,S.y) := ht (by dsimp; omega) (by omega)
      have hc : t (S.x+i,S.y+S.side) ≤ t (S.x+S.side,S.y+i) := ht (by dsimp; omega) (by dsimp; omega)
      dsimp only [rays]; linarith only [ha,hb,hc]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (hg ▸ (mem_Ico.mp hi).2))
      fun i _ _ => rays_nonneg ht S i

/-- The finite rank L-path lower bound; applies to **arbitrary** upper
oscillation bounds and any square partition, independently of why it stopped. -/
theorem path_cost {t : Addr → ℝ} (ht : TimeOrder t) {Q : Node} {g : ℕ} (hg : Q.side = 4*g)
    {p z : Addr} (hp : p ∈ (central Q g).vertices) (hz : z ∈ (central Q g).vertices)
    {F : Finset Node} (part : Partition F Q) {v : Node → ℝ} (osc : ∀ S ∈ F, OscBound t S (v S)) :
    Q.side * (t z - t p) ≤ 8 * ∑ S ∈ F, (S.side : ℝ) * v S := by
  have split : Q.rect.mass (east t + south t) = ∑ S ∈ F, S.rect.mass (east t + south t) := by
    simp only [Rect.mass,← sum_biUnion part.disjoint,part.cover]
  have h := (lower ht hg hp hz).trans_eq split |>.trans (sum_le_sum fun S hs => upper (osc S hs))
  rw [← mul_sum] at h
  rw [hg,Nat.cast_mul,Nat.cast_ofNat]; linarith only [h]

/-! ## Extracting the comparable bottom leaves from the two bills -/
/-- The two bills use exactly the same disjoint partition. -/
structure Bills (Q : Node) (F : Finset Node) (v : Node → ℝ) (D γ C : ℝ) : Prop where
  quadratic : ∑ S ∈ F, (v S)^2 ≤ C*D^2
  path : γ*(Q.side*D) ≤ ∑ S ∈ F, S.side * v S

/-- `k/L`, with the absolute **floor exponent**, not the depth of the tree. -/
def step (floor : ℕ) (Q : Node) : ℝ := (2:ℝ)^floor / Q.side

/-- Closed comparison band; `σ = (k/L)D` in the application. -/
def band (F : Finset Node) (floor : ℕ) (v : Node → ℝ) (σ a B : ℝ) :=
  F.filter fun S => S.lev = floor ∧ a*σ ≤ v S ∧ v S ≤ B*σ

private theorem young {B : ℝ} (hB : 0 < B) (u v : ℝ) : u*v ≤ (B/4)*u^2 + B⁻¹*v^2 := by
  apply le_of_mul_le_mul_right (a := B) _ hB
  rw [add_mul, mul_right_comm (B⁻¹), inv_mul_cancel₀ hB.ne', one_mul]
  nlinarith only [sq_nonneg (B*u-2*v)]

/-- Quantitative two-bill endpoint. For example take `B = 4 C / γ` and
then make `ε` small enough that `B loss ≤ γ`. The count is in units of
`(L/k)²`, not just a positive total rank or physical area. -/
theorem Cover.count_of_bills {e j : ℕ} {b w : Addr → ℝ} {d U ε : ℝ} {Q : Node} {F : Finset Node}
    (cover : Cover e j b w d U ε Q F) {v : Node → ℝ} {D γ C B : ℝ}
    (bill : Bills Q F v D γ C) (hD : 0 < D) (hγ : 0 < γ) (hB : 0 < B)
    (high : 4*C ≤ γ*B) (small : B * loss e ε ≤ γ) :
    γ/(4*B) * ((Q.side:ℝ)/(2:ℝ)^(j+e))^2 ≤
      (band F (j+e) v (step (j+e) Q * D) (γ/4) B).card := by
  classical
  let floor := j+e
  let h := step floor Q
  let K := band F floor v (h*D) (γ/4) B
  let u := fun S : Node => (S.side:ℝ)/Q.side
  let z := fun S => v S / D
  have hL : (0:ℝ) < Q.side := Nat.cast_pos.mpr Q.side_pos
  have hh : 0 < h := by dsimp [h,step]; positivity
  have unit (A : Finset Node) : ∑ S ∈ A, (u S)^2 = (∑ S ∈ A, (S.side:ℝ)^2)/(Q.side:ℝ)^2 := by
    simp only [u,div_pow,sum_div]
  have nu : ∑ S ∈ F, (u S)^2 = 1 := by
    rw [unit,show (∑ S ∈ F, (S.side:ℝ)^2) = (Q.side:ℝ)^2 by exact_mod_cast cover.tree.partition.area,
      div_self (pow_ne_zero _ hL.ne')]
  have large : ∑ S ∈ F.filter (fun S => floor < S.lev), (u S)^2 ≤ loss e ε := by
    rw [unit,div_le_iff₀ (sq_pos_of_pos hL)]; exact cover.large
  have nz : ∑ S ∈ F, (z S)^2 ≤ C := by
    simpa only [z,div_pow,← sum_div,div_le_iff₀ (sq_pos_of_pos hD)] using bill.quadratic
  have lower : γ ≤ ∑ S ∈ F, u S*z S := by
    simp only [u,z,div_mul_div_comm,← sum_div,le_div_iff₀ (mul_pos hL hD)]; exact bill.path
  have price (S : Node) (hs : S ∈ F) : u S*z S ≤ γ/4*(u S)^2 + B⁻¹*(z S)^2 +
      B/4*(if floor < S.lev then (u S)^2 else 0) + (if S ∈ K then B*h^2 else 0) := by
    have p₁ : 0 ≤ γ/4*(u S)^2 := by positivity
    have p₂ : 0 ≤ B⁻¹*(z S)^2 := by positivity
    have p₃ : 0 ≤ (if S ∈ K then B*h^2 else 0) := by positivity
    by_cases above : floor < S.lev
    · rw [ite_eq_left above]; linarith only [young hB (u S) (z S),p₁,p₃]
    have eqn : S.lev = floor := le_antisymm (le_of_not_gt above) (cover.tree.terminal hs).2.1
    have hu : u S = h := by simp only [u,h,step,Node.side,Nat.cast_pow,Nat.cast_ofNat,eqn]
    have mem : S ∈ K ↔ γ/4*h ≤ z S ∧ z S ≤ B*h := by
      simp only [K,band,mem_filter,hs,eqn,true_and,z,le_div_iff₀ hD,div_le_iff₀ hD,mul_assoc]
    rw [ite_eq_right above,mul_zero,add_zero,hu]
    by_cases low : γ/4*h ≤ z S
    · by_cases high' : z S ≤ B*h
      · rw [ite_eq_left (mem.mpr ⟨low,high'⟩)]
        rw [hu] at p₁; nlinarith only [mul_le_mul_of_nonneg_left high' hh.le,p₁,p₂]
      · rw [ite_eq_right (fun hmem => high' (mem.mp hmem).2),add_zero]
        have hz := (mul_pos hB hh).le.trans (le_of_not_ge high')
        have tail : h*z S ≤ B⁻¹*(z S)^2 := by
          rw [← div_eq_inv_mul,le_div_iff₀ hB]
          nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge high') hz]
        rw [hu] at p₁; linarith only [tail,p₁]
    · rw [ite_eq_right (fun hmem => low (mem.mp hmem).1),add_zero]
      nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge low) hh.le,p₂]
  have debit := lower.trans (sum_le_sum price)
  have hK : K ⊆ F := filter_subset ..
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hK,
    sum_const,nsmul_eq_mul,nu,mul_one] at debit
  have paid : B⁻¹*C ≤ γ/4 := by rw [← div_eq_inv_mul,div_le_iff₀ hB]; linarith only [high]
  have keep : γ/4 ≤ (K.card:ℝ)*(B*h^2) := by
    linarith only [debit,paid,mul_le_mul_of_nonneg_left nz (inv_nonneg.mpr hB.le),
      mul_le_mul_of_nonneg_left large (show 0 ≤ B/4 by positivity),small]
  calc
    _ = (γ/4)/(B*h^2) := by dsimp [h,step,floor]; field_simp
    _ ≤ _ := (div_le_iff₀ (mul_pos hB (sq_pos_of_pos hh))).mpr keep

/-! ## The two bills for the physical images of one partition -/
def box (G : Chart) (S : Node) : RankRect := G.box S.rect (Nat.le_add_right ..) (Nat.le_add_right ..)

def diam (G : Chart) (S : Node) := Metric.diam (G.A.rankImage G.B G.ab (box G S))

def time (G : Chart) (p : Addr) := (G.point p).1

theorem time_order (G : Chart) : TimeOrder (time G) := fun _ _ hx hy => G.time_mono hx hy

theorem diam_osc (G : Chart) (S : Node) : OscBound (time G) S (diam G S) := by
  intro p hp z hz
  have mem (u) (hu : u ∈ S.rect.vertices) : G.point u ∈ G.A.rankImage G.B G.ab (box G S) :=
    Set.mem_image_of_mem _ (G.mem_box.mpr hu)
  have dist := Metric.dist_le_diam_of_mem (G.A.isCompact_rankImage G.B G.ab (box G S)).isBounded (mem z hz) (mem p hp)
  rw [Prod.dist_eq] at dist
  exact (le_abs_self _).trans ((le_max_left ..).trans dist)

theorem box_subset (G : Chart) {S Q : Node} (h : S.cells ⊆ Q.cells) : (box G S).carrier ⊆ (box G Q).carrier := by
  have H := Node.fits_of_cells h
  intro r hr
  exact ⟨⟨(sub_le_sub_right (Nat.cast_le.mpr H.xl) _).trans hr.1.1,hr.1.2.trans (sub_le_sub_right (Nat.cast_le.mpr H.xh) _)⟩,
    ⟨(sub_le_sub_right (Nat.cast_le.mpr H.yl) _).trans hr.2.1,hr.2.2.trans (sub_le_sub_right (Nat.cast_le.mpr H.yh) _)⟩⟩

theorem box_disjoint (G : Chart) {S T : Node} (h : Disjoint S.cells T.cells) :
    Disjoint (interior (box G S).carrier) (interior (box G T).carrier) := by
  rw [RankRect.interior_carrier,RankRect.interior_carrier,Set.disjoint_left]
  intro r hs ht
  have cross {A B : Node} (ha : r ∈ Set.Ioo (box G A).xLo (box G A).xHi ×ˢ Set.Ioo (box G A).yLo (box G A).yHi)
      (hb : r ∈ Set.Ioo (box G B).xLo (box G B).xHi ×ˢ Set.Ioo (box G B).yLo (box G B).yHi) :
      A.x < B.x+B.side ∧ A.y < B.y+B.side := by
    have a := ha.1.1.trans hb.1.2
    have b := ha.2.1.trans hb.2.2
    simpa only [box,Chart.box,Node.rect,Rect.square,sub_lt_sub_iff_right,Nat.cast_lt] using And.intro a b
  obtain ⟨x₁,y₁⟩ := cross hs ht
  obtain ⟨x₂,y₂⟩ := cross ht hs
  have := S.side_pos; have := T.side_pos
  refine disjoint_left.mp h (show (max S.x T.x,max S.y T.y) ∈ S.cells from ?_) ?_ <;>
    simp only [Rect.mem_cells,Node.rect,Rect.square] <;> omega

/-- Local geometric output, retaining two actual occupied addresses. `f` is
area per squared diameter and `c` is time per diameter. -/
structure Exposed (G : Chart) (sites : Finset Addr) (c f : ℝ) (S : Node) : Prop where
  fat : f * (diam G S)^2 ≤ volume.real (G.A.rankImage G.B G.ab (box G S))
  pair : ∃ g, S.side = 4*g ∧ ∃ p ∈ sites, ∃ z ∈ sites,
    p ∈ (central S g).cells ∧ z ∈ (central S g).cells ∧ time G p < time G z ∧
      c * diam G S ≤ time G z - time G p

theorem Exposed.diam_pos {G sites c f S} (E : Exposed G sites c f S) : 0 < diam G S := by
  obtain ⟨g,hg,p,_,z,_,hp,hz,ht,_⟩ := E.pair
  have fits : Fits (central S g) S.rect := by constructor <;> dsimp [central,Node.rect,Rect.square] <;> omega
  exact (sub_pos.mpr ht).trans_le (diam_osc G S _ (S.rect.cells_subset_vertices (fits.cells hp)) _
    (S.rect.cells_subset_vertices (fits.cells hz)))

/-- The area and L-path bills on the **same physical diameters**. The local
hypotheses concern single squares only (no sum or packing estimate). -/
theorem physical_bills {G : Chart} {sites : Finset Addr} {c f : ℝ} (hf : 0 < f)
    {Q : Node} {F : Finset Node} (part : Partition F Q) (root : Exposed G sites c f Q)
    (leaf : ∀ S ∈ F, Exposed G sites c f S) : Bills Q F (diam G) (diam G Q) (c/8) (4/f) := by
  constructor
  · have harea := G.A.sum_area_rankImage_le G.B G.ab F (box G)
      (fun i hi j hj ne => box_disjoint G (part.disjoint hi hj ne)) (box G Q)
      (fun _ hs => box_subset G (part.subset hs))
    have pay := (sum_le_sum (fun S hs => (leaf S hs).fat)).trans (harea.trans (G.A.area_rankImage_le_sq_diam G.B G.ab _))
    rw [← mul_sum] at pay
    rw [div_mul_eq_mul_div,le_div_iff₀ hf]
    change f * _ ≤ (2 * diam G Q)^2 at pay; linarith only [pay]
  · obtain ⟨g,hg,p,_,z,_,hp,hz,_,gap⟩ := root.pair
    have bill := path_cost (time_order G) hg ((central Q g).cells_subset_vertices hp)
      ((central Q g).cells_subset_vertices hz) part (fun S _ => diam_osc G S)
    linarith only [bill,mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg Q.side (α := ℝ))]

/-! ## Passing Jensen mesh tiles supply the local three-bank test -/
def Placed (S : Node) : Prop := 0 < S.a.1 ∧ 0 < S.a.2

theorem placed_quarter (l : ℕ) (a : Addr) : Placed (Node.quarter l a) := by simp [Placed,Node.quarter]

theorem Placed.of_sub {Q S : Node} (hq : Placed Q) (hs : S.cells ⊆ Q.cells) : Placed S := by
  have f := Node.fits_of_cells hs
  exact ⟨Nat.pos_of_mul_pos_right ((Nat.mul_pos hq.1 Q.side_pos).trans_le f.xl),
    Nat.pos_of_mul_pos_right ((Nat.mul_pos hq.2 Q.side_pos).trans_le f.yl)⟩

def window (m : ℕ) (S : Node) : Window where
  a := ((S.a.1-1)*2^(m+2),(S.a.2-1)*2^(m+2))
  b := 2^m
  h := 2^(S.lev-(m+2))
  hb := Nat.two_pow_pos _
  hh := Nat.two_pow_pos _

theorem window_q (m : ℕ) (S : Node) : (window m S).q = 2^(m+2) := by simp [Window.q,window,pow_add,mul_comm]

private theorem window_origin {m : ℕ} {S : Node} (hp : Placed S) (room : m+2 ≤ S.lev) :
    let W := window m S
    W.q*W.h = S.side ∧ W.a.1*W.h+S.side = S.x ∧ W.a.2*W.h+S.side = S.y := by
  intro W
  have ep : 2^(m+2)*W.h = S.side := (side_mesh room (0,0)).symm
  have coord (i : ℕ) (hi : 0 < i) : (i-1)*2^(m+2)*W.h+S.side = i*S.side := by
    rw [mul_assoc,ep,← Nat.succ_mul,show (i-1).succ=i by omega]
  exact ⟨(congrArg (· * W.h) (window_q ..)).trans ep,coord _ hp.1,coord _ hp.2⟩

/-- All three windows agree in absolute *unit* coordinates. -/
theorem window_rects {m : ℕ} {S : Node} (hp : Placed S) (room : m+2 ≤ S.lev) :
    let W := window m S
    (W.S.scale W.h = S.rect) ∧ (W.triple.scale W.h = S.halo 1) ∧
      (W.central.scale W.h = central S (W.b*W.h)) ∧ S.side = 4*(W.b*W.h) := by
  intro W
  obtain ⟨eqr,ex,ey⟩ := window_origin hp room
  change W.q*W.h = S.side at eqr
  change W.a.1*W.h+S.side = S.x at ex
  change W.a.2*W.h+S.side = S.y at ey
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Window.S,Rect.center,Rect.scale,Rect.square,Node.rect,Rect.mk.injEq,add_mul,eqr]; omega
  · simp only [Window.triple,Rect.scale,Rect.square,Node.halo,Rect.mk.injEq,add_mul,mul_assoc,one_mul,eqr]; omega
  · simp only [Window.central,Window.S,Rect.center,Rect.scale,Rect.square,central,Rect.mk.injEq,add_mul,mul_assoc,eqr]; omega
  · rw [← eqr,Window.q,mul_assoc]

private theorem mesh_cells (m : ℕ) (S : Node) (a : Addr) :
    (mesh S (m+2) a).cells = (Rect.tile (window m S).h a).cells := by
  simp [Node.cells,Node.rect,Node.x,Node.y,Node.side,Rect.tile,Rect.scale,Rect.square,window,add_mul]

private theorem box_congr (G : Chart) {R T : Rect} {hx hy hx' hy'} (eqn : R = T) :
    G.box R hx hy = G.box T hx' hy' := by subst T; rfl

/-- No local witness, area or time bill is supplied here. They are derived
from the two Jensen tests, designated bit certificates, domination of the
forward-edge tariff, and RankLocal's uniform speed/mesh parameters. -/
theorem exposed_of_passes {G : Chart} {sites : Finset Addr} {w : Addr → ℝ} {m : ℕ} {S : Node}
    {d U V s : ℝ} (hs : ∀ z ∈ sites, G.Site z) (hp : Placed S) (room : m+2 ≤ S.lev)
    (pass : Passes (m+2) (siteBit sites) w d U S)
    (dom : ∀ z ∈ (S.halo 1).cells, (bill G.count z:ℝ) ≤ w z)
    (fine : Fine (window m S) d U) (speed : Speeds G V s) :
    let c := timeFraction V s (2^(m+2))
    Exposed G sites c (s*c^2/4) S := by
  intro c
  let W := window m S
  obtain ⟨square,triple,mid,side⟩ := window_rects hp room
  have hq : W.q = 2^(m+2) := window_q ..
  have test (a) (ha : a ∈ W.triple.cells) :
      d*(W.h:ℝ)^2 ≤ (Rect.tile W.h a).mass (siteBit sites) ∧ (Rect.tile W.h a).mass w ≤ U*(W.h:ℝ)^2 := by
    have hsub := Rect.tile_subset_scale ha W.h
    change (Rect.tile W.h a).cells ⊆ ((window m S).triple.scale (window m S).h).cells at hsub
    rw [triple,← mesh_cells m S a] at hsub
    have h := pass a hsub
    rw [mesh_cells] at h
    change d ≤ Jensen.mean (Rect.tile W.h a).cells (siteBit sites) ∧ Jensen.mean (Rect.tile W.h a).cells w ≤ U at h
    have hh : (0:ℝ) < W.h := Nat.cast_pos.mpr W.hh
    simpa only [Jensen.mean,Rect.card_tile,Nat.cast_pow,le_div_iff₀ (sq_pos_of_pos hh),
      div_le_iff₀ (sq_pos_of_pos hh),Rect.mass] using h
  have H : Pass G W sites d U := Pass.of_bills hs (fun a ha => (test a ha).1) (fun a ha => (test a ha).2)
    (fun z hz => dom z (triple ▸ hz))
  obtain ⟨p,z,u,h⟩ := H.local_witness fine speed
  have eqn : G.square W = box G S := box_congr G square
  have he := mem_occupied.mp h.early_mem
  have hl := mem_occupied.mp h.late_mem
  refine ⟨?_,W.b*W.h,side,p,he.2,z,hl.2,mid ▸ he.1,mid ▸ hl.1,h.forward,?_⟩
  · simpa only [hq,eqn,diam,c] using h.fatness speed
  · simpa only [hq,eqn,diam,c,time] using h.duration

/-! ## Disjoint comparable bottom leaves from a good top -/

/-- Local time fraction and local area per squared diameter. -/
structure Rates where
  c : ℝ
  f : ℝ

namespace Rates
def γ (ρ : Rates) := ρ.c/8
def C (ρ : Rates) := 4/ρ.f
def B (ρ : Rates) := 4*ρ.C/ρ.γ

def Admits (ρ : Rates) (e : ℕ) (ε : ℝ) : Prop := 16*(2^e:ℝ)^2*ε < 1 ∧ ρ.B * loss e ε ≤ ρ.γ

private theorem positive {ρ : Rates} (hc : 0 < ρ.c) (hf : 0 < ρ.f) :
    0 < ρ.γ ∧ 0 < ρ.C ∧ 0 < ρ.B := by dsimp [B,C,γ]; exact ⟨by positivity,by positivity,by positivity⟩

/-- There is slack for both the quarter test and the large-leaf debit after
all local constants have been fixed. No uniformity in raw cell bills. -/
theorem exists_tolerance (ρ : Rates) (hc : 0 < ρ.c) (hf : 0 < ρ.f) (e : ℕ) :
    ∃ ε > 0, ρ.Admits e ε := by
  obtain ⟨hg,_,hB⟩ := positive hc hf
  let A := 16*(2^e:ℝ)^2
  let K := (36*(2:ℝ)^e)^2
  have ha : 0 < A := by dsimp [A]; positivity
  have hk : 0 < K := by dsimp [K]; positivity
  let ε := min ((1/2)/A) (ρ.γ/(ρ.B*K))
  have h₁ : ε*A ≤ 1/2 := (le_div_iff₀ ha).mp (min_le_left ..)
  have h₂ : ε*(ρ.B*K) ≤ ρ.γ := (le_div_iff₀ (mul_pos hB hk)).mp (min_le_right ..)
  refine ⟨ε,lt_min (by positivity) (by positivity),?_,?_⟩
  · change A*ε < 1; linarith only [h₁]
  · change ρ.B*(K*ε) ≤ ρ.γ; linarith only [h₂]
end Rates

def rates (m : ℕ) (V s : ℝ) : Rates :=
  let c := timeFraction V s (2^(m+2))
  ⟨c,s*c^2/4⟩

theorem rates_pos {G : Chart} {V s : ℝ} (v : Speeds G V s) (m : ℕ) :
    0 < (rates m V s).c ∧ 0 < (rates m V s).f := by
  have h := v.fraction_pos (2^(m+2))
  exact ⟨h,div_pos (mul_pos v.pos (sq_pos_of_pos h)) (by norm_num)⟩

def Resolution (m : ℕ) (d U : ℝ) : Prop := ∀ W : Window, W.q = 2^(m+2) → Fine W d U

theorem exists_resolution {d U : ℝ} (hd : 0 < d) (hU : 1 ≤ U) : ∃ m, Resolution m d U := by
  obtain ⟨m,hm⟩ := exists_dyadic_resolution hd hU
  exact ⟨m,fun W hw => hm W (hw ▸ Nat.pow_le_pow_right (by decide) (Nat.le_add_right m 2))⟩

/-- All outputs concern the *same* actual tree. `tree.partition` gives its
half-open cover; `box_disjoint` converts disjoint leaves to disjoint open
real-rank interiors for subsequent physical area arguments. -/
structure Harvest (e j : ℕ) (G : Chart) (sites : Finset Addr) (w : Addr → ℝ) (d U ε : ℝ)
    (ρ : Rates) (Q : Node) (F : Finset Node) : Prop extends Cover e j (siteBit sites) w d U ε Q F where
  root : Exposed G sites ρ.c ρ.f Q
  leaf : ∀ S ∈ F, Exposed G sites ρ.c ρ.f S
  bills : Bills Q F (diam G) (diam G Q) ρ.γ ρ.C
  count : ρ.γ/(4*ρ.B) * ((Q.side:ℝ)/(2:ℝ)^(j+e))^2 ≤
    (band F (j+e) (diam G) (step (j+e) Q * diam G Q) (ρ.γ/4) ρ.B).card

theorem Budget.harvest {N j l m : ℕ} {a : Addr} {G : Chart} {sites : Finset Addr} {w : Addr → ℝ}
    {d U V s ε : ℝ} (budget : Budget N j l a (siteBit sites) w d U ε) (room : j+(m+2) ≤ l)
    (res : Resolution m d U) (speed : Speeds G V s) (tol : (rates m V s).Admits (m+2) ε)
    (cert : ∀ p ∈ sites, G.Site p) (dom : ∀ z ∈ (top l a).cells, (bill G.count z:ℝ) ≤ w z) :
    ∃ F, Harvest (m+2) j G sites w d U ε (rates m V s) (Node.quarter l a) F := by
  let Q := Node.quarter l a
  let ρ := rates m V s
  obtain ⟨F,h⟩ := budget.cover room tol.1
  have expose {S : Node} (hs : S.cells ⊆ Q.cells) (floor : j+(m+2) ≤ S.lev)
      (pass : Passes (m+2) (siteBit sites) w d U S) : Exposed G sites ρ.c ρ.f S :=
    exposed_of_passes cert ((placed_quarter l a).of_sub hs) (by omega) pass
      (fun z hz => dom z (halo_in_top hs hz)) (res _ (window_q ..)) speed
  have root := expose (S := Q) Subset.rfl room h.tree.pass
  have leaf (S) (hs : S ∈ F) := expose (h.tree.partition.subset hs) (h.tree.terminal hs).2.1 (h.tree.terminal hs).1
  obtain ⟨hc,hf⟩ := rates_pos speed m
  have bills := physical_bills hf h.tree.partition root leaf
  obtain ⟨hg,_,hB⟩ := Rates.positive hc hf
  have high : 4*ρ.C ≤ ρ.γ*ρ.B := by unfold Rates.B; rw [mul_div_cancel₀ _ hg.ne']
  exact ⟨F,h,root,leaf,bills,h.count_of_bills bills root.diam_pos hg hB high tol.2⟩

/-- Part-valued interface for Jensen (`exists_block_top`, `exists_fixed_bottom`).
Write the selected sufficiently high top exponent as `l+2`. Neither passing
the enlarged test nor any *summed* geometric bound is an input. -/
theorem harvest_of_top {N j l m : ℕ} {H : Finset Addr} {G : Chart} {sites : Finset Addr} {w : Addr → ℝ}
    {d U V s ε : ℝ} (height : l+2 ≤ N) (room : j+(m+2) ≤ l)
    (part : H ∈ (Jensen.dyadic (Jensen.squareBoard N) (l+2)).parts)
    (bad : (Jensen.bad (Jensen.dyadic (Jensen.squareBoard N)) j (l+2) H (siteBit sites) w d U).card ≤ ε*H.card)
    (res : Resolution m d U) (speed : Speeds G V s) (tol : (rates m V s).Admits (m+2) ε)
    (cert : ∀ p ∈ sites, G.Site p) (dom : ∀ z ∈ H, (bill G.count z:ℝ) ≤ w z) :
    ∃ a, (top l a).cells = H ∧ ∃ F, Harvest (m+2) j G sites w d U ε (rates m V s) (Node.quarter l a) F := by
  obtain ⟨a,ha,budget⟩ := budget_of_part height part bad
  exact ⟨a,ha,budget.harvest room res speed tol cert (ha ▸ dom)⟩
end E101.RankTree
