/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.DenseSums
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Submission.E101.Additive.Terminal

@[expose] public noncomputable section

/-! # An assigned dense two-law graph, with no full-sumset hypothesis

One-sided BSG suffices. Apply it to high-degree left vertices, then take
popular right vertices. Two successive averages on these *same* vertices
pin a sum name of each kind (not necessarily on the same edge). This puts
both a large right set and its scalar dilate in reflected translates of the
small-difference left set, without losing the original assigned edges.
-/

namespace E101.Terminal.Sampler
open Finset Submodule Module Matrix
open scoped Classical Pointwise
section
/-- Use the private homogeneous vectors themselves as names. `cells` is not
implicitly completed to all pairs whose outputs happen to be in the lists. -/
structure Table (V : Type*) [AddCommGroup V] [Module ℝ V] (t : ℝ) (k n : ℕ) where
  A : Finset V
  B : Finset V
  C : Finset V
  D : Finset V
  cells : Finset (V × V)
  sizeA : A.card ≤ n
  sizeB : B.card ≤ n
  sizeC : C.card ≤ n
  sizeD : D.card ≤ n
  banks : cells ⊆ A ×ˢ B
  laws : ∀ p ∈ cells, p.1 + p.2 ∈ C ∧ p.1 + t • p.2 ∈ D
  mass : n*n ≤ k*cells.card

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A family of at most C·D weights of total mass at least D·A/K keeps
half that lower bound after discarding weights below A/(2KC). -/
theorem popular_mass {α : Type*} (S : Finset α) (f : α → ℕ) {C D A K : ℕ}
    (hC : 0 < C) (size : S.card ≤ C*D) (mass : D*A ≤ K*S.sum f) :
    D*A ≤ (2*K)*∑ s ∈ S.filter (fun s => A ≤ (2*K*C)*f s), f s := by
  let p s := A ≤ (2*K*C)*f s
  let J := S.filter (fun s => ¬p s)
  have bad : (2*K)*J.sum f ≤ D*A := by
    apply Nat.le_of_mul_le_mul_left _ hC
    rw [← mul_assoc,mul_comm C (2*K),mul_sum,← mul_assoc C]
    exact (sum_le_card_nsmul J (fun i => (2*K*C)*f i) A (fun _ h => (lt_of_not_ge (mem_filter.mp h).2).le)).trans
      (Nat.mul_le_mul_right _ ((card_filter_le ..).trans size))
  rw [← sum_filter_add_sum_filter_not S p f,mul_add] at mass
  change D*A ≤ (2*K)*(S.filter p).sum f
  rw [mul_assoc] at bad ⊢
  change D*A ≤ K*(S.filter p).sum f + K*J.sum f at mass
  omega

/-- Convert a lower bound on total mass to a count using a uniform cap. -/
theorem count_of_mass {α : Type*} {S : Finset α} {f : α → ℕ} {A D K : ℕ}
    (ha : 0 < A) (mass : D*A ≤ K*S.sum f) (cap : ∀ i ∈ S, f i ≤ A) : D ≤ K*S.card :=
  Nat.le_of_mul_le_mul_right
    (mass.trans ((Nat.mul_le_mul_left K (sum_le_card_nsmul S f A cap)).trans_eq (mul_assoc ..).symm)) ha

/-- Combine a count of retained indices with a uniform lower bound on their weights. -/
theorem mass_of_count {α : Type*} {S : Finset α} (f : α → ℕ) {A D K L : ℕ}
    (size : D ≤ K*S.card) (low : ∀ i ∈ S, A ≤ L*f i) : D*A ≤ (K*L)*S.sum f := by
  rw [mul_assoc,mul_sum]
  refine (Nat.mul_le_mul_right A size).trans ?_
  rw [mul_assoc]; exact Nat.mul_le_mul_left _ (card_nsmul_le_sum _ _ _ low)

omit [Module ℝ V] in
/-- Pin one output across many popular columns. This is just double counting
in the graph on columns and output names. -/
private theorem pin (U S Z : Finset V) (q : V → V) {n P : ℕ}
    (hz : Z.card ≤ n) (hne : Z.Nonempty)
    (h : ∀ b ∈ S, n ≤ P*(Z.filter (fun z => z-q b ∈ U)).card) :
    ∃ z ∈ Z, S.card ≤ P * (S.filter (fun b => z-q b ∈ U)).card := by
  let r b z := z - q b ∈ U
  have hm : S.card*n ≤ P*∑ z ∈ Z, (S.bipartiteBelow r z).card := by
    rw [← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow,mul_sum]
    exact card_nsmul_le_sum _ _ _ h
  have hh : (∑ _ ∈ Z, S.card) ≤ ∑ z ∈ Z, P*(S.bipartiteBelow r z).card := by
    rw [←mul_sum]; simp only [sum_const,nsmul_eq_mul]
    exact (Nat.mul_le_mul_right _ hz).trans ((Nat.mul_comm ..) ▸ hm)
  exact exists_le_of_sum_le hne hh

/-- Bound for both the reciprocal retained density and the structural losses. -/
def restrictionCost (k : ℕ) := (32*k^2)^4 + 16384*(2*k)^6 + 8*k + 1

/-- `U` has bounded difference constant; both `V'` and `t • V'` are in
reflected translates of `U`. Only the normed *counts* use `n`. -/
theorem restrict_table {t : ℝ} {k n : ℕ} (T : Table V t k n) (hk : 0 < k) (hn : 0 < n) :
    let M := restrictionCost k
    ∃ (U V' : Finset V) (c d : V), U ⊆ T.A ∧ V' ⊆ T.B ∧
      n ≤ M*U.card ∧ n ≤ M*V'.card ∧ (U-U).card ≤ M*U.card ∧
      (∀ b ∈ V', c-b ∈ U ∧ d-t • b ∈ U) ∧
      n*n ≤ M*((U ×ˢ V').filter (· ∈ T.cells)).card := by
  classical
  let row a := (T.B.filter fun b => (a,b) ∈ T.cells).card
  let H := T.A.filter fun a => n ≤ (2*k)*row a
  have er : T.cells = (T.A ×ˢ T.B).filter (· ∈ T.cells) := by
    ext p; exact ⟨fun h => mem_filter.mpr ⟨T.banks h,h⟩, fun h => (mem_filter.mp h).2⟩
  have sumrow (X : Finset V) : ((X ×ˢ T.B).filter (· ∈ T.cells)).card = ∑ a ∈ X, row a := by
    simp only [row,card_eq_sum_ones,sum_filter,sum_product]
  have hmass := T.mass
  rw [er,sumrow] at hmass
  have hH : n*n ≤ (2*k)*(∑ a ∈ H, row a) := by
    simpa only [Nat.mul_one] using popular_mass T.A row (C := 1) zero_lt_one (by simpa using T.sizeA) hmass
  rw [←sumrow] at hH
  have sub : (H ×ˢ T.B).filter (· ∈ T.cells) ⊆ (H ×ˢ T.B).filter (fun w => w.1+w.2 ∈ T.C) := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (T.laws _ (mem_filter.mp hp).2).1⟩
  have hBSG := hH.trans (Nat.mul_le_mul_left _ (card_le_card sub))
  obtain ⟨U,uH,usize,udiff⟩ := Erdos101Research.dense_graph_bsg_explicit (2*k) (by omega)
    H T.B T.C n hn ((card_filter_le ..).trans T.sizeA) T.sizeB T.sizeC hBSG
  let col b := (U.filter fun a => (a,b) ∈ T.cells).card
  have sumcol (Y : Finset V) : ((U ×ˢ Y).filter (· ∈ T.cells)).card = ∑ b ∈ Y, col b := by
    simp only [col,card_eq_sum_ones,sum_filter,sum_product_right]
  let Q := 16*k^2
  let P := 2*Q
  have ub : n ≤ (8*k)*U.card := by convert usize using 1; ring
  have ee : n*n ≤ Q*∑ b ∈ T.B, col b := by
    rw [← sumcol,sumrow,show Q = 8*k*(2*k) by dsimp [Q]; ring]
    exact mass_of_count row ub fun _ ha => (mem_filter.mp (uH ha)).2
  let Y := T.B.filter fun b => n ≤ P * col b
  have hY : n*n ≤ P*∑ b ∈ Y, col b := by
    simpa only [Nat.mul_one] using popular_mass T.B col (C := 1) zero_lt_one (by simpa using T.sizeB) ee
  have uA := uH.trans (filter_subset ..)
  have un : U.card ≤ n := (card_le_card uA).trans T.sizeA
  have ysize := count_of_mass hn hY (fun _ _ => (card_filter_le ..).trans un)
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.mul_pos hn hn).trans_le T.mass))
  have get (Z : Finset V) (q : V → V) (S : Finset V) (hS : S ⊆ Y) (zsize : Z.card ≤ n)
      (hz : ∀ w ∈ T.cells, w.1+q w.2 ∈ Z) :
      ∃ z ∈ Z, S.card ≤ P*(S.filter fun b => z-q b ∈ U).card := by
    apply pin U S Z q zsize ⟨_, hz p hp⟩
    intro b hb
    refine (mem_filter.mp (hS hb)).2.trans (Nat.mul_le_mul_left _ ?_)
    apply card_le_card_of_injOn (fun a => a+q b)
    · intro a ha
      obtain ⟨hu,he⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hz (a,b) he,by simpa using hu⟩
    · exact (add_left_injective (q b)).injOn
  obtain ⟨c,_,hc⟩ := get T.C id Y Subset.rfl T.sizeC (fun w h => (T.laws w h).1)
  let Y₁ := Y.filter fun b => c-b ∈ U
  change Y.card ≤ P*Y₁.card at hc
  obtain ⟨d,_,hd⟩ := get T.D (t • ·) Y₁ (filter_subset ..) T.sizeD (fun w h => (T.laws w h).2)
  let Z := Y₁.filter fun b => d-t • b ∈ U
  change Y₁.card ≤ P*Z.card at hd
  have zY : Z ⊆ Y := (filter_subset ..).trans (filter_subset ..)
  have zs : n ≤ P^3*Z.card := calc
    _ ≤ _ := ysize
    _ ≤ P*(P*Y₁.card) := Nat.mul_le_mul_left _ hc
    _ ≤ P*(P*(P*Z.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
    _ = _ := by ring
  have edges : n*n ≤ P^4*((U ×ˢ Z).filter (· ∈ T.cells)).card := by
    rw [sumcol,show P^4 = P^3*P from pow_succ ..]
    exact mass_of_count col zs fun _ h => (mem_filter.mp (zY h)).2
  have p4 : P^4 ≤ restrictionCost k := by dsimp [P,Q,restrictionCost]; ring_nf; omega
  have p3 : P^3 ≤ P^4 := Nat.pow_le_pow_right (by dsimp [P,Q]; positivity) (by decide)
  exact ⟨U,Z,c,d,uA,zY.trans (filter_subset ..),ub.trans (Nat.mul_le_mul_right _ (by unfold restrictionCost; omega)),
    zs.trans (Nat.mul_le_mul_right _ (p3.trans p4)),udiff.trans (Nat.mul_le_mul_right _ (by unfold restrictionCost; omega)),
    fun _ hb => ⟨(mem_filter.mp (mem_filter.mp hb).1).2,(mem_filter.mp hb).2⟩,
    edges.trans (Nat.mul_le_mul_right _ p4)⟩
end

/-! ## Simultaneous scalar colors -/
section
variable {V : Type*} [AddCommGroup V]

/-- Fixed-order growth, in natural-number form. -/
theorem growth {X : Finset V} {K : ℕ} (hX : X.Nonempty) (hd : (X-X).card ≤ K*X.card) (a b : ℕ) :
    (a • X - b • X).card ≤ K^(a+b)*X.card := by
  have q : ((X-X).card : ℚ≥0) / X.card ≤ K := (div_le_iff₀ (Nat.cast_pos.mpr hX.card_pos)).2
    (by exact_mod_cast hd)
  have h : ((a • X-b • X).card : ℚ≥0) ≤ (K : ℚ≥0)^(a+b)*X.card :=
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hX X a b).trans (by gcongr)
  exact_mod_cast h

variable [Module ℝ V]

private theorem scale_diff (z : ℝ) (A B : Finset V) : z • A - z • B = z • (A-B) := by
  ext v; constructor
  · rintro h
    obtain ⟨_,ha,_,hb,rfl⟩ := mem_sub.mp h
    obtain ⟨a,ha',rfl⟩ := mem_smul_finset.mp ha
    obtain ⟨b,hb',rfl⟩ := mem_smul_finset.mp hb
    exact mem_smul_finset.mpr ⟨a-b,sub_mem_sub ha' hb',smul_sub ..⟩
  · rintro h
    obtain ⟨_,h',rfl⟩ := mem_smul_finset.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp h'
    simpa only [smul_sub] using sub_mem_sub (smul_mem_smul_finset (a := z) ha) (smul_mem_smul_finset (a := z) hb)

private theorem power_diff {t : ℝ} (ht : t ≠ 0) {X : Finset V} {K : ℕ}
    (hX : X.Nonempty) (hd : (X-X).card ≤ K*X.card) (hm : (X-t • X).card ≤ K*X.card) (r : ℕ) :
    ((t^r) • X-X).card ≤ K^(r+1)*X.card := by
  induction r with
  | zero => simpa using hd
  | succ r ih =>
    have e := ruzsa_triangle_inequality_sub_sub_sub (t • ((t^r) • X)) (t • X) X
    rw [card_smul_finset₀ ht,scale_diff,card_smul_finset₀ ht] at e
    rw [pow_succ',mul_smul]
    apply Nat.le_of_mul_le_mul_right (c := X.card) _ hX.card_pos
    exact e.trans ((Nat.mul_le_mul ih hm).trans_eq (by rw [pow_succ K (r+1)]; ring))

private theorem centers {t : ℝ} (ht : t ≠ 0) {X : Finset V} {K : ℕ}
    (hX : X.Nonempty) (hd : (X-X).card ≤ K*X.card) (hm : (X-t • X).card ≤ K*X.card) (r j : ℕ) :
    ∃ F : Finset V, F.card ≤ K^(r+j+2) ∧
      ∀ x ∈ X, ∃ c : F, j • ((t^r) • x) - (c : V) ∈ X-X := by
  let Y := (t^r) • X
  have nz := pow_ne_zero r ht
  have yc : Y.card = X.card := card_smul_finset₀ nz X
  have hy : Y.Nonempty := card_pos.mp (yc ▸ hX.card_pos)
  have yd : (Y-Y).card ≤ K*Y.card := by
    dsimp only [Y]; rw [scale_diff,card_smul_finset₀ nz,card_smul_finset₀ nz]; exact hd
  have yy : (Y+j • Y).card ≤ K^(j+1)*X.card := by
    simpa only [zero_nsmul,sub_zero,Nat.add_zero,succ_nsmul',yc] using growth hy yd (j+1) 0
  have jj : (j • Y+X).card ≤ K^(r+j+2)*X.card := by
    apply Nat.le_of_mul_le_mul_left (c := X.card) _ hX.card_pos
    have e := ruzsa_triangle_inequality_add_sub_add X Y (j • Y)
    rw [yc,add_comm X] at e
    refine e.trans ((Nat.mul_le_mul (power_diff ht hX hd hm r) yy).trans_eq ?_)
    rw [show r+j+2=r+1+(j+1) by omega,pow_add K (r+1)]; ring
  obtain ⟨F,_,small,cover⟩ := ruzsa_covering_add (A := j • Y) hX (K := (K^(r+j+2) : ℕ)) (by exact_mod_cast jj)
  refine ⟨F,by exact_mod_cast small,?_⟩
  intro x hx
  obtain ⟨c,hc,z,hz,e⟩ := mem_add.mp (cover (nsmul_mem_nsmul (smul_mem_smul_finset hx)))
  exact ⟨⟨c,hc⟩,by simpa [←e] using hz⟩

/-- Threshold for a collision; this, unlike the density loss, grows with `L`. -/
def colors (K d L : ℕ) := ∏ p : Fin d × Fin L, K^(p.1.val+p.2.val+2)

/-- One nonzero physical vector works simultaneously for all digits and powers. -/
theorem scalar_collision {t : ℝ} (ht : t ≠ 0) {X : Finset V} {K : ℕ}
    (hX : X.Nonempty) (hd : (X-X).card ≤ K*X.card) (hm : (X-t • X).card ≤ K*X.card)
    (d L : ℕ) (many : colors K d L < X.card) :
    ∃ g : V, g ≠ 0 ∧ ∀ (r : Fin d) (j : Fin L), j.val • ((t^r.val) • g) ∈ (X-X)-(X-X) := by
  choose F hF hcover using fun p : Fin d × Fin L => centers ht hX hd hm p.1.val p.2.val
  choose color hc using fun (x : X) (p : Fin d × Fin L) => hcover p x.val x.property
  have few : Fintype.card ((p : Fin d × Fin L) → F p) ≤ colors K d L := by
    simp only [colors,Fintype.card_pi,Fintype.card_coe]; exact prod_le_prod fun p _ => hF p
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt color
    (few.trans_lt (by simpa only [Fintype.card_coe] using many))
  refine ⟨a.val-b.val,sub_ne_zero.mpr fun h => ne (Subtype.ext h),fun r j => ?_⟩
  have e := congrArg Subtype.val (congrFun eq (r,j))
  simpa only [smul_sub,e,sub_sub_sub_cancel_right] using sub_mem_sub (hc a (r,j)) (hc b (r,j))
end

/-! ## Assigned sampling on scalar coefficient boxes -/
section
/-- Power-basis digit reading, also usable before testing independence of the powers. -/
def digit {d L : ℕ} (t : ℝ) (i : Fin d → Fin L) : ℝ := ∑ r, (i r).val * t^r.val

def powerBox (t : ℝ) (d L : ℕ) := univ.image (digit (d := d) (L := L) t)

theorem powerBox_card (t : ℝ) (L : ℕ) :
    (powerBox t (minpoly ℚ t).natDegree L).card = L^(minpoly ℚ t).natDegree := by
  apply (card_image_of_injective _ ?_).trans (by simp)
  intro i j e
  have eqn : ∑ r, ((i r).val : ℚ) • t^(r : ℕ) = ∑ r, ((j r).val : ℚ) • t^(r : ℕ) := by
    simpa only [digit,Rat.smul_def,Rat.cast_natCast,smul_eq_mul] using e
  funext r; apply Fin.ext
  exact_mod_cast (linearIndependent_pow (K := ℚ) t).eq_coords_of_eq eqn r

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- All starts in one role cost a fixed-order growth bound, irrespective of side length. -/
theorem start_list {t : ℝ} {g : V} {X U : Finset V} {d L M : ℕ} (sub : X-X ⊆ U-U)
    (hU : U.Nonempty) (hd : (U-U).card ≤ M*U.card)
    (digits : ∀ (r : Fin d) (j : Fin L), j.val • ((t^r.val) • g) ∈ (X-X)-(X-X)) :
    ∃ S : Finset V, S.card ≤ M^(4*d+1)*U.card ∧
      ∀ a ∈ U, ∀ i ∈ powerBox t d L, a-i • g ∈ S ∧ a+i • g ∈ S := by
  let H := (2*d) • U - (2*d) • U
  have into := sub_subset_sub sub sub
  have shape : d • ((U-U)-(U-U)) = H := by
    dsimp [H]; simp only [sub_eq_add_neg,neg_add_rev,neg_neg,nsmul_add,←neg_nsmul,
      show 2*d = d+d by omega, add_nsmul]
    simp only [add_assoc,add_left_comm,add_comm]
  have inside {i} (hi : i ∈ powerBox t d L) : i • g ∈ H := by
    obtain ⟨I,_,rfl⟩ := mem_image.mp hi
    rw [←shape,mem_nsmul]
    refine ⟨fun r => ⟨_,into (digits r (I r))⟩,?_⟩
    simp only [List.sum_ofFn,digit,sum_smul,mul_smul,Nat.cast_smul_eq_nsmul]
  have cost : (U+H).card ≤ M^(4*d+1)*U.card := by
    have eqn : U+H = (2*d+1) • U - (2*d) • U := by dsimp [H]; simp only [succ_nsmul,sub_eq_add_neg]; ac_rfl
    rw [eqn,show 4*d+1=(2*d+1)+(2*d) by omega]; exact growth hU hd _ _
  refine ⟨U+H,cost,fun a ha i hi => ⟨?_,add_mem_add ha (inside hi)⟩⟩
  obtain ⟨x,hx,y,hy,e⟩ := mem_sub.mp (inside hi)
  have neg : -(i • g) ∈ H := by rw [←e,neg_sub]; exact sub_mem_sub hy hx
  simpa only [sub_eq_add_neg] using add_mem_add ha neg

/-- The actual assigned scalar pairs at fixed offsets. -/
def patch {t : ℝ} {k n : ℕ} (T : Table V t k n) (B : Finset ℝ) (s u g : V) :=
  (B ×ˢ B).filter fun w => (s+w.1 • g,u+w.2 • g) ∈ T.cells

theorem mem_patch {t : ℝ} {k n : ℕ} {T : Table V t k n} {B : Finset ℝ} {s u g : V} {w : ℝ × ℝ} :
    w ∈ patch T B s u g ↔ w ∈ B ×ˢ B ∧ (s+w.1 • g,u+w.2 • g) ∈ T.cells := mem_filter

/-- Translate averaging on the original cells, with reflected right bank. -/
private theorem average {t : ℝ} {k n : ℕ} (T : Table V t k n) {U Y S : Finset V} {B : Finset ℝ}
    {c g : V} {M C : ℕ} (hn : 0 < n) (hB : B.Nonempty) (reflect : ∀ b ∈ Y, c-b ∈ U)
    (dense : n*n ≤ M*((U ×ˢ Y).filter (· ∈ T.cells)).card) (cost : S.card ≤ C*n)
    (maps : ∀ a ∈ U, ∀ i ∈ B, a-i • g ∈ S ∧ a+i • g ∈ S) :
    ∃ s u, B.card^2 ≤ (M*C^2)*(patch T B s u g).card := by
  let E := (U ×ˢ Y).filter (· ∈ T.cells)
  let jobs := E ×ˢ (B ×ˢ B)
  let start (p : (V × V) × (ℝ × ℝ)) := (p.1.1 - p.2.1 • g, c-p.1.2 + p.2.2 • g)
  have into : ∀ p ∈ jobs, start p ∈ S ×ˢ S := by grind
  have hE : E.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.mul_pos hn hn).trans_le dense))
  obtain ⟨p,hp⟩ := hE.product (hB.product hB)
  obtain ⟨⟨s,v⟩,_,h⟩ := heavy_fiber jobs (S ×ˢ S) ⟨_,into p hp⟩ start into
  have fb : (jobs.filter (start · = (s,v))).card ≤ (patch T B s (c-v) g).card := by
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨⟨a,b⟩,i,j⟩ hp
      obtain ⟨hj,eqn⟩ := mem_filter.mp hp
      obtain ⟨he,hi⟩ := mem_product.mp hj
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eqn
      apply mem_filter.mpr ⟨hi,?_⟩
      convert (mem_filter.mp he).2 using 1; dsimp [start]; congr 1 <;> abel
    · rintro ⟨⟨a,b⟩,i,j⟩ hp ⟨⟨a',b'⟩,i',j'⟩ hq ij
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ij
      have e := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
      have ea := sub_left_inj.mp e₁
      have eb := sub_right_inj.mp (add_right_cancel e₂)
      exact Prod.ext (Prod.ext ea eb) rfl
  refine ⟨s,c-v,Nat.le_of_mul_le_mul_left (c := n*n) ?_ (Nat.mul_pos hn hn)⟩
  calc
    _ ≤ (M*E.card)*B.card^2 := Nat.mul_le_mul_right _ dense
    _ = M*jobs.card := by simp [jobs,pow_two,mul_assoc]
    _ ≤ M*((S ×ˢ S).card*(jobs.filter (start · = (s,v))).card) := Nat.mul_le_mul_left _ h
    _ ≤ M*((C*n*(C*n))*(patch T B s (c-v) g).card) := by rw [card_product]; gcongr
    _ = _ := by ring

/-- The reciprocal density, independent of the requested side length. -/
def boxCost (k d : ℕ) := restrictionCost k * (restrictionCost k ^ (4*d+1))^2

/-- A sufficient crop threshold for this particular requested side length. -/
def cropSize (k d L : ℕ) := restrictionCost k * colors ((restrictionCost k)^2) d L + 1

omit [Module ℝ V] in
/-- A reflection into U embeds all differences, independently of the center. -/
theorem reflected_diff {X U : Finset V} {c : V} (h : ∀ x ∈ X, c-x ∈ U) : X-X ⊆ U-U := by
  rintro z hz; obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
  simpa only [sub_sub_sub_cancel_left] using sub_mem_sub (h b hb) (h a ha)

/-- A reflected copy of X and a reflected dilate in the same small-difference
set suffice for both the box construction and the transcendental rank test. -/
theorem reflected_collision {t : ℝ} {M n d L : ℕ} {U X : Finset V} {c e : V}
    (ht : t ≠ 0) (un : U.card ≤ n) (xs : n ≤ M*X.card) (ud : (U-U).card ≤ M*U.card)
    (both : ∀ b ∈ X, c-b ∈ U ∧ e-t • b ∈ U) (large : M*colors (M^2) d L+1 ≤ n) :
    X.Nonempty ∧ (X-X).card ≤ M^2*X.card ∧ X-X ⊆ U-U ∧
    ∃ g : V, g ≠ 0 ∧ ∀ (r : Fin d) (j : Fin L), j.val • ((t^r.val) • g) ∈ (X-X)-(X-X) := by
  have sub := reflected_diff (X := X) fun b hb => (both b hb).1
  have bound : (U-U).card ≤ M^2*X.card := by
    rw [sq,mul_assoc]; exact ud.trans (Nat.mul_le_mul_left _ (un.trans xs))
  have diff := (card_le_card sub).trans bound
  have many : colors (M^2) d L < X.card := by
    by_contra! h; have := xs.trans (Nat.mul_le_mul_left M h); omega
  have hX := card_pos.mp (Nat.zero_le _ |>.trans_lt many)
  refine ⟨hX,diff,sub,scalar_collision ht hX diff ?_ d L many⟩
  refine le_trans (card_le_card_of_injOn (fun z => c-e-z) (t := U-U) ?_ sub_right_injective.injOn) bound
  intro z hz; obtain ⟨a,ha,_,hb,rfl⟩ := mem_sub.mp hz
  obtain ⟨b,hb',rfl⟩ := mem_smul_finset.mp hb
  change c-e-(a-t • b) ∈ U-U
  rw [show c-e-(a-t • b) = (c-a)-(e-t • b) by abel]
  exact sub_mem_sub (both _ ha).1 (both _ hb').2

/-- Both lists are sampled with the *same* nonzero physical direction. The
theorem holds even for a truncated power list not spanning the scalar field. -/
theorem dense_box {t : ℝ} (ht : t ≠ 0) {k n : ℕ} (hk : 0 < k) (d L : ℕ) (hL : 0 < L)
    (T : Table V t k n) (large : cropSize k d L ≤ n) :
    ∃ (s u g : V), g ≠ 0 ∧ (powerBox t d L).card^2 ≤
      boxCost k d * (patch T (powerBox t d L) s u g).card := by
  let M := restrictionCost k
  have hn : 0 < n := (Nat.succ_pos _).trans_le large
  obtain ⟨U,Y,c,e,uA,_,us,ys,ud,both,mass⟩ := restrict_table T hk hn
  have un := (card_le_card uA).trans T.sizeA
  obtain ⟨_,_,sub,g,hg,digits⟩ := reflected_collision (d := d) (L := L) ht un ys ud both large
  obtain ⟨S,hS,maps⟩ := start_list sub (card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le us))) ud digits
  have hB : (powerBox t d L).Nonempty := ⟨_,mem_image_of_mem _ (mem_univ (fun _ : Fin d => (⟨0,hL⟩ : Fin L)))⟩
  obtain ⟨s,u,sz⟩ := average T hn hB (fun b hb => (both b hb).1) mass
    (hS.trans (Nat.mul_le_mul_left _ un)) maps
  exact ⟨s,u,g,hg,sz⟩
end

/-! ## The physical conclusion of the terminal sampler -/

abbrev Col := Fin 3 → ℝ

def pencil (w : Col × Col) := span ℝ (Set.range ![w.1,w.2])

/-- Exactly the physical rank information used by sampling. -/
structure TruePencils {t : ℝ} {k n : ℕ} (T : Table Col t k n) : Prop where
  rank_two : ∀ w ∈ T.cells, LinearIndependent ℝ ![w.1,w.2]
  distinct : (T.cells : Set (Col × Col)).InjOn pencil

private theorem independent_starts {t : ℝ} {k n : ℕ} {T : Table Col t k n} (H : TruePencils T)
    {B : Finset ℝ} {s u g : Col} (hg : g ≠ 0) (hm : 1 < (patch T B s u g).card) :
    LinearIndependent ℝ ![s,u,g] := by
  let P := span ℝ (Set.range ![s,u,g])
  by_contra bad
  have dim : finrank ℝ P ≤ 2 := by
    rw [linearIndependent_iff_card_le_finrank_span] at bad
    change ¬ Fintype.card (Fin 3) ≤ finrank ℝ P at bad
    simp only [Fintype.card_fin] at bad; omega
  have hs : s ∈ P := subset_span ⟨0,rfl⟩
  have hu : u ∈ P := subset_span ⟨1,rfl⟩
  have hd : g ∈ P := subset_span ⟨2,rfl⟩
  let loc (w : ℝ × ℝ) := (s+w.1 • g,u+w.2 • g)
  have same w (hw : w ∈ patch T B s u g) : pencil (loc w) = P := by
    apply eq_of_le_of_finrank_le
    · apply span_le.mpr (Set.range_subset_iff.mpr ?_)
      intro i; fin_cases i
      · exact P.add_mem hs (P.smul_mem _ hd)
      · exact P.add_mem hu (P.smul_mem _ hd)
    · unfold pencil; rw [finrank_span_eq_card (H.rank_two (loc w) (mem_patch.mp hw).2)]; exact dim
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hm
  have e : loc a = loc b := H.distinct (mem_patch.mp ha).2 (mem_patch.mp hb).2 ((same a ha).trans (same b hb).symm)
  exact ne (Prod.ext (smul_left_injective ℝ hg (add_left_cancel (congrArg Prod.fst e)))
    (smul_left_injective ℝ hg (add_left_cancel (congrArg Prod.snd e))))

/-- An actual frame, not a formal affine identification of the indices. -/
structure Frame (s u g : Col) where
  toPhysical : Col ≃ₗ[ℝ] Col
  read : ∀ p q z : ℝ, toPhysical ![p,q,z] = p • s + q • u + z • g

private def frameOf {s u g : Col} (li : LinearIndependent ℝ ![s,u,g]) : Frame s u g where
  toPhysical := LinearEquiv.ofInjectiveOfFinrankEq (Fintype.linearCombination ℝ ![s,u,g])
    (linearIndependent_iff_injective_fintypeLinearCombination.mp li) rfl
  read p q z := by
    change (∑ i : Fin 3, (![p,q,z] i) • (![s,u,g] i)) = _
    simp [Fin.sum_univ_succ,add_assoc]

/-- All four normal levels are read in *one* physical chart, on assigned cells. -/
theorem Frame.rows {t : ℝ} {k n : ℕ} {T : Table Col t k n} {B : Finset ℝ} {s u g : Col}
    (F : Frame s u g) {i j : ℝ} (h : (i,j) ∈ patch T B s u g) :
    let a := F.toPhysical ![1,0,i]; let b := F.toPhysical ![0,1,j]
    (a,b) ∈ T.cells ∧ F.toPhysical ![1,1,i+j] = a+b ∧ a+b ∈ T.C ∧
      F.toPhysical ![1,t,i+t*j] = a+t • b ∧ a+t • b ∈ T.D := by
  simp only [F.read,one_smul,zero_smul,add_zero,zero_add]
  have hc := (mem_patch.mp h).2
  exact ⟨hc,by rw [add_smul]; abel,(T.laws _ hc).1,by rw [add_smul,mul_smul,smul_add]; abel,(T.laws _ hc).2⟩

/-- **Terminal coefficient-box sampler.** Put `d=deg(minpoly t)`. For every
positive side `L`, crop size at least `cropSize k d L` gives an assigned
patch of scalar pairs of density at least `1/boxCost k d`. Its direction
is physically nonzero and the two offsets and direction form a frame.
For very small boxes one original row can already meet the density goal. -/
theorem normal_box {t : ℝ} (ht : t ≠ 0) (_alg : IsIntegral ℚ t) {k n : ℕ} (hk : 0 < k)
    (L : ℕ) (hL : 0 < L) (T : Table Col t k n) (H : TruePencils T)
    (large : cropSize k (minpoly ℚ t).natDegree L ≤ n) :
    let d := (minpoly ℚ t).natDegree
    ∃ s u g : Col, g ≠ 0 ∧ Nonempty (Frame s u g) ∧
      (L^d)^2 ≤ boxCost k d * (patch T (powerBox t d L) s u g).card := by
  let d := (minpoly ℚ t).natDegree
  let B := powerBox t d L
  obtain ⟨s,u,g,hg,mass⟩ := dense_box ht hk d L hL T large
  rw [powerBox_card] at mass
  by_cases two : 1 < (patch T B s u g).card
  · exact ⟨s,u,g,hg,⟨frameOf (independent_starts H hg two)⟩,mass⟩
  have small := mass.trans (Nat.mul_le_mul_left (boxCost k d) (Nat.le_of_not_gt two))
  have hn : 0 < n := (Nat.succ_pos _).trans_le large
  obtain ⟨⟨a,b⟩,hab⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.mul_pos hn hn).trans_le T.mass))
  obtain ⟨v,hv⟩ := exists_linearIndependent_snoc_of_lt_finrank (H.rank_two _ hab) (by simp [Col])
  have idv : Fin.snoc ![a,b] v = ![a,b,v] := by funext i; fin_cases i <;> rfl
  rw [idv] at hv
  have zero : (0 : ℝ) ∈ B := by refine mem_image.mpr ⟨fun _ => (⟨0,hL⟩ : Fin L),mem_univ _,?_⟩; simp [digit]
  have pos : 0 < (patch T B a b v).card := card_pos.mpr ⟨(0,0),mem_patch.mpr
    ⟨mk_mem_product zero zero,by simpa using hab⟩⟩
  exact ⟨a,b,v,hv.ne_zero 2,⟨frameOf hv⟩,small.trans (Nat.mul_le_mul_left _ pos)⟩

/-! ## Counting dense slices and complete bipartite starts (with repetitions) -/
open Fintype (piFinset mem_piFinset card_piFinset_const)

/-- At scale `D` there are many slices with a fixed positive share of `A`
points. `D` need not be the actual number of slices. -/
theorem popular {α : Type*} (S : Finset α) (f : α → ℕ) {C D A K : ℕ}
    (hA : 0 < A) (hC : 0 < C) (size : S.card ≤ C*D) (cap : ∀ s ∈ S, f s ≤ A)
    (mass : D*A ≤ K*S.sum f) :
    ∃ H ⊆ S, D ≤ (2*K)*H.card ∧ ∀ s ∈ H, A ≤ (2*K*C)*f s := by
  refine ⟨_,filter_subset ..,count_of_mass hA (popular_mass S f hC size mass) ?_,fun _ h => (mem_filter.mp h).2⟩
  exact fun s hs => cap s (mem_filter.mp hs).1

/-- Tuple box, in actual scalar coordinates. -/
def cube {α : Type*} (B : Finset α) (r : ℕ) : Finset (Fin r → α) := piFinset fun _ => B

theorem mem_cube {α : Type*} {B : Finset α} {r : ℕ} {x : Fin r → α} : x ∈ cube B r ↔ ∀ i, x i ∈ B := mem_piFinset

@[simp] theorem card_cube {α : Type*} (B : Finset α) (r : ℕ) : (cube B r).card = B.card^r := card_piFinset_const ..

/-- Clone the right vertex `r` times on all-passing pairs. -/
private theorem clone {α β : Type*} (X : Finset α) (Y : Finset β) (r : ℕ) (R : α → β → Prop)
    [∀ x y, Decidable (R x y)] {K : ℕ} (hy : 0 < Y.card)
    (mass : X.card*Y.card ≤ K*((X ×ˢ Y).filter (fun w => R w.1 w.2)).card) :
    X.card*Y.card^r ≤ (2*K)^(r+1)*((X ×ˢ cube Y r).filter (fun w => ∀ i, R w.1 (w.2 i))).card := by
  let f x := (Y.filter (R x)).card
  have e : ((X ×ˢ Y).filter (fun w => R w.1 w.2)).card = X.sum f := by
    simp only [f,card_eq_sum_ones,sum_filter,sum_product]
  obtain ⟨H,sub,sz,rich⟩ := popular X f hy (by decide : 0 < 1) (by simp) (fun _ _ => card_filter_le ..) (e ▸ mass)
  have into : ∀ x ∈ X, (cube Y r).filter (fun w => ∀ i, R x (w i)) = cube (Y.filter (R x)) r := by
    intro x _; ext w; simp only [mem_filter,mem_cube,forall_and]
  have et : ((X ×ˢ cube Y r).filter (fun w => ∀ i, R w.1 (w.2 i))).card = ∑ x ∈ X, (f x)^r := by
    calc _ = ∑ x ∈ X, ((cube Y r).filter (fun w => ∀ i, R x (w i))).card := by
           simp only [card_eq_sum_ones,sum_product,sum_filter]
         _ = _ := sum_congr rfl fun x hx => by rw [into x hx,card_cube]
  rw [et,pow_succ']
  refine (mass_of_count (fun x => f x ^ r) sz ?_ (L := (2*K)^r) (A := Y.card^r)).trans
    (Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub))
  intro x hx; simpa only [mul_pow,mul_one] using Nat.pow_le_pow_left (rich x hx) r

def completeCost (K r : ℕ) := (2*(2*K)^(r+1))^(r+1)

/-- A positive density of *variable* starts for every left/right pair, before
installing any of the measuring factors. The loss depends only on `K,r`. -/
theorem complete_starts {α : Type*} (B : Finset α) (r : ℕ) (E : Finset (α × α)) {K : ℕ}
    (hB : 0 < B.card) (sub : E ⊆ B ×ˢ B) (mass : B.card^2 ≤ K*E.card) :
    let A := (cube B (r+r)).filter fun s => ∀ i j : Fin r, (s (i.castAdd r),s (Fin.natAdd r j)) ∈ E
    B.card^(r+r) ≤ completeCost K r * A.card := by
  let R (y x : α) := (x,y) ∈ E
  have e : ((B ×ˢ B).filter fun w => R w.1 w.2).card = E.card := by
    apply card_equiv (Equiv.prodComm _ _)
    intro w; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨by simpa [and_comm] using mem_product.mp (sub h),h⟩⟩
  have m := clone B B r R hB (K := K) (by rw [e,←pow_two]; exact mass)
  let S (s : Fin r → α) (y : α) := ∀ i, (s i,y) ∈ E
  have es : ((cube B r ×ˢ B).filter fun w => S w.1 w.2).card =
      ((B ×ˢ cube B r).filter (fun w => ∀ i, R w.1 (w.2 i))).card := by
    apply card_equiv (Equiv.prodComm _ _); intro w; simp [S,R,and_comm]
  have m' := clone (cube B r) B r S hB (K := (2*K)^(r+1)) (by rw [es,card_cube,mul_comm]; exact m)
  let A := (cube B (r+r)).filter fun s => ∀ i j : Fin r, (s (i.castAdd r),s (Fin.natAdd r j)) ∈ E
  have le : ((cube B r ×ˢ cube B r).filter (fun w => ∀ i, S w.1 (w.2 i))).card ≤ A.card := by
    apply card_le_card_of_injOn (Fin.appendEquiv r r)
    · rintro ⟨s,t⟩ h; obtain ⟨hst,hs⟩ := mem_filter.mp h; obtain ⟨hl,hr⟩ := mem_product.mp hst
      apply mem_filter.mpr; constructor
      · apply mem_cube.mpr; apply Fin.addCases
        · intro i; simpa only [Fin.appendEquiv_apply,Fin.append_left] using mem_cube.mp hl i
        · intro j; simpa only [Fin.appendEquiv_apply,Fin.append_right] using mem_cube.mp hr j
      · intro i j; simpa only [Fin.appendEquiv_apply,Fin.append_left,Fin.append_right] using hs j i
    · exact (Fin.appendEquiv r r).injective.injOn
  rw [card_cube,←pow_add] at m'
  exact m'.trans (Nat.mul_le_mul_left _ le)

/-! ## A triangle-removal step on translated scalar slices -/
section
open SimpleGraph

private def planeWords (B : Finset ℝ) (F : Finset (ℝ × ℝ)) :=
  (B ×ˢ B ×ˢ (B-B)).filter fun p => (p.1,p.2.1) ∈ F ∧ (p.1+p.2.2,p.2.1) ∈ F ∧ (p.1,p.2.1+p.2.2) ∈ F

private theorem plane_mass (C K : ℕ) (hK : 0 < K) : ∃ Q : ℕ, 0 < Q ∧ ∀ (B : Finset ℝ) (F : Finset (ℝ × ℝ)),
    (B+B).card ≤ C*B.card → F ⊆ B ×ˢ B → B.card^2 ≤ K*F.card → B.card^3 ≤ Q*(planeWords B F).card := by
  let e : ℝ := ((K : ℝ)*(2+C)^2)⁻¹
  have ep : 0 < e := by dsimp [e]; positivity
  have bp := triangleRemovalBound_pos ep
  obtain ⟨Q,hQ⟩ := exists_nat_gt (triangleRemovalBound e)⁻¹
  have q0 : 0 < Q := Nat.cast_pos.mp ((inv_pos.mpr bp).trans hQ)
  refine ⟨Q,q0,?_⟩
  intro B F cost sub mass
  let Z := B+B
  let T : Finset (B × B × Z) := univ.filter fun p => (p.1.val,p.2.1.val) ∈ F ∧ p.2.2.val=p.1.val+p.2.1.val
  have into : F ⊆ T.image (fun w => (w.1.val,w.2.1.val)) := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp (sub h)
    exact mem_image.mpr ⟨(⟨a,ha⟩,⟨b,hb⟩,⟨a+b,add_mem_add ha hb⟩),mem_filter.mpr ⟨mem_univ _,h,rfl⟩,rfl⟩
  have total : B.card+B.card+Z.card ≤ (2+C)*B.card := by dsimp [Z]; rw [add_mul]; omega
  have m : e * (((Fintype.card B + Fintype.card B + Fintype.card Z)^2 : ℕ) : ℝ) ≤ T.card := by
    simp only [Fintype.card_coe,Nat.cast_pow]; rw [mul_comm,←div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < (K:ℝ)*(2+C)^2)]
    have h : (B.card+B.card+Z.card)^2 ≤ T.card*(K*(2+C)^2) := calc
      _ ≤ ((2+C)*B.card)^2 := Nat.pow_le_pow_left total 2
      _ = (2+C)^2*B.card^2 := mul_pow ..
      _ ≤ (2+C)^2*(K*T.card) := Nat.mul_le_mul_left _ (mass.trans
        (Nat.mul_le_mul_left _ ((card_le_card into).trans card_image_le)))
      _ = _ := by ring
    exact_mod_cast h
  obtain ⟨W,lower,pass⟩ := corner_words (fun x : B => x.val) (fun y : B => y.val) (fun z : Z => z.val)
    Subtype.coe_injective Subtype.coe_injective Subtype.coe_injective T (fun _ _ _ h => (mem_filter.mp h).2.2) e m
  have valid : ∀ p ∈ T.image (fun w => (w.1.val,w.2.1.val)), p ∈ F := by
    intro p hp; obtain ⟨w,hw,rfl⟩ := mem_image.mp hp; exact (mem_filter.mp hw).2.1
  have incl : W ⊆ planeWords B F := by
    rintro ⟨x,y,h⟩ hw
    obtain ⟨a,b,c⟩ := pass x y h hw
    have xy := mem_product.mp (sub (valid _ a))
    have hh : h ∈ B-B := by simpa using sub_mem_sub (mem_product.mp (sub (valid _ b))).1 xy.1
    exact mem_filter.mpr ⟨mk_mem_product xy.1 (mk_mem_product xy.2 hh),valid _ a,valid _ b,valid _ c⟩
  have e1 : triangleRemovalBound e * (B.card : ℝ)^3 ≤ (planeWords B F).card := by
    refine le_trans ?_ (lower.trans (by exact_mod_cast card_le_card incl)); simp only [Fintype.card_coe,Nat.cast_add]; gcongr; linarith
  have q : (1 : ℝ) ≤ Q * triangleRemovalBound e := (div_le_iff₀ bp).mp (by simpa using hQ.le)
  exact_mod_cast (calc (B.card : ℝ)^3 = 1*B.card^3 := by ring
                       _ ≤ ((Q : ℝ)*triangleRemovalBound e)*B.card^3 := by gcongr
                       _ ≤ Q*(planeWords B F).card := by rw [mul_assoc]; gcongr)

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

/-- The actual words for an arbitrary prescribed pair of displacement vectors. -/
def triWords (X : Finset G) (H : Finset ℝ) (u v : G) := (X ×ˢ H).filter fun w =>
  w.1+w.2 • u ∈ X ∧ w.1+w.2 • v ∈ X

theorem mem_triWords {X : Finset G} {H : Finset ℝ} {u v : G} {w : G × ℝ} : w ∈ triWords X H u v ↔
    w ∈ X ×ˢ H ∧ w.1+w.2 • u ∈ X ∧ w.1+w.2 • v ∈ X := mem_filter

/-- Every retained dense set works, with the same constant. The offset list
is a *geometric* upper bound for translating slices, not a growth hypothesis
on the original labels. -/
theorem triangle_mass (C K : ℕ) (hC : 0 < C) (hK : 0 < K) : ∃ Q : ℕ, 0 < Q ∧
    ∀ (D : ℕ) (X S : Finset G) (B : Finset ℝ) (u v : G),
    0 < B.card → D ≤ K*X.card → S.card ≤ C*D → (B+B).card ≤ C*B.card →
    (∀ a ∈ X, ∀ x ∈ B, ∀ y ∈ B, a-x • u-y • v ∈ S) → D*B.card ≤ Q*(triWords X (B-B) u v).card := by
  obtain ⟨q,q0,localBound⟩ := plane_mass C (2*K*C) (by positivity)
  refine ⟨2*K*q,by positivity,?_⟩
  intro D X S B u v bpos xd sc bc offsets
  let sl (s : G) := (B ×ˢ B).filter fun w => s+w.1 • u+w.2 • v ∈ X
  have count : X.card*B.card^2 ≤ ∑ s ∈ S, (sl s).card := by
    rw [←card_sigma, pow_two,←card_product B B,←card_product]
    apply card_le_card_of_injOn (fun p : G × ℝ × ℝ => Sigma.mk (p.1-p.2.1 • u-p.2.2 • v) (p.2) : _ → Σ _ : G, ℝ × ℝ)
    · rintro ⟨a,x,y⟩ h
      obtain ⟨ha,hb⟩ := mem_product.mp h; obtain ⟨hx,hy⟩ := mem_product.mp hb
      exact mem_sigma.mpr ⟨offsets a ha x hx y hy,mem_filter.mpr ⟨hb,by dsimp; convert ha using 1; abel⟩⟩
    · rintro ⟨a,x,y⟩ _ ⟨a',x',y'⟩ _ eqn
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (congrArg (fun p : Σ _ : G, ℝ × ℝ => p.2) eqn)
      exact Prod.ext (sub_left_inj.mp (sub_left_inj.mp (congrArg Sigma.fst eqn))) rfl
  have mass : D*B.card^2 ≤ K*∑ s ∈ S, (sl s).card := calc
    _ ≤ (K*X.card)*B.card^2 := Nat.mul_le_mul_right _ xd
    _ = K*(X.card*B.card^2) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left K count
  obtain ⟨H,_,hs,rich⟩ := popular S (fun s => (sl s).card) (Nat.pow_pos bpos) hC sc
    (fun _ _ => (card_filter_le ..).trans_eq (by rw [card_product,pow_two])) mass
  let W := triWords X (B-B) u v
  let Y := H.sigma fun s => planeWords B (sl s)
  have upper : Y.card ≤ W.card*B.card^2 := by
    rw [pow_two,←card_product B B,←card_product]
    apply card_le_card_of_injOn (fun p : Σ _ : G, ℝ × ℝ × ℝ =>
      ((p.1+p.2.1 • u+p.2.2.1 • v,p.2.2.2),(p.2.1,p.2.2.1)))
    · rintro ⟨s,x,y,h⟩ hp
      obtain ⟨inside,base,hx,hy⟩ := mem_filter.mp (mem_sigma.mp hp).2
      obtain ⟨xb,yb,hb⟩ := (mem_product.mp inside).imp_right mem_product.mp
      apply mk_mem_product _ (mk_mem_product xb yb)
      refine mem_triWords.mpr ⟨mk_mem_product (mem_filter.mp base).2 hb,?_,?_⟩
      · convert (mem_filter.mp hx).2 using 1; dsimp; rw [add_smul]; abel
      · convert (mem_filter.mp hy).2 using 1; dsimp; rw [add_smul]; abel
    · rintro ⟨s,x,y,h⟩ _ ⟨s',x',y',h'⟩ _ eqn
      obtain ⟨ea,exy⟩ := Prod.mk.inj eqn; obtain ⟨rfl,rfl⟩ := Prod.mk.inj exy
      obtain ⟨es,rfl⟩ := Prod.mk.inj ea
      obtain rfl := add_right_cancel (add_right_cancel es); rfl
  have e : D*B.card^3 ≤ (2*K*q)*Y.card := by
    rw [card_sigma]
    exact mass_of_count (fun s => (planeWords B (sl s)).card) hs fun s h => localBound B (sl s) bc (filter_subset ..) (rich s h)
  apply Nat.le_of_mul_le_mul_right (c := B.card^2) _ (Nat.pow_pos bpos)
  calc _ = D*B.card^3 := by ring
       _ ≤ _ := e.trans (Nat.mul_le_mul_left _ upper)
       _ = _ := by ring
end

/-! ## Bounded expansion in the *output* coefficient field -/
open IntermediateField
open scoped IntermediateField

abbrev Coeff (t : ℝ) := Subfield.closure ({t} : Set ℝ)

private theorem repr_coeff {t a : ℝ} (alg : IsIntegral ℚ t) (ha : a ∈ Coeff t) :
    ∃ f : Fin (minpoly ℚ t).natDegree → ℚ, ∑ r, (f r : ℝ)*t^r.val = a := by
  let K := ℚ⟮t⟯
  have sub : Coeff t ≤ K.toSubfield := Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self ℚ t))
  let x : K := ⟨a,sub ha⟩
  let pb := IntermediateField.adjoin.powerBasis alg
  refine ⟨pb.basis.repr x,?_⟩
  have eqn := congrArg (fun z : K => z.val) (pb.basis.sum_repr x)
  simp only [IntermediateField.coe_sum,pb.basis_eq_pow,Rat.smul_def] at eqn
  exact eqn

private theorem clear_den {ι : Type*} [Fintype ι] (a : ι → ℚ) :
    ∃ Q : ℕ, 0 < Q ∧ ∃ w : ι → ℤ, ∀ i, (Q : ℝ)*(a i : ℝ) = w i := by
  let Q := ∏ i, (a i).den
  have q0 : 0 < Q := prod_pos fun i _ => Nat.pos_of_ne_zero (a i).den_nz
  have dvd (i) : (a i).den ∣ Q := dvd_prod_of_mem _ (mem_univ i)
  choose m hm using dvd
  refine ⟨Q,q0,fun i => (m i : ℤ)*(a i).num,fun i => ?_⟩
  have e : ((a i : ℚ) : ℝ) * ((a i).den : ℝ) = ((a i).num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num (a i)
  rw [hm i]; push_cast; rw [←e]; ring

/-- A finite list of coefficients in `Q(t)` generates only `O(L^d)` sums
with each digit in `[0,L)`, even for nonintegral coefficients. -/
theorem finite_forms {ι : Type*} [Fintype ι] {t : ℝ} (alg : IsIntegral ℚ t) (z : ι → ℝ)
    (hz : ∀ i, z i ∈ Coeff t) : ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, 0 < L → ∃ S : Finset ℝ,
      S.card ≤ C*L^(minpoly ℚ t).natDegree ∧ ∀ b : ι → Fin L, ∑ i, (b i).val*z i ∈ S := by
  let d := (minpoly ℚ t).natDegree
  choose f repr using fun i => repr_coeff alg (hz i)
  obtain ⟨Q,q0,w,hw⟩ := clear_den (fun p : ι × Fin d => f p.1 p.2)
  let M := ∑ j : Fin d, ∑ i : ι, (w (i,j)).natAbs
  refine ⟨(2*M+1)^d,by positivity,?_⟩
  intro L hL
  let J := Icc (-(M*L : ℕ) : ℤ) (M*L : ℕ)
  let read (a : Fin d → ℤ) : ℝ := (∑ j, (a j : ℝ)*t^j.val)/Q
  refine ⟨(cube J d).image read,?_ ,?_⟩
  · have jc : J.card ≤ (2*M+1)*L := by dsimp only [J]; rw [Int.card_Icc,add_mul,one_mul,Nat.mul_assoc]; omega
    exact card_image_le.trans (by rw [card_cube,←mul_pow]; exact Nat.pow_le_pow_left jc d)
  intro b
  let a j := ∑ i : ι, ((b i).val : ℤ)*w (i,j)
  have bounded (j : Fin d) : |a j| ≤ (M*L : ℕ) := by
    have hj : ∑ i, (w (i,j)).natAbs ≤ M := single_le_sum (f := fun j => ∑ i, (w (i,j)).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have hj' : ∑ i, |w (i,j)| ≤ (M : ℤ) := by exact_mod_cast (by simpa only [Int.natCast_natAbs] using (show (∑ i, ((w (i,j)).natAbs : ℤ)) ≤ M by exact_mod_cast hj) : _)
    calc |a j| ≤ ∑ i, |((b i).val : ℤ)*w (i,j)| := abs_sum_le_sum_abs ..
         _ ≤ ∑ i, (L : ℤ)*|w (i,j)| := sum_le_sum fun i _ => by
           rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((b i).val : ℤ))]; gcongr; exact_mod_cast (b i).isLt.le
         _ ≤ _ := by rw [←mul_sum,Nat.cast_mul,mul_comm (M : ℤ)]; gcongr
  apply mem_image.mpr ⟨a,mem_cube.mpr (fun j => mem_Icc.mpr (abs_le.mp (bounded j))),?_⟩
  apply (div_eq_iff (by exact_mod_cast q0.ne' : (Q : ℝ) ≠ 0)).mpr
  dsimp only [a]; push_cast
  calc _ = ∑ i, ∑ j : Fin d, ((b i).val : ℝ)*(w (i,j) : ℝ)*t^j.val := by simp_rw [sum_mul]; rw [sum_comm]
       _ = ∑ i, ((b i).val : ℝ) * z i * Q := by
         apply sum_congr rfl; intro i _; rw [←repr i,mul_sum,sum_mul]
         exact sum_congr rfl fun j _ => by rw [←hw (i,j)]; ring
       _ = _ := (sum_mul ..).symm

/-- Uniform bound for the offset lists used by a prescribed scalar triangle. -/
theorem offset_coordinate {t : ℝ} (alg : IsIntegral ℚ t) {u v : ℝ} (hu : u ∈ Coeff t) (hv : v ∈ Coeff t) :
    ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, 0 < L → let B := powerBox t (minpoly ℚ t).natDegree L
    ∃ S : Finset ℝ, S.card ≤ C*B.card ∧ ∀ a ∈ B, ∀ x ∈ B, ∀ y ∈ B, a-x*u-y*v ∈ S := by
  let d := (minpoly ℚ t).natDegree
  let z (p : Fin 3 × Fin d) : ℝ := ![1,-u,-v] p.1 * t^p.2.val
  have hz (p) : z p ∈ Coeff t := by
    apply Subfield.mul_mem _ _ ((Coeff t).pow_mem (Subfield.subset_closure (by simp)) _)
    obtain ⟨j,r⟩ := p; fin_cases j
    · exact (Coeff t).one_mem
    · exact (Coeff t).neg_mem hu
    · exact (Coeff t).neg_mem hv
  obtain ⟨C,hC,bound⟩ := finite_forms alg z hz
  refine ⟨C,hC,fun L hL => ?_⟩
  obtain ⟨S,sc,inside⟩ := bound L hL
  refine ⟨S,(powerBox_card t L).symm ▸ sc,?_⟩
  intro a ha x hx y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha; obtain ⟨j,_,rfl⟩ := mem_image.mp hx; obtain ⟨k,_,rfl⟩ := mem_image.mp hy
  have h := inside fun p => (![i,j,k] p.1) p.2
  convert h using 1
  rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_succ,z,digit,Finset.sum_mul,←mul_assoc,mul_right_comm,sub_eq_add_neg,add_assoc]
  rfl

/-! ## Iterated triangle displacements with freely variable field steps -/
section
structure WalkBoxes {m r : ℕ} (C : ℕ) (B : Finset ℝ) (u v : Fin r → Fin m → ℝ) : Prop where
  plus : (B+B).card ≤ C*B.card
  minus : (B-B).card ≤ C*B.card
  offsets : ∀ i, ∃ S : Finset (Fin m → ℝ), S.card ≤ C*B.card^m ∧
    ∀ a ∈ cube B m, ∀ x ∈ B, ∀ y ∈ B, a-x • u i-y • v i ∈ S

/-- The expansion budget is chosen only from the algebraic scalar and the
fixed list of displacements, before the side or the assigned set. -/
theorem walk_geometry {t : ℝ} (alg : IsIntegral ℚ t) {m r : ℕ} (u v : Fin r → Fin m → ℝ)
    (hu : ∀ i j, u i j ∈ Coeff t) (hv : ∀ i j, v i j ∈ Coeff t) :
    ∃ C : ℕ, 0 < C ∧ ∀ L, 0 < L → WalkBoxes C (powerBox t (minpoly ℚ t).natDegree L) u v := by
  choose c _ hc using fun i j => offset_coordinate alg (hu i j) (hv i j)
  obtain ⟨a,_,ha⟩ := offset_coordinate alg ((Coeff t).neg_mem (Coeff t).one_mem) (Coeff t).zero_mem
  obtain ⟨b,_,hb⟩ := offset_coordinate alg (Coeff t).one_mem (Coeff t).zero_mem
  let C := a+b+(∑ i, ∏ j, c i j)+1
  refine ⟨C,Nat.succ_pos _,?_⟩
  intro L hL
  let B := powerBox t (minpoly ℚ t).natDegree L
  have zero : 0 ∈ B := by refine mem_image.mpr ⟨fun _ => (⟨0,hL⟩ : Fin L),mem_univ _,?_⟩; simp [digit]
  obtain ⟨P,pc,pin⟩ := ha L hL
  obtain ⟨N,nc,nin⟩ := hb L hL
  constructor
  · have sub : B+B ⊆ P := by
      intro w hw; obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hw; simpa using pin x hx y hy 0 zero
    exact (card_le_card sub).trans (pc.trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega)))
  · have sub : B-B ⊆ N := by
      intro w hw; obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hw; simpa using nin x hx y hy 0 zero
    exact (card_le_card sub).trans (nc.trans (Nat.mul_le_mul_right _ (by dsimp [C]; omega)))
  intro i
  choose S sz works using fun j => hc i j L hL
  refine ⟨Fintype.piFinset S,?_,?_⟩
  · have ci := single_le_sum (f := fun i => ∏ j, c i j) (fun _ _ => Nat.zero_le _) (mem_univ i)
    calc _ = ∏ j, (S j).card := Fintype.card_piFinset ..
         _ ≤ ∏ j, c i j*B.card := prod_le_prod fun j _ => sz j
         _ ≤ C*B.card^m := by rw [prod_mul_distrib]; simp only [prod_const,card_univ,Fintype.card_fin]; gcongr; dsimp [C]; omega
  · intro z hz x hx y hy; apply Fintype.mem_piFinset.mpr
    intro j; simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm x,mul_comm y] using
      works j (z j) (mem_cube.mp hz j) x hx y hy

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

/-- `3^r` displacements, all based at one actual start, with one scalar for
both sides of each triangle. -/
def Displacement {r : ℕ} (u v : Fin r → G) (h : Fin r → ℝ) (w : Fin r → Fin 3) : G :=
  ∑ i, h i • ![0,u i,v i] (w i)

def walks {r : ℕ} (A : Finset G) (H : Finset ℝ) (u v : Fin r → G) :=
  (cube H r ×ˢ A).filter fun p => ∀ w, p.2+Displacement u v p.1 w ∈ A

theorem mem_walks {r : ℕ} {A : Finset G} {H : Finset ℝ} {u v : Fin r → G} {p : (Fin r → ℝ) × G} :
    p ∈ walks A H u v ↔ p.1 ∈ cube H r ∧ p.2 ∈ A ∧ ∀ w, p.2+Displacement u v p.1 w ∈ A := by
  simp only [walks,mem_filter,mem_product,and_assoc]

/-- A uniform supersaturation bound for any fixed number of triangles. -/
theorem walk_mass (m r C : ℕ) (hC : 0 < C) : ∀ K : ℕ, 0 < K → ∃ Q : ℕ, 0 < Q ∧
    ∀ (B : Finset ℝ) (A : Finset (Fin m → ℝ)) (u v : Fin r → Fin m → ℝ),
    WalkBoxes C B u v → 0 < B.card → A ⊆ cube B m → B.card^m ≤ K*A.card →
    B.card^r*B.card^m ≤ Q*(walks A (B-B) u v).card := by
  induction r with
  | zero =>
    intro K hK; refine ⟨K,hK,?_⟩; intro B A u v _ _ _ mass
    rw [pow_zero,one_mul]; refine mass.trans (Nat.mul_le_mul_left _ ?_)
    apply card_le_card_of_injOn (fun s => (Fin.elim0,s))
    · intro s hs; exact mem_walks.mpr ⟨mem_cube.mpr (fun i => i.elim0),hs,fun w => by simpa [Displacement] using hs⟩
    · exact fun _ _ _ _ e => congrArg Prod.snd e
  | succ r ih =>
    intro K hK
    obtain ⟨q,q0,one⟩ := triangle_mass (G := Fin m → ℝ) C K hC hK
    obtain ⟨P,hP,ind⟩ := ih (2*q*C) (by positivity)
    refine ⟨(2*q)*P,by positivity,?_⟩
    intro B A u v geo b0 sub mass
    let H := B-B
    let X (h : ℝ) := A.filter fun s => s+h • u 0 ∈ A ∧ s+h • v 0 ∈ A
    have sizeX (h : ℝ) : (X h).card ≤ B.card^m := (card_filter_le ..).trans ((card_le_card sub).trans_eq (card_cube ..))
    obtain ⟨S,sc,offsets⟩ := geo.offsets 0
    have e := one (B.card^m) A S B (u 0) (v 0) b0 mass sc geo.plus (fun a ha => offsets a (sub ha))
    have total : (triWords A H (u 0) (v 0)).card = H.sum (fun h => (X h).card) := by
      calc _ = ∑ h ∈ H, (A.filter fun s => s+h • u 0 ∈ A ∧ s+h • v 0 ∈ A).card := by
              simp only [triWords,card_eq_sum_ones,sum_filter,sum_product_right]
              apply sum_congr rfl; intro h _; apply sum_congr rfl; intro s _
              split_ifs <;> rfl
           _ = _ := rfl
    rw [total,mul_comm (B.card^m)] at e
    obtain ⟨J,hJ,jmass,good⟩ := popular H (fun h => (X h).card) (Nat.pow_pos b0) hC geo.minus (fun h _ => sizeX h) e
    let ul := Fin.tail u; let vl := Fin.tail v
    have tail : WalkBoxes C B ul vl := ⟨geo.plus,geo.minus,fun i => geo.offsets i.succ⟩
    let sites h := walks (X h) H ul vl
    have many (h) (hh : h ∈ J) := ind B (X h) ul vl tail b0 ((filter_subset ..).trans sub) (good h hh)
    have incl : (J.sigma sites).card ≤ (walks A H u v).card := by
      apply card_le_card_of_injOn (fun p : Σ _ : ℝ, (Fin r → ℝ) × (Fin m → ℝ) => (Fin.cons p.1 p.2.1,p.2.2))
      · rintro ⟨h,hs,s⟩ hp
        obtain ⟨hj,hm⟩ := mem_sigma.mp hp
        obtain ⟨hsteps,sa,ok⟩ := mem_walks.mp hm
        refine mem_walks.mpr ⟨mem_cube.mpr (Fin.cases (hJ hj) (fun i => mem_cube.mp hsteps i)),(mem_filter.mp sa).1,?_⟩
        intro w
        obtain ⟨base,e₁,e₂⟩ := mem_filter.mp (ok (Fin.tail w))
        rw [Displacement,Fin.sum_univ_succ]
        change s+(h • ![0,u 0,v 0] (w 0)+Displacement ul vl hs (Fin.tail w)) ∈ A
        rw [add_comm (h • _),←add_assoc]
        generalize w 0 = j
        fin_cases j
        · simpa using base
        · exact e₁
        · exact e₂
      · rintro ⟨h,hs,s⟩ _ ⟨b,bs,x⟩ _ eqn
        obtain ⟨f,rfl⟩ := Prod.mk.inj eqn
        obtain rfl := congrFun f 0
        have : hs=bs := funext fun i => congrFun f i.succ
        subst bs; rfl
    rw [card_sigma] at incl
    rw [show B.card^(r+1)*B.card^m = B.card*(B.card^r*B.card^m) by ring]
    exact (mass_of_count (fun h => (sites h).card) jmass many).trans (Nat.mul_le_mul_left _ incl)
end

/-! ## Passing private names through the physical sampler -/

structure Names (A B C D : Type*) [Fintype A] [Fintype B] [Fintype C] [Fintype D] (t : ℝ) (k n : ℕ) where
  a : A → Col
  b : B → Col
  c : C → Col
  d : D → Col
  sumKey : A × B → C
  mixKey : A × B → D
  pairs : Finset (A × B)
  size : Fintype.card A ≤ n ∧ Fintype.card B ≤ n ∧ Fintype.card C ≤ n ∧ Fintype.card D ≤ n
  mass : n*n ≤ k*pairs.card
  laws : ∀ p ∈ pairs, c (sumKey p) = a p.1+b p.2 ∧ d (mixKey p) = a p.1+t • b p.2
  two : ∀ p ∈ pairs, LinearIndependent ℝ ![a p.1,b p.2]
  distinct : (pairs : Set (A × B)).InjOn fun p => pencil (a p.1,b p.2)

namespace Names
variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {t : ℝ} {k n : ℕ} (N : Names A B C D t k n)

def table : Table Col t k n where
  A := univ.image N.a
  B := univ.image N.b
  C := univ.image N.c
  D := univ.image N.d
  sizeA := card_image_le.trans (by simpa using N.size.1)
  sizeB := card_image_le.trans (by simpa using N.size.2.1)
  sizeC := card_image_le.trans (by simpa using N.size.2.2.1)
  sizeD := card_image_le.trans (by simpa using N.size.2.2.2)
  cells := N.pairs.image (Prod.map N.a N.b)
  banks := by rintro _ h; obtain ⟨p,_,rfl⟩ := mem_image.mp h
              exact mk_mem_product (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _))
  laws := by rintro _ h; obtain ⟨p,hp,rfl⟩ := mem_image.mp h
             exact ⟨mem_image.mpr ⟨_,mem_univ _,(N.laws p hp).1⟩,mem_image.mpr ⟨_,mem_univ _,(N.laws p hp).2⟩⟩
  mass := by
    rw [card_image_of_injOn (f := Prod.map N.a N.b) (fun x hx y hy e => N.distinct hx hy (congrArg pencil e))]; exact N.mass

theorem pencils : TruePencils N.table where
  rank_two := by intro w h; obtain ⟨p,hp,rfl⟩ := mem_image.mp h; exact N.two p hp
  distinct := by
    intro v h w h' e
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h; obtain ⟨q,hq,rfl⟩ := mem_image.mp h'
    exact congrArg (Prod.map N.a N.b) (N.distinct hp hq e)

/-- Recover the original named witnesses, not just an unassigned sumset hit.
Distinct rays within an output bank imply injective private representatives,
so these equations also identify its key uniquely at any repeated level. -/
theorem named_cell {S : Finset ℝ} {s u g : Col} (F : Frame s u g) {i j : ℝ}
    (h : (i,j) ∈ patch N.table S s u g) :
    ∃ p ∈ N.pairs, N.a p.1 = F.toPhysical ![1,0,i] ∧ N.b p.2 = F.toPhysical ![0,1,j] ∧
      N.c (N.sumKey p) = F.toPhysical ![1,1,i+j] ∧ N.d (N.mixKey p) = F.toPhysical ![1,t,i+t*j] := by
  obtain ⟨row,hc,_,hd,_⟩ := F.rows h
  obtain ⟨p,hp,e⟩ := mem_image.mp row
  obtain ⟨ha,hb⟩ := Prod.mk.inj e
  change N.a p.1 = _ at ha; change N.b p.2 = _ at hb
  exact ⟨p,hp,ha,hb,(N.laws p hp).1.trans (hc ▸ congrArg₂ (·+·) ha hb),
    (N.laws p hp).2.trans (hd ▸ congrArg₂ (fun x y : Col => x+t • y) ha hb)⟩
end Names

/-! ## An integral rank bound from reduction modulo two -/

variable {V : Type*} [AddCommGroup V] [IsAddTorsionFree V]

theorem lattice_rank_bound {X : Finset V} (hX : X.Nonempty) {K : ℕ} (diff : (X-X).card ≤ K*X.card) :
    finrank ℤ (span ℤ (X : Set V)) ≤ K^3 := by
  let L := span ℤ (X : Set V)
  let : Module.Finite ℤ L := Module.Finite.span_of_finite _ X.finite_toSet
  let : Module.IsTorsionFree ℤ V := Module.isTorsionFree_int_iff_isAddTorsionFree.mpr inferInstance
  let d := finrank ℤ L
  let b := Module.finBasis ℤ L
  let F := Fin d → ZMod 2
  let π : L →ₗ[ℤ] F := LinearMap.pi fun i => (Int.castAddHom (ZMod 2)).toIntLinearMap.comp (b.coord i)
  have onto : Function.Surjective π := by
    intro f; let z : Fin d → ℤ := fun i => (f i).val
    use b.equivFun.symm z
    funext i
    change ((b.equivFun (b.equivFun.symm z) i : ℤ) : ZMod 2) = f i
    rw [b.equivFun.apply_symm_apply]
    exact_mod_cast ZMod.natCast_zmod_val (f i)
  let lift (x : X) : L := ⟨x,subset_span x.property⟩
  have gen : span ℤ (Set.range lift) = ⊤ := (span_range_subtype_eq_top_iff L _).mpr (by simp [L])
  let color (x : X) : F := π (lift x)
  let C := univ.image color
  let P := span (ZMod 2) (C : Set F)
  have full : P = ⊤ := by
    have all : ⊤ ≤ (P.restrictScalars ℤ).comap π := by
      rw [←gen]; apply span_le.mpr; rintro _ ⟨x,rfl⟩; exact subset_span (mem_image_of_mem color (mem_univ x))
    apply top_le_iff.mp; intro f _; obtain ⟨x,rfl⟩ := onto f
    exact all (Submodule.mem_top (x := x))
  have lower : d ≤ C.card := by
    have h := finrank_span_finset_le_card (R := ZMod 2) C
    change finrank (ZMod 2) P ≤ C.card at h
    rw [full,finrank_top] at h
    change finrank (ZMod 2) (Fin d → ZMod 2) ≤ C.card at h
    rwa [finrank_fin_fun] at h
  choose rep eqn using fun c : C => (mem_image.mp c.property).imp fun x hx => hx.2
  have vanish (f : F) : (2 : ℕ) • f = 0 := by funext i; change (2 : ℕ) • (f i) = 0; simp [nsmul_eq_mul,show (2 : ZMod 2)=0 by decide]
  have pack : C.card*X.card ≤ ((3 : ℕ) • X).card := by
    rw [←Fintype.card_coe,←Fintype.card_coe (s := X),←Fintype.card_prod,←card_univ]
    apply card_le_card_of_injOn (fun p : C × X => (rep p.1 : V) + (2 : ℕ) • (p.2 : V))
    · intro p _; rw [show (3 : ℕ) = 2+1 by decide,succ_nsmul']; exact add_mem_add (rep p.1).property (nsmul_mem_nsmul p.2.property)
    · rintro ⟨c,x⟩ _ ⟨c',x'⟩ _ h
      have hh : lift (rep c)+ (2 : ℕ) • lift x = lift (rep c')+(2 : ℕ) • lift x' := Subtype.ext h
      have cols := congrArg π hh
      simp only [map_add,map_nsmul,vanish,add_zero] at cols
      change color (rep c) = color (rep c') at cols
      obtain rfl : c = c' := Subtype.ext ((eqn c).symm.trans (cols.trans (eqn c')))
      have eqx := add_left_cancel h
      exact Prod.ext rfl (Subtype.ext (nsmul_right_injective (by decide : (2 : ℕ) ≠ 0) eqx))
  refine lower.trans (Nat.le_of_mul_le_mul_right (pack.trans ?_) hX.card_pos)
  simpa only [zero_nsmul,sub_zero,Nat.add_zero] using growth hX diff 3 0
end E101.Terminal.Sampler
