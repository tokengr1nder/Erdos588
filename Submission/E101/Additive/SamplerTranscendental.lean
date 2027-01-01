/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Submission.E101.Additive.Sampler
public import Submission.E101.Cap

@[expose] public noncomputable section

/-! # Genericity before pinning the steps

The polynomial is tested on *real scalar* steps and starts, not on names.
All those variables range over a single list of size `O(L^d)`. Thus
Schwartz-Zippel applies directly, even to a polynomial with real
coefficients; no degree or height bound on the incoming names is needed.
-/
namespace E101.Terminal.Sampler
open Finset MvPolynomial
open scoped Classical Pointwise

/-- A degree bound on excluded configurations and a bound on forbidden
replacements have the same density cost. -/
private theorem discard_sparse {α : Type*} {N t C D Q a : ℕ} {W : Finset α} (ok : α → Prop) [DecidablePred ok]
    (hN : 0 < N) (bounds : N ≤ t ∧ t ≤ C*N) (mass : N^a ≤ Q*W.card)
    (large : 2*Q*D*C^a ≤ N) (small : (W.filter fun w => ¬ok w).card*t ≤ D*t^a) :
    N^a ≤ (2*Q)*(W.filter ok).card := by
  have bd : (2*Q)*(W.filter fun w => ¬ok w).card ≤ N^a := by
    apply Nat.le_of_mul_le_mul_right (c := N) _ hN
    rw [mul_assoc]
    calc _ ≤ (2*Q)*(D*t^a) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ bounds.1).trans small)
         _ ≤ (2*Q)*(D*(C*N)^a) := by gcongr; exact bounds.2
         _ = (2*Q*D*C^a)*N^a := by rw [mul_pow]; ring
         _ ≤ _ := (Nat.mul_le_mul_right _ large).trans_eq (mul_comm ..)
  rw [← W.card_filter_add_card_filter_not ok,mul_add] at mass
  rw [mul_assoc] at bd ⊢; omega

private theorem discard_zeros {α : Type*} {N C Q a : ℕ} (hN : 0 < N) (T : Finset ℝ)
    (W : Finset α) (f : α → Fin a → ℝ) (inj : Function.Injective f)
    (bounds : N ≤ T.card ∧ T.card ≤ C*N) (inside : ∀ w ∈ W, f w ∈ cube T a)
    (mass : N^a ≤ Q*W.card) {P : MvPolynomial (Fin a) ℝ} (hp : P ≠ 0)
    (large : 2*Q*P.totalDegree*C^a ≤ N) :
    N^a ≤ (2*Q)*(W.filter (fun w => eval (f w) P ≠ 0)).card := by
  let bad := W.filter (fun w => ¬ eval (f w) P ≠ 0)
  let Z := (cube T a).filter (fun x => eval x P = 0)
  have bz : bad.card ≤ Z.card := card_le_card_of_injOn f (fun _ h =>
    mem_filter.mpr ⟨inside _ (mem_filter.mp h).1,not_not.mp (mem_filter.mp h).2⟩) inj.injOn
  have tpos := hN.trans_le bounds.1
  have zi : Z.card*T.card ≤ P.totalDegree*T.card^a := by
    have e := schwartz_zippel_totalDegree hp T
    exact_mod_cast (div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr tpos : (0 : ℚ≥0) < T.card) _) (Nat.cast_pos.mpr tpos)).mp e
  exact discard_sparse (fun w => eval (f w) P ≠ 0) hN bounds mass large ((Nat.mul_le_mul_right _ bz).trans zi)

/-- A forbidden list may depend arbitrarily on the starts and on one
other step. Charge a bad walk once for each replacement of its last
step by an element of T. The replacement map has fibers of size at most D. -/
private theorem discard_values {N C Q D q m : ℕ} (hN : 0 < N) (T : Finset ℝ)
    (W : Finset ((Fin q → ℝ) × (Fin m → ℝ)))
    (bounds : N ≤ T.card ∧ T.card ≤ C*N)
    (inside : ∀ w ∈ W, w ∈ cube T q ×ˢ cube T m)
    (mass : N^(q+m) ≤ Q*W.card)
    (i j : Fin q) (ne : i ≠ j)
    (ban : (Fin m → ℝ) → ℝ → Finset ℝ) (small : ∀ s t, (ban s t).card ≤ D)
    (large : 2*Q*D*C^(q+m) ≤ N) :
    N^(q+m) ≤ (2*Q)*(W.filter (fun w => w.1 j ∉ ban w.2 (w.1 i))).card := by
  let ok (w : (Fin q → ℝ) × (Fin m → ℝ)) := w.1 j ∉ ban w.2 (w.1 i)
  let bad := W.filter (fun w => ¬ok w)
  let Z := cube T q ×ˢ cube T m
  let put (p : ((Fin q → ℝ) × (Fin m → ℝ)) × ℝ) := (Function.update p.1.1 j p.2,p.1.2)
  have into (p) (hp : p ∈ bad ×ˢ T) : put p ∈ Z := by
    obtain ⟨hw,ht⟩ := mem_product.mp hp
    obtain ⟨hs,ha⟩ := mem_product.mp (inside _ (mem_filter.mp hw).1)
    refine mk_mem_product (mem_cube.mpr ?_) ha
    intro k
    by_cases e : k = j
    · simpa [e] using ht
    · simpa [Function.update_of_ne e] using mem_cube.mp hs k
  have bound : (bad ×ˢ T).card ≤ D*Z.card := by
    apply card_le_mul_card_image_of_maps_to into
    intro z _
    refine le_trans (card_le_card_of_injOn (fun p => p.1.1 j) ?_ ?_) (small z.2 (z.1 i))
    · intro p hp
      obtain ⟨hmem,rfl⟩ := mem_filter.mp hp
      have h := (mem_filter.mp (mem_product.mp hmem).1).2
      change ¬ (¬ (p.1.1 j ∈ ban p.1.2 (p.1.1 i))) at h
      simpa only [Finset.mem_coe, put,Function.update_of_ne ne] using not_not.mp h
    · intro p hp p' hp' e
      have eqn := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
      have atStep (k) := congrFun (congrArg Prod.fst eqn) k
      have sameStarts := congrArg Prod.snd eqn
      refine Prod.ext (Prod.ext ?_ sameStarts) ?_
      · funext k
        by_cases h : k = j
        · exact h.symm ▸ e
        · simpa only [put,Function.update_of_ne h] using atStep k
      · simpa [put] using atStep j
  simp only [Z,card_product,card_cube,← pow_add] at bound
  exact discard_sparse ok hN bounds mass large bound

/-- A single common tuple of nonzero steps and many distinct start tuples.
Every word on all triangles tests **every** left/right assigned pair. `P`
may be the product of any finite menu of proper exceptional polynomials. -/
structure Family {r q : ℕ} (B : Finset ℝ) (E : Finset (ℝ × ℝ))
    (u v : Fin q → Fin (r+r) → ℝ) (P : MvPolynomial (Fin (q+(r+r))) ℝ) (M : ℕ) where
  steps : Fin q → ℝ
  step_mem : ∀ i, steps i ∈ B-B
  nonzero : ∀ i, steps i ≠ 0
  starts : Finset (Fin (r+r) → ℝ)
  start_mem : starts ⊆ cube B (r+r)
  count : B.card^(r+r) ≤ M*starts.card
  generic : ∀ s ∈ starts, eval (Fin.append steps s) P ≠ 0
  assigned : ∀ s ∈ starts, ∀ (w : Fin q → Fin 3) (i j : Fin r),
    let x := s+Displacement u v steps w
    (x (i.castAdd r),x (Fin.natAdd r j)) ∈ E

instance {r q M : ℕ} {B E u v P} :
    Finite (Family (r := r) (q := q) B E u v P M) := by
  let code (F : Family (r := r) (q := q) B E u v P M) :
      ↥(cube (B-B) q) × ↥((cube B (r+r)).powerset) :=
    (⟨F.steps,mem_cube.mpr F.step_mem⟩,⟨F.starts,mem_powerset.mpr F.start_mem⟩)
  refine Finite.of_injective code ?_
  intro F G h
  have hs : F.steps = G.steps := congrArg (fun z => z.1.val) h
  have ht : F.starts = G.starts := congrArg (fun z => z.2.val) h
  cases F; cases G; cases hs; cases ht; rfl

/-- Uniform density of generic occurrences. Order of choices: density and
displacements, then a positive reciprocal output density `M`, then a
polynomial and a sufficiently large side, and only then the assigned table. -/
theorem fixed_steps {t : ℝ} (alg : IsIntegral ℚ t) {r q : ℕ} (u v : Fin q → Fin (r+r) → ℝ)
    (hu : ∀ i j, u i j ∈ Coeff t) (hv : ∀ i j, v i j ∈ Coeff t) {K : ℕ} (hK : 0 < K)
    (D : ℕ) (i j : Fin q) (ne : i ≠ j) :
    ∃ M : ℕ, 0 < M ∧ ∀ P : MvPolynomial (Fin (q+(r+r))) ℝ, P ≠ 0 → ∃ L₀ : ℕ, 0 < L₀ ∧
    ∀ L ≥ L₀, let B := powerBox t (minpoly ℚ t).natDegree L
    ∀ E ⊆ B ×ˢ B, B.card^2 ≤ K*E.card →
    ∀ ban : (Fin (r+r) → ℝ) → ℝ → Finset ℝ, (∀ s t, (ban s t).card ≤ D) →
      ∃ F : Family B E u v P M, ∀ s ∈ F.starts, F.steps j ∉ ban s (F.steps i) := by
  let m := r+r
  obtain ⟨C,hC,geometry⟩ := walk_geometry alg u v hu hv
  obtain ⟨Q,hQ,all⟩ := walk_mass m q C hC (completeCost K r) (by unfold completeCost; positivity)
  let M := 2*(2*Q)*C^q
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro P hp
  let R : MvPolynomial (Fin (q+m)) ℝ := P*∏ i : Fin q, MvPolynomial.X (i.castAdd m)
  have hR : R ≠ 0 := mul_ne_zero hp (prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _)
  let L₀ := max (2*Q*R.totalDegree*(C+1)^(q+m)) (2*(2*Q)*D*(C+1)^(q+m))+1
  refine ⟨L₀,Nat.succ_pos _,?_⟩
  intro L hL B E sub mass ban small
  have posL : 0 < L := (Nat.succ_pos _).trans_le hL
  have posB : 0 < B.card := by dsimp [B]; rw [powerBox_card]; positivity
  have Lb : L ≤ B.card := by dsimp [B]; rw [powerBox_card]; exact Nat.le_self_pow (minpoly.natDegree_pos alg).ne' _
  let A := (cube B m).filter fun s => ∀ i j : Fin r, (s (i.castAdd r),s (Fin.natAdd r j)) ∈ E
  have aDense := complete_starts B r E posB sub mass
  let H := B-B
  let W := walks A H u v
  have geo := geometry L posL
  have wmass : B.card^(q+m) ≤ Q*W.card := by rw [pow_add]; exact all B A u v geo posB (filter_subset ..) aDense
  let T := H ∪ B
  have ts : T.card ≤ (C+1)*B.card := (card_union_le ..).trans (by rw [add_one_mul]; exact Nat.add_le_add_right geo.minus _)
  let join := @Fin.appendEquiv ℝ q m
  have into (w) (hw : w ∈ W) : join w ∈ cube T (q+m) := by
    obtain ⟨hh,hs,_⟩ := mem_walks.mp hw
    apply mem_cube.mpr; apply Fin.addCases
    · intro i; change Fin.append w.1 w.2 (i.castAdd m) ∈ T; rw [Fin.append_left]; exact mem_union_left _ (mem_cube.mp hh i)
    · intro i; change Fin.append w.1 w.2 (Fin.natAdd q i) ∈ T; rw [Fin.append_right]; exact mem_union_right _ (mem_cube.mp (mem_filter.mp hs).1 i)
  let Generic := W.filter fun w => eval (join w) R ≠ 0
  have generic : B.card^(q+m) ≤ (2*Q)*Generic.card := discard_zeros posB T W join join.injective
    ⟨card_le_card subset_union_right,ts⟩ into wmass hR ((le_max_left ..).trans ((Nat.le_succ _).trans (hL.trans Lb)))
  have inside (w) (hw : w ∈ Generic) : w ∈ cube T q ×ˢ cube T m := by
    have h := mem_cube.mp (into w (mem_filter.mp hw).1)
    apply mk_mem_product
    · apply mem_cube.mpr; intro a
      change ∀ k, Fin.append w.1 w.2 k ∈ T at h
      simpa only [Fin.append_left] using h (a.castAdd m)
    · apply mem_cube.mpr; intro a
      change ∀ k, Fin.append w.1 w.2 k ∈ T at h
      simpa only [Fin.append_right] using h (Fin.natAdd q a)
  let Good := Generic.filter fun w => w.1 j ∉ ban w.2 (w.1 i)
  have good : B.card^(q+m) ≤ (2*(2*Q))*Good.card :=
    discard_values posB T Generic ⟨card_le_card subset_union_right,ts⟩ inside generic i j ne ban small
      ((le_max_right ..).trans ((Nat.le_succ _).trans (hL.trans Lb)))
  have walk (w) (hw : w ∈ Good) : w ∈ W := (mem_filter.mp (mem_filter.mp hw).1).1
  have gp : Good.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.pow_pos posB).trans_le good))
  have steps_mem (w) (hw : w ∈ Good) := (mem_walks.mp (walk w hw)).1
  obtain ⟨w,hw⟩ := gp
  obtain ⟨h,hh,fib⟩ := heavy_fiber Good (cube H q) ⟨_,steps_mem w hw⟩ Prod.fst steps_mem
  let S := A.filter fun s => (h,s) ∈ Good
  have le : (Good.filter (Prod.fst · = h)).card ≤ S.card := by
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨h',s⟩ hs; obtain ⟨hm,rfl⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨(mem_walks.mp (walk _ hm)).2.1,hm⟩
    · intro a ha b hb e; exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e
  have cnt : B.card^m ≤ M*S.card := by
    apply Nat.le_of_mul_le_mul_left (c := B.card^q) _ (Nat.pow_pos posB)
    calc _ = B.card^(q+m) := (pow_add ..).symm
         _ ≤ (2*(2*Q))*((cube H q).card*S.card) := good.trans (Nat.mul_le_mul_left _ (fib.trans (Nat.mul_le_mul_left _ le)))
         _ ≤ (2*(2*Q))*((C*B.card)^q*S.card) := by rw [card_cube]; gcongr; exact geo.minus
         _ = _ := by rw [mul_pow]; dsimp [M]; ring
  have reg s (hs : s ∈ S) : eval (Fin.append h s) P ≠ 0 ∧ ∀ i, h i ≠ 0 := by
    have e := (mem_filter.mp (mem_filter.mp (mem_filter.mp hs).2).1).2
    change eval (Fin.append h s) (P * ∏ i : Fin q, X (i.castAdd m)) ≠ 0 at e
    simpa only [map_mul,map_prod,eval_X,Fin.append_left,mul_ne_zero_iff,prod_ne_zero_iff,mem_univ,true_implies] using e
  obtain ⟨s,hs⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.pow_pos posB).trans_le cnt))
  refine ⟨⟨h,mem_cube.mp hh,(reg s hs).2,S,(filter_subset ..).trans (filter_subset ..),cnt,
    fun s hs => (reg s hs).1,?_⟩,fun _ hs => (mem_filter.mp (mem_filter.mp hs).2).2⟩
  intro z hz w i j
  have hw := (mem_walks.mp (walk _ (mem_filter.mp hz).2)).2.2 w
  exact (mem_filter.mp hw).2 i j

/-! ## Six-factor physical handoff -/
open Matrix

/-- Pinning six steps still leaves quadratically many **distinct** designated
input pairs (not merely many copies of the same two inputs). -/
theorem Family.designated_pairs {r q M : ℕ} {B : Finset ℝ} (pos : 0 < B.card) {E u v P}
    (F : Family (r := r+1) (q := q) B E u v P M) (i j : Fin (r+1)) :
    let pair (s : Fin ((r+1)+(r+1)) → ℝ) := (s (i.castAdd (r+1)),s (Fin.natAdd (r+1) j))
    B.card^2 ≤ M*(F.starts.image pair).card := by
  intro pair
  let left (s : Fin ((r+1)+(r+1)) → ℝ) (a : Fin (r+1)) := s (a.castAdd (r+1))
  let right (s : Fin ((r+1)+(r+1)) → ℝ) (a : Fin (r+1)) := s (Fin.natAdd (r+1) a)
  have cap : F.starts.card ≤ ((F.starts.image pair) ×ˢ cube B r ×ˢ cube B r).card := by
    apply card_le_card_of_injOn (fun s => (pair s,i.removeNth (left s),j.removeNth (right s)))
    · intro s hs; have hb := mem_cube.mp (F.start_mem hs)
      exact mk_mem_product (mem_image_of_mem _ hs) (mk_mem_product (mem_cube.mpr fun _ => hb _) (mem_cube.mpr fun _ => hb _))
    · intro s _ t _ eqn
      obtain ⟨ep,el,er⟩ := (Prod.mk.inj eqn).imp_right Prod.mk.inj
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj ep
      funext k; apply Fin.addCases (motive := fun k => s k = t k) _ _ k
      · exact (Fin.forall_iff_succAbove i).mpr ⟨e₁,congrFun el⟩
      · exact (Fin.forall_iff_succAbove j).mpr ⟨e₂,congrFun er⟩
  simp only [card_product,card_cube] at cap
  apply Nat.le_of_mul_le_mul_right (c := B.card^r*B.card^r) _ (Nat.mul_pos (Nat.pow_pos pos) (Nat.pow_pos pos))
  calc _ = B.card^(r+1+(r+1)) := by ring
       _ ≤ M*((F.starts.image pair).card*(B.card^r*B.card^r)) := F.count.trans (Nat.mul_le_mul_left _ cap)
       _ = _ := by ring

/-! ## Conditional last counting step on private readouts -/
section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- At most ambientCap read vectors on an affine line of nonzero direction. -/
def LineCap (A : Finset V) : Prop := ∀ x g : V, g ≠ 0 → (A.filter (fun a => ∃ i : ℝ, a=x+i • g)).card ≤ ambientCap

/-- The one-law bound needs a cap only on the first of the three vector lists. -/
theorem capped_sums (k : ℕ) (hk : 0 < k) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ A B C : Finset V,
    A.card ≤ n → B.card ≤ n → C.card ≤ n → LineCap A →
    k*((A ×ˢ B).filter (fun p => p.1+p.2 ∈ C)).card < n*n := by
  let K := 16384*k^6
  let L := ambientCap*K^5+1
  refine ⟨4*k*colors K 1 L+1,?_⟩
  intro n hn A B C aN bN cN cap
  by_contra! dense
  obtain ⟨U,sub,size,diff⟩ := Erdos101Research.dense_graph_bsg_explicit k hk A B C n ((Nat.succ_pos _).trans_le hn) aN bN cN dense
  have many : colors K 1 L < U.card := by by_contra! h; have := size.trans (Nat.mul_le_mul_left _ h); omega
  have hU := card_pos.mp (Nat.zero_le _ |>.trans_lt many)
  obtain ⟨g,hg,steps⟩ := scalar_collision (t := 1) one_ne_zero hU diff (by simpa using diff) 1 L many
  obtain ⟨S,sc,maps⟩ := start_list (X := U) (fun _ hi => hi) hU diff steps
  let Y : Finset (V × Fin L) := U ×ˢ univ
  let f (p : V × Fin L) := p.1+(p.2.val : ℝ) • g
  have into (p) (hp : p ∈ Y) : f p ∈ S := by
    apply (maps p.1 (mem_product.mp hp).1 _ ?_).2
    exact mem_image.mpr ⟨fun _ => p.2,mem_univ _,by simp [digit]⟩
  have bound : Y.card ≤ ambientCap*S.card := by
    apply card_le_mul_card_image_of_maps_to into
    intro y _; refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) (cap y g hg)
    · intro p hp; obtain ⟨hp,eqn⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub (mem_product.mp hp).1, -(p.2.val : ℝ),by rw [←eqn,neg_smul]; dsimp [f]; abel⟩
    · rintro ⟨a,i⟩ hi ⟨a',j⟩ hj ea
      obtain rfl : a = a' := ea
      have eqn := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have ij := smul_left_injective ℝ hg (add_left_cancel eqn)
      exact Prod.ext rfl (Fin.ext (Nat.cast_injective ij))
  have contra : U.card*L ≤ U.card*(ambientCap*K^5) := calc
    _ = Y.card := by simp [Y]
    _ ≤ _ := bound
    _ ≤ ambientCap*(K^5*U.card) := Nat.mul_le_mul_left _ sc
    _ = _ := by ring
  exact (Nat.not_succ_le_self _) (Nat.le_of_mul_le_mul_left contra hU.card_pos)

/-- Once private packet readouts give actual sums on the designated pairs,
their cap contradicts sampling. Injectivity and the cap are required only
on used inputs, and no growth assumption is imposed on their vector values.
`C` bounds the scalar output levels in the already sampled coefficient box. -/
theorem private_sum_obstruction (M C : ℕ) (hM : 0 < M) (hC : 0 < C) : ∃ N₀ : ℕ,
    ∀ (B : Finset ℝ) (E : Finset (ℝ × ℝ)), N₀ ≤ B.card → E ⊆ B ×ˢ B → B.card^2 ≤ M*E.card →
    (B+B).card ≤ C*B.card → ∀ (a b c : ℝ → V),
    (E.image Prod.fst : Set ℝ).InjOn a → (E.image Prod.snd : Set ℝ).InjOn b →
    LineCap ((E.image Prod.fst).image a) → (∀ w ∈ E, a w.1+b w.2=c (w.1+w.2)) → False := by
  let k := C^2*M
  obtain ⟨n₀,th⟩ := capped_sums (V := V) k (by dsimp [k]; positivity)
  refine ⟨n₀,?_⟩
  intro B E large sub mass plus a b c ia ib cap law
  let A₁ := (E.image Prod.fst).image a
  let B₁ := (E.image Prod.snd).image b
  let C₁ := (B+B).image c
  have pn : B.card ≤ C*B.card := Nat.le_mul_of_pos_left _ hC
  have small := th (C*B.card) (large.trans pn) A₁ B₁ C₁
    (card_image_le.trans ((card_le_card (image_subset_iff.mpr (fun _ h => (mem_product.mp (sub h)).1))).trans pn))
    (card_image_le.trans ((card_le_card (image_subset_iff.mpr (fun _ h => (mem_product.mp (sub h)).2))).trans pn))
    (card_image_le.trans plus) cap
  have keep : E.card ≤ ((A₁ ×ˢ B₁).filter fun w => w.1+w.2 ∈ C₁).card := by
    apply card_le_card_of_injOn (Prod.map a b)
    · intro w hw; obtain ⟨hl,hr⟩ := mem_product.mp (sub hw)
      exact mem_filter.mpr ⟨mk_mem_product (mem_image_of_mem a (mem_image_of_mem Prod.fst hw))
        (mem_image_of_mem b (mem_image_of_mem Prod.snd hw)),(law w hw).symm ▸ mem_image_of_mem c (add_mem_add hl hr)⟩
    · intro p hp q hq e; exact Prod.ext (ia (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) (congrArg Prod.fst e))
        (ib (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) (congrArg Prod.snd e))
  apply small.not_ge
  calc _ = C^2*B.card^2 := by ring
       _ ≤ C^2*(M*E.card) := Nat.mul_le_mul_left _ mass
       _ = k*E.card := by dsimp [k]; ring
       _ ≤ _ := Nat.mul_le_mul_left _ keep

/-- No further small-sumset assumption even on the coefficient indices:
`Q(t)` gives the sum-level bound. Apply after `terminal_six` has chosen `M`
and take the maximum of its side threshold and this one. The remaining
premise is geometric: private, injective and jointly additive capped
readouts on the designated pairs of this *one* family. -/
theorem no_private_readouts {t : ℝ} (alg : IsIntegral ℚ t) {M : ℕ} (hM : 0 < M) :
    ∃ L₁ : ℕ, 0 < L₁ ∧ ∀ L ≥ L₁, let B := powerBox t (minpoly ℚ t).natDegree L
    ∀ {r q : ℕ} {E u v P} (F : Family (r := r+1) (q := q) B E u v P M) (i j : Fin (r+1)),
    let pairs := F.starts.image fun s => (s (i.castAdd (r+1)),s (Fin.natAdd (r+1) j))
    ∀ (a b c : ℝ → V), (pairs.image Prod.fst : Set ℝ).InjOn a → (pairs.image Prod.snd : Set ℝ).InjOn b →
      LineCap ((pairs.image Prod.fst).image a) → (∀ w ∈ pairs, a w.1+b w.2=c (w.1+w.2)) → False := by
  let u : Fin 0 → Fin 0 → ℝ := Fin.elim0
  obtain ⟨C,hC,lists⟩ := walk_geometry alg u u (fun i => i.elim0) (fun i => i.elim0)
  obtain ⟨N₀,finish⟩ := private_sum_obstruction (V := V) M C hM hC
  refine ⟨N₀+1,Nat.succ_pos _,?_⟩
  intro L hL B r q E u' v P F i j pairs
  have hB : L ≤ B.card := by rw [powerBox_card]; exact Nat.le_self_pow (minpoly.natDegree_pos alg).ne' _
  apply finish B pairs ((Nat.le_succ N₀).trans (hL.trans hB)) _ (F.designated_pairs ((Nat.succ_pos _).trans_le (hL.trans hB)) i j)
    (lists L ((Nat.succ_pos _).trans_le hL)).plus
  intro p hp; obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
  exact mk_mem_product (mem_cube.mp (F.start_mem hs) _) (mem_cube.mp (F.start_mem hs) _)
end

/-! ## The transcendental exit, without a field-degree assumption -/
open Polynomial Submodule Module
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem powers_independent {t : ℝ} (tr : Transcendental ℚ t) {g : V} (hg : g ≠ 0) (d : ℕ) :
    LinearIndependent ℤ (fun i : Fin d => (t^i.val) • g) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  have hs : (∑ j, (f j : ℝ)*t^j.val) • g = 0 := by
    simpa only [sum_smul,mul_smul,Int.cast_smul_eq_zsmul] using hf
  have zero := (smul_eq_zero.mp hs).resolve_right hg
  let P : ℚ[X] := ∑ j, monomial j.val (f j : ℚ)
  have hp : aeval t P = 0 := by simpa [P,Polynomial.aeval_monomial] using zero
  have ep : P = 0 := transcendental_iff_injective.mp tr (hp.trans (map_zero _).symm)
  have c := congrArg (fun p : ℚ[X] => p.coeff i.val) ep
  simpa [P,finsetSum_coeff,Polynomial.coeff_monomial,Fin.val_inj] using c

/-- No true-pencil or cap hypotheses are needed for this branch. The crop
threshold is uniform even in the transcendental scalar. -/
theorem transcendental_bound {t : ℝ} (tr : Transcendental ℚ t) {k n : ℕ} (hk : 0 < k)
    (T : Table V t k n) :
    let M := restrictionCost k
    n < cropSize k ((M^2)^3+1) 2 := by
  let M := restrictionCost k
  let K := M^2
  let d := K^3+1
  change n < cropSize k d 2
  by_contra! large
  have hn : 0 < n := (Nat.succ_pos _).trans_le large
  obtain ⟨U,X,c,e,uA,_,_,xs,ud,both,_⟩ := restrict_table T hk hn
  have ht : t ≠ 0 := by rintro rfl; exact tr isAlgebraic_zero
  obtain ⟨hX,diff,_,g,hg,all⟩ := reflected_collision (d := d) (L := 2) ht ((card_le_card uA).trans T.sizeA) xs ud both large
  let L := span ℤ (X : Set V)
  have inc (z) (hz : z ∈ X-X) : z ∈ L := by
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz; exact L.sub_mem (subset_span ha) (subset_span hb)
  have inside (i : Fin d) : (t^i.val) • g ∈ L := by
    have h : (t^i.val) • g ∈ (X-X)-(X-X) := by simpa using all i (1 : Fin 2)
    obtain ⟨a,ha,b,hb,e⟩ := mem_sub.mp h; exact e ▸ L.sub_mem (inc _ ha) (inc _ hb)
  let P (i : Fin d) : L := ⟨_,inside i⟩
  have li : LinearIndependent ℤ P := LinearIndependent.of_comp L.subtype (powers_independent tr hg d)
  let : Module.Finite ℤ L := Module.Finite.span_of_finite _ X.finite_toSet
  let : IsAddTorsionFree V := IsAddTorsionFree.of_isTorsionFree ℝ V
  have lo : d ≤ finrank ℤ L := by simpa only [Fintype.card_fin] using li.fintype_card_le_finrank
  exact (Nat.not_succ_le_self _) (lo.trans (lattice_rank_bound hX diff))
end E101.Terminal.Sampler
