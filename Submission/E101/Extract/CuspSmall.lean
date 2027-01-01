/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Geometry.Crop
public import Submission.E101.Extract.CuspInfo

@[expose] public noncomputable section

/-!
# Small-arity two-bank boards

Physical names in each bank are indexed by `Fin N` (unused names are welcome).
Both roles in a bank use this same alphabet: the same wire can be low-slope on
one row and high-slope on another. The two banks need not share wires or use
related enumerations. Coordinates can live in any linearly ordered field;
probabilities and information in `CuspInfo` always live in ℝ.
-/

namespace E101.CuspSmall
open E101.CuspInfo Finset Real
open scoped Classical

abbrev Names (ρ : Type*) (N : ℕ) := Bool → ρ → Fin N

structure Bank (ρ K : Type*) (N : ℕ) where
  name : Names ρ N
  offset : Fin N → K
  slope : Fin N → K

section
variable {ρ K : Type*} {N : ℕ} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Bank.eval (B : Bank ρ K N) (l : Fin N) (t : K) := B.offset l + B.slope l * t

structure Bank.Fits (B : Bank ρ K N) (s : Finset ρ) (t z : ρ → K) (w : K) : Prop where
  nonneg : 0 ≤ w
  bound : ∀ l, |B.slope l| ≤ w
  incident : ∀ r ∈ s, ∀ i, z r = B.eval (B.name i r) (t r)
  sorted : ∀ r ∈ s, B.slope (B.name false r) < B.slope (B.name true r)

omit [IsStrictOrderedRing K] in
lemma Bank.Fits.mono {B : Bank ρ K N} {s s' : Finset ρ} {t z : ρ → K} {w : K}
    (h : B.Fits s t z w) (hs : s' ⊆ s) : B.Fits s' t z w :=
  ⟨h.nonneg, h.bound, fun r hr => h.incident r (hs hr), fun r hr => h.sorted r (hs hr)⟩

/-- The actual geometric input. Distinct rows have distinct points. Pair
injectivity concerns labels on *rows*, not arbitrary candidate pairs. -/
structure Board (ρ K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (N : ℕ) where
  rows : Finset ρ
  x : ρ → K
  y : ρ → K
  H : Bank ρ K N
  V : Bank ρ K N
  u : K
  v : K
  horizontal : H.Fits rows x y u
  vertical : V.Fits rows y x v
  points : Set.InjOn (joint x y) rows
  injH : Set.InjOn (joint (H.name false) (H.name true)) rows
  injV : Set.InjOn (joint (V.name false) (V.name true)) rows
  cross : ∀ i j, Set.InjOn (joint (H.name i) (V.name j)) rows

/-- Local interface between geometry and the tree. `height` is measured on the
*receiving* bank. Both sending names give the same bit using a single partition
of physical labels, including labels unused on these rows. -/
structure Ordered (K : Type*) [LT K] (s : Finset ρ) (recv send : Names ρ N)
    (T : ρ → Bool) : Prop where
  nonempty : ∀ b, (fiber s T b).Nonempty
  partition : ∃ bit : Fin N → Bool, ∀ i r, r ∈ s → T r = bit (send i r)
  order : ∃ height : Fin N → K,
    (∀ r ∈ fiber s T false, height (recv false r) < height (recv true r)) ∧
    (∀ r ∈ fiber s T true, height (recv true r) < height (recv false r))

/-! ## Counting signed rank displacements of fresh receiver pairs -/
section
variable {ρ K : Type*} {N : ℕ}

private lemma distinct_gaps (s : Finset ℕ) (hp : ∀ i ∈ s, 0 < i) :
    s.card^2 ≤ 2*∑ i ∈ s, i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha := hp a (mem_insert_self a s)
    have hs (i) (hi : i ∈ s) := hp i (mem_insert_of_mem hi)
    have hz : 0 ∉ s := fun h => (hs 0 h).false
    have hh : a ∉ s := fun h => (hlt a h).false
    have hc : (insert 0 s).card ≤ (range a).card := by
      apply card_le_card; intro x hx; rw [mem_range]; rcases mem_insert.mp hx with rfl | hx
      · exact ha
      · exact hlt x hx
    rw [card_insert_of_notMem hz, card_range] at hc
    rw [card_insert_of_notMem hh, sum_insert hh]; nlinarith only [ih hs, hc]

private lemma positive_side {s : Finset ρ} (hne : s.Nonempty) {X Y : ρ → Fin N}
    (inj : Set.InjOn (joint X Y) s) {A : Finset (Fin N)}
    (hx : ∀ r ∈ s, X r ∈ A) (hy : ∀ r ∈ s, Y r ∈ A) {k : Fin N → ℕ}
    (hk : Set.InjOn k A) (hsign : ∀ r ∈ s, k (X r) < k (Y r)) :
    (s.card : ℝ) ≤ 2*(A.card : ℝ)^2 *
      rowMean s (fun r => (k (Y r) : ℝ)/A.card - (k (X r) : ℝ)/A.card) := by
  let g (r : ρ) := k (Y r) - k (X r)
  have one (a : Fin N) : (fiber s X a).card^2 ≤ 2*∑ r ∈ fiber s X a, g r := by
    have hi : Set.InjOn g (fiber s X a) := by
      intro r hr t ht he
      obtain ⟨hr,er⟩ := mem_fiber.mp hr
      obtain ⟨ht,et⟩ := mem_fiber.mp ht
      apply inj hr ht; apply Prod.ext (er.trans et.symm)
      apply hk (hy r hr) (hy t ht)
      have h₁ := hsign r hr; have h₂ := hsign t ht
      dsimp only [g] at he; simp only [er, et] at he h₁ h₂; omega
    have h := distinct_gaps ((fiber s X a).image g) (by
      intro n hn; obtain ⟨r,hr,rfl⟩ := mem_image.mp hn
      exact Nat.sub_pos_of_lt (hsign r (mem_fiber.mp hr).1))
    rwa [card_image_of_injOn hi, sum_image hi] at h
  have hc : ∑ a ∈ A, (fiber s X a).card = s.card := by simpa using sum_fibers s X A hx (fun _ => (1:ℕ))
  have hsq : s.card^2 ≤ 2*A.card*∑ r ∈ s, g r := calc
    _ = (∑ a ∈ A, (fiber s X a).card)^2 := by rw [hc]
    _ ≤ A.card*∑ a ∈ A, (fiber s X a).card^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ A.card*∑ a ∈ A, 2*∑ r ∈ fiber s X a, g r := Nat.mul_le_mul_left _ (sum_le_sum (fun a _ => one a))
    _ = _ := by rw [← mul_sum, sum_fibers s X A hx]; ring
  have hsq' : (s.card:ℝ)^2 ≤ 2*A.card*∑ r ∈ s, (g r : ℝ) := by exact_mod_cast hsq
  have hA : (0:ℝ) < A.card := by obtain ⟨r,hr⟩ := hne; exact Nat.cast_pos.mpr (card_pos.mpr ⟨X r,hx r hr⟩)
  have hs : (0:ℝ) < s.card := Nat.cast_pos.mpr hne.card_pos
  have eqn : (∑ r ∈ s, ((k (Y r):ℝ)/A.card - (k (X r):ℝ)/A.card)) =
      (∑ r ∈ s, (g r : ℝ)) / A.card := by
    rw [sum_div]; apply sum_congr rfl; intro r hr
    rw [← sub_div, Nat.cast_sub (hsign r hr).le]
  rw [rowMean, eqn]; field_simp; nlinarith only [hsq']

/-- Sort a candidate list by height, with a deterministic name tie-break. -/
private lemma ranks [LinearOrder K] (A : Finset (Fin N)) (z : Fin N → K) :
    ∃ k : Fin N → ℕ, Set.InjOn k A ∧ (∀ i, k i ≤ A.card) ∧
      ∀ i ∈ A, ∀ j, z i < z j → k i < k j := by
  let key (i : Fin N) : K ×ₗ Fin N := toLex (z i,i)
  let k (i : Fin N) := (A.filter (fun j => key j < key i)).card
  have strict {i j} (hi : i ∈ A) (h : key i < key j) : k i < k j := by
    apply card_lt_card; apply (ssubset_iff_of_subset ?_).mpr
    · exact ⟨i, mem_filter.mpr ⟨hi,h⟩, by simp⟩
    · intro a ha; obtain ⟨ha,hh⟩ := mem_filter.mp ha; exact mem_filter.mpr ⟨ha,hh.trans h⟩
  refine ⟨k, ?_, fun _ => card_le_card (filter_subset ..), fun i hi j h =>
    strict hi (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))⟩
  intro i hi j hj he
  rcases lt_trichotomy (key i) (key j) with hl | eqn | hr
  · exact False.elim ((strict hi hl).ne he)
  · exact congrArg (fun p : K ×ₗ Fin N => (ofLex p).2) eqn
  · exact False.elim ((strict hj hr).ne he.symm)

/-- Pure finite version of the rank drift. The score is fixed on the whole
node; neither row law has been conditioned on future successful cuts. -/
theorem Ordered.rank_gap [LinearOrder K] {s : Finset ρ} {W S : Names ρ N} {T : ρ → Bool}
    (h : Ordered K s W S T) {A : Finset (Fin N)} (covers : ∀ i r, r ∈ s → W i r ∈ A)
    (inj : Set.InjOn (joint (W false) (W true)) s) :
    ∃ z : Fin N → ℝ, (∀ i r, r ∈ s → z (W i r) ∈ Set.Icc 0 1) ∧
      (s.card : ℝ) ≤ 2*(A.card:ℝ)^2 * branchGap s T (fun r => z (W true r) - z (W false r)) := by
  obtain ⟨height,hl,hr⟩ := h.order
  obtain ⟨k,hk,hbound,hs⟩ := ranks A height
  let z (i : Fin N) := (k i : ℝ) / A.card
  have cov (b i) (r) (hr : r ∈ fiber s T b) := covers i r (mem_fiber.mp hr).1
  have hL := positive_side (h.nonempty false) (inj.mono (fiber_subset s T false))
    (cov false false) (cov false true) hk (fun r hm => hs _ (cov false false r hm) _ (hl r hm))
  have inj' : Set.InjOn (joint (W true) (W false)) s := fun _ hi _ hj he =>
    inj hi hj (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  have hR := positive_side (h.nonempty true) (inj'.mono (fiber_subset s T true))
    (cov true true) (cov true false) hk (fun r hm => hs _ (cov true true r hm) _ (hr r hm))
  refine ⟨z, ?_, ?_⟩
  · intro i r hm
    have ha : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ⟨_, covers i r hm⟩)
    exact ⟨div_nonneg (by positivity) ha.le, (div_le_one ha).mpr (Nat.cast_le.mpr (hbound _))⟩
  · have eqn : rowMean (fiber s T true) (fun r => z (W false r) - z (W true r)) =
        -rowMean (fiber s T true) (fun r => z (W true r) - z (W false r)) := by
      simp only [rowMean, sum_sub_distrib]; ring
    change _ ≤ _ * rowMean _ (fun r => z (W false r) - z (W true r)) at hR
    rw [eqn] at hR
    have hm : ((fiber s T false).card:ℝ) + (fiber s T true).card = s.card := by
      exact_mod_cast card_branches s T
    dsimp only [branchGap]; dsimp only [z] at *; linarith only [hL, hR, hm]

/-- Fresh-pair count followed by the checked Pinsker/minority lemma. -/
theorem Ordered.charge [LinearOrder K] {s : Finset ρ} {W S : Names ρ N} {T : ρ → Bool}
    (h : Ordered K s W S T) {A : Finset (Fin N)} (covers : ∀ i r, r ∈ s → W i r ∈ A)
    (inj : Set.InjOn (joint (W false) (W true)) s) {a : ℝ} (good : a^2*(A.card:ℝ)^2 ≤ s.card) :
    a^4 * min (law s T false) (law s T true) / 512 ≤ mutualInfo s (W false) T + mutualInfo s (W true) T := by
  obtain ⟨z,hz,hg⟩ := h.rank_gap covers inj
  apply minority_charge _ _ z z (hz false) (hz true) (h.nonempty false) (h.nonempty true)
  obtain ⟨r,hr⟩ := h.nonempty false
  have ha : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ⟨_, covers false r (mem_fiber.mp hr).1⟩)
  apply le_of_mul_le_mul_right (a := (A.card:ℝ)^2) _ (sq_pos_of_pos ha)
  nlinarith only [good, hg, mul_nonneg (sq_nonneg a) (sq_nonneg (A.card:ℝ))]
end

/-! ## Geometric ordered split at small arity -/
section
variable {ρ K : Type*} {N : ℕ} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private structure Window (s : Finset ρ) (x : ρ → K) where
  lo : K
  hi : K
  bounds : ∀ r ∈ s, x r ∈ Set.Icc lo hi
  left : ∃ r ∈ s, x r = lo
  right : ∃ r ∈ s, x r = hi

private def window {s : Finset ρ} (hs : s.Nonempty) (x : ρ → K) : Window s x :=
  let z := s.image x
  ⟨z.min' (hs.image x), z.max' (hs.image x), fun _ hr =>
    ⟨min'_le _ _ (mem_image_of_mem x hr), le_max' _ _ (mem_image_of_mem x hr)⟩,
    mem_image.mp (z.min'_mem _), mem_image.mp (z.max'_mem _)⟩

private theorem free_threshold (c : Fin N → K) {lo hi w : K} (hw : 0 ≤ w)
    (h : (N : K)*w < hi-lo) : ∃ θ, lo < θ ∧ θ < hi ∧ ∀ l, w/2 < |θ-c l| := by
  let e := (hi-lo-N*w)/(N+2)
  have hd : (0:K) < N+2 := by positivity
  have he : 0 < e := div_pos (by linarith) hd
  have heq : e*(N+2) = hi-lo-N*w := div_mul_cancel₀ _ hd.ne'
  let z (i : Fin (N+1)) := lo + e + (i.val : K)*(w+e)
  have hstep : 0 ≤ w+e := by linarith
  have sep {i j : Fin (N+1)} (hij : i < j) : w < z j - z i := by
    have hij' : (i.val : K) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
    dsimp only [z]; nlinarith only [he, mul_le_mul_of_nonneg_right hij' hstep]
  have ex : ∃ i, ∀ l, w/2 < |z i-c l| := by
    by_contra! hn
    choose f hf using hn
    obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have ha := abs_le.mp (hf i)
    have hb := abs_le.mp (hf j)
    rw [eq] at ha
    rcases lt_or_gt_of_ne hij with hij | hij
    · linarith [sep hij]
    · linarith [sep hij]
  obtain ⟨i,hi'⟩ := ex
  have hn : (i.val : K) ≤ N := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  refine ⟨z i, ?_, ?_, hi'⟩ <;> dsimp only [z]
  · linarith only [mul_nonneg (Nat.cast_nonneg (α := K) i.val) hstep, he]
  · nlinarith only [mul_le_mul_of_nonneg_right hn hstep, heq, he]

private theorem axis_cut {s : Finset ρ} {x y : ρ → K} (X : Window s x) (Y : Window s y)
    {A B : Bank ρ K N} {u v : K} (hA : A.Fits s x y u) (hB : B.Fits s y x v)
    (h : N * (v*(Y.hi-Y.lo)) < X.hi-X.lo) :
    ∃ θ : K, (∀ r ∈ s, x r ≠ θ) ∧ Ordered K s A.name B.name (fun r => decide (θ < x r)) := by
  let w := v*(Y.hi-Y.lo)
  let mid := (Y.hi+Y.lo)/2
  let c (l : Fin N) := B.eval l mid
  obtain ⟨r₀,hr₀,h₀⟩ := X.left
  obtain ⟨r₁,hr₁,h₁⟩ := X.right
  have hY := Y.bounds r₀ hr₀
  have hw : 0 ≤ w := mul_nonneg hB.nonneg (sub_nonneg.mpr (hY.1.trans hY.2))
  obtain ⟨θ,hlo,hhi,hθ⟩ := free_threshold c hw h
  have near (i) (r) (hr : r ∈ s) : |x r-c (B.name i r)| ≤ w/2 := by
    obtain ⟨hmin,hmax⟩ := Y.bounds r hr
    have hy : |y r - mid| ≤ (Y.hi-Y.lo)/2 := by dsimp only [mid]; rw [abs_le]; constructor <;> linarith
    rw [hB.incident r hr i]
    dsimp only [c, Bank.eval]
    rw [show B.offset _ + B.slope _ * y r - (B.offset _ + B.slope _ * mid) =
      B.slope (B.name i r) * (y r-mid) by ring, abs_mul]
    calc
      _ ≤ v*((Y.hi-Y.lo)/2) := mul_le_mul (hB.bound _) hy (abs_nonneg _) hB.nonneg
      _ = w/2 := by dsimp only [w]; ring
  have neθ (r) (hr : r ∈ s) : x r ≠ θ := by
    intro heq; have hn := near false r hr; rw [heq] at hn; exact (hθ _).not_ge hn
  refine ⟨θ, neθ, ?_, ?_, ?_⟩
  · intro b; cases b with
    | false => exact ⟨r₀, mem_fiber.mpr ⟨hr₀, by simp [h₀, hlo.not_gt]⟩⟩
    | true => exact ⟨r₁, mem_fiber.mpr ⟨hr₁, by simp [h₁, hhi]⟩⟩
  · refine ⟨fun l => decide (θ < c l), fun i r hr => ?_⟩
    have hn := abs_le.mp (near i r hr)
    have hd := hθ (B.name i r)
    by_cases hc : θ < c (B.name i r)
    · rw [abs_of_neg (sub_neg.mpr hc)] at hd
      simp [hc, show θ < x r by linarith]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hc))] at hd
      simp [hc, show ¬ θ < x r by linarith]
  · refine ⟨fun l => A.eval l θ, ?_, ?_⟩
    all_goals
      intro r hr
      obtain ⟨hs,ht⟩ := mem_fiber.mp hr
      have heq := (hA.incident r hs false).symm.trans (hA.incident r hs true)
      have hd := sub_pos.mpr (hA.sorted r hs)
      dsimp only [Bank.eval] at heq ⊢
    · have hside : ¬ θ < x r := of_decide_eq_false ht
      nlinarith only [heq, mul_pos hd (sub_pos.mpr ((le_of_not_gt hside).lt_of_ne (neθ r hs)))]
    · have hside : θ < x r := of_decide_eq_true ht
      nlinarith only [heq, mul_pos hd (sub_pos.mpr hside)]

/-- Every nonsingleton subtable admits a strictly separating coordinate cut;
its bit is a physical-label partition in the sending bank and all receiver
heights have the indicated strict order at the actual threshold. -/
theorem Board.ordered_split (D : Board ρ K N) (small : (N:K)^2 * D.u * D.v < 1)
    {s : Finset ρ} (hs : s ⊆ D.rows) (hm : 1 < s.card) :
    (∃ θ : K, (∀ r ∈ s, D.x r ≠ θ) ∧
      Ordered K s D.H.name D.V.name (fun r => decide (θ < D.x r))) ∨
    (∃ θ : K, (∀ r ∈ s, D.y r ≠ θ) ∧
      Ordered K s D.V.name D.H.name (fun r => decide (θ < D.y r))) := by
  have hn := card_pos.mp (Nat.zero_lt_of_lt hm)
  let X := window hn D.x
  let Y := window hn D.y
  by_cases hx : N * (D.v*(Y.hi-Y.lo)) < X.hi-X.lo
  · exact Or.inl (axis_cut X Y (D.horizontal.mono hs) (D.vertical.mono hs) hx)
  apply Or.inr; apply axis_cut Y X (D.vertical.mono hs) (D.horizontal.mono hs)
  by_contra! hy
  have hx' := le_of_not_gt hx
  obtain ⟨r,hr,t,ht,hne⟩ := one_lt_card.mp hm
  obtain ⟨xl,xh⟩ := X.bounds r hr
  obtain ⟨yl,yh⟩ := Y.bounds r hr
  have xpos : 0 < X.hi-X.lo := by
    by_contra! hz
    have ez : X.hi-X.lo = 0 := by linarith
    rw [ez] at hy; simp only [mul_zero] at hy
    obtain ⟨xl',xh'⟩ := X.bounds t ht
    obtain ⟨yl',yh'⟩ := Y.bounds t ht
    exact hne (D.points (hs hr) (hs ht) (Prod.ext (by dsimp [joint]; linarith) (by dsimp [joint]; linarith)))
  have h := mul_le_mul_of_nonneg_left hy (mul_nonneg (Nat.cast_nonneg N) D.vertical.nonneg)
  have h' := mul_lt_mul_of_pos_right small xpos
  nlinarith only [hx', h, h']
end

/-! ## Ordered trees and their candidate rectangles -/
section
variable {ρ K : Type*} {N : ℕ}

abbrev Roles (ρ : Type*) (N : ℕ) := Sender → Names ρ N

def other : Sender → Sender | .fst => .snd | .snd => .fst

/-- A certificate on the existing row-test tree (not a second tree on label pairs). -/
def Certified (K : Type*) [LT K] (F : Roles ρ N) : CuspInfo.Tree ρ → Finset ρ → Prop
  | .leaf, s => s.card ≤ 1
  | .cut d T lo hi, s => Ordered K s (F (other d)) (F d) T ∧
      Certified K F lo (fiber s T false) ∧ Certified K F hi (fiber s T true)

/-- Build the tree from a local oracle. Its two nonempty fibers are proper
subtables, so the recursion always reaches singleton rows. -/
theorem tree_of_splits [LT K] {F : Roles ρ N} {R : Finset ρ}
    (split : ∀ s ⊆ R, 1 < s.card → ∃ d T, Ordered K s (F (other d)) (F d) T) :
    ∃ t, Certified K F t R := by
  suffices aux : ∀ s ⊆ R, ∃ t, Certified K F t s from aux R Subset.rfl
  intro s; induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    by_cases hm : s.card ≤ 1
    · exact ⟨.leaf, hm⟩
    obtain ⟨d,T,h⟩ := split s hs (lt_of_not_ge hm)
    have sub (b) : fiber s T b ⊂ s := by
      apply (ssubset_iff_of_subset (fiber_subset ..)).mpr
      obtain ⟨r,hr⟩ := h.nonempty (!b)
      obtain ⟨hr,ht⟩ := mem_fiber.mp hr
      exact ⟨r,hr,by simp [ht]⟩
    obtain ⟨l,hl⟩ := ih _ (sub false) ((fiber_subset ..).trans hs)
    obtain ⟨r,hr⟩ := ih _ (sub true) ((fiber_subset ..).trans hs)
    exact ⟨.cut d T l r,h,hl,hr⟩

def Board.roles [Field K] [LinearOrder K] [IsStrictOrderedRing K] (D : Board ρ K N) : Roles ρ N
  | .fst => D.H.name
  | .snd => D.V.name

theorem Board.tree [Field K] [LinearOrder K] [IsStrictOrderedRing K] (D : Board ρ K N)
    (small : (N:K)^2*D.u*D.v < 1) : ∃ t, Certified K D.roles t D.rows := by
  apply tree_of_splits; intro s hs hm
  rcases D.ordered_split small hs hm with ⟨θ,_,h⟩ | ⟨θ,_,h⟩
  · exact ⟨.snd,_,h⟩
  · exact ⟨.fst,_,h⟩

theorem Certified.readable [LT K] {F : Roles ρ N} {t : CuspInfo.Tree ρ} {s : Finset ρ}
    (h : Certified K F t s) (i : Bool) : t.Readable s (F .fst i) (F .snd i) := by
  induction t generalizing s with
  | leaf => trivial
  | cut d T lo hi il ir =>
    obtain ⟨cut,hl,hr⟩ := h
    obtain ⟨bit,hb⟩ := cut.partition
    refine ⟨?_, il hl, ir hr⟩
    cases d <;> exact reads_of_function bit (hb i)

/-- Candidate rectangle with shared physical lists in each bank. -/
abbrev Frame (N : ℕ) := Sender → Finset (Fin N)

def Frame.Covers (C : Frame N) (s : Finset ρ) (F : Roles ρ N) : Prop := ∀ d i r, r ∈ s → F d i r ∈ C d

def Frame.area (C : Frame N) : ℝ := (C .fst).card * ((C .snd).card : ℝ)

def Frame.child (C : Frame N) (d : Sender) (bit : Fin N → Bool) (b : Bool) : Frame N :=
  fun j => if j = d then fiber (C d) bit b else C j

@[simp] lemma Frame.child_send (C : Frame N) (d : Sender) (bit : Fin N → Bool) (b : Bool) :
    C.child d bit b d = fiber (C d) bit b := by simp [Frame.child]

@[simp] lemma Frame.child_recv (C : Frame N) (d : Sender) (bit : Fin N → Bool) (b : Bool) :
    C.child d bit b (other d) = C (other d) := by cases d <;> simp [Frame.child, other]

lemma Frame.area_as (C : Frame N) (d : Sender) :
    C.area = ((C d).card:ℝ)*(C (other d)).card := by cases d <;> simp [Frame.area, other, mul_comm]

/-- Area conservation, including unused pairs. Applied recursively this is
exactly the disjoint-rectangle bound for a stopping antichain. -/
theorem Frame.area_children (C : Frame N) (d : Sender) (bit : Fin N → Bool) :
    (C.child d bit false).area + (C.child d bit true).area = C.area := by
  rw [(C.child d bit false).area_as d, (C.child d bit true).area_as d, C.area_as d]
  simp only [Frame.child_send, Frame.child_recv, ← add_mul, ← Nat.cast_add, card_branches]

lemma Frame.Covers.child {C : Frame N} {s : Finset ρ} {F : Roles ρ N} (h : C.Covers s F)
    {d : Sender} {T : ρ → Bool} {bit : Fin N → Bool} (hb : ∀ i r, r ∈ s → T r = bit (F d i r))
    (b : Bool) : (C.child d bit b).Covers (fiber s T b) F := by
  intro j i r hr; obtain ⟨hr,ht⟩ := mem_fiber.mp hr
  by_cases he : j = d
  · subst j; rw [Frame.child_send]; exact mem_fiber.mpr ⟨h d i r hr, (hb i r hr).symm.trans ht⟩
  · simpa [Frame.child, he] using h j i r hr

/-- Within-bank pair capacity at a node, not a disjointness assertion between nodes. -/
lemma Frame.Covers.capacity {C : Frame N} {s : Finset ρ} {F : Roles ρ N} (h : C.Covers s F)
    (d : Sender) (inj : Set.InjOn (joint (F d false) (F d true)) s) :
    (s.card:ℝ) ≤ ((C d).card:ℝ)^2 := by
  have hh := card_le_card_of_injOn _ (t := C d ×ˢ C d)
    (fun _ hr => mem_product.mpr ⟨h d false _ hr, h d true _ hr⟩) inj
  rw [card_product, ← sq] at hh; exact_mod_cast hh

def Frame.Good (C : Frame N) (a : ℝ) (s : Finset ρ) : Prop := a*C.area ≤ s.card

/-- At a good node either bank has enough rows per squared list size. -/
theorem Frame.good_square {C : Frame N} {s : Finset ρ} {F : Roles ρ N} (h : C.Covers s F)
    (hn : s.Nonempty) (inj : ∀ d, Set.InjOn (joint (F d false) (F d true)) s)
    {a : ℝ} (ha : 0 ≤ a) (good : C.Good a s) (d : Sender) : a^2*((C d).card:ℝ)^2 ≤ s.card := by
  obtain ⟨r,hr⟩ := hn
  have hp : (0:ℝ) < (C (other d)).card := Nat.cast_pos.mpr (card_pos.mpr ⟨_,h _ false r hr⟩)
  have hg : a*(C d).card*(C (other d)).card ≤ (s.card:ℝ) := by
    simpa only [Frame.Good, C.area_as d, mul_assoc] using good
  have hk := hg.trans (h.capacity _ (inj (other d)))
  rw [sq] at hk
  have hh := le_of_mul_le_mul_right hk hp
  nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg ha (Nat.cast_nonneg (C d).card)), hg]

/-- A good child cannot be arbitrarily small: **the receiver list was not pruned**. -/
theorem Frame.child_jump {C : Frame N} {s : Finset ρ} {F : Roles ρ N} (h : C.Covers s F)
    (inj : ∀ d, Set.InjOn (joint (F d false) (F d true)) s) {d : Sender} {T : ρ → Bool}
    {bit : Fin N → Bool} (hb : ∀ i r, r ∈ s → T r = bit (F d i r)) (b : Bool)
    (hn : (fiber s T b).Nonempty) {a : ℝ} (ha : 0 ≤ a) (good : (C.child d bit b).Good a (fiber s T b)) :
    a^2*s.card ≤ (fiber s T b).card := by
  have hh := Frame.good_square (h.child hb b) hn (fun j => (inj j).mono (fiber_subset ..)) ha good (other d)
  rw [Frame.child_recv] at hh
  exact (mul_le_mul_of_nonneg_left (h.capacity _ (inj (other d))) (sq_nonneg a)).trans hh
end

/-! ## Good paths on the candidate-pair tree -/
section
variable {ρ K : Type*} {N : ℕ}

/-- The diagonal pairs see the same bit; only the receiver's information is billed. -/
def nodeInfo (F : Roles ρ N) (s : Finset ρ) (d : Sender) (T : ρ → Bool) : ℝ :=
  cutInfo s (F .fst false) (F .snd false) d T + cutInfo s (F .fst true) (F .snd true) d T

lemma nodeInfo_recv (F : Roles ρ N) (s : Finset ρ) (d : Sender) (T : ρ → Bool) :
    nodeInfo F s d T = mutualInfo s (F (other d) false) T + mutualInfo s (F (other d) true) T := by
  cases d <;> rfl

def bill (F : Roles ρ N) (t : CuspInfo.Tree ρ) (s : Finset ρ) : ℝ :=
  t.sumInternal s (fun u d T => (u.card:ℝ)*nodeInfo F u d T)

lemma bill_cut (F : Roles ρ N) (s : Finset ρ) (d : Sender) (T : ρ → Bool) (lo hi : CuspInfo.Tree ρ) :
    bill F (.cut d T lo hi) s = s.card*nodeInfo F s d T +
      bill F lo (fiber s T false) + bill F hi (fiber s T true) := rfl

lemma bill_nonneg (F : Roles ρ N) (t : CuspInfo.Tree ρ) (s : Finset ρ) : 0 ≤ bill F t s := by
  induction t generalizing s with
  | leaf => exact le_rfl
  | cut d T lo hi il ir =>
    rw [bill_cut, nodeInfo_recv]; exact add_nonneg (add_nonneg (mul_nonneg (by positivity)
      (add_nonneg (mutualInfo_nonneg ..) (mutualInfo_nonneg ..))) (il _)) (ir _)

private lemma bill_scale (F : Roles ρ N) (t : CuspInfo.Tree ρ) (s : Finset ρ) {m : ℝ} (hm : m ≠ 0) :
    bill F t s = m*(t.sumInternal s (fun u d T => (u.card:ℝ)/m * cutInfo u (F .fst false) (F .snd false) d T) +
      t.sumInternal s (fun u d T => (u.card:ℝ)/m * cutInfo u (F .fst true) (F .snd true) d T)) := by
  induction t generalizing s with
  | leaf => simp [bill, CuspInfo.Tree.sumInternal]
  | cut d T lo hi il ir =>
    rw [bill_cut, il, ir]; simp only [CuspInfo.Tree.sumInternal, nodeInfo]; field_simp; ring

/-- The *same* certified tree spends at most the checked two-pair root budget. -/
theorem Certified.bill_budget [LT K] {F : Roles ρ N} {t : CuspInfo.Tree ρ} {s : Finset ρ}
    (cert : Certified K F t s) (hn : s.Nonempty)
    (diagonal : ∀ i, Set.InjOn (joint (F .fst i) (F .snd i)) s) :
    bill F t s ≤ s.card*(2*log (1/density s N)) := by
  have hx (d i) : (s.image (F d i)).card ≤ N := by simpa using card_le_univ (s.image (F d i))
  rw [bill_scale F t s (m := s.card) (Nat.cast_ne_zero.mpr hn.card_pos.ne')]
  exact mul_le_mul_of_nonneg_left (t.diagonal_budget hn _ _ _ _ (cert.readable false) (cert.readable true)
    (diagonal false) (diagonal true) (hx .fst false) (hx .snd false) (hx .fst true) (hx .snd true))
    (Nat.cast_nonneg _)

/-- Relative log cost of a rare good child; the common child costs at most the minority mass. -/
def logFactor (a : ℝ) := 1 + 2*log (1/a)

def pathRate (a : ℝ) := (512/a^4)*logFactor a

lemma logFactor_nonneg {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) : 0 ≤ logFactor a := by
  unfold logFactor; linarith only [log_nonneg ((one_le_div ha).mpr h1)]

lemma pathRate_nonneg {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) : 0 ≤ pathRate a :=
  mul_nonneg (by positivity) (logFactor_nonneg ha h1)

private lemma edge {a m k g : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hk : 0 < k) (hkm : k ≤ m)
    (hg : 0 ≤ g) (hgl : g ≤ k) (jump : 0 < g → a^2*m ≤ k) :
    g*(log m-log k) ≤ m-k ∧ g*(log m-log k) ≤ 2*log (1/a)*k := by
  have hm := hk.trans_le hkm
  have hpos := div_pos hm hk
  have he := mul_le_mul_of_nonneg_right hgl (sub_nonneg.mpr (log_le_log hk hkm))
  rw [← log_div hm.ne' hk.ne'] at he ⊢
  constructor
  · apply he.trans
    calc k*log (m/k) ≤ k*(m/k-1) := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hpos) hk.le
         _ = m-k := by field_simp
  · by_cases hp : 0 < g
    · have hratio : m/k ≤ (1/a)^2 := by
        rw [div_le_iff₀ hk, div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (sq_pos_of_pos ha)]
        linarith only [jump hp]
      have hh := log_le_log hpos hratio
      rw [log_pow, Nat.cast_ofNat] at hh
      exact he.trans ((mul_le_mul_of_nonneg_left hh hk.le).trans_eq (mul_comm ..))
    · rw [le_antisymm (le_of_not_gt hp) hg, zero_mul]
      exact mul_nonneg (mul_nonneg (by norm_num) (log_nonneg ((one_le_div ha).mpr h1))) hk.le

private lemma edges {a m l r p q : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (hl : 0 < l) (hr : 0 < r)
    (hm : l+r=m) (hp : 0 ≤ p) (hpl : p ≤ l) (hq : 0 ≤ q) (hqr : q ≤ r)
    (jl : 0 < p → a^2*m ≤ l) (jr : 0 < q → a^2*m ≤ r) :
    p*(log m-log l) + q*(log m-log r) ≤ logFactor a * min l r := by
  have el := edge ha h1 hl (by linarith : l ≤ m) hp hpl jl
  have er := edge ha h1 hr (by linarith : r ≤ m) hq hqr jr
  unfold logFactor; rcases le_total l r with hh | hh
  · rw [min_eq_left hh]; linarith only [el.2,er.1,hm]
  · rw [min_eq_right hh]; linarith only [er.2,el.1,hm]

/-- Payment in row units: the rarer child size, not its squared probability. -/
private lemma pay [LinearOrder K] {F : Roles ρ N} {s : Finset ρ} {d : Sender} {T : ρ → Bool}
    (cut : Ordered K s (F (other d)) (F d) T) {C : Frame N} (cov : C.Covers s F)
    (inj : ∀ j, Set.InjOn (joint (F j false) (F j true)) s) {a : ℝ}
    (ha : 0 < a) (h1 : a ≤ 1) (good : C.Good a s) :
    logFactor a * min ((fiber s T false).card:ℝ) (fiber s T true).card ≤
      pathRate a * (s.card * nodeInfo F s d T) := by
  have hn := (cut.nonempty false).mono (fiber_subset s T false)
  have hm : (0:ℝ) < s.card := Nat.cast_pos.mpr hn.card_pos
  have hc := cut.charge (cov (other d)) (inj _) (Frame.good_square cov hn inj ha.le good _)
  rw [← nodeInfo_recv] at hc
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hm.le) (pathRate_nonneg ha h1))
  apply le_of_eq
  rw [law, law, min_div_div_right hm.le]; unfold pathRate; field_simp

/-- `g` counts rows surviving to singleton leaves without a bad ancestor. -/
private structure Kept (a area m cost g : ℝ) : Prop where
  nonneg : 0 ≤ g
  le_rows : g ≤ m
  good : 0 < g → a*area ≤ m
  loss : m-g ≤ a*area
  work : g*log m ≤ pathRate a*cost

private lemma stop_bad {F : Roles ρ N} {s : Finset ρ} (t : CuspInfo.Tree ρ) {C : Frame N}
    {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (bad : ¬ C.Good a s) :
    Kept a C.area s.card (bill F t s) 0 := by
  refine ⟨le_rfl, Nat.cast_nonneg _, by simp, ?_, ?_⟩
  · simpa only [sub_zero] using (lt_of_not_ge bad).le
  · simpa only [zero_mul] using mul_nonneg (pathRate_nonneg ha h1) (bill_nonneg F t s)

/-- Unnormalized path ledger. Lost mass is bounded by `a` times the candidate
area of this subtree, not by a fresh copy of root area at every depth. -/
private theorem paths [LinearOrder K] {F : Roles ρ N} {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1)
    (t : CuspInfo.Tree ρ) (s : Finset ρ) (C : Frame N) (cert : Certified K F t s)
    (cov : C.Covers s F) (inj : ∀ j, Set.InjOn (joint (F j false) (F j true)) s) (hn : s.Nonempty) :
    ∃ g, Kept a C.area s.card (bill F t s) g := by
  induction t generalizing s C with
  | leaf =>
    by_cases good : C.Good a s
    · have he : s.card = 1 := le_antisymm cert hn.card_pos
      refine ⟨s.card, Nat.cast_nonneg _, le_rfl, fun _ => good, ?_, ?_⟩
      · rw [sub_self]; exact mul_nonneg ha.le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      · simp [he, bill, CuspInfo.Tree.sumInternal]
    · exact ⟨0,stop_bad _ ha h1 good⟩
  | cut d T lo hi il ir =>
    by_cases good : C.Good a s
    swap
    · exact ⟨0,stop_bad _ ha h1 good⟩
    obtain ⟨cut,cl,cr⟩ := cert
    obtain ⟨bit,hb⟩ := cut.partition
    have cinj (b j) := (inj j).mono (show ↑(fiber s T b) ⊆ (s : Set ρ) from fiber_subset ..)
    obtain ⟨p,lp⟩ := il _ _ cl (cov.child hb false) (cinj false) (cut.nonempty false)
    obtain ⟨q,rq⟩ := ir _ _ cr (cov.child hb true) (cinj true) (cut.nonempty true)
    have hm : ((fiber s T false).card:ℝ) + (fiber s T true).card = s.card := by exact_mod_cast card_branches s T
    have jump (b) := Frame.child_jump cov inj hb b (cut.nonempty b) ha.le
    have ee := edges ha h1 (Nat.cast_pos.mpr (cut.nonempty false).card_pos)
      (Nat.cast_pos.mpr (cut.nonempty true).card_pos) hm lp.nonneg lp.le_rows rq.nonneg rq.le_rows
      (fun h => jump false (lp.good h)) (fun h => jump true (rq.good h))
    have paid := ee.trans (pay cut cov inj ha h1 good)
    refine ⟨p+q, add_nonneg lp.nonneg rq.nonneg, by linarith only [hm,lp.le_rows,rq.le_rows],
      fun _ => good, ?_, ?_⟩
    · rw [← C.area_children d bit]; linarith only [lp.loss,rq.loss,hm]
    · rw [bill_cut]; linarith only [paid,lp.work,rq.work]

/-- Consequence of the two stopping estimates, exposed without any good-path
or entropy assumption. `R` need not itself have uniform marginal labels. -/
theorem Certified.path_bound [LinearOrder K] {F : Roles ρ N} {t : CuspInfo.Tree ρ} {R : Finset ρ}
    (cert : Certified K F t R) (hn : R.Nonempty)
    (inj : ∀ j, Set.InjOn (joint (F j false) (F j true)) R)
    (diag : ∀ i, Set.InjOn (joint (F .fst i) (F .snd i)) R)
    {a : ℝ} (ha : 0 < a) (h1 : a ≤ 1) (harea : a*(N:ℝ)^2 ≤ R.card/2) :
    log R.card ≤ 4*pathRate a*log (1/density R N) := by
  let C : Frame N := fun _ => univ
  have cov : C.Covers R F := fun _ _ _ _ => mem_univ _
  obtain ⟨g,hg⟩ := paths ha h1 t R C cert cov inj hn
  have eqn : C.area = (N:ℝ)^2 := by simp [Frame.area, C, sq]
  have hloss := hg.loss; rw [eqn] at hloss
  have hhalf : (R.card:ℝ)/2 ≤ g := by linarith only [hloss,harea]
  have hlog : 0 ≤ log (R.card:ℝ) := log_nonneg (by exact_mod_cast hn.card_pos)
  have paid := ((mul_le_mul_of_nonneg_right hhalf hlog).trans hg.work).trans
    (mul_le_mul_of_nonneg_left (cert.bill_budget hn diag) (pathRate_nonneg ha h1))
  apply le_of_mul_le_mul_right (a := (R.card:ℝ)) _ (Nat.cast_pos.mpr hn.card_pos)
  linarith only [paid]
end

/-! ## Finite cusp exclusion at small arity -/

/-- Explicit log bound as a function of a positive lower density, not of `N`. -/
def logBound (δ : ℝ) : ℝ := 4*pathRate (δ/8)*log (1/δ)

/-- A uniform natural-number cutoff for the number of actual vertices. -/
def rowBound (δ : ℝ) : ℕ := ⌊exp (logBound δ)⌋₊

variable {ρ K : Type*} {N : ℕ} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma rows_nonempty {s : Finset ρ} (hp : 0 < density s N) : s.Nonempty := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp [density] at hp
  · exact hn

/-- Quantitative (7) for actual geometric rows. No lower bound on either
branch probability is supplied by the caller. -/
theorem Board.log_card_le_of_density (D : Board ρ K N) (small : (N:K)^2*D.u*D.v < 1)
    {δ : ℝ} (hp : 0 < δ) (dense : δ ≤ density D.rows N) : log D.rows.card ≤ logBound δ := by
  have hn := rows_nonempty (hp.trans_le dense)
  obtain ⟨r,_⟩ := hn
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (D.H.name false r).isLt)
  have hcap : (D.rows.card:ℝ) ≤ (N:ℝ)^2 := by
    let C : Frame N := fun _ => univ
    have h : C.Covers D.rows D.roles := fun _ _ _ _ => mem_univ _
    simpa [C] using h.capacity .fst D.injH
  have hd := (le_div_iff₀ (sq_pos_of_pos hN)).mp dense
  have hd1 : δ ≤ 1 := by
    apply le_of_mul_le_mul_right (a := (N:ℝ)^2) _ (sq_pos_of_pos hN)
    simpa only [one_mul] using hd.trans hcap
  have ha : 0 < δ/8 := by positivity
  have h1 : δ/8 ≤ 1 := by linarith
  have harea : δ/8*(N:ℝ)^2 ≤ D.rows.card/2 := by linarith only [hd, Nat.cast_nonneg (α := ℝ) D.rows.card]
  obtain ⟨t,cert⟩ := D.tree small
  have inj (j : Sender) : Set.InjOn (joint (D.roles j false) (D.roles j true)) D.rows := by
    cases j with
    | fst => exact D.injH
    | snd => exact D.injV
  have hh := cert.path_bound (rows_nonempty (hp.trans_le dense)) inj (fun i => D.cross i i) ha h1 harea
  exact hh.trans (mul_le_mul_of_nonneg_left
    (log_le_log (one_div_pos.mpr (hp.trans_le dense)) (one_div_le_one_div_of_le hp dense))
    (mul_nonneg (by norm_num) (pathRate_nonneg ha h1)))

/-- **Small-arity finite cusp exclusion.** Uniform in the board, widths,
arity, and even coordinate field: only the positive lower density enters
the upper bound on the number of rows. -/
theorem Board.card_le_of_density (D : Board ρ K N) (small : (N:K)^2*D.u*D.v < 1)
    {δ : ℝ} (hp : 0 < δ) (dense : δ ≤ density D.rows N) : D.rows.card ≤ rowBound δ := by
  apply Nat.le_floor
  simpa only [exp_log (Nat.cast_pos.mpr (rows_nonempty (hp.trans_le dense)).card_pos)] using
    exp_le_exp_of_le (D.log_card_le_of_density small hp dense)
end

/-!
# From unrestricted arity to the small cusp bound

The counting chart `D` and the width chart `B` may differ. The link is on
*physical names*: at every selected row each bank reads its labels from the
four slots of `D`, via a fixed wire-to-label map for that bank. In particular,
if both charts use the same numbering of wires, the maps can be the identity.
We restrict both banks to the *same* cropped alphabet, retaining their actual
slopes, offsets and points in the width chart. No small-board oracle is used.
-/

variable {W R K : Type*} [Fintype W] {N : ℕ}

/-- The bank's two readings on a selected row are labels of named witnesses
on that row, not merely labels in a bank of the right population. -/
def Bank.UsesSlots (B : Bank R K N) (D : FourDiagram W R) (A : Finset R) (tag : W → Fin N) : Prop :=
  ∀ r ∈ A, ∀ i, ∃ j, tag (D.slot r j) = B.name i r

variable [Field K] [LinearOrder K]

private theorem restrict_bank {B : Bank R K N} {D : FourDiagram W R} {A s : Finset R}
    {b : Finset W} {t z : R → K} {w : K} {tag : W → Fin N}
    (fit : B.Fits A t z w) (uses : B.UsesSlots D A tag) (sub : s ⊆ A)
    (cover : ∀ r ∈ s, ∀ j, D.slot r j ∈ b) :
    ∃ (C : Bank s K b.card) (read : Fin b.card → Fin N),
      C.Fits univ (t ∘ Subtype.val) (z ∘ Subtype.val) w ∧ ∀ i (r : s), read (C.name i r) = B.name i r.val := by
  let e : b ≃ Fin b.card := Fintype.equivFinOfCardEq (Fintype.card_coe b)
  choose slot hslot using fun (i : Bool) (r : s) => uses r.val (sub r.property) i
  let name (i : Bool) (r : s) := e ⟨D.slot r.val (slot i r), cover r.val r.property _⟩
  let read (j : Fin b.card) := tag (e.symm j).val
  have hread (i : Bool) (r : s) : read (name i r) = B.name i r.val := by
    simpa only [read, name, Equiv.symm_apply_apply] using hslot i r
  let C : Bank s K b.card := ⟨name, B.offset ∘ read, B.slope ∘ read⟩
  refine ⟨C, read, ⟨fit.nonneg, fun j => fit.bound (read j), ?_, ?_⟩, hread⟩
  · intro r _ i
    change z r.val = B.offset (read (name i r)) + B.slope (read (name i r)) * t r.val
    rw [hread]; exact fit.incident r.val (sub r.property) i
  · intro r _
    change B.slope (read (name false r)) < B.slope (read (name true r))
    rw [hread, hread]; exact fit.sorted r.val (sub r.property)

variable [IsStrictOrderedRing K]

/-- A dense cusp board of arbitrary arity supported by the diagram cannot
have large `k` at fixed `δ` if the widths are small at scale `5*k`. There is
no smallness assumption at the original arity. -/
theorem Board.large_to_small (B : Board R K N) (D : FourDiagram W R) (tagH tagV : W → Fin N)
    (hH : B.H.UsesSlots D B.rows tagH) (hV : B.V.UsesSlots D B.rows tagV)
    {k : ℕ} (hk : ambientCap ≤ k) (hkn : k ≤ Fintype.card W) {δ : ℝ} (hδ : 0 < δ)
    (dense : δ ≤ density B.rows (Fintype.card W)) (small : (5 * (k : K))^2 * B.u * B.v < 1) :
    δ * (k : ℝ)^2 / 9 ≤ (rowBound (δ / 225) : ℝ) := by
  obtain ⟨b, s, sub, cover, size, mass, dens⟩ := D.exists_crop_at_density B.rows hk hkn hδ dense
  obtain ⟨H, fH, fitH, readH⟩ := restrict_bank B.horizontal hH sub cover
  obtain ⟨V, fV, fitV, readV⟩ := restrict_bank B.vertical hV sub cover
  -- Any equality of two new labels reads back to an equality of the old pair.
  have pair {X Y : s → Fin b.card} {x y : R → Fin N} {f g : Fin b.card → Fin N}
      (hx : ∀ r : s, f (X r) = x r.val) (hy : ∀ r : s, g (Y r) = y r.val)
      (inj : Set.InjOn (joint x y) B.rows) : Set.InjOn (joint X Y) (univ : Finset s) := by
    intro p _ q _ he
    apply Subtype.ext
    apply inj (sub p.property) (sub q.property)
    exact Prod.ext ((hx p).symm.trans ((congrArg f (congrArg Prod.fst he)).trans (hx q)))
      ((hy p).symm.trans ((congrArg g (congrArg Prod.snd he)).trans (hy q)))
  let C : Board s K b.card :=
    { rows := univ, x := B.x ∘ Subtype.val, y := B.y ∘ Subtype.val, H := H, V := V, u := B.u, v := B.v
      horizontal := fitH, vertical := fitV
      points := fun p _ q _ h => Subtype.ext (B.points (sub p.property) (sub q.property) h)
      injH := pair (readH false) (readH true) B.injH
      injV := pair (readV false) (readV true) B.injV
      cross := fun i j => pair (readH i) (readV j) (B.cross i j) }
  have sq : (b.card : K)^2 ≤ (5 * (k : K))^2 := by exact_mod_cast Nat.pow_le_pow_left size 2
  have small' : (b.card : K)^2 * C.u * C.v < 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sq B.horizontal.nonneg)
      B.vertical.nonneg).trans_lt small
  have dense' : δ / 225 ≤ density C.rows b.card := by
    simpa only [C, density, card_univ, Fintype.card_coe] using dens
  have bound := C.card_le_of_density small' (by positivity : 0 < δ / 225) dense'
  exact mass.trans (Nat.cast_le.mpr (by simpa only [C, card_univ, Fintype.card_coe] using bound))

end E101.CuspSmall
