/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Camera.Chart
public import Submission.E101.Model.Normalize

@[expose] public noncomputable section

/-! # Public ray readings used by the breadth argument

The chart need only transport rays a.e.; no law for a version of the matrix
on exceptional points is needed. Dead flags have no significance. The
ambient chart may be larger than the span after thinning. -/
namespace E101.Camera.Breadth
open Process Stationary MeasureTheory Submodule Module Function Filter Finset
open scoped Classical Topology

/-- Stationarity makes a root-null row test absent at every indexed cell,
even though its version need not translate on exceptional samples. -/
theorem never {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (inv : ∀ g : Cell, MeasurePreserving (g +ᵥ ·) μ μ) {P : Ω → Cell → Prop}
    (he : ∀ g : Cell, ∀ᵐ z ∂μ, ∀ p, P (g +ᵥ z) p ↔ P z (g+p)) (hn : ¬ 0 < μ.real {z | P z 0}) :
    ∀ᵐ z ∂μ, ∀ p, ¬ P z p := by
  have hz : μ {z | P z 0} = 0 := (measureReal_eq_zero_iff (by finiteness)).mp (le_antisymm (le_of_not_gt hn) measureReal_nonneg)
  have h0 : ∀ᵐ z ∂μ, ¬ P z 0 := by simpa only [ae_iff,not_not] using hz
  apply ae_all_iff.mpr; intro p
  filter_upwards [(inv p).quasiMeasurePreserving.tendsto_ae h0,he p] with z h0 hp
  exact fun h => h0 ((hp 0).2 (by simpa using h))

section
abbrev Flat (k : Subfield ℝ) (m : ℕ) := Submodule k (V k m)
variable {k : Subfield ℝ} {m : ℕ}

instance flatCountable [Countable k] : Countable (Flat k m) := by
  apply Surjective.countable (f := fun s : Finset (V k m) => span k (s : Set (V k m)))
  intro S
  obtain ⟨s,_,_,h,_⟩ := exists_finset_span_eq_linearIndepOn k (S : Set (V k m))
  exact ⟨s,h.trans (span_eq S)⟩

-- Only used for *selection*, never for compactness or weak convergence.
scoped instance flatMeas : MeasurableSpace (Flat k m) := ⊤
scoped instance : DiscreteMeasurableSpace (Flat k m) := ⟨fun _ => trivial⟩

abbrev pencil (q : Flag → V k m) (p : Cell) := span k (Set.range fun a : Role => q (p,a))

def rowSpan (q : Flag → V k m) (b : Keep.Bits) (J : Finset Role) : Flat k m :=
  span k {v | ∃ p, b p = true ∧ ∃ a ∈ J, q (p,a) = v}

theorem rowSpan_le {q : Flag → V k m} {b : Keep.Bits} {J : Finset Role} {S : Flat k m} :
    rowSpan q b J ≤ S ↔ ∀ p, b p = true → ∀ a ∈ J, q (p,a) ∈ S := by
  rw [rowSpan,span_le]; exact ⟨fun h p hp a ha => h ⟨p,hp,a,ha,rfl⟩,fun h _ ⟨p,hp,a,ha,e⟩ => e ▸ h p hp a ha⟩

theorem mem_rowSpan {q : Flag → V k m} {b : Keep.Bits} {J : Finset Role} {p : Cell} (hp : b p = true) {a : Role} (ha : a ∈ J) :
    q (p,a) ∈ rowSpan q b J := rowSpan_le.mp le_rfl p hp a ha

/-- A whole-patch incidence lift is one way to read pair uniqueness without
making any transversality assumption for unmarked pencils. -/
theorem eq_of_two {x : Code} (lift : PatchLiftable x) {p t : Cell} (hp : x.live p = true) (ht : x.live t = true)
    {a b c d : Role} (ab : a ≠ b) (hac : x.same (p,a) (t,c) = true) (hbd : x.same (p,b) (t,d) = true) : p = t := by
  let P : Finset Cell := {p,t}
  have hP (s) (hs : s ∈ P) : x.live s = true := by rcases Finset.mem_insert.mp hs with rfl | h; exact hp; exact (Finset.mem_singleton.mp h).symm ▸ ht
  let u : P := ⟨p,Finset.mem_insert_self ..⟩
  let v : P := ⟨t,by simp [P]⟩
  obtain ⟨L⟩ := lift P hP 1 zero_lt_one
  exact congrArg Subtype.val (L.D.eq_of_two ab ((L.same_iff u v a c).1 hac) ((L.same_iff u v b d).1 hbd))

variable {Ω : Type} [MeasurableSpace Ω] [Countable k]

theorem measurable_rowSpan {q : Ω → Flag → V k m} (mq : ∀ i, Measurable fun z => q z i)
    {b : Ω → Keep.Bits} (mb : Measurable b) (J : Finset Role) : Measurable fun z => rowSpan (q z) (b z) J := by
  have ml (S : Flat k m) : Measurable fun z => rowSpan (q z) (b z) J ≤ S := by
    simp only [rowSpan_le]; exact .forall fun p => (((measurable_pi_apply p).comp mb).eq_const true).imp
      (.forall fun a => measurable_const.imp ((measurable_of_countable (fun v : V k m => v ∈ S)).comp (mq (p,a))))
  apply measurable_to_countable'; intro S
  have e : {z | rowSpan (q z) (b z) J = S} = {z | ∀ T : Flat k m, rowSpan (q z) (b z) J ≤ T ↔ S ≤ T} := by
    ext z; exact ⟨fun h T => by rw [show rowSpan (q z) (b z) J = S from h],fun h => le_antisymm ((h S).2 le_rfl) ((h _).1 le_rfl)⟩
  change MeasurableSet {z | rowSpan (q z) (b z) J = S}
  rw [e]; exact (Measurable.forall fun T => (ml T).iff measurable_const).setOf

variable [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}

/-- Minimal incidence interface. `centers` is injectivity on *marked supporting
pencils*, not just injectivity of wire names. No independent role samples.
Neither the representatives nor any basis has to move strictly. -/
structure Model (k : Subfield ℝ) (m : ℕ) {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω]
    (μ : Measure Ω) (gap : ℝ) (X : Ω → Code) where
  drawing : IsDrawing μ gap X
  q : Ω → Flag → V k m
  read (i : Flag) : Measurable fun z => q z i
  move : Cell → Ω → V k m ≃ₗ[k] V k m
  transport (g : Cell) : ∀ᵐ z ∂μ, ∀ i : Flag, RayEq (q (g +ᵥ z) i) (move g z (q z (Code.moveFlag g i)))
  names : ∀ᵐ z ∂μ, ∀ i j : Flag, (X z).live i.1 = true → (X z).live j.1 = true →
    (RayEq (q z i) (q z j) ↔ (X z).same i j = true)
  pairs : ∀ᵐ z ∂μ, ∀ p, (X z).live p = true → ∀ a b : Role, a ≠ b →
    LinearIndependent k ![q z (p,a),q z (p,b)] ∧ pencil (q z) p = span k (Set.range ![q z (p,a),q z (p,b)])
  centers : ∀ᵐ z ∂μ, ∀ p t, (X z).live p = true → (X z).live t = true → pencil (q z) p = pencil (q z) t → p = t

variable (M : Model k m μ gap X)

abbrev Model.carrier (z : Ω) := rowSpan (M.q z) (X z).live Finset.univ

include M in
omit [Countable k] in
theorem Model.measurable_live : Measurable (fun z => (X z).live) := Measurable.of_eval fun p =>
  (Code.continuous_live p).measurable.comp M.drawing.measurable

theorem Model.measurable_carrier : Measurable M.carrier := measurable_rowSpan M.read M.measurable_live _

omit [Countable k] in
theorem ray_mem_iff {v w : V k m} (h : RayEq v w) (S : Flat k m) : v ∈ S ↔ w ∈ S := by
  obtain ⟨c,rfl⟩ := h; exact S.smul_mem_iff c.ne_zero

omit [Countable k] in
theorem rowSpan_move {q q' : Flag → V k m} {g : Cell} (T : V k m ≃ₗ[k] V k m)
    (hq : ∀ i, RayEq (q' i) (T (q (Code.moveFlag g i)))) (b : Keep.Bits) (J : Finset Role) :
    rowSpan q' (Keep.shift g b) J = (rowSpan q b J).map T.toLinearMap := by
  apply le_antisymm
  · apply rowSpan_le.mpr; intro p hp a ha
    exact (ray_mem_iff (hq (p,a)) _).2 ⟨_,mem_rowSpan (q := q) (b := b) (p := g+p) hp ha,rfl⟩
  · apply Submodule.map_le_iff_le_comap.mpr; apply rowSpan_le.mpr; intro p hp a ha
    have hy : Keep.shift g b (-g+p) = true := by simpa [Keep.shift] using hp
    have h := (ray_mem_iff (hq (-g+p,a)) _).1 (mem_rowSpan (q := q') hy ha)
    simpa [Code.moveFlag] using h

omit [Countable k] in
theorem Model.carrier_move (g : Cell) : ∀ᵐ z ∂μ, M.carrier (g +ᵥ z) = (M.carrier z).map (M.move g z).toLinearMap := by
  filter_upwards [M.transport g,M.drawing.equivariant g] with z hz hx
  unfold Model.carrier; rw [hx]; exact rowSpan_move (q := M.q z) (q' := M.q (g +ᵥ z)) (g := g) (M.move g z) hz (X z).live Finset.univ

/-- Probability of a Borel row predicate at the root is an activity score. -/
def mark (P : Ω → Cell → Prop) (z : Ω) : Keep.Bits := fun p => decide (P z p)

omit [MeasurableSpace Ω] [AddAction Cell Ω] in
@[simp] theorem mark_read {P : Ω → Cell → Prop} {z : Ω} {p : Cell} : mark P z p = true ↔ P z p := by simp [mark]
omit [AddAction Cell Ω] in
theorem measurable_mark {P : Ω → Cell → Prop} (h : ∀ p, Measurable fun z => P z p) : Measurable (mark P) :=
  E101.Model.RowMask.measurable_bits h
end

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
  {k : Subfield ℝ} {m d r : ℕ}

/-! ## The maximum on the entire offset list -/
section
open Set
open E101.Model.Normalize (unitList inUnit mem_unitList measurable_unitList list_card)
variable [Countable k] (M : Model k m μ gap X)

/-- Threshold on the intercepts in the present lab. The existential flat can
vary with both sample and scale. The rank ceiling is inclusive. -/
def Witness (z : Ω) (J : Finset Role) (W : ℝ) (d : ℕ) (U : Flat k m × Finset Flag) :=
  finrank k U.1 ≤ d ∧ ∀ i ∈ U.2, isRep (X z) i ∧ |(X z).off i| < W ∧ i.2 ∈ J ∧ M.q z i ∈ U.1

def Heavy (J : Finset Role) (W L : ℝ) (d : ℕ) : Set Ω := {z | ∃ U, Witness M z J W d U ∧ L ≤ (U.2.card : ℝ)}

theorem measurable_witness (J W d U) : Measurable fun z => Witness M z J W d U := measurable_const.and
  (.forall fun i => measurable_const.imp (((measurable_isRep i).comp M.drawing.measurable).and
    (((((Code.measurable_off i).comp M.drawing.measurable).abs.lt measurable_const).and (measurable_const.and
      ((measurable_of_countable (fun v : V k m => v ∈ U.1)).comp (M.read i)))))))

theorem measurableSet_heavy (J W L d) : MeasurableSet (Heavy M J W L d) :=
  (Measurable.exists fun U => (measurable_witness M J W d U).and measurable_const).setOf

theorem choose_witness (J W L d) : ∃ u : Ω → Flat k m × Finset Flag, Measurable u ∧
    ∀ z, Witness M z J W d (u z) ∧ (z ∈ Heavy M J W L d → L ≤ ((u z).2.card : ℝ)) := by
  let P z U := Witness M z J W d U ∧ (z ∈ Heavy M J W L d → L ≤ (U.2.card : ℝ))
  obtain ⟨u,mu,hu⟩ := Bundle.countable_choice P fun U => (measurable_witness M J W d U).and
    ((measurableSet_heavy M J W L d).mem.imp measurable_const)
  refine ⟨u,mu,fun z => hu z ?_⟩
  by_cases h : z ∈ Heavy M J W L d
  · obtain ⟨U,hW,hL⟩ := h; exact ⟨U,hW,fun _ => hL⟩
  · exact ⟨(⊥,∅),⟨by simp,by simp⟩,fun hp => (h hp).elim⟩

/-- `o(R)` in probability, uniformly over all moving proper subspaces of a
rank-`r` name span (take `d=r-1`, `0<r`). -/
def Broad (d : ℕ) : Prop := ∀ A ε η : ℝ, 0 < A → 0 < ε → 0 < η → ∀ᶠ n : ℕ in atTop,
  μ.real (Heavy M univ (A*n) (ε*n) d) < η

omit [AddAction Cell Ω] in
theorem role_union [IsFiniteMeasure μ] (E : Role → Set Ω) {δ : ℝ} (h : ∀ j, μ.real (E j) < δ/4) :
    μ.real (⋃ j, E j) < δ := by
  refine (measureReal_iUnion_fintype_le E).trans_lt ?_
  exact (sum_lt_sum_of_nonempty univ_nonempty fun j _ => h j).trans_eq (by simp; ring)

omit [Countable k] in
/-- One fixed width per bank suffices. -/
theorem broad_of_banks [IsFiniteMeasure μ] (h : ∀ (a : Role) (ε η : ℝ), 0 < ε → 0 < η →
    ∀ᶠ n : ℕ in atTop, μ.real (Heavy M {a} (2*n) (ε*n) d) < η) : Broad M d := by
  intro A ε η _ hε hη
  obtain ⟨C,hC⟩ := exists_nat_gt (max A 0)
  have c : 0 < (C:ℝ) := lt_of_le_of_lt (le_max_right ..) hC
  let δ := ε/(4*C)
  have hd : 0 < δ := div_pos hε (by positivity)
  have grow : Tendsto (fun n : ℕ => C*n) atTop atTop := tendsto_atTop_mono (fun n =>
    Nat.le_mul_of_pos_left n (Nat.cast_pos.mp c)) tendsto_id
  filter_upwards [eventually_all.mpr (fun a : Role => grow.eventually (h a δ (η/4) hd (by positivity)))] with n hn
  let E a := Heavy M {a} (2*(C*n:ℕ)) (δ*(C*n:ℕ)) d
  have sub : Heavy M univ (A*n) (ε*n) d ⊆ ⋃ a, E a := by
    rintro z ⟨U,⟨hU,hi⟩,hL⟩
    let f (a : Role) := U.2.filter fun i => i.2 = a
    obtain ⟨a,_,large⟩ := heavy_fiber U.2 univ univ_nonempty Prod.snd fun i _ => mem_univ _
    have count : U.2.card ≤ 4*(f a).card := by simpa only [card_univ,Fintype.card_fin] using large
    have bound : (U.2.card:ℝ) ≤ 4*(f a).card := by exact_mod_cast count
    have ha : ε*n/4 ≤ ((f a).card:ℝ) := by linarith
    apply mem_iUnion.mpr; refine ⟨a,(U.1,f a),⟨hU,?_⟩,?_⟩
    · intro i h'; obtain ⟨hm,ea⟩ := mem_filter.mp h'
      have upper := mul_le_mul_of_nonneg_right ((le_max_left A 0).trans hC.le) (Nat.cast_nonneg n (α := ℝ))
      refine ⟨(hi i hm).1,(hi i hm).2.1.trans_le ?_,by simpa only [Finset.mem_singleton] using ea,(hi i hm).2.2.2⟩
      push_cast; linarith [mul_nonneg c.le (Nat.cast_nonneg n (α := ℝ))]
    · convert ha using 1; dsimp [δ]; push_cast; field_simp
  exact (measureReal_mono sub).trans_lt (role_union E hn)

/-- Finite, continuous unit-strip test on incidence bits. -/
def listTest (s : Finset Flag) : C(Keep.Bits,ℝ) := ∑ i ∈ s,
  (⟨fun b => Keep.score (Keep.shift i.1 b),Keep.continuous_score.comp (Keep.continuous_shift _)⟩ : C(Keep.Bits,ℝ))

theorem listTest_apply (s : Finset Flag) (b : Keep.Bits) : listTest s b = ((s.filter fun i => b i.1 = true).card : ℝ) := by
  simp [listTest,ContinuousMap.sum_apply,Keep.score,Keep.shift]

def stripTest (X : Ω → Code) (z : Ω) := listTest (unitList (X z))

theorem integrable_stripTest (D : IsDrawing μ gap X) : Integrable (stripTest X) μ := by
  refine Scenery.integrable_test_of_envelope _ ?_ (Core.bin_moment D 0).2 ?_
  · exact fun b => (measurable_of_countable (fun s => listTest s b)).comp (measurable_unitList.comp D.measurable)
  · filter_upwards [(Core.bin_moment D 0).1] with z hz b
    rw [stripTest,listTest_apply,Real.norm_natCast]
    exact (Nat.cast_le.mpr (card_filter_le ..)).trans (list_card hz)

end

/-! ## Compactness of incidence tests for moving linear spaces -/
section
variable [Countable k] {J : Finset Role} (M : Model k m μ gap X)

def Fits (q : Flag → V k m) (J : Finset Role) (d : ℕ) (l : List Cell) : Prop :=
  ∃ S : Flat k m, finrank k S ≤ d ∧ ∀ p ∈ l, ∀ a ∈ J, q (p,a) ∈ S

theorem measurable_fits (l : List Cell) : Measurable fun z => Fits (M.q z) J d l :=
  .exists fun S => measurable_const.and (.forall fun p => measurable_const.imp (.forall fun a => measurable_const.imp
    ((measurable_of_countable (fun v : V k m => v ∈ S)).comp (M.read (p,a)))))

omit [Countable k] in
theorem bound_of_fits {q : Flag → V k m} {b : Keep.Bits} (h : ∀ l : List Cell, (∀ p ∈ l, b p = true) → Fits q J d l) :
    finrank k (rowSpan q b J) ≤ d := by
  obtain ⟨v,hv,he,_⟩ := exists_fun_fin_finrank_span_eq k {v | ∃ p, b p = true ∧ ∃ a ∈ J, q (p,a) = v}
  choose p hp a ha eqn using hv
  obtain ⟨S,hr,hs⟩ := h (List.ofFn p) ((List.forall_mem_ofFn_iff ..).mpr hp)
  apply le_trans _ hr; apply Submodule.finrank_mono
  rw [rowSpan,← he]; apply span_le.mpr; rintro _ ⟨i,rfl⟩
  rw [← eqn i]; exact hs _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ (ha i)

/-- Over precisely the given base, with positive root retention. -/
structure Selection (J : Finset Role) (d : ℕ) (ν : Measure (Ω × Keep.Bits)) : Prop where
  projection : MeasurePreserving Prod.fst ν μ
  erg : Bundle.ErgodicLaw ν
  active : 0 < ν.real {z | z.2 0 = true}
  live : ∀ᵐ z ∂ν, ∀ p, z.2 p = true → (X z.1).live p = true
  bound : ∀ᵐ z ∂ν, finrank k (rowSpan (M.q z.1) z.2 J) ≤ d

variable {M}
abbrev Selection.space {ν : Measure (Ω × Keep.Bits)} (_ : Selection M J d ν) (z : Ω × Keep.Bits) := rowSpan (M.q z.1) z.2 J

theorem Selection.measurable_space {ν : Measure (Ω × Keep.Bits)} (H : Selection M J d ν) : Measurable H.space :=
  measurable_rowSpan (fun i => (M.read i).comp measurable_fst) measurable_snd _

omit [Countable k] in
theorem Selection.space_move {ν : Measure (Ω × Keep.Bits)} (H : Selection M J d ν) (g : Cell) :
    ∀ᵐ z ∂ν, H.space (g +ᵥ z) = (H.space z).map (M.move g z.1).toLinearMap := by
  filter_upwards [H.projection.quasiMeasurePreserving.tendsto_ae (M.transport g)] with z hz
  exact rowSpan_move (q := M.q z.1) (q' := M.q (g +ᵥ z.1)) (g := g) (M.move g z.1) hz z.2 J

/-- The dimension of a measurable family of subspaces carried by
linear equivalences is constant on an ergodic component. -/
private theorem fixed_rank {S : Ω → Flat k m} (erg : Bundle.ErgodicLaw μ)
    (ms : Measurable S) (T : Cell → Ω → V k m ≃ₗ[k] V k m)
    (move : ∀ g : Cell, ∀ᵐ z ∂μ, S (g +ᵥ z) = (S z).map (T g z).toLinearMap) :
    ∃ r : ℕ, ∀ᵐ z ∂μ, finrank k (S z) = r := by
  let f z := finrank k (S z)
  have mf : Measurable f := (measurable_of_countable (fun E : Flat k m => finrank k E)).comp ms
  have inv (g : Cell) : f ∘ (g +ᵥ ·) =ᵐ[μ] f := (move g).mono fun z h => by
    change finrank k (S (g +ᵥ z)) = _; rw [h,LinearEquiv.finrank_map_eq]
  exact erg.ae_eq_const mf (inv _) (inv _)

/-- Deterministic rank on the returned component. -/
theorem Selection.rank {ν : Measure (Ω × Keep.Bits)} [IsProbabilityMeasure ν] (H : Selection M J d ν) :
    ∃ r ≤ d, ∀ᵐ z ∂ν, finrank k (H.space z) = r := by
  obtain ⟨r,hr⟩ := fixed_rank H.erg H.measurable_space (fun g z => M.move g z.1) H.space_move
  obtain ⟨z,hz,hd⟩ := (hr.and H.bound).exists
  change finrank k (H.space z) = r at hz; exact ⟨r,hz ▸ hd,hr⟩

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

/-- Single theorem for whole-row and single-port selections. A positive stable
observation vanishing on the empty mark suffices; it can count unit-strip
names at representatives arbitrarily far from the root. -/

theorem select_of_observation {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {b : ℕ → Ω → Keep.Bits}
    (mb : ∀ n, Measurable (b n)) (live : ∀ n, ∀ᵐ z ∂μ, ∀ p, b n z p = true → (X z).live p = true)
    (fit : ∀ n, ∀ᵐ z ∂μ, ∃ S : Flat k m, finrank k S ≤ d ∧ ∀ p, b n z p = true → ∀ a ∈ J, M.q z (p,a) ∈ S)
    {F : Ω → C(Keep.Bits,ℝ)} (hF : Integrable F μ) (empty : ∀ z, F z (fun _ => false) = 0)
    {δ : ℝ} (pos : 0 < δ) (obs : ∀ᶠ n in atTop, δ ≤ stableIntegral (Keep.windowLaw μ (rootWindow (r n)) (b n)) F) :
    ∃ ν : ProbabilityMeasure (Ω × Keep.Bits), Selection M J d ν := by
  have good (l : List Cell) (n : ℕ) (g : Cell) (_ : g ∈ rootWindow (r n)) :
      ∀ᵐ z ∂μ, (∀ p ∈ l, b n z (g+p) = true) → Fits (M.q (g +ᵥ z)) J d l := by
    filter_upwards [fit n,M.transport g] with z hfit ht
    obtain ⟨S,hS,h⟩ := hfit
    intro hb; refine ⟨S.map (M.move g z).toLinearMap,by rwa [LinearEquiv.finrank_map_eq],fun p hp a ha => ?_⟩
    exact (ray_mem_iff (ht (p,a)) _).2 ⟨_,h _ (hb _ hp) _ ha,rfl⟩
  obtain ⟨q,inv,lower,ν,h⟩ := Keep.observed_extension (P := id) (Good := fun l => {z | Fits (M.q z) J d l})
    M.drawing hr mb live (fun l => (measurable_fits M (J := J) (d := d) l).setOf) good hF obs
  let ρ := (q : Measure (Ω × Keep.Bits))
  have seen : 0 < stableIntegral ρ F := pos.trans_le lower
  have active : 0 < ∫ z, Keep.score z.2 ∂ρ := by
    rw [Keep.integral_score_eq_real measurable_snd]; by_contra hn
    have off := never inv (P := fun z p => z.2 p = true) (fun _ => .of_forall fun _ _ => Iff.rfl) hn
    apply seen.ne'; unfold stableIntegral; apply integral_eq_zero_of_ae
    filter_upwards [off] with z hz
    rw [show z.2 = fun _ => false from funext fun p => Bool.eq_false_iff.mpr (hz p),empty]; rfl
  exact ⟨ν,h.projection,h.ergodic,active.trans_le h.retention_ge,h.retained,
    h.good.mono fun z hz => bound_of_fits hz⟩
end

/-! ## Failed moving breadth gives a stationary touching subspace -/
section
open E101.Model.Normalize (unitList inUnit score_tubes mean_lower ae_unit_finite)
variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] [Countable k]
variable (M : Model k m μ gap X)

/-- No incidence is assumed to occur near the representative. Each selected
whole name pays one receiving root per time in a window of size `3R`; the
receiving representative is found afresh. The strip test is base-`L¹`. -/
theorem select_of_not_broad (hg : 0 < gap) (bad : ¬ Broad M d) :
    ∃ a : Role, ∃ ν : ProbabilityMeasure (Ω × Keep.Bits), Selection M {a} d ν := by
  have bad := mt (broad_of_banks M) bad
  push Not at bad
  obtain ⟨a,ε,η,hε,hη,hfreq⟩ := bad
  choose R hR hpass using fun n : ℕ => hfreq.forall_exists_of_atTop (n+1)
  have grow : Tendsto (fun n => 3*R n) atTop atTop := tendsto_atTop_mono (fun n => by change n ≤ 3*R n; have := hR n; omega) tendsto_id
  let W n := rootWindow (3*R n)
  let E n := Heavy M {a} (2*R n) (ε*R n) d
  have mE n : MeasurableSet (E n) := measurableSet_heavy ..
  choose u mu hu using fun n => choose_witness M {a} (2*R n) (ε*R n) d
  let b n := mark fun z p => (X z).live p = true ∧ M.q z (p,a) ∈ (u n z).1
  have test (n z p) : b n z p = true ↔ (X z).live p = true ∧ M.q z (p,a) ∈ (u n z).1 := mark_read
  have mb n : Measurable (b n) := measurable_mark fun p => (((measurable_pi_apply p).comp M.measurable_live).eq_const true).and
    ((measurable_of_countable (fun w : V k m × Flat k m => w.1 ∈ w.2)).comp ((M.read _).prodMk (mu n).fst))
  let F := stripTest X
  have hF : Integrable F μ := integrable_stripTest M.drawing
  let f (n : ℕ) (g : Cell) (z : Ω) := F (g +ᵥ z) (Keep.shift g (b n z))
  refine ⟨a,?_⟩; apply select_of_observation grow mb (fun n => .of_forall fun z p hp => ((test ..).mp hp).1)
    (M := M) (fun n => .of_forall fun z => ⟨_,(hu n z).1.1,fun p hp j hj => (Finset.mem_singleton.mp hj).symm ▸ ((test ..).mp hp).2⟩)
    hF (fun z => by simp [F,stripTest,listTest_apply]) (δ := η*ε/441) (by positivity)
  apply Eventually.of_forall; intro n
  have bound : ∀ᵐ z ∂μ, (E n).indicator (fun _ => ε*(R n:ℝ)^2) z ≤ ∑ g ∈ W n, f n g z := by
    have hf (g : Cell) := (M.drawing.erg.preserving g).quasiMeasurePreserving.tendsto_ae (ae_unit_finite M.drawing)
    filter_upwards [M.drawing.valid,M.names,ae_all_iff.mpr M.drawing.equivariant,ae_all_iff.mpr hf] with z v names shift finiteAt
    by_cases passed : z ∈ E n
    · rw [Set.indicator_of_mem passed]; let U := (u n z).2
      have w := (hu n z).1.2
      rw [show ε*(R n:ℝ)^2 = (R n:ℝ)*(ε*R n) by ring]
      refine (mul_le_mul_of_nonneg_left ((hu n z).2 passed) (Nat.cast_nonneg _)).trans ?_
      refine score_tubes (n := R n) v.nameLaw U (fun g => shift g ▸ finiteAt g)
        (total := fun g => f n g z) (fun g i => if b n z (g+i.1) then 1 else 0)
        (fun _ _ => by split <;> norm_num) ?_ ?_
      · intro g; simp [f,F,stripTest,listTest_apply,shift,Keep.shift]
      intro i hi; refine ⟨(w i hi).1,(w i hi).2.1.le,fun g j bit => ?_⟩
      have er : (Code.moveFlag g j).2 = a := (v.role_of_same hg bit).trans
        (Finset.mem_singleton.mp (w i hi).2.2.1)
      have hq := (ray_mem_iff ((names _ _ (v.same_data bit).1 (v.same_data bit).2.1).2 bit) (u n z).1).mpr (w i hi).2.2.2
      exact ite_eq_left ((test ..).2 ⟨(v.same_data bit).1,by simpa only [Code.moveFlag,← er] using hq⟩)
    · rw [Set.indicator_of_notMem passed]; apply sum_nonneg; intro g _; simp [f,F,stripTest,listTest_apply]
  obtain ⟨hi,he⟩ := Keep.marked_average (Keep.measurable_sample (mb n)) (fun g => M.drawing.erg.preserving g) hF
  refine le_trans ?_ (he (W n)).ge
  refine mean_lower (n := R n) (by have := hR n; omega) (by positivity : 0 ≤ η*ε/441)
    (f := f n) hi ((integrable_const _).indicator (mE n)) bound ?_
  rw [integral_indicator_const _ (mE n)]
  convert mul_le_mul_of_nonneg_right (hpass n) (by positivity : 0 ≤ ε*(R n:ℝ)^2) using 1; ring
end

/-! ## Competitors for integer rank descent -/
section
variable [Countable k]

structure Cut (μ : Measure Ω) (gap : ℝ) (X : Ω → Code) where
  Base : Type
  [ms : MeasurableSpace Base]
  [std : StandardBorelSpace Base]
  [action : AddAction Cell Base]
  [mact : MeasurableConstVAdd Cell Base]
  prob : ProbabilityMeasure Base
  π : Base → Ω
  projection : MeasurePreserving π (prob : Measure Base) μ
  equivariant (g : Cell) : ∀ᵐ z ∂(prob : Measure Base), π (g +ᵥ z) = g +ᵥ π z
  Y : Base → Code
  drawing : IsDrawing (prob : Measure Base) gap Y
  sub : ∀ᵐ z ∂(prob : Measure Base), ∃ b : Keep.Bits, Y z = (X (π z)).mask b

attribute [instance] Cut.ms Cut.std Cut.action Cut.mact
namespace Cut
variable (C : Cut μ gap X)
abbrev law := (C.prob : Measure C.Base)

def model (M : Model k m μ gap X) : Model k m C.law gap C.Y where
  drawing := C.drawing
  q z := M.q (C.π z)
  read i := (M.read i).comp C.projection.measurable
  move g z := M.move g (C.π z)
  transport g := by
    filter_upwards [C.equivariant g,C.projection.quasiMeasurePreserving.tendsto_ae (M.transport g)] with z e h
    rw [e]; exact h
  names := by
    filter_upwards [C.sub,C.projection.quasiMeasurePreserving.tendsto_ae M.names] with z ⟨b,h⟩ named i j hi hj
    rw [h] at hi hj ⊢
    rw [Code.mask_same_of_keep (Code.mask_live_iff.mp hi).1 (Code.mask_live_iff.mp hj).1]
    exact named i j (Code.mask_live_iff.mp hi).2 (Code.mask_live_iff.mp hj).2
  pairs := by
    filter_upwards [C.sub,C.projection.quasiMeasurePreserving.tendsto_ae M.pairs] with z ⟨b,h⟩ H p hp
    exact H p (Code.mask_live_iff.mp (h ▸ hp)).2
  centers := by
    filter_upwards [C.sub,C.projection.quasiMeasurePreserving.tendsto_ae M.centers] with z ⟨b,h⟩ H p t hp ht
    exact H p t (Code.mask_live_iff.mp (h ▸ hp)).2 (Code.mask_live_iff.mp (h ▸ ht)).2

omit [Countable k] in
theorem carrier_le (M : Model k m μ gap X) : ∀ᵐ z ∂C.law, (C.model M).carrier z ≤ M.carrier (C.π z) := by
  filter_upwards [C.sub] with z ⟨b,h⟩; apply rowSpan_le.mpr; intro p hp a ha
  exact mem_rowSpan (q := M.q _) (b := (X (C.π z)).live) (p := p) (Code.mask_live_iff.mp (h ▸ hp)).2 ha

def comp (B : Cut C.law gap C.Y) : Cut μ gap X where
  Base := B.Base
  prob := B.prob
  π := C.π ∘ B.π
  projection := C.projection.comp B.projection
  equivariant g := by
    filter_upwards [B.equivariant g,B.projection.quasiMeasurePreserving.tendsto_ae (C.equivariant g)] with z hb hc
    change C.π (B.π _) = _; rw [hb,hc]; rfl
  Y := B.Y
  drawing := B.drawing
  sub := by
    filter_upwards [B.sub,B.projection.quasiMeasurePreserving.tendsto_ae C.sub] with z ⟨b,h⟩ ⟨c,e⟩
    refine ⟨fun p => b p && c p,?_⟩; rw [h,e]; apply Prod.ext
    · funext p; simp only [Code.mask,Code.live,Bool.and_assoc]; rfl
    · funext i; simp only [Code.mask,Code.same,Function.comp_apply,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

def refl (D : IsDrawing μ gap X) : Cut μ gap X where
  Base := Ω
  prob := ⟨μ,inferInstance⟩
  π := id
  projection := MeasurePreserving.id _
  equivariant _ := .of_forall fun _ => rfl
  Y := X
  drawing := D
  sub := .of_forall fun z => ⟨fun _ => true,by ext1 <;> simp [Code.mask,Code.live,Code.same]⟩

def mask (D : IsDrawing μ gap X) {b : Ω → Keep.Bits} (mb : Measurable b)
    (he : ∀ g : Cell, ∀ᵐ z ∂μ, b (g +ᵥ z) = Keep.shift g (b z))
    (hl : ∀ᵐ z ∂μ, ∀ p, b z p = true → (X z).live p = true) (ha : 0 < μ.real {z | b z 0 = true}) : Cut μ gap X where
  Base := Ω
  prob := ⟨μ,inferInstance⟩
  π := id
  projection := MeasurePreserving.id _
  equivariant _ := .of_forall fun _ => rfl
  Y z := (X z).mask (b z)
  drawing := D.mask mb he hl ((Keep.integral_score_eq_real mb).symm ▸ ha)
  sub := .of_forall fun z => ⟨b z,rfl⟩
end Cut

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] {M : Model k m μ gap X}
variable {J : Finset Role} {ν : ProbabilityMeasure (Ω × Keep.Bits)}

def Selection.cut (H : Selection M J d ν) : Cut μ gap X where
  Base := Ω × Keep.Bits
  prob := ν
  π := Prod.fst
  projection := H.projection
  equivariant _ := .of_forall fun _ => rfl
  Y z := (X z.1).mask z.2
  drawing := (M.drawing.comap H.projection H.erg (fun _ => .of_forall fun _ => rfl)).mask measurable_snd
    (fun _ => .of_forall fun _ => rfl) H.live ((Keep.integral_score_eq_real (μ := (ν : Measure (Ω × Keep.Bits))) (k := Prod.snd) measurable_snd).symm ▸ H.active)
  sub := .of_forall fun z => ⟨z.2,rfl⟩

omit [Countable k] [IsProbabilityMeasure μ] in
theorem Selection.cut_span (H : Selection M J d ν) : ∀ᵐ z ∂(ν : Measure (Ω × Keep.Bits)),
    (H.cut.model M).carrier z = rowSpan (M.q z.1) z.2 Finset.univ := by
  filter_upwards [H.live] with z hl
  have eqn : ((X z.1).mask z.2).live = z.2 := by funext p; cases h : z.2 p <;> simp [h,hl p]
  exact congrArg (fun b => rowSpan (M.q z.1) b Finset.univ) eqn

omit [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
theorem Model.rank (M : Model k m μ gap X) : ∃ r : ℕ, ∀ᵐ z ∂μ, finrank k (M.carrier z) = r :=
  fixed_rank M.drawing.erg M.measurable_carrier M.move M.carrier_move

/-- Minimum over *all* extensions with actual positive whole-row thinnings.
Any further such experiment can be composed with the chosen competitor. -/
theorem minimize (M : Model k m μ gap X) : ∃ (C : Cut μ gap X) (r : ℕ),
    (∀ᵐ z ∂C.law, finrank k ((C.model M).carrier z) = r) ∧ ∀ (B : Cut μ gap X) (t : ℕ),
    (∀ᵐ z ∂B.law, finrank k ((B.model M).carrier z) ≤ t) → r ≤ t := by
  let P r := ∃ C : Cut μ gap X, ∀ᵐ z ∂C.law, finrank k ((C.model M).carrier z) = r
  have ex : ∃ r, P r := by
    let C := Cut.refl M.drawing
    obtain ⟨r,hr⟩ := (C.model M).rank; exact ⟨r,C,hr⟩
  obtain ⟨C,hC⟩ := Nat.find_spec ex
  refine ⟨C,Nat.find ex,hC,fun B t ht => ?_⟩
  obtain ⟨s,hs⟩ := (B.model M).rank; obtain ⟨z,e,h⟩ := (hs.and ht).exists
  exact (Nat.find_min' ex (show P s from ⟨B,hs⟩)).trans (e ▸ h)
end

/-! ## Square-root color clustering on true cells -/
section
/-- Quantified version of `∑ sqrt(e_T) ≤ n`. Both endpoints take values in
the same name budget; they need not take all possible pairs of values. -/
theorem cluster {I W C : Type*} (s : Finset I) (names : Finset W) (x y : I → W) (color : W → C)
    (mx : ∀ i ∈ s, x i ∈ names) (my : ∀ i ∈ s, y i ∈ names) (hc : ∀ i ∈ s, color (x i) = color (y i))
    (inj : Set.InjOn (fun i => (x i,y i)) (s : Set I)) :
    let rows c := s.filter fun i => color (x i) = c
    (∑ c ∈ names.image color, Real.sqrt ((rows c).card : ℝ)) ≤ names.card ∧
    (s.Nonempty → ∃ c ∈ names.image color, (s.card : ℝ) ≤ names.card * Real.sqrt ((rows c).card : ℝ)) := by
  let colors := names.image color
  let rows c := s.filter fun i => color (x i) = c
  let bank c := names.filter fun j => color j = c
  have h₁ c : (rows c).card ≤ (bank c).card^2 := by
    rw [sq,← card_product]
    apply card_le_card_of_injOn (fun i => (x i,y i))
    · intro i hi; obtain ⟨hi,he⟩ := mem_filter.mp hi
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mx i hi,he⟩,mem_filter.mpr ⟨my i hi,(hc i hi).symm.trans he⟩⟩
    · exact inj.mono (filter_subset ..)
  have h₂ c : Real.sqrt ((rows c).card:ℝ) ≤ (bank c).card := (Real.sqrt_le_iff).mpr ⟨by positivity,by exact_mod_cast h₁ c⟩
  have hbank : names.card = ∑ c ∈ colors, (bank c).card := card_eq_sum_card_fiberwise fun j hj => mem_image_of_mem _ hj
  have hrow : s.card = ∑ c ∈ colors, (rows c).card := card_eq_sum_card_fiberwise fun i hi => mem_image_of_mem _ (mx i hi)
  have hsum : ∑ c ∈ colors, Real.sqrt ((rows c).card:ℝ) ≤ names.card := by
    rw [hbank,Nat.cast_sum]; exact sum_le_sum fun c _ => h₂ c
  refine ⟨hsum,fun hon => ?_⟩
  obtain ⟨i,hi⟩ := hon
  obtain ⟨c,hm,hmax⟩ := colors.exists_max_image (fun c => Real.sqrt ((rows c).card:ℝ)) ⟨_,mem_image_of_mem _ (mx i hi)⟩
  refine ⟨c,hm,?_⟩; rw [hrow,Nat.cast_sum]
  calc _ ≤ ∑ j ∈ colors, Real.sqrt ((rows j).card:ℝ) * Real.sqrt ((rows c).card:ℝ) := by
         apply sum_le_sum; intro j hj
         simpa only [Real.mul_self_sqrt (Nat.cast_nonneg _)] using mul_le_mul_of_nonneg_left (hmax j hj) (Real.sqrt_nonneg ((rows j).card:ℝ))
       _ = _ := (sum_mul ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _)

variable {q : Flag → V k m} {p : Cell} {S : Flat k m}

def color (S : Flat k m) (v : V k m) := S ⊔ span k {v}

theorem pencil_le {a b : Role} (he : pencil q p = span k (Set.range ![q (p,a),q (p,b)]))
    (ha : q (p,a) ∈ S) (hb : q (p,b) ∈ S) : pencil q p ≤ S := by
  rw [he]; apply span_le.mpr; rintro _ ⟨i,rfl⟩; fin_cases i <;> assumption

theorem color_contains {a b : Role} (he : pencil q p = span k (Set.range ![q (p,a),q (p,b)]))
    (ha : q (p,a) ∈ S) : pencil q p ≤ color S (q (p,b)) :=
  pencil_le he ((show S ≤ color S (q (p,b)) from le_sup_left) ha)
    ((show span k {q (p,b)} ≤ color S (q (p,b)) from le_sup_right) (subset_span (Set.mem_singleton _)))

theorem same_color {a b c : Role} (hb : pencil q p = span k (Set.range ![q (p,a),q (p,b)]))
    (hc : pencil q p = span k (Set.range ![q (p,a),q (p,c)])) (ha : q (p,a) ∈ S) : color S (q (p,b)) = color S (q (p,c)) :=
  le_antisymm (sup_le le_sup_left ((span_singleton_le_iff_mem ..).2 (color_contains hc ha (subset_span ⟨b,rfl⟩))))
    (sup_le le_sup_left ((span_singleton_le_iff_mem ..).2 (color_contains hb ha (subset_span ⟨c,rfl⟩))))

theorem color_congr {v w : V k m} (h : RayEq v w) (S : Flat k m) : color S v = color S w := by
  apply congrArg (S ⊔ ·); apply le_antisymm
  · exact (span_singleton_le_iff_mem ..).2 ((ray_mem_iff h _).2 (subset_span (Set.mem_singleton _)))
  · exact (span_singleton_le_iff_mem ..).2 ((ray_mem_iff h _).1 (subset_span (Set.mem_singleton _)))
end

/-! ## Stationarizing a whole-row color -/
section
variable [Countable k] (M : Model k m μ gap X)

def contained (q : Flag → V k m) (T : Flat k m) (s : Finset Cell) : Finset Cell := s.filter fun p => ∀ a : Role, q (p,a) ∈ T

theorem measurable_contained {T : Ω → Flat k m} (mT : Measurable T) {s : Ω → Finset Cell} (ms : Measurable s) :
    Measurable fun z => contained (M.q z) (T z) (s z) := by
  apply measurable_finset_iff.mpr; intro p; simp only [contained,mem_filter]; exact ((measurable_finset_iff.mp ms) p).and
    (.forall fun a => (measurable_of_countable (fun x : V k m × Flat k m => x.1 ∈ x.2)).comp ((M.read (p,a)).prodMk mT))

omit [Countable k] in
private theorem crop_color {q : Flag → V k m} {x : Code} {S : Flat k m} {a : Role} {s : Finset Cell} {n : ℕ}
    (hx : NameLaw x) (lift : PatchLiftable x) (hs : s ⊆ Core.liveRows n x)
    (named : ∀ i j, x.same i j = true → RayEq (q i) (q j))
    (pair : ∀ p ∈ s, ∀ b, a ≠ b → pencil q p = span k (Set.range ![q (p,a),q (p,b)]))
    (hit : ∀ p ∈ s, q (p,a) ∈ S) : ∃ T : Flat k m, finrank k T ≤ finrank k S+1 ∧
    (s.card:ℝ) ≤ (Core.names (Core.table n x) s).card * Real.sqrt ((contained q T s).card:ℝ) := by
  obtain ⟨b,c,hab,hac,hbc⟩ := (show ∀ a : Role, ∃ b c : Role, a ≠ b ∧ a ≠ c ∧ b ≠ c by decide) a
  let bank j p := repOf x (p,j)
  let C i := color S (q i)
  let N := Core.names (Core.table n x) s
  have live p (hp : p ∈ s) := (Core.mem_liveRows.mp (hs hp)).2
  have name j p (hp : p ∈ s) : bank j p ∈ N := Core.mem_names.mpr ⟨p,hp,Core.mem_table.mpr ⟨(Core.mem_liveRows.mp (hs hp)).1,j,rfl⟩⟩
  have read' j p (hp : p ∈ s) : C (bank j p) = color S (q (p,j)) :=
    (color_congr (named _ _ (hx.same_repOf (i := (p,j)) (live p hp))) S).symm
  have eqn p (hp : p ∈ s) : C (bank b p) = C (bank c p) := by
    rw [read' b p hp, read' c p hp]; exact same_color (pair p hp b hab) (pair p hp c hac) (hit p hp)
  by_cases hon : s.Nonempty
  · obtain ⟨T,hT,ht⟩ := (cluster s N (bank b) (bank c) C (name b) (name c) eqn (by
      intro p hp t ht eqn'; exact eq_of_two lift (live p hp) (live t ht) hbc
        ((hx.same_iff_repOf_eq (i := (p,b)) (j := (t,b)) (live p hp) (live t ht)).2 (congrArg Prod.fst eqn'))
        ((hx.same_iff_repOf_eq (i := (p,c)) (j := (t,c)) (live p hp) (live t ht)).2 (congrArg Prod.snd eqn')))).2 hon
    obtain ⟨i,_,rfl⟩ := mem_image.mp hT
    refine ⟨C i,?_,ht.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (card_le_card ?_))) (Nat.cast_nonneg _))⟩
    · by_cases hi : q i ∈ S
      · change finrank k (S ⊔ span k {q i} : Flat k m) ≤ _
        rw [sup_eq_left.mpr (show span k {q i} ≤ S from (span_singleton_le_iff_mem ..).mpr hi)]; omega
      · exact (Submodule.finrank_sup_span_singleton hi).le
    · intro p hp; obtain ⟨hp,he⟩ := mem_filter.mp hp
      rw [read' b p hp] at he; exact mem_filter.mpr ⟨hp,fun j => he ▸ color_contains (pair p hp b hab) (hit p hp) (subset_span ⟨j,rfl⟩)⟩
  · exact ⟨⊥,by simp,by simp [not_nonempty_iff_eq_empty.mp hon,contained]⟩

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

theorem select_color (hg : 0 < gap) {S : Ω → Flat k m} {a : Role}
    (rank : ∀ᵐ z ∂μ, finrank k (S z) ≤ d) (touch : ∀ᵐ z ∂μ, ∀ p, (X z).live p = true → M.q z (p,a) ∈ S z) :
    ∃ ν : ProbabilityMeasure (Ω × Keep.Bits), Selection M univ (d+1) ν := by
  obtain ⟨Q⟩ := Core.exists_source M.drawing hg
  let ρ := ∫ z, liveAtZero (X z) ∂μ
  have hρ : 0 < ρ := M.drawing.active
  let P n z (T : Flat k m) := finrank k T ≤ d+1 ∧ ((Q.cells n z).card:ℝ) ≤ Q.B*n * Real.sqrt ((contained (M.q z) T (Q.cells n z)).card:ℝ)
  have mcard {s : Ω → Finset Cell} (ms : Measurable s) : Measurable fun z => ((s z).card:ℝ) := (measurable_of_countable (fun u : Finset Cell => (u.card:ℝ))).comp ms
  choose T mT hT using fun n => Bundle.countable_choice (P n) fun T => measurable_const.and <|
    measurableSet_setOfPred.mp (measurableSet_le (mcard (Q.measurable_cells n)) (measurable_const.mul (Real.continuous_sqrt.measurable.comp
      (mcard (measurable_contained M (T := fun _ => T) measurable_const (Q.measurable_cells n))))))
  have ok n : ∀ᵐ z ∂μ, P n z (T n z) := by
    filter_upwards [M.names,M.pairs,M.drawing.liftable,M.drawing.valid,rank,touch] with z named pair lift v hr hi
    let hs := Q.sub_liveRows n z
    obtain ⟨U,hU,hn⟩ := crop_color v.nameLaw lift hs
      (fun i j e => (named i j (v.same_data e).1 (v.same_data e).2.1).2 e)
      (fun p hp b hb => (pair p (Core.mem_liveRows.mp (hs hp)).2 a b hb).2)
      (fun p hp => hi p (Core.mem_liveRows.mp (hs hp)).2)
    exact hT n z ⟨U,hU.trans (Nat.add_le_add_right hr 1),hn.trans (mul_le_mul_of_nonneg_right (Q.width n z) (Real.sqrt_nonneg _))⟩
  let rows n z := contained (M.q z) (T n z) (Q.cells n z)
  have mr n : Measurable (rows n) := measurable_contained M (mT n) (Q.measurable_cells n)
  have sub n z : rows n z ⊆ Q.cells n z := filter_subset ..
  let K := Q.B^2 / (4*ρ)
  have hB := Q.B_pos
  have hK : 0 < K := by dsimp [K]; positivity
  have loss (n : ℕ) : ∀ᵐ z ∂μ, ((Q.cells n z).card:ℝ) ≤ ρ*n^2 + K*((rows n z).card:ℝ) := by
    filter_upwards [ok n] with z hz; apply hz.2.trans
    let t := ((rows n z).card:ℝ)
    have et : (Real.sqrt t)^2 = t := Real.sq_sqrt (Nat.cast_nonneg _)
    change Q.B*n*√t ≤ ρ*n^2 + (Q.B^2/(4*ρ))*t
    have eqn : Q.B^2/(4*ρ)*t = Q.B^2*t/(4*ρ) := by ring
    rw [eqn,← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 4*ρ)]
    nlinarith only [sq_nonneg (2*ρ*n-Q.B*Real.sqrt t),congrArg (fun v => Q.B^2*v) et]
  obtain ⟨mb,live,δ,pos,den⟩ := Q.dense_subsets mr sub hK loss
  exact select_of_observation (r := id) tendsto_id mb live
    (fun n => (ok n).mono fun z h => ⟨T n z,h.1,fun p hp a _ => (mem_filter.mp (Keep.ofFinset_apply.mp hp)).2 a⟩)
    (integrable_const (⟨Keep.score,Keep.continuous_score⟩ : C(Keep.Bits,ℝ))) (fun _ => rfl) pos den
end

/-! ## Rank descent or a stationary hyperplane with one port at infinity -/
section
variable [Countable k] (M : Model k m μ gap X)

/-- Actual hyperplane *in the actual carrier*. All remaining cells are true
positive-intensity cells; the exceptional (inside) port is fixed. -/
structure Hyper (r : ℕ) where
  space : Ω → Flat k m
  sub : ∀ᵐ z ∂μ, space z ≤ M.carrier z
  rank : ∀ᵐ z ∂μ, finrank k (M.carrier z) = r
  codim : ∀ᵐ z ∂μ, finrank k (space z) + 1 = r
  port : Role
  one : ∀ᵐ z ∂μ, ∀ p, (X z).live p = true → ∀ a, M.q z (p,a) ∈ space z ↔ a = port

omit [Countable k] in
theorem Model.two_le (h : ∀ᵐ z ∂μ, finrank k (M.carrier z) ≤ r) : 2 ≤ r := by
  have freq : ∃ᵐ z ∂μ, (X z).live 0 = true := frequently_ae_iff.mpr M.drawing.liveEvent_pos.ne'
  obtain ⟨z,h0,pair,hz⟩ := (freq.and_eventually (M.pairs.and h)).exists
  obtain ⟨li,_⟩ := pair 0 h0 0 1 (by decide)
  have le : span k (Set.range ![M.q z (0,0),M.q z (0,1)]) ≤ M.carrier z := by
    apply span_le.mpr; rintro _ ⟨a,rfl⟩; fin_cases a <;> exact mem_rowSpan (q := M.q z) (p := 0) h0 (mem_univ _)
  have := (Submodule.finrank_mono le).trans hz
  rwa [finrank_span_eq_card li,Fintype.card_fin] at this

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

def rowCut {P : Ω → Cell → Prop} (mp : ∀ p, Measurable fun z => P z p)
    (shift : ∀ g : Cell, ∀ᵐ z ∂μ, ∀ p, P (g +ᵥ z) p ↔ P z (g+p))
    (hl : ∀ᵐ z ∂μ, ∀ p, P z p → (X z).live p = true) (mass : 0 < μ.real {z | P z 0}) : Cut μ gap X :=
  Cut.mask M.drawing (measurable_mark mp) (fun g => (shift g).mono fun z h => funext fun p =>
    Bool.eq_iff_iff.mpr <| (mark_read.trans (h p)).trans mark_read.symm) (hl.mono fun z h p hp => h p (mark_read.mp hp))
    (by simpa only [mark_read] using mass)

/-- One induction step, with the proper hyperplane alternative explicitly
codimension one, not merely bounded above by the old rank minus one. -/
theorem descend (hg : 0 < gap) (rank : ∀ᵐ z ∂μ, finrank k (M.carrier z) = r) (bad : ¬ Broad M (r-1)) :
    (∃ C : Cut μ gap X, ∀ᵐ z ∂C.law, finrank k ((C.model M).carrier z) < r) ∨
    ∃ C : Cut μ gap X, Nonempty (Hyper (C.model M) r) := by
  obtain ⟨a,ν,H⟩ := select_of_not_broad M hg bad
  let C := H.cut
  let N := C.model M
  let S : C.Base → Flat k m := H.space
  have mS : Measurable S := H.measurable_space
  have shiftS (g : Cell) : ∀ᵐ z ∂C.law, S (g +ᵥ z) = (S z).map (N.move g z).toLinearMap := H.space_move g
  have hit : ∀ᵐ z ∂C.law, ∀ p, (C.Y z).live p = true → N.q z (p,a) ∈ S z := .of_forall fun z p hp =>
    mem_rowSpan (q := M.q z.1) (b := z.2) (p := p) (Code.mask_live_iff.mp hp).1 (mem_singleton_self a)
  obtain ⟨s,hs,hS⟩ := H.rank
  have hS' : ∀ᵐ z ∂C.law, finrank k (S z) = s := hS
  have hr := M.two_le (rank.mono fun _ h => h.le)
  let Whole z p := (C.Y z).live p = true ∧ ∀ j : Role, N.q z (p,j) ∈ S z
  have mW p : Measurable fun z => Whole z p := (((measurable_pi_apply p).comp N.measurable_live).eq_const true).and
    (.forall fun j => (measurable_of_countable (fun x : V k m × Flat k m => x.1 ∈ x.2)).comp ((N.read (p,j)).prodMk mS))
  have sh (g : Cell) : ∀ᵐ z ∂C.law, ∀ p, Whole (g +ᵥ z) p ↔ Whole z (g+p) := by
    filter_upwards [shiftS g,N.drawing.equivariant g,N.transport g] with z hs hx hq p
    dsimp only [Whole]; rw [hx,Code.shift_live,hs]; apply and_congr_right; intro _
    apply forall_congr'; intro j; rw [ray_mem_iff (hq (p,j))]
    exact ⟨fun ⟨v,hv,e⟩ => (N.move g z).injective e ▸ hv,fun h => ⟨_,h,rfl⟩⟩
  by_cases pos : 0 < C.law.real {z | Whole z 0}
  · let B := rowCut N mW sh (.of_forall fun _ _ h => h.1) pos
    left; refine ⟨C.comp B,?_⟩
    have sub (z : C.Base) : ((C.comp B).model M).carrier z ≤ S z := by
      apply rowSpan_le.mpr; intro p hp j _
      exact (mark_read.mp (Code.mask_live_iff.mp hp).1 : Whole z p).2 j
    exact hS'.mono fun z hz => (Submodule.finrank_mono (sub z)).trans_lt (by omega)
  by_cases small : s+1 < r
  · obtain ⟨ξ,K⟩ := select_color N hg (hS'.mono fun _ h => h.le) hit
    left; refine ⟨C.comp K.cut,?_⟩
    filter_upwards [K.cut_span,K.bound] with z he hb
    exact (he.symm ▸ hb : finrank k ((K.cut.model N).carrier z) ≤ s+1).trans_lt small
  obtain ⟨r',h'⟩ := N.rank
  have upper : r' ≤ r := by
    have hproj : ∀ᵐ z ∂C.law, finrank k (M.carrier (C.π z)) = r := C.projection.quasiMeasurePreserving.tendsto_ae rank
    obtain ⟨z,hle,he,h⟩ := ((C.carrier_le M).and (hproj.and h')).exists
    change finrank k ((C.model M).carrier z) = r' at h; rw [← h,← he]; exact Submodule.finrank_mono hle
  by_cases lt : r' < r
  · exact Or.inl ⟨C,h'.mono fun _ e => e.trans_lt lt⟩
  right; refine ⟨C,⟨S,?_,by simpa only [le_antisymm upper (le_of_not_gt lt)] using h',hS'.mono fun _ h => by omega,a,?_⟩⟩
  · filter_upwards [H.cut_span] with z h; change _ ≤ (H.cut.model M).carrier z; rw [h]
    exact rowSpan_le.mpr fun p hp j _ => mem_rowSpan (q := M.q z.1) (b := z.2) hp (mem_univ j)
  · filter_upwards [hit,N.pairs,never N.drawing.erg.preserving sh pos] with z ht hp no p hl j
    refine ⟨fun hj => ?_,fun e => e ▸ ht p hl⟩
    by_contra ne
    have le := pencil_le (hp p hl a j (Ne.symm ne)).2 (ht p hl) hj
    exact no p ⟨hl,fun t => le (subset_span ⟨t,rfl⟩)⟩

/-- Whole-row minimality can be imposed once, over arbitrary stationary
extensions. This is the model in which the weld or one-port exit is made. -/
theorem dichotomy (hg : 0 < gap) : ∃ (C : Cut μ gap X) (r : ℕ), 2 ≤ r ∧
    (∀ᵐ z ∂C.law, finrank k ((C.model M).carrier z) = r) ∧
    (Broad (C.model M) (r-1) ∨ ∃ B : Cut C.law gap C.Y, Nonempty (Hyper (B.model (C.model M)) r)) := by
  obtain ⟨C,r,rank,minimal⟩ := minimize M
  refine ⟨C,r,(C.model M).two_le (rank.mono fun _ h => h.le),rank,?_⟩
  by_cases hb : Broad (C.model M) (r-1)
  · exact Or.inl hb
  · obtain ⟨B,lt⟩ | exit := descend (C.model M) hg rank hb
    · have le := minimal (C.comp B) (r-1) (lt.mono fun _ h => Nat.le_pred_of_lt h)
      have := (C.model M).two_le (rank.mono fun _ h => h.le); omega
    · exact Or.inr exit
end

/-! ## Affine chart on the three outside ports -/
section
variable {v w u : V k m}

theorem ray_symm (h : RayEq v w) : RayEq w v := by obtain ⟨a,rfl⟩ := h; exact ⟨a⁻¹,by simp [smul_smul]⟩
theorem ray_trans (h : RayEq u v) (e : RayEq v w) : RayEq u w := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := e; exact ⟨a*b,by simp only [Units.val_mul,smul_smul]⟩
theorem ray_map (T : V k m ≃ₗ[k] V k m) (h : RayEq v w) : RayEq (T v) (T w) := by
  obtain ⟨a,rfl⟩ := h; exact ⟨a,T.map_smul _ _⟩

def aff (f : V k m →ₗ[k] k) (v : V k m) := (f v)⁻¹ • v

theorem aff_ray {f : V k m →ₗ[k] k} (h : f v ≠ 0) : RayEq (aff f v) v := ⟨(Units.mk0 _ h)⁻¹,rfl⟩
theorem aff_named {f : V k m →ₗ[k] k} (h : RayEq v w) : aff f v = aff f w := by
  obtain ⟨a,rfl⟩ := h; simp [aff,map_smul,smul_smul]

theorem aff_one {f : V k m →ₗ[k] k} (h : f v ≠ 0) : f (aff f v) = 1 := by simp [aff,h]

/-- Normalization by a covector on the ambient chart, even if the
hyperplane is only codimension one in the (smaller) name span. -/
theorem exists_covector {S E : Flat k m} (hs : S ≤ E) (dim : finrank k S+1 = finrank k E) :
    ∃ f : V k m →ₗ[k] k, E ⊓ LinearMap.ker f = S := by
  have lt : S < E := lt_of_le_of_ne hs (fun h => by rw [h] at dim; omega)
  obtain ⟨x,hx,hn⟩ := IsConcreteLE.exists_of_lt lt
  obtain ⟨f,nz,ker⟩ := Submodule.exists_le_ker_of_notMem hn
  have strict : E ⊓ LinearMap.ker f < E := lt_of_le_of_ne inf_le_left fun h => nz (LinearMap.mem_ker.mp
    (show x ∈ E ⊓ LinearMap.ker f from h.symm ▸ hx).2)
  refine ⟨f,(Submodule.eq_of_le_of_finrank_le (le_inf hs ker) ?_).symm⟩
  have := Submodule.finrank_lt_finrank_of_lt strict; omega

/-- A projectively invariant finite-coordinate test; `A,B,C` here are
row-local scaffolding, **not** the final named labels. -/
def Frame (v : Role → V k m) (α : k) := ∃ A B C : V k m, RayEq A (v 0) ∧ RayEq B (v 1) ∧ RayEq C (v 2) ∧
  RayEq (B-A) (v 3) ∧ C = α • A + (1-α) • B

private theorem map_frame {v w : Role → V k m} {α : k} (T : V k m ≃ₗ[k] V k m) (hw : ∀ i, RayEq (w i) (T (v i))) :
    Frame v α → Frame w α := by
  rintro ⟨A,B,C,hA,hB,hC,hD,hE⟩
  refine ⟨T A,T B,T C,ray_trans (ray_map T hA) (ray_symm (hw _)),ray_trans (ray_map T hB) (ray_symm (hw _)),
    ray_trans (ray_map T hC) (ray_symm (hw _)),?_,by rw [hE,map_add,map_smul,map_smul]⟩
  rw [← map_sub]; exact ray_trans (ray_map T hD) (ray_symm (hw _))

theorem frame_iff {v w : Role → V k m} {α : k} (T : V k m ≃ₗ[k] V k m) (hw : ∀ i, RayEq (w i) (T (v i))) :
    Frame w α ↔ Frame v α := ⟨map_frame T.symm (fun i => ray_symm (by simpa using ray_map T.symm (hw i))),map_frame T hw⟩

/-- A projective row test becomes one affine interpolation and one *ray*
of differences on the actual externally normalized names. -/
theorem Frame.read {v : Role → V k m} {α : k} (h : Frame v α) (f : V k m →ₗ[k] k) (h0 : f (v 0) ≠ 0) (hd : f (v 3) = 0) :
    aff f (v 2) = α • aff f (v 0) + (1-α) • aff f (v 1) ∧ RayEq (aff f (v 1) - aff f (v 0)) (v 3) := by
  obtain ⟨A,B,C,hA,hB,hC,hD,hE⟩ := h
  rw [← aff_named hA,← aff_named hB,← aff_named hC]
  have hn : f A ≠ 0 := fun e => h0 (LinearMap.mem_ker.mp ((ray_mem_iff hA _).1 (LinearMap.mem_ker.mpr e)))
  have eqB : f B = f A := sub_eq_zero.mp (by rw [← map_sub]; exact LinearMap.mem_ker.mp ((ray_mem_iff hD _).2 (LinearMap.mem_ker.mpr hd)))
  have eqC : f C = f A := by rw [hE,map_add,map_smul,map_smul,eqB]; simp only [smul_eq_mul]; ring
  unfold aff; rw [eqC,eqB]; constructor
  · rw [hE,smul_add,smul_comm (f A)⁻¹ α,smul_comm (f A)⁻¹ (1-α)]
  · rw [← smul_sub]; exact ray_trans (show RayEq ((f A)⁻¹ • (B-A)) (B-A) from ⟨(Units.mk0 _ hn)⁻¹,rfl⟩) hD

/-- Every actual four-ray pencil in the indicated stratum passes a test with
nondegenerate coefficient. Proved over `k`, not in a quotient of ray names. -/
theorem exists_frame {v : Role → V k m} {P : Flat k m} (pair : ∀ i j : Role, i ≠ j →
    LinearIndependent k ![v i,v j] ∧ P = span k (Set.range ![v i,v j])) (mem : ∀ i, v i ∈ P)
    (f : V k m →ₗ[k] k) (outside : ∀ i : Role, i ≠ 3 → f (v i) ≠ 0) (inside : f (v 3) = 0) :
    ∃ α : k, α ≠ 0 ∧ 1-α ≠ 0 ∧ Frame v α := by
  let w i := aff f (v i)
  have one (i : Role) (hi : i ≠ 3) : f (w i) = 1 := aff_one (outside i hi)
  have ray (i : Role) (hi : i ≠ 3) : RayEq (w i) (v i) := aff_ray (outside i hi)
  have wm (i : Role) : w i ∈ P := P.smul_mem _ (mem i)
  have repr (i j : Role) (ne : i ≠ j) (x : V k m) (hx : x ∈ P) : ∃ l r : k, l • v i + r • v j = x := by
    rw [(pair i j ne).2,Matrix.range_cons_cons_empty] at hx; exact mem_span_pair.mp hx
  have diff (i j : Role) (ne : i ≠ j) (hi : i ≠ 3) (hj : j ≠ 3) : w i ≠ w j := by
    intro h
    obtain ⟨c,hc⟩ := ray_trans (ray_symm (ray i hi)) (h ▸ ray j hj : RayEq (w i) (v j))
    have li := (pair j i ne.symm).1
    exact (LinearIndependent.pair_iff' (by simpa using li.ne_zero (0 : Fin 2))).mp li c hc.symm
  obtain ⟨u,t,he⟩ := repr 0 3 (by decide) (w 1-w 0) (P.sub_mem (wm 1) (wm 0))
  have hv : u = 0 := by
    have h := congrArg f he; simp only [map_add,map_smul,map_sub,one 1 (by decide),one 0 (by decide),inside,smul_eq_mul,mul_zero,add_zero,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (outside _ (by decide))
  rw [hv,zero_smul,zero_add] at he
  have ht : t ≠ 0 := fun h => diff 1 0 (by decide) (by decide) (by decide) (sub_eq_zero.mp (by simpa [h] using he.symm))
  obtain ⟨l,r,h⟩ := repr 0 1 (by decide) (w 2) (wm 2)
  let α := l*f (v 0); let β := r*f (v 1)
  have sum : α+β = 1 := by simpa only [α,β,map_add,map_smul,smul_eq_mul,one 2 (by decide)] using congrArg f h
  have eqn : w 2 = α • w 0 + β • w 1 := by
    simp only [w,aff,α,β,smul_smul,mul_assoc,mul_inv_cancel₀ (outside 0 (by decide)),mul_inv_cancel₀ (outside 1 (by decide)),mul_one]; exact h.symm
  have ha : α ≠ 0 := by
    intro e; have : β = 1 := by linear_combination sum - e
    exact diff 2 1 (by decide) (by decide) (by decide) (by simpa [e,this] using eqn)
  have hb : β ≠ 0 := by
    intro e; have : α = 1 := by linear_combination sum - e
    exact diff 2 0 (by decide) (by decide) (by decide) (by simpa [e,this] using eqn)
  have hβ : 1-α = β := by linear_combination -sum
  exact ⟨α,ha,hβ ▸ hb,w 0,w 1,w 2,ray 0 (by decide),ray 1 (by decide),ray 2 (by decide),⟨Units.mk0 t ht,he.symm⟩,hβ ▸ eqn⟩
end

/-! ## Freeze the ordered outsider fraction on positive true rows -/
section
variable [Countable k] {M : Model k m μ gap X}

abbrev slots (q : Flag → V k m) (σ : Equiv.Perm Role) (p : Cell) (i : Role) := q (p,σ i)

omit [Countable k] in
theorem Hyper.covector (H : Hyper M r) : ∀ᵐ z ∂μ, ∃ f : V k m →ₗ[k] k, M.carrier z ⊓ LinearMap.ker f = H.space z ∧
    ∀ p, (X z).live p = true → ∀ a : Role, f (M.q z (p,a)) = 0 ↔ a = H.port := by
  filter_upwards [H.codim,H.rank,H.one,H.sub] with z dim hr one sub
  obtain ⟨f,hf⟩ := exists_covector sub (dim.trans hr.symm); refine ⟨f,hf,fun p hp a => ?_⟩
  rw [← one p hp,← hf]; exact ⟨fun e => ⟨mem_rowSpan (q := M.q z) (p := p) hp (mem_univ a),e⟩,And.right⟩

/-- All good-row tests are intrinsic; changing chart cannot bias the chosen
fraction. Countability enters in freezing *one coefficient across scales*. -/
def At (M : Model k m μ gap X) (σ : Equiv.Perm Role) (α : k) (z : Ω) (p : Cell) :=
  (X z).live p = true ∧ Frame (slots (M.q z) σ p) α

theorem measurable_at (σ : Equiv.Perm Role) (α : k) (p : Cell) : Measurable fun z => At M σ α z p :=
  (((measurable_pi_apply p).comp M.measurable_live).eq_const true).and ((measurable_of_countable (fun v : Role → V k m => Frame v α)).comp
    (Measurable.of_eval fun j => M.read (p,σ j)))

omit [Countable k] in
theorem at_move (σ : Equiv.Perm Role) (α : k) (g : Cell) : ∀ᵐ z ∂μ, ∀ p, At M σ α (g +ᵥ z) p ↔ At M σ α z (g+p) := by
  filter_upwards [M.transport g,M.drawing.equivariant g] with z h hx p
  unfold At; rw [hx,Code.shift_live]; exact and_congr_right fun _ => frame_iff (M.move g z) (fun j => h (p,σ j))

variable [IsProbabilityMeasure μ]

theorem freeze (H : Hyper M r) : ∃ (σ : Equiv.Perm Role) (α : k), σ 3 = H.port ∧ α ≠ 0 ∧ 1-α ≠ 0 ∧
    0 < μ.real {z | At M σ α z 0} := by
  let σ := Equiv.swap (3 : Role) H.port
  have ed : σ 3 = H.port := Equiv.swap_apply_left ..
  let E (t : {x : k // x ≠ 0 ∧ 1-x ≠ 0}) := {z | At M σ t.val z 0}
  have any : ∀ᵐ z ∂μ, (X z).live 0 = true → ∃ t, z ∈ E t := by
    filter_upwards [H.covector,M.pairs] with z ⟨f,_,hf⟩ pair hl
    obtain ⟨α,ha,hb,fr⟩ := exists_frame (v := slots (M.q z) σ 0) (P := pencil (M.q z) 0)
      (fun i j hij => pair 0 hl (σ i) (σ j) (σ.injective.ne hij)) (fun i => subset_span ⟨σ i,rfl⟩) f
      (fun i ne h => ne (σ.injective (((hf 0 hl (σ i)).1 h).trans ed.symm))) ((hf 0 hl _).2 ed)
    exact ⟨⟨α,ha,hb⟩,hl,fr⟩
  obtain ⟨⟨α,ha,hb⟩,h⟩ := M.drawing.positive_member E any
  exact ⟨σ,α,ed,ha,hb,ENNReal.toReal_pos h (measure_ne_top _ _)⟩

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω]

def calibratedCut (σ : Equiv.Perm Role) (α : k) (mass : 0 < μ.real {z | At M σ α z 0}) :=
  rowCut M (fun p => measurable_at σ α p) (at_move σ α) (.of_forall fun _ _ h => h.1) mass

omit [StandardBorelSpace Ω] in
/-- A dense finite crop with linear name budget on an arbitrarily specified
conull locus. The constants do not depend on the radius or the null set. -/
theorem dense_crops (D : IsDrawing μ gap X) (hg : 0 < gap) : ∃ δ > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ G : Ω → Prop, (∀ᵐ z ∂μ, G z) → ∃ z, G z ∧ ∃ P : Finset Cell, P ⊆ Core.liveRows n (X z) ∧
    δ*n^2 ≤ (P.card:ℝ) ∧ ((Core.names (Core.table n (X z)) P).card:ℝ) ≤ B*n := by
  obtain ⟨Q⟩ := Core.exists_source D hg
  refine ⟨_,mul_pos (by norm_num : (0:ℝ) < 2) D.active,_,Q.B_pos,?_⟩
  filter_upwards [Q.expected] with n hn G hG
  have hi := Core.integrable_card (μ := μ) (Q.measurable_cells n) fun z => card_le_card ((Q.sub_liveRows n z).trans (filter_subset ..))
  obtain ⟨z,h,le⟩ := exists_notMem_null_integral_le hi (ae_iff.mp hG)
  exact ⟨z,not_not.mp h,Q.cells n z,Q.sub_liveRows n z,hn.trans le,Q.width n z⟩
end

/-! ## Adapter for the stationary arithmetic chart -/

variable [Countable k] [IsProbabilityMeasure μ]

def ofChart (L : Law k μ gap X m) : Model k m μ gap X where
  drawing := L.drawing
  q z := (L.view z).q
  read := L.measurable_q
  move g z := glEquiv (L.lift g z)
  transport g := L.motion g
  names := L.geometry.mono fun z H i j hi hj => ⟨fun ⟨u,e⟩ => H.distinct hi hj u e,fun e => ⟨1,by simp [H.named e]⟩⟩
  pairs := (L.geometry.and L.drawing.valid).mono fun _ ⟨H,hv⟩ p hp a b h => ⟨H.pair_independent hv hp h,H.span_pair hp a b h⟩
  centers := by
    filter_upwards [L.geometry,L.drawing.valid,L.drawing.liftable] with z H v lift p t hp ht eqn
    have ex (a : Role) := (H.mem_pencil_iff v ht (i := (p,a)) hp).mp (by change _ ∈ pencil (L.view z).q t; rw [← eqn]; exact subset_span ⟨a,rfl⟩)
    obtain ⟨b,hb⟩ := ex 0; obtain ⟨c,hc⟩ := ex 1
    exact eq_of_two lift hp ht (by decide : (0 : Role) ≠ 1) (v.nameLaw.same_rev hb) (v.nameLaw.same_rev hc)

/-- The active pencil also bounds the dimension of the ambient chart. -/
theorem chart_two_le (L : Law k μ gap X m) : 2 ≤ m :=
  (ofChart L).two_le (.of_forall fun _ => (Submodule.finrank_le _).trans_eq (finrank_fin_fun k))
end E101.Camera.Breadth
