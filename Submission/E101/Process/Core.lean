/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Linear.Motion
public import Submission.E101.Stationary.Keep

@[expose] public noncomputable section

/-! # Spatial crops of one parent drawing

`[-n,n)²` indexes whole unit tiles of the closed physical square of radius `n`.
The finite incidence table stores *parent name representatives*, which need not
be in the window. Empty tiles are never included in the initial row set.
-/
namespace E101.Process.Core
open Finset MeasureTheory Filter Motion
open scoped Classical ENNReal

def axis (n : ℕ) : Finset ℤ := Ico (-(n : ℤ)) (n : ℤ)
def square (n : ℕ) : Finset Cell := axis n ×ˢ axis n

@[simp] theorem card_square (n : ℕ) : (square n).card = (2*n)^2 := by
  rw [square, card_product, axis, Int.card_Ico, sq]; congr 1 <;> omega

theorem square_sub_root (n : ℕ) : square n ⊆ rootWindow n := by
  have ax : axis n ⊆ rootAxis n := fun p hp => by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hp; apply mem_Icc.mpr; constructor <;> omega
  exact product_subset_product ax ax

/-- Includes unit-tile offsets equal to `1` in a limit code. -/
theorem pos_bounds (x : Code) {n : ℕ} {p : Cell} (hp : p ∈ square n) :
    |(x.pos p).1| ≤ n ∧ |(x.pos p).2| ≤ n := by
  have ax {k : ℤ} (hk : k ∈ axis n) (u : UnitSeg) : |(k : ℝ) + u| ≤ n := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    have h₁ : -(n : ℝ) ≤ k := by exact_mod_cast lo
    have h₂ : (k : ℝ) + 1 ≤ n := by exact_mod_cast (show k+1 ≤ (n : ℤ) by omega)
    exact abs_le.mpr ⟨by linarith [u.property.1], by linarith [u.property.2]⟩
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  exact ⟨ax h₁ (x.1 p).2.1.1, ax h₂ (x.1 p).2.1.2⟩

theorem speed_bound (x : Code) (i : Flag) : |x.vel i| ≤ 1 := abs_le.mpr ((x.1 i.1).2.2 i.2).property

theorem off_bound (x : Code) {n : ℕ} {p : Cell} (hp : p ∈ square n) (j : Role) :
    |x.off (p,j)| ≤ 2*(n : ℝ) := by
  obtain ⟨ht,hy⟩ := pos_bounds x hp
  calc _ ≤ |(x.pos p).2| + |x.vel (p,j) * (x.pos p).1| := abs_sub _ _
       _ ≤ n + 1*(n : ℝ) := by rw [abs_mul]; gcongr; exact speed_bound x _
       _ = _ := by ring

def liveRows (n : ℕ) (x : Code) : Finset Cell := (square n).filter fun p => x.live p = true

@[simp] theorem mem_liveRows {n : ℕ} {x : Code} {p : Cell} :
    p ∈ liveRows n x ↔ p ∈ square n ∧ x.live p = true := mem_filter

@[fun_prop] theorem measurable_liveRows (n : ℕ) : Measurable (liveRows n) := by
  apply measurable_finset_iff.mpr; intro p; simp only [mem_liveRows]; fun_prop (disch := measurability)

/-- A discrete finite incidence record. Its second projection is a name, not a
pair of real line parameters. Only live rows will be tested in this record. -/
abbrev Table := Finset (Cell × Flag)

def table (n : ℕ) (x : Code) : Table :=
  ((square n) ×ˢ (univ : Finset Role)).image fun i => (i.1, repOf x i)

@[simp] theorem mem_table {n : ℕ} {x : Code} {p : Cell} {i : Flag} :
    (p,i) ∈ table n x ↔ p ∈ square n ∧ ∃ j : Role, repOf x (p,j) = i := by
  constructor
  · rintro h; obtain ⟨⟨q,j⟩, hq, e⟩ := mem_image.mp h
    cases e; exact ⟨(mem_product.mp hq).1, j, rfl⟩
  · rintro ⟨hp,j,rfl⟩; exact mem_image.mpr ⟨(p,j),mem_product.mpr ⟨hp,mem_univ _⟩,rfl⟩

@[fun_prop] theorem measurable_table (n : ℕ) : Measurable (table n) := by
  apply measurable_finset_iff.mpr; rintro ⟨p,i⟩; simp only [mem_table]; fun_prop

/-- Distinct whole names incident to the supplied row subset. -/
def names (E : Table) (S : Finset Cell) : Finset Flag := (E.filter fun e => e.1 ∈ S).image Prod.snd

theorem mem_names {E : Table} {S : Finset Cell} {i : Flag} :
    i ∈ names E S ↔ ∃ p ∈ S, (p,i) ∈ E := by
  constructor
  · intro h; obtain ⟨⟨p,j⟩, hp, rfl⟩ := mem_image.mp h
    exact ⟨p,(mem_filter.mp hp).2,(mem_filter.mp hp).1⟩
  · rintro ⟨p,hp,he⟩; exact mem_image.mpr ⟨(p,i),mem_filter.mpr ⟨he,hp⟩,rfl⟩

theorem names_mono (E : Table) {S T : Finset Cell} (h : S ⊆ T) : names E S ⊆ names E T := by
  intro i hi; obtain ⟨p,hp,he⟩ := mem_names.mp hi; exact mem_names.mpr ⟨p,h hp,he⟩

@[simp] theorem names_empty (E : Table) : names E ∅ = ∅ := by simp [names]

def hits (E : Table) (S : Finset Cell) (i : Flag) := S.filter fun p => (p,i) ∈ E

@[simp] theorem mem_hits {E : Table} {S : Finset Cell} {p : Cell} {i : Flag} :
    p ∈ hits E S i ↔ p ∈ S ∧ (p,i) ∈ E := mem_filter

def whole (n : ℕ) (x : Code) : Finset Flag := names (table n x) (liveRows n x)

/-! ## First moments in a spatial square -/

section
def bins (n : ℕ) := Finset.Ico (-2*(n : ℤ)) (2*(n : ℤ)+1)
@[simp] theorem bins_card (n : ℕ) : (bins n).card = 4*n+1 := by rw [bins,Int.card_Ico]; omega

def bin (k : ℤ) (x : Code) := unitStrip x k (fun _ => 1)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrable_card [IsFiniteMeasure μ] {α : Type*} [Countable α] {S : Ω → Finset α}
    (hS : Measurable S) {m : ℕ} (hm : ∀ z, (S z).card ≤ m) : Integrable (fun z => ((S z).card : ℝ)) μ := by
  apply (integrable_const (m : ℝ)).mono'
    ((measurable_of_countable (f := fun s : Finset α => (s.card : ℝ))).comp hS).aestronglyMeasurable
  exact .of_forall fun z => by simpa only [Function.comp_apply,Real.norm_natCast] using (Nat.cast_le (α := ℝ)).mpr (hm z)

variable [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {gap : ℝ} {X : Ω → Code}
    (D : IsDrawing μ gap X)
include D

theorem integral_shift (g : Cell) (F : Code → ℝ) :
    (∫ z, F (Code.shift g (X z)) ∂μ) = ∫ z, F (X z) ∂μ := by
  exact (integral_congr_ae ((D.equivariant g).mono fun _ he => congrArg F he.symm)).trans
    ((D.erg.preserving g).integral_comp (MeasurableEquiv.vadd g).measurableEmbedding (fun z => F (X z)))

omit [MeasurableConstVAdd Cell Ω] in
theorem bin_moment (k : ℤ) : (∀ᵐ z ∂μ, bin k (X z) < ∞) ∧ Integrable (fun z => (bin k (X z)).toReal) μ :=
  unitStrip_firstMoment D.measurable k (fun _ => measurable_const) (.of_forall fun _ _ => le_rfl)
    ENNReal.one_lt_top (D.moment _)

theorem integral_bin (k : ℤ) : (∫ z, (bin k (X z)).toReal ∂μ) = ∫ z, (bin 0 (X z)).toReal ∂μ := by
  rw [← integral_shift D (0,k) (fun x => (bin 0 x).toReal)]
  apply integral_congr_ae; filter_upwards [D.valid] with z hz
  have eq := unitStrip_shift_vertical hz.nameLaw k 0 (u := fun _ => 1) (w := fun _ => 1) (fun _ => rfl)
  simpa only [zero_add,bin] using congrArg ENNReal.toReal eq.symm

/-- The mean of the *entire* covering slab (also counting unused-in-crop
names) is exactly `(4n+1)` times the unit-bin mean. -/
theorem integral_bins (n : ℕ) :
    (∫ z, ∑ k ∈ bins n, (bin k (X z)).toReal ∂μ) = (4*(n : ℝ)+1) * ∫ z, (bin 0 (X z)).toReal ∂μ := by
  rw [integral_finsetSum _ (fun k _ => (bin_moment D k).2)]
  simp only [integral_bin D,sum_const,nsmul_eq_mul,bins_card]; push_cast; rfl

/-- One bit per tile is the packing bound. By stationarity its mean is the
root activity at *every* cell; independence of live bits is not needed. -/
theorem integral_liveRows [IsFiniteMeasure μ] (n : ℕ) :
    (∫ z, ((liveRows n (X z)).card : ℝ) ∂μ) = (4*(n : ℝ)^2) * ∫ z, liveAtZero (X z) ∂μ := by
  let f (p : Cell) (x : Code) := liveAtZero (Code.shift p x)
  have he (z : Ω) : ((liveRows n (X z)).card : ℝ) = ∑ p ∈ square n, f p (X z) := by
    simp [f,liveAtZero,liveRows]
  have hi (p : Cell) : Integrable (fun z => f p (X z)) μ := by
    apply (integrable_const (1 : ℝ)).mono'
      ((continuous_liveAtZero.measurable.comp (Code.measurable_shift p)).comp D.measurable).aestronglyMeasurable
    exact .of_forall fun z => by by_cases h : (X z).live p = true <;> simp [liveAtZero,h]
  simp_rw [he]; rw [integral_finsetSum _ (fun p _ => hi p)]
  simp only [f,integral_shift D,sum_const,nsmul_eq_mul,card_square]; push_cast; ring
end

/-! ## Counting even the parent lines which cross the square between witnesses -/

section
/-- A closed-square line intersection is an exact scalar Borel predicate. -/
theorem meets_iff {R : ℝ} (hR : 0 ≤ R) (o v : ℝ) :
    (∃ t : ℝ, |t| ≤ R ∧ |o+v*t| ≤ R) ↔ |o| ≤ R + |v| * R := by
  constructor
  · rintro ⟨t,ht,hy⟩
    calc |o| = |(o+v*t)-v*t| := by rw [add_sub_cancel_right]
         _ ≤ |o+v*t| + |v*t| := abs_sub ..
         _ ≤ _ := by rw [abs_mul]; gcongr
  · intro h
    by_cases ho : |o| ≤ R
    · exact ⟨0,by simpa using hR,by simpa using ho⟩
    have hv : v ≠ 0 := by rintro rfl; exact ho (by simpa using h)
    have y (b : ℝ) : o+v*((b-o)/v) = b := by field_simp; ring
    by_cases s : 0 ≤ o
    · rw [abs_of_nonneg s] at h ho
      refine ⟨(R-o)/v,?_,by rw [y,abs_of_nonneg hR]⟩
      rw [abs_div,div_le_iff₀ (abs_pos.mpr hv),abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge ho)),mul_comm]
      linarith
    · rw [abs_of_neg (lt_of_not_ge s)] at h ho
      refine ⟨(-R-o)/v,?_,by rw [y,abs_neg,abs_of_nonneg hR]⟩
      rw [abs_div,div_le_iff₀ (abs_pos.mpr hv),abs_of_nonneg (by linarith : 0 ≤ -R-o),mul_comm]
      linarith

/-- Counts distinct *used names in the entire parent*, not flags or sites in the box. -/
def crossingCount (n : ℕ) (x : Code) : ℝ≥0∞ := wireSum x fun i =>
  if |x.off i| ≤ n + |x.vel i| * n then 1 else 0

theorem crossingCount_eq (n : ℕ) (x : Code) : crossingCount n x = wireSum x (fun i =>
    if ∃ t : ℝ, |t| ≤ n ∧ |x.off i + x.vel i*t| ≤ n then 1 else 0) := by
  simp only [meets_iff n.cast_nonneg,crossingCount]

@[fun_prop] theorem measurable_crossingCount (n : ℕ) : Measurable (crossingCount n) := by
  apply measurable_wireSum measurable_id; intro i
  exact Measurable.ite (measurableSet_le (Code.measurable_off i).abs
    (measurable_const.add ((Code.measurable_vel i).abs.mul measurable_const))) measurable_const measurable_const

/-- The whole lines of all crop witnesses really do intersect the physical square. -/
theorem whole_le_crossingCount {n : ℕ} {x : Code} (h : NameLaw x) :
    ((whole n x).card : ℝ≥0∞) ≤ crossingCount n x := by
  rw [crossingCount_eq,wireSum_eq_tsum]
  apply le_trans _ (ENNReal.sum_le_tsum (whole n x))
  calc _ = ∑ _ ∈ whole n x, (1 : ℝ≥0∞) := by simp
       _ ≤ _ := by
         apply sum_le_sum; intro i hi
         obtain ⟨p,hp,he⟩ := mem_names.mp hi
         obtain ⟨hs,j,rfl⟩ := mem_table.mp he
         have hl : x.live (p,j).1 = true := (mem_liveRows.mp hp).2
         obtain ⟨_,_,hv,ho⟩ := h.same_data (h.same_repOf hl)
         obtain ⟨ht,hy⟩ := pos_bounds x hs
         have hit : ∃ t : ℝ, |t| ≤ n ∧ |x.off (p,j) + x.vel (p,j)*t| ≤ n :=
           ⟨_,ht,by simpa only [Code.off,sub_add_cancel] using hy⟩
         simp only [ite_eq_left (h.isRep_repOf hl),← hv,← ho,ite_eq_left hit,le_rfl]

def slab (n : ℕ) (x : Code) : ℝ≥0∞ := ∑ k ∈ bins n, bin k x

theorem crossingCount_le_slab (n : ℕ) (x : Code) : crossingCount n x ≤ slab n x := by
  change _ ≤ ∑ k ∈ Finset.Ico (-2*(n : ℤ)) (2*(n : ℤ)+1), unitStrip x k (fun _ => 1)
  rw [← wireStrip_Ico_eq_sum_unitStrip,wireStrip,crossingCount]
  apply wireSum_mono; intro i
  split_ifs with h inside inside
  · rfl
  · exfalso; apply inside; push_cast
    have bound := h.trans (add_le_add_right (mul_le_mul_of_nonneg_right (speed_bound x i) n.cast_nonneg) _)
    obtain ⟨lo,hi⟩ := abs_le.mp bound; constructor <;> linarith
  all_goals exact bot_le

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
    (D : IsDrawing μ gap X)
include D

theorem slab_finite (n : ℕ) : ∀ᵐ z ∂μ, slab n (X z) < ∞ := by
  filter_upwards [ae_all_iff.mpr fun k => (bin_moment D k).1] with z hz
  exact ENNReal.sum_lt_top.mpr fun i _ => hz i

private theorem real_slab (n : ℕ) : (fun z => (slab n (X z)).toReal) =ᵐ[μ]
    fun z => ∑ k ∈ bins n, (bin k (X z)).toReal := by
  filter_upwards [ae_all_iff.mpr fun k => (bin_moment D k).1] with z hz
  exact ENNReal.toReal_sum fun k _ => (hz k).ne

theorem integrable_slab (n : ℕ) : Integrable (fun z => (slab n (X z)).toReal) μ :=
  (integrable_finsetSum (bins n) (fun k _ => (bin_moment D k).2)).congr (real_slab D n).symm

theorem crossingCount_finite (n : ℕ) : ∀ᵐ z ∂μ, crossingCount n (X z) < ∞ :=
  (slab_finite D n).mono fun z hz => (crossingCount_le_slab n (X z)).trans_lt hz

theorem integrable_crossingCount (n : ℕ) : Integrable (fun z => (crossingCount n (X z)).toReal) μ := by
  apply (integrable_slab D n).mono' (((measurable_crossingCount n).comp D.measurable).ennreal_toReal.aestronglyMeasurable)
  filter_upwards [slab_finite D n] with z hz
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hz.ne (crossingCount_le_slab n (X z))

variable [MeasurableConstVAdd Cell Ω]

theorem integral_slab (n : ℕ) : (∫ z, (slab n (X z)).toReal ∂μ) =
    (4*(n : ℝ)+1) * ∫ z, (bin 0 (X z)).toReal ∂μ := (integral_congr_ae (real_slab D n)).trans (integral_bins D n)

theorem integral_crossingCount (n : ℕ) : (∫ z, (crossingCount n (X z)).toReal ∂μ) ≤
    (4*(n : ℝ)+1) * ∫ z, (bin 0 (X z)).toReal ∂μ := by
  rw [← integral_slab D]
  exact integral_mono_ae (integrable_crossingCount D n) (integrable_slab D n)
    ((slab_finite D n).mono fun z hz => ENNReal.toReal_mono hz.ne (crossingCount_le_slab n (X z)))

/-- A linear first moment even for the strengthened pre-peel oversize gate. -/
theorem exists_crossing_budget : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    (∫ z, (crossingCount n (X z)).toReal ∂μ) ≤ K*n := by
  let u := ∫ z, (bin 0 (X z)).toReal ∂μ
  have hu : 0 ≤ u := integral_nonneg fun _ => ENNReal.toReal_nonneg
  refine ⟨5*u+1,by positivity,fun n hn => (integral_crossingCount D n).trans ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  change (4*(n : ℝ)+1)*u ≤ _; nlinarith [mul_nonneg (sub_nonneg.mpr hn') hu]
end

/-! ## Measurable peeling in the actual finite incidence table -/

/-- A complete pruning trace on one and the same parent incidence table. -/
inductive Peels (E : Table) (d : ℝ) : Finset Cell → Finset Cell → Prop
  | done (S) (rich : ∀ i ∈ names E S, d ≤ ((hits E S i).card : ℝ)) : Peels E d S S
  | drop {S T i} (used : i ∈ names E S) (low : ((hits E S i).card : ℝ) < d)
      (rest : Peels E d (S \ hits E S i) T) : Peels E d S T

theorem exists_peels (E : Table) (d : ℝ) (S : Finset Cell) : ∃ T, Peels E d S T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ i ∈ names E S, d ≤ ((hits E S i).card : ℝ)
    · exact ⟨S,.done S h⟩
    · push Not at h
      obtain ⟨i,hi,low⟩ := h
      obtain ⟨p,hp,he⟩ := mem_names.mp hi
      obtain ⟨T,hT⟩ := ih _ (sdiff_ssubset (filter_subset _ _) ⟨p,mem_hits.mpr ⟨hp,he⟩⟩)
      exact ⟨T,.drop hi low hT⟩

def peel (E : Table) (d : ℝ) (S : Finset Cell) : Finset Cell := (exists_peels E d S).choose

theorem peel_trace (E : Table) (d : ℝ) (S : Finset Cell) : Peels E d S (peel E d S) :=
  (exists_peels E d S).choose_spec

private theorem names_drop {E : Table} {S : Finset Cell} {i : Flag} (hi : i ∈ names E S) :
    (names E (S \ hits E S i)).card < (names E S).card := by
  apply card_lt_card; apply ssubset_iff_subset_ne.mpr
  refine ⟨names_mono E sdiff_subset, fun eq => ?_⟩
  obtain ⟨p,hp,he⟩ := mem_names.mp (eq ▸ hi : i ∈ names E (S \ hits E S i))
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp; exact h₂ (mem_hits.mpr ⟨h₁,he⟩)

theorem Peels.bounds {E d S T} (h : Peels E d S T) (hd : 0 ≤ d) :
    T ⊆ S ∧ (∀ i ∈ names E T, d ≤ ((hits E T i).card : ℝ)) ∧
    (S.card : ℝ) ≤ T.card + d * (names E S).card := by
  induction h with
  | done S rich => exact ⟨Subset.rfl,rich,le_add_of_nonneg_right (by positivity)⟩
  | @drop S T i used low rest ih =>
    obtain ⟨hs,hr,hl⟩ := ih
    refine ⟨hs.trans sdiff_subset,hr,?_⟩
    have h₁ : ((S \ hits E S i).card : ℝ) + (hits E S i).card = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ _ : hits E S i ⊆ S)
    have h₂ : ((names E (S \ hits E S i)).card : ℝ) + 1 ≤ (names E S).card := by
      exact_mod_cast Nat.succ_le_of_lt (names_drop used)
    linarith [mul_le_mul_of_nonneg_left h₂ hd]

/-- The gate is tested *before* peeling, on all used parent lines meeting the
closed physical square (even without a witness in it). Infinite counts do
not pass by the `toReal ∞ = 0` convention. -/
def Pass (gap B θ : ℝ) (n : ℕ) (x : Code) : Prop :=
  Valid gap x ∧ 8 ≤ θ*n ∧ crossingCount n x < ∞ ∧ (crossingCount n x).toReal ≤ B*n

theorem measurableSet_pass (gap B θ : ℝ) (n : ℕ) : MeasurableSet {x | Pass gap B θ n x} :=
  (isClosed_valid gap).measurableSet.inter <| (MeasurableSet.const _).inter <|
    (measurableSet_lt (measurable_crossingCount n) measurable_const).inter
    (measurableSet_le (measurable_crossingCount n).ennreal_toReal measurable_const)

def crop (gap B θ : ℝ) (n : ℕ) (x : Code) : Finset Cell :=
  if Pass gap B θ n x then peel (table n x) (θ*n) (liveRows n x) else ∅

theorem crop_of_fail {gap B θ : ℝ} {n : ℕ} {x : Code} (h : ¬Pass gap B θ n x) :
    crop gap B θ n x = ∅ := ite_eq_right h

@[fun_prop] theorem measurable_crop (gap B θ : ℝ) (n : ℕ) : Measurable (crop gap B θ n) :=
  Measurable.ite (measurableSet_pass ..)
    ((measurable_of_countable (f := fun a : Table × Finset Cell => peel a.1 (θ*n) a.2)).comp
      ((measurable_table n).prodMk (measurable_liveRows n))) measurable_const

theorem crop_sub {gap B θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) (x : Code) : crop gap B θ n x ⊆ liveRows n x := by
  rw [crop]; split_ifs
  · exact ((peel_trace ..).bounds (mul_nonneg hθ n.cast_nonneg)).1
  · exact empty_subset _

theorem crop_rich {gap B θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) (x : Code) :
    ∀ i ∈ names (table n x) (crop gap B θ n x),
      θ*n ≤ ((hits (table n x) (crop gap B θ n x) i).card : ℝ) := by
  rw [crop]; split_ifs
  · exact ((peel_trace ..).bounds (mul_nonneg hθ n.cast_nonneg)).2.1
  · simp

theorem crop_name_bound {gap B θ : ℝ} (hB : 0 ≤ B) (hθ : 0 ≤ θ) (n : ℕ) (x : Code) :
    ((names (table n x) (crop gap B θ n x)).card : ℝ) ≤ B*n := by
  by_cases h : Pass gap B θ n x
  · apply (Nat.cast_le.mpr (card_le_card (names_mono _ (crop_sub hθ ..)))).trans
    apply le_trans _ h.2.2.2
    simpa only [ENNReal.toReal_natCast,whole] using ENNReal.toReal_mono h.2.2.1.ne (whole_le_crossingCount h.1.nameLaw)
  · rw [crop_of_fail h,names_empty,card_empty,Nat.cast_zero]; positivity

/-- Markov charging without conditioning the base: on an oversized sample even
throwing away every row costs at most `(4/B)*n` times its whole-name count. -/
theorem crop_charge {gap B θ : ℝ} (hB : 0 < B) (hθ : 0 ≤ θ) {n : ℕ} {x : Code}
    (hx : Valid gap x) (h8 : 8 ≤ θ*n) (hf : crossingCount n x < ∞) :
    ((liveRows n x).card : ℝ) ≤ (crop gap B θ n x).card + ((θ + 4/B)*n) * (crossingCount n x).toReal := by
  let m := (crossingCount n x).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hn : ((whole n x).card : ℝ) ≤ m := by
    simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono hf.ne (whole_le_crossingCount hx.nameLaw)
  by_cases h : m ≤ B*n
  · have hp : Pass gap B θ n x := ⟨hx,h8,hf,h⟩
    rw [crop,ite_eq_left hp]
    apply ((peel_trace (table n x) (θ*n) (liveRows n x)).bounds (mul_nonneg hθ n.cast_nonneg)).2.2.trans
    apply add_le_add_right
    calc θ*n*((whole n x).card : ℝ) ≤ θ*n*m := mul_le_mul_of_nonneg_left hn (by positivity)
         _ ≤ ((θ+4/B)*n)*m := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have hs : ((liveRows n x).card : ℝ) ≤ 4*(n : ℝ)^2 := by
      calc _ ≤ ((square n).card : ℝ) := Nat.cast_le.mpr (card_filter_le ..)
           _ = _ := by rw [card_square]; push_cast; ring
    change _ ≤ _ + ((θ + 4/B)*n)*m
    have he : (4/B * (n : ℝ)) * (B*n) = 4*(n : ℝ)^2 := by field_simp
    have hm' := mul_le_mul_of_nonneg_left (le_of_not_ge h) (show 0 ≤ 4/B * (n : ℝ) by positivity)
    rw [he] at hm'
    nlinarith only [hs,hm',mul_nonneg (mul_nonneg hθ n.cast_nonneg) hm,
      Nat.cast_nonneg (α := ℝ) (crop gap B θ n x).card]

/-! ## A positive-density finite source, without conditioning the base -/

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} (D : IsDrawing μ gap X)
include D

theorem integral_charge {B θ : ℝ} (hB : 0 < B) (hθ : 0 ≤ θ) {n : ℕ} (h8 : 8 ≤ θ*n) :
    (4*(n : ℝ)^2) * (∫ z, liveAtZero (X z) ∂μ) ≤ (∫ z, ((crop gap B θ n (X z)).card : ℝ) ∂μ) +
      ((θ + 4/B)*n) * ∫ z, (crossingCount n (X z)).toReal ∂μ := by
  have hW (z : Ω) := card_le_card (filter_subset _ _ : liveRows n (X z) ⊆ square n)
  have hL := integrable_card (μ := μ) ((measurable_liveRows n).comp D.measurable) hW
  have hC := integrable_card (μ := μ) ((measurable_crop gap B θ n).comp D.measurable)
    (fun z => (card_le_card (crop_sub hθ n (X z))).trans (hW z))
  have hN := integrable_crossingCount D n
  simp only [Function.comp_apply] at hL hC
  rw [← integral_liveRows D,← integral_const_mul,← integral_add hC (hN.const_mul _)]
  apply integral_mono_ae hL (hC.add (hN.const_mul _))
  filter_upwards [D.valid,crossingCount_finite D n] with z hx hf using crop_charge hB hθ hx h8 hf

/-- In fact *all sufficiently large* radii retain in expectation at least
half of the original activity times the square's area. -/
theorem exists_dense_crops : ∃ B : ℝ, 0 < B ∧ ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ n : ℕ in atTop,
    (2*(∫ z, liveAtZero (X z) ∂μ)) * (n : ℝ)^2 ≤ ∫ z, ((crop gap B θ n (X z)).card : ℝ) ∂μ := by
  obtain ⟨K,hK,hN⟩ := exists_crossing_budget D
  let ρ := ∫ z, liveAtZero (X z) ∂μ
  have hρ : 0 < ρ := D.active
  let B := 4*K/ρ; let θ := ρ/K
  have hB : 0 < B := div_pos (by positivity) hρ
  have hθ : 0 < θ := div_pos hρ hK
  refine ⟨B,hB,θ,hθ,?_⟩
  have grow : Tendsto (fun n : ℕ => θ*(n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hθ
  filter_upwards [eventually_ge_atTop 1, grow.eventually_ge_atTop 8] with n hn h8
  have h := integral_charge D hB hθ.le h8
  have hm := mul_le_mul_of_nonneg_left (hN n hn) (show 0 ≤ (θ+4/B)*(n : ℝ) by positivity)
  have he : ((θ+4/B)*n)*(K*n) = 2*ρ*(n : ℝ)^2 := by dsimp [θ,B]; field_simp; ring
  rw [he] at hm
  change (4*(n : ℝ)^2)*ρ ≤ _ at h
  linarith only [h,hm]
end

/-! ## The four-column labelling and its translations -/

section
variable {n : ℕ} {gap : ℝ} {x : Code} {S : Finset Cell} (hx : Valid gap x) (hS : S ⊆ liveRows n x)

/-- Four distinct whole names at each retained row. -/
def label (s : S) : Role ↪ names (table n x) S where
  toFun j := ⟨repOf x (s,j), mem_names.mpr ⟨s,s.property,
    mem_table.mpr ⟨(mem_liveRows.mp (hS s.property)).1,j,rfl⟩⟩⟩
  inj' a b e := by
    have hl := (mem_liveRows.mp (hS s.property)).2
    exact (hx.same_at_live s hl a b).mp <| (hx.nameLaw.same_iff_repOf_eq
      (i := ((s : Cell),a)) (j := ((s : Cell),b)) hl hl).mpr (congrArg Subtype.val e)

@[simp] theorem label_val (s : S) (j : Role) : (label hx hS s j : Flag) = repOf x (s,j) := rfl

theorem mem_range_label (p : S) (i : names (table n x) S) :
    i ∈ Set.range (label hx hS p) ↔ ((p : Cell),(i : Flag)) ∈ table n x := by
  constructor
  · rintro ⟨j,rfl⟩; exact mem_table.mpr ⟨(mem_liveRows.mp (hS p.property)).1,j,rfl⟩
  · intro h; obtain ⟨_,j,hj⟩ := mem_table.mp h; exact ⟨j,Subtype.ext hj⟩

/-- The Gram degree counts *sites*, with no factor of four or multiplicity
from the occurrence flags of a name. -/
theorem marks_card (i : names (table n x) S) :
    (Gram.marks (label hx hS) i).card = (hits (table n x) S i).card := by
  have he : (Gram.marks (label hx hS) i).image Subtype.val = hits (table n x) S i := by
    ext p; constructor
    · intro h; obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact mem_hits.mpr ⟨q.property,(mem_range_label hx hS q i).mp ((Gram.mem_marks _).mp hq)⟩
    · intro h; obtain ⟨hp,he⟩ := mem_hits.mp h
      exact mem_image.mpr ⟨⟨p,hp⟩,(Gram.mem_marks _).mpr ((mem_range_label hx hS ⟨p,hp⟩ i).mpr he),rfl⟩
  rw [← he,card_image_of_injective _ Subtype.val_injective]

/-- One finite table in the translated *full parent*, for any lattice root. -/
def flagCore (g : Cell) : FlagCore (Code.shift g x) (label hx hS) where
  cell s := -g + (s : Cell)
  wire i := Code.moveFlag (-g) i
  live s := by simpa only [Code.shift_live,add_neg_cancel_left] using (mem_liveRows.mp (hS s.property)).2
  same s j := by
    simpa only [Code.shift_same, Code.moveFlag, add_neg_cancel_left, label_val, Prod.eta] using
      hx.nameLaw.same_repOf (i := ((s : Cell),j)) (mem_liveRows.mp (hS s.property)).2

@[simp] theorem core_speed (g : Cell) (i : names (table n x) S) :
    (flagCore hx hS g).speed i = x.vel i := by simp [FlagCore.speed,flagCore,Code.moveFlag]

theorem core_position (g : Cell) (s : S) :
    (Code.shift g x).pos ((flagCore hx hS g).cell s) = x.pos s - ((g.1 : ℝ),(g.2 : ℝ)) := by simp [flagCore]

theorem core_time (g : Cell) (s : S) : |(flagCore hx hS g).time s - (-(g.1 : ℝ))| ≤ n := by
  rw [FlagCore.time,core_position,Prod.fst_sub,sub_neg_eq_add,sub_add_cancel]
  exact (pos_bounds x (mem_liveRows.mp (hS s.property)).1).1

theorem core_port (g : Cell) (s : S) (a b : Role) (ne : a ≠ b) :
    gap ≤ |(flagCore hx hS g).speed (label hx hS s a) - (flagCore hx hS g).speed (label hx hS s b)| := by
  have hl := (mem_liveRows.mp (hS s.property)).2
  have hv (j : Role) : x.vel (label hx hS s j) = x.vel (s,j) :=
    (hx.same_data (hx.nameLaw.same_repOf (i := ((s : Cell),j)) hl)).2.2.1.symm
  simp only [core_speed,hv]
  rcases lt_or_gt_of_ne ne with lt | gt
  · linarith only [hx.cross_vel (i := ((s : Cell),a)) (j := ((s : Cell),b)) hl hl lt,
      neg_le_abs (x.vel (s,a) - x.vel (s,b))]
  · linarith only [hx.cross_vel (i := ((s : Cell),b)) (j := ((s : Cell),a)) hl hl gt,
      le_abs_self (x.vel (s,a) - x.vel (s,b))]

/-- The parent provides sup-metric separation. This implies the squared
Euclidean inequality used in the physical Gram estimate. -/
theorem core_separated (g : Cell) (s t : S) (ne : s ≠ t) :
    (1 : ℝ)^2 ≤ ((flagCore hx hS g).time t - (flagCore hx hS g).time s)^2 +
      ((flagCore hx hS g).height t - (flagCore hx hS g).height s)^2 := by
  let C := flagCore hx hS g
  have nd : C.cell t ≠ C.cell s := fun eq => ne (Subtype.ext (add_left_cancel eq).symm)
  have hd := (hx.shift g).separated (C.live t) (C.live s) nd
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,le_max_iff] at hd
  change (1 : ℝ)^2 ≤ (C.time t-C.time s)^2 + (C.height t-C.height s)^2
  change 1 ≤ |C.time t-C.time s| ∨ 1 ≤ |C.height t-C.height s| at hd
  rcases hd with h | h
  · have lo := pow_le_pow_left₀ (zero_le_one' ℝ) h 2; rw [sq_abs] at lo
    linarith [sq_nonneg (C.height t-C.height s)]
  · have lo := pow_le_pow_left₀ (zero_le_one' ℝ) h 2; rw [sq_abs] at lo
    linarith [sq_nonneg (C.time t-C.time s)]
end

/-! ## One bound on all rerooted full-parent restrictions -/

def rankCost (gap B θ : ℝ) : ℝ :=
  (2*B*(2*(2*(1 : ℝ))^2) / (gap^2 * θ^3 * (1/Real.sqrt (1+(1 : ℝ)^2))^2 / 512))^2

def rankBound (gap B θ : ℝ) : ℕ := ⌈rankCost gap B θ⌉₊

/-- The very same physical Jacobian bounds the translated flag ranks and, at
the origin, both the name span and the number of colours. -/
theorem translated_nullity {gap B θ : ℝ} {n : ℕ} {x : Code} (h : Pass gap B θ n x)
    (hg : 0 < gap) (hB : 0 < B) (hθ : 0 < θ) (g : Cell) :
    let hs := crop_sub hθ.le n x (gap := gap) (B := B)
    let C := flagCore h.1 hs g
    Gram.nullity (Gram.fourJacobian (label h.1 hs) C.speed C.time) ≤ rankBound gap B θ := by
  intro hs C
  have hn : 0 < (n : ℝ) := by
    by_contra! e
    linarith only [h.2.1, mul_nonpos_of_nonneg_of_nonpos hθ.le e]
  refine Nat.cast_le.mp (le_trans ?_ (Nat.le_ceil (rankCost gap B θ)))
  refine Gram.visible_lab_nullity (label h.1 hs) C.speed C.offset C.time C.height (B := B) (s₀ := 1) (t₀ := -(g.1 : ℝ))
    hn h.2.1 zero_lt_one hg (zero_le_one' ℝ)
    (by rw [Fintype.card_coe]; exact crop_name_bound hB.le hθ.le ..)
    (core_time h.1 hs g) (fun i => by rw [core_speed]; exact speed_bound x i) ?_
    (core_port h.1 hs g) (fun i => by rw [marks_card]; exact crop_rich hθ.le n x i i.property)
    (core_separated h.1 hs g)
  intro p a
  obtain ⟨_,_,hv,ho⟩ := (h.1.shift g).nameLaw.same_data (C.same p a)
  change _ = (Code.shift g x).off _ + (Code.shift g x).vel _ * _
  rw [← ho, ← hv, Code.off]; ring

/-- Exact in the old code at *every* integer root, including on the failure
branch (the only supported test there has empty domain). -/
theorem translated_rank {gap B θ : ℝ} (hg : 0 < gap) (hB : 0 < B) (hθ : 0 < θ)
    (n : ℕ) (x : Code) (g : Cell) {T : Type*} (slots : T → FlagSlot)
    (kept : ∀ i, g + (slots i).1.1 ∈ crop gap B θ n x) :
    restrictionRank (flagRows (Code.shift g x)) slots ≤ rankBound gap B θ := by
  classical
  by_cases h : Pass gap B θ n x
  · let S := crop gap B θ n x
    have hS : S ⊆ liveRows n x := crop_sub hθ.le ..
    let C := flagCore h.1 hS g
    let s (i : T) : S := ⟨g + (slots i).1.1,kept i⟩
    refine le_trans (C.restrictionRank_le (h.1.shift g).nameLaw slots
      (fun i => label h.1 hS (s i) (slots i).1.2) ?_) (translated_nullity h hg hB hθ g)
    intro i
    have he : C.cell (s i) = (slots i).1.1 := by simp [C,flagCore,s]
    simpa only [he,Prod.eta] using C.same (s i) (slots i).1.2
  · let _ : IsEmpty T := ⟨fun i => Finset.notMem_empty _ (crop_of_fail h ▸ kept i)⟩
    have hz : restrictionRank (flagRows (Code.shift g x)) slots = 0 := Module.finrank_eq_zero_of_subsingleton ..
    rw [hz]; exact Nat.zero_le _

/-- Index all finite witness lists in one countable family, including repeated
roles, both scalar components and the empty list. -/
abbrev Test := (m : ℕ) × (Fin m → FlagSlot)

def testCells (q : Test) : List Cell := List.ofFn fun i => (q.2 i).1.1

def Good {Ω : Type*} (X : Ω → Code) (r : ℕ) (q : Test) : Set Ω :=
  {z | restrictionRank (flagRows (X z)) q.2 ≤ r}

theorem measurableSet_good {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Code} (hX : Measurable X) (r : ℕ) (q : Test) :
    MeasurableSet (Good X r q) := measurableSet_le ((measurable_flagRestrictionRank q.2).comp hX) measurable_const

/-! ## Positive-density finite spatial sources for full-parent rank tests -/

section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}

/-- The data to be chosen are just two constants. All the selections, bits
and the common rank ceiling are fixed functions of them and the parent. -/
structure Source (D : IsDrawing μ gap X) where
  B : ℝ
  θ : ℝ
  B_pos : 0 < B
  θ_pos : 0 < θ
  gap_pos : 0 < gap
  expected : ∀ᶠ n : ℕ in atTop, (2*(∫ z, liveAtZero (X z) ∂μ)) * (n : ℝ)^2 ≤
    ∫ z, ((crop gap B θ n (X z)).card : ℝ) ∂μ

/-- No standard Borel hypothesis on the base is needed for the finite source. -/
theorem exists_source [IsProbabilityMeasure μ] [MeasurableConstVAdd Cell Ω] (D : IsDrawing μ gap X)
    (hg : 0 < gap) : Nonempty (Source D) := by
  obtain ⟨B,hB,θ,hθ,hd⟩ := exists_dense_crops D
  exact ⟨⟨B,θ,hB,hθ,hg,hd⟩⟩

namespace Source
variable {D : IsDrawing μ gap X} (Q : Source D)

abbrev cells (n : ℕ) (z : Ω) := crop gap Q.B Q.θ n (X z)
def keep (n : ℕ) (z : Ω) (p : Cell) : Bool := decide (p ∈ Q.cells n z)
abbrev rank := rankBound gap Q.B Q.θ

theorem measurable_cells (n : ℕ) : Measurable (Q.cells n) := (measurable_crop ..).comp D.measurable

theorem sub_liveRows (n : ℕ) (z : Ω) : Q.cells n z ⊆ liveRows n (X z) := crop_sub Q.θ_pos.le ..

theorem width (n : ℕ) (z : Ω) : ((names (table n (X z)) (Q.cells n z)).card : ℝ) ≤ Q.B*n :=
  crop_name_bound Q.B_pos.le Q.θ_pos.le ..

theorem degree (n : ℕ) (z : Ω) (i : Flag) (hi : i ∈ names (table n (X z)) (Q.cells n z)) :
    Q.θ*n ≤ ((hits (table n (X z)) (Q.cells n z) i).card : ℝ) := crop_rich Q.θ_pos.le n (X z) i hi

open Stationary

variable [IsProbabilityMeasure μ] {T : ℕ → Ω → Finset Cell} (mT : ∀ n, Measurable (T n))
    (sub : ∀ n z, T n z ⊆ Q.cells n z) {K : ℝ} (hK : 0 < K)
    (loss : ∀ n, ∀ᵐ z ∂μ, ((Q.cells n z).card : ℝ) ≤
      (∫ z, liveAtZero (X z) ∂μ)*n^2 + K*((T n z).card : ℝ))
include Q mT sub hK loss

/-- A subset can lose half the expected mass and a fixed multiplicative factor.
The full crop, one field component and one colour all satisfy this estimate. -/
theorem dense_subsets [MeasurableConstVAdd Cell Ω] :
    (∀ n, Measurable (fun z => Keep.ofFinset (T n z))) ∧
    (∀ n, ∀ᵐ z ∂μ, ∀ p, Keep.ofFinset (T n z) p = true → (X z).live p = true) ∧
    ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, δ ≤ stableIntegral
      (Keep.windowLaw μ (rootWindow n) (fun z => Keep.ofFinset (T n z))) (fun _ => ⟨Keep.score,Keep.continuous_score⟩) := by
  let ρ := ∫ z, liveAtZero (X z) ∂μ
  have hρ : 0 < ρ := D.active
  have mb n : Measurable (fun z => Keep.ofFinset (T n z)) :=
    (measurable_of_countable Keep.ofFinset).comp (mT n)
  refine ⟨mb, fun n => .of_forall fun z p hp =>
    (mem_liveRows.mp (Q.sub_liveRows n z (sub n z (Keep.ofFinset_apply.mp hp)))).2, ρ/(49*K), by positivity, ?_⟩
  filter_upwards [Q.expected,eventually_ge_atTop 1] with n hn h1
  have win z : Q.cells n z ⊆ rootWindow n := (Q.sub_liveRows n z).trans ((filter_subset ..).trans (square_sub_root n))
  have ir := integrable_card (μ := μ) (mT n) (fun z => card_le_card ((sub n z).trans (win z)))
  have hh := integral_mono_ae (integrable_card (μ := μ) (Q.measurable_cells n) (fun z => card_le_card (win z)))
    ((integrable_const (ρ*(n:ℝ)^2)).add (ir.const_mul K)) (loss n)
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const _) (ir.const_mul K),integral_const,probReal_univ,one_smul,integral_const_mul] at hh
  have cnt z : Keep.count (rootWindow n) (Keep.ofFinset (T n z)) = (T n z).card := by
    rw [Keep.count_ofFinset,inter_eq_right.mpr ((sub n z).trans (win z))]
  simp only [stableIntegral,ContinuousMap.coe_mk,Keep.integral_score_windowLaw D.erg.toPairInvariant _ (mb n),Keep.density,cnt,integral_div]
  apply (le_div_iff₀ (Nat.cast_pos.mpr (rootWindow_nonempty _).card_pos)).mpr
  calc _ ≤ _ := mul_le_mul_of_nonneg_left (rootWindow_card_le h1) (by positivity : 0 ≤ ρ/(49*K))
       _ = ρ*(n:ℝ)^2/K := by ring
       _ ≤ _ := (div_le_iff₀ hK).mpr (by change (2*ρ)*(n:ℝ)^2 ≤ _ at hn; linarith)

/-- Transfer the finite tests with positive density and the original parent. -/
theorem extension [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] {ι : Type*} [Countable ι]
    {P : ι → List Cell} {G : ι → Set Ω} (hm : ∀ i, MeasurableSet (G i))
    (ok : ∀ i n (g : Cell), ∀ᵐ z ∂μ, (∀ p ∈ P i, g+p ∈ T n z) → g +ᵥ z ∈ G i) :
    ∃ ν : ProbabilityMeasure (Ω × Keep.Bits), MeasurePreserving Prod.fst (ν : Measure (Ω × Keep.Bits)) μ ∧
      IsDrawing (ν : Measure (Ω × Keep.Bits)) gap (X ∘ Prod.fst) ∧ 0 < ∫ z, Keep.score z.2 ∂(ν : Measure (Ω × Keep.Bits)) ∧
      ∀ᵐ z ∂(ν : Measure (Ω × Keep.Bits)), (∀ p, z.2 p = true → (X z.1).live p = true) ∧
        ∀ i, (∀ p ∈ P i, z.2 p = true) → z.1 ∈ G i := by
  obtain ⟨mb, live, δ, pos, hd⟩ := Q.dense_subsets mT sub hK loss
  obtain ⟨q,_,lower,ν,h⟩ := Keep.observed_extension (P := P) (r := id) D tendsto_id mb live hm
    (fun i n g _ => (ok i n g).mono fun _ hz hb => hz fun p hp => Keep.ofFinset_apply.mp (hb p hp))
    (integrable_const (⟨Keep.score,Keep.continuous_score⟩ : C(Keep.Bits,ℝ))) hd
  exact ⟨ν,h.projection,D.comap h.projection h.ergodic (fun _ => .of_forall fun _ => rfl),
    h.score_pos (pos.trans_le lower),h.retained.and h.good⟩
end Source
end

open Stationary
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}

/-- Endpoint without source parameters: a positive ergodic thinning over the
unchanged marginal and a single rank bound on all finite retained witness
lists. The rank, activity, and live containment refer to the same law. -/
theorem exists_ranked_extension [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]
    (D : IsDrawing μ gap X) (hg : 0 < gap) : ∃ r : ℕ, ∃ ν : ProbabilityMeasure (Ω × Keep.Bits),
    MeasurePreserving Prod.fst (ν : Measure (Ω × Keep.Bits)) μ ∧ IsDrawing (ν : Measure (Ω × Keep.Bits)) gap (X ∘ Prod.fst) ∧
    0 < (∫ z, Keep.score z.2 ∂(ν : Measure (Ω × Keep.Bits))) ∧
    (∀ᵐ z ∂(ν : Measure (Ω × Keep.Bits)), ∀ p, z.2 p = true → (X z.1).live p = true) ∧
    ∀ᵐ z ∂(ν : Measure (Ω × Keep.Bits)), ∀ (m : ℕ) (l : Fin m → FlagSlot),
      (∀ i, z.2 (l i).1.1 = true) → restrictionRank (flagRows (X z.1)) l ≤ r := by
  obtain ⟨Q⟩ := exists_source D hg
  have loss (n : ℕ) : ∀ᵐ z ∂μ, ((Q.cells n z).card : ℝ) ≤
      (∫ z, liveAtZero (X z) ∂μ)*n^2 + 1*((Q.cells n z).card : ℝ) := by
    have pos := D.active
    exact .of_forall fun z => by rw [one_mul]; exact le_add_of_nonneg_left (by positivity)
  obtain ⟨ν,hπ,parent,pos,good⟩ := Q.extension Q.measurable_cells (fun _ _ => Subset.rfl) one_pos loss
    (P := testCells) (measurableSet_good D.measurable Q.rank) (fun q n g => by
      filter_upwards [D.equivariant g] with z hz h
      change restrictionRank (flagRows (X (g +ᵥ z))) q.2 ≤ _
      rw [hz]; apply translated_rank hg Q.B_pos Q.θ_pos n (X z) g q.2
      exact (List.forall_mem_ofFn_iff (f := fun i => (q.2 i).1.1) (P := fun p => g+p ∈ Q.cells n z)).mp h)
  refine ⟨Q.rank,ν,hπ,parent,pos,good.mono fun _ h => h.1,?_⟩
  filter_upwards [good] with z hz m l hl
  exact hz.2 ⟨m,l⟩ ((List.forall_mem_ofFn_iff (P := fun p => z.2 p = true)).mpr hl)
end E101.Process.Core
