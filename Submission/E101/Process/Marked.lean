/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Stationary.Cross
public import Submission.E101.Process.Mask
public import Submission.E101.Analysis.FitLaw

@[expose] public noncomputable section

/-! # Static role marks on an active drawing

The counting kernel has one atom per *name*, not per incident cell. The four
mark spaces need not agree. No measurable selection of representatives on a
conull set is used: `isRep` defines the kernel on the whole sample space.
-/
namespace E101.Process
open MeasureTheory ProbabilityTheory Stationary Set Filter
open scoped Classical ENNReal Topology
section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω]
  {μ : Measure Ω} {gap : ℝ} {X : Ω → Code} {A : Role → Type*} [∀ k, MeasurableSpace (A k)]

/-- Marks may carry more than speed. Invariance under a name bit and transport
under a shift are separate conditions. Nothing uses the padding at dead flags. -/
structure StaticMarks (μ : Measure Ω) (X : Ω → Code) (A : Role → Type*) [∀ k, MeasurableSpace (A k)] where
  mark : Ω → Cell → (k : Role) → A k
  measurable_mark : ∀ p k, Measurable fun z => mark z p k
  named : ∀ᵐ z ∂μ, ∀ p q k, (X z).same (p,k) (q,k) = true → mark z p k = mark z q k
  covariant : ∀ g : Cell, ∀ᵐ z ∂μ, ∀ p k, (X z).live (g+p) = true →
    mark (g +ᵥ z) p k = mark z (g+p) k
  speed : (k : Role) → A k → ℝ
  measurable_speed : ∀ k, Measurable (speed k)
  speed_bound : ∀ k a, |speed k a| ≤ 1
  speed_eq : ∀ᵐ z ∂μ, ∀ p k, (X z).live p = true → speed k (mark z p k) = (X z).vel (p,k)
  transverse : ∀ i j, i < j → Transverse (speed i) (speed j)

/-- The cells whose slot `k` is the selected representative of its name. -/
abbrev RoleRep (x : Code) (k : Role) := {p : Cell // isRep x (p,k)}

/-- Project the existing enumeration to a single role, without counting
new representatives or merging atoms of identical mark. -/
theorem wireSum_role (x : Code) (k : Role) (f : Cell → ℝ≥0∞) :
    wireSum x (fun i => if i.2 = k then f i.1 else 0) = ∑' p : RoleRep x k, f p := by
  rw [wireSum_eq_tsum, ENNReal.tsum_prod']
  calc _ = ∑' p : Cell, if isRep x (p,k) then f p else 0 := by
         apply tsum_congr; intro p
         rw [← tsum_ite_eq' k (fun j => if isRep x (p,j) then f p else 0)]
         apply tsum_congr; intro j; by_cases e : j = k
         · simp [e]
         · simp [e,Ne.symm e]
       _ = ∑' p, {q : Cell | isRep x (q,k)}.indicator f p := by
         apply tsum_congr; intro p; by_cases h : isRep x (p,k) <;> simp [h]
       _ = _ := (tsum_subtype _ f).symm

variable {B : Type*} [MeasurableSpace B]

/-- Concrete point measure at one role, even on an empty or invalid code. -/
def roleAtoms (x : Code) (k : Role) (m : Cell → B) : Measure (ℝ × B) :=
  Measure.sum fun p : RoleRep x k => Measure.dirac (x.off (p,k), m p)

theorem roleAtoms_apply (x : Code) (k : Role) (m : Cell → B) {s : Set (ℝ × B)} (hs : MeasurableSet s) :
    roleAtoms x k m s = wireSum x (fun i => if i.2 = k then
      (if (x.off i, m i.1) ∈ s then 1 else 0) else 0) := by
  rw [roleAtoms, Measure.sum_apply _ hs]
  calc _ = ∑' p : RoleRep x k, if (x.off (p,k),m p) ∈ s then (1 : ℝ≥0∞) else 0 := by
         apply tsum_congr; intro p; rw [Measure.dirac_apply' _ hs]; rfl
       _ = _ := by
         rw [← wireSum_role x k (fun p => if (x.off (p,k),m p) ∈ s then 1 else 0)]; apply wireSum_congr; rintro ⟨⟨p,j⟩, hj⟩
         by_cases e : j = k <;> simp [e]

theorem roleAtoms_stripMass (x : Code) (k : Role) (m : Cell → B) {w : B → ℝ≥0∞}
    (hw : Measurable w) (a b : ℝ) : stripMass (roleAtoms x k m) w a b =
    wireStrip x (Ico a b) (fun i => if i.2 = k then w (m i.1) else 0) := by
  rw [roleAtoms, stripMass_sum_dirac _ hw, wireStrip]
  calc _ = wireSum x (fun i => if i.2 = k then
           (if x.off (i.1,k) ∈ Ico a b then w (m i.1) else 0) else 0) :=
         (wireSum_role x k (fun p => if x.off (p,k) ∈ Ico a b then w (m p) else 0)).symm
       _ = _ := by
         apply wireSum_congr; rintro ⟨⟨p,j⟩, hj⟩
         by_cases e : j = k <;> simp [e]

namespace StaticMarks
variable (M : StaticMarks μ X A) (D : IsDrawing μ gap X)

/-- The designated mark, before restricting the base measure to live rows. -/
def code (k : Role) (z : Ω) : A k := M.mark z 0 k

@[fun_prop] theorem measurable_code (k : Role) : Measurable (M.code k) := M.measurable_mark 0 k

theorem transverse_of_ne (i j : Role) (h : i ≠ j) : Transverse (M.speed i) (M.speed j) :=
  (lt_or_gt_of_ne h).elim (M.transverse i j) fun lt a b => (M.transverse j i lt b a).symm

include M D in
/-- A.e. names cannot change roles: their speed agrees whereas the entire
speed carriers of distinct roles are disjoint. No additional gap input. -/
theorem ae_role_of_same : ∀ᵐ z ∂μ, ∀ i j : Flag, (X z).same i j = true → i.2 = j.2 := by
  filter_upwards [D.valid,M.speed_eq] with z v hs ⟨p,i⟩ ⟨q,j⟩ h
  obtain ⟨hp,hq,ev,_⟩ := v.same_data h
  have e := (hs p i hp).trans (ev.trans (hs q j hq).symm)
  exact Classical.byContradiction fun ne => M.transverse_of_ne i j ne _ _ e

/-- The actual sample measure, not its expectation or a normalized law. -/
def kernel (k : Role) : Kernel Ω (ℝ × A k) where
  toFun z := roleAtoms (X z) k (fun p => M.mark z p k)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs => by
    simp only [roleAtoms_apply _ _ _ hs]
    apply measurable_wireSum D.measurable; intro i
    by_cases hi : i.2 = k
    · simp only [ite_eq_left hi]; exact Measurable.ite (hs.preimage
        (((Code.measurable_off i).comp D.measurable).prodMk (M.measurable_mark i.1 k))) measurable_const measurable_const
    · simp only [ite_eq_right hi]; exact measurable_const

theorem kernel_apply (k : Role) (z : Ω) : M.kernel D k z =
    Measure.sum fun p : RoleRep (X z) k => Measure.dirac ((X z).off (p,k),M.mark z p k) := rfl

instance sFinite_kernel_apply (k : Role) (z : Ω) : SFinite (M.kernel D k z) := by
  rw [M.kernel_apply]; infer_instance

theorem stripMass_kernel (k : Role) (z : Ω) {w : A k → ℝ≥0∞} (hw : Measurable w) (a b : ℝ) :
    stripMass (M.kernel D k z) w a b = wireStrip (X z) (Ico a b)
      (fun i => if i.2 = k then w (M.mark z i.1 k) else 0) :=
  roleAtoms_stripMass (X z) k (fun p => M.mark z p k) hw a b

/-- Reselect the old-lab representative after translation, using the name bit
for its mark. First moments are paid for by the *unmarked* drawing budget. -/
theorem isStripKernel (k : Role) : IsStripKernel μ (M.kernel D k) (M.speed k) where
  measurable_speed := M.measurable_speed k
  speed_bound := M.speed_bound k
  map_shift g := by
    filter_upwards [D.equivariant g,D.valid,M.ae_role_of_same D,M.named,M.covariant g,M.speed_eq]
      with z hx v hr hn hc hv
    let H := v.nameLaw
    change roleAtoms (X (g +ᵥ z)) k (fun p => M.mark (g +ᵥ z) p k) =
      (roleAtoms (X z) k (fun p => M.mark z p k)).map (offsetShear (M.speed k) g)
    rw [hx]; ext s hs
    have hm := measurable_offsetShear (M.measurable_speed k) g
    rw [roleAtoms_apply _ _ _ hs, Measure.map_apply hm hs, roleAtoms_apply _ _ _ (hs.preimage hm)]
    apply wireSum_shift H g; intro r
    let t := H.shiftRepEquiv g r
    have bit : (X z).same (Code.moveFlag g r) t = true := H.shiftRepEquiv_same g r
    have e : r.val.2 = t.val.2 := hr (Code.moveFlag g r) t bit
    by_cases ek : r.val.2 = k
    · have et := e.symm.trans ek
      have er : Code.moveFlag g r = (g+r.val.1,k) := Prod.ext rfl ek
      have et' : (t : Flag) = (t.val.1,k) := Prod.ext rfl et
      have bit' := bit; rw [er,et'] at bit'
      have mark := (hc r.val.1 k r.property.1).trans (hn _ _ k bit')
      have speed : M.speed k (M.mark z t.val.1 k) = (X z).vel t := et' ▸ hv _ k t.property.1
      change (if r.val.2 = k then _ else _) = (if t.val.2 = k then _ else _)
      simp only [ite_eq_left ek, ite_eq_left et, H.shiftRepEquiv_off, mem_preimage, offsetShear, mark, speed, t]
    · have et : t.val.2 ≠ k := fun h => ek (e.trans h)
      exact (ite_eq_right ek).trans (ite_eq_right et).symm
  moment a b := by
    let R := max (-a) b + 1
    refine (lintegral_mono (g := fun z => stripCount (X z) R) fun z => ?_).trans_lt (D.moment R)
    change roleAtoms (X z) k (fun p => M.mark z p k) (offsetSlab a b) ≤ _
    rw [roleAtoms_apply _ _ _ (measurableSet_offsetSlab _ _)]
    dsimp only; unfold stripCount wireStrip
    apply wireSum_mono; intro i
    by_cases ek : i.val.2 = k <;> simp only [ek, ite_true, ite_false, zero_le]
    simp only [offsetSlab, mem_preimage, mem_ofPred_eq]
    split_ifs with hin hR hR <;> try simp
    exfalso; apply hR; rw [abs_lt]; dsimp [R]
    constructor <;> linarith [hin.1,hin.2,le_max_left (-a) b,le_max_right (-a) b]

/-- Finite role intensity, keeping both the distribution and its total mass. -/
def rho (k : Role) : Measure (A k) := stripMarkMarginal μ (M.kernel D k)

instance finite_rho (k : Role) : IsFiniteMeasure (M.rho D k) := (M.isStripKernel D k).finite_markMarginal
end StaticMarks
end

/-! ## The row measure and the two directions of singleton sampling -/
section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Code}

def liveEvent (X : Ω → Code) (p : Cell) : Set Ω := {z | (X z).live p = true}

theorem measurableSet_liveEvent (hX : Measurable X) (p : Cell) : MeasurableSet (liveEvent X p) :=
  measurableSet_eq_fun ((Code.continuous_live p).measurable.comp hX) measurable_const

/-- Intensity of true rows at the designated lattice cell (not normalized). -/
def rowMeasure (μ : Measure Ω) (X : Ω → Code) : Measure Ω := μ.restrict (liveEvent X 0)

instance [IsFiniteMeasure μ] : IsFiniteMeasure (rowMeasure μ X) := inferInstanceAs (IsFiniteMeasure (μ.restrict _))

theorem integral_liveAtZero_eq (hX : Measurable X) :
    (∫ z, liveAtZero (X z) ∂μ) = μ.real (liveEvent X 0) := by
  calc _ = ∫ z, (liveEvent X 0).indicator 1 z ∂μ := by
         apply integral_congr_ae; exact ae_of_all _ fun z => by
           by_cases h : (X z).live 0 = true <;> simp [liveAtZero,liveEvent,h]
       _ = _ := integral_indicator_one (measurableSet_liveEvent hX _)

variable [AddAction Cell Ω] {gap : ℝ} {A : Role → Type*} [∀ k, MeasurableSpace (A k)]

theorem IsDrawing.liveEvent_pos (D : IsDrawing μ gap X) : 0 < μ (liveEvent X 0) := by
  have h := D.active; rw [integral_liveAtZero_eq D.measurable,measureReal_def] at h
  exact (ENNReal.toReal_pos_iff.mp h).1

theorem IsDrawing.rowMeasure_ne_zero (D : IsDrawing μ gap X) : rowMeasure μ X ≠ 0 :=
  mt Measure.restrict_eq_zero.mp D.liveEvent_pos.ne'

namespace StaticMarks
variable (M : StaticMarks μ X A) (D : IsDrawing μ gap X)
include D

/-- Lookup of the very same height and mark in the global role enumeration. -/
theorem ae_rep_at_live : ∀ᵐ z ∂μ, ∀ p k, (X z).live p = true → ∃ r : RoleRep (X z) k,
    (X z).off (r,k) = (X z).off (p,k) ∧ M.mark z r k = M.mark z p k := by
  filter_upwards [D.valid,M.ae_role_of_same D,M.named] with z v role hn p k hl
  let t := repOf (X z) (p,k)
  have bit : (X z).same (p,k) t = true := v.nameLaw.same_repOf hl
  have e : (t.1,k) = t := Prod.ext rfl (role (p,k) t bit)
  have bit' : (X z).same (p,k) (t.1,k) = true := e.symm ▸ bit
  refine ⟨⟨t.1, e.symm ▸ v.nameLaw.isRep_repOf (i := (p,k)) hl⟩, (v.same_data bit').2.2.2.symm,
    (hn _ _ _ bit').symm⟩

/-- Even at a height or mark atom, the incidence supplies a whole unit of
mass in the counting kernel. -/
theorem ae_dirac_le_kernel : ∀ᵐ z ∂μ, ∀ p k, (X z).live p = true →
    Measure.dirac ((X z).off (p,k),M.mark z p k) ≤ M.kernel D k z := by
  filter_upwards [M.ae_rep_at_live D] with z hz p k hl
  obtain ⟨r,hr,hm⟩ := hz p k hl
  rw [← hr, ← hm, M.kernel_apply]
  exact Measure.le_sum (fun p : RoleRep (X z) k => Measure.dirac ((X z).off (p,k),M.mark z p k)) r

theorem code_null_iff (k : Role) {s : Set (A k)} (hs : MeasurableSet s) :
    (rowMeasure μ X).map (M.code k) s = 0 ↔ ∀ᵐ z ∂μ, (X z).live 0 = true → M.code k z ∉ s := by
  rw [Measure.map_apply (M.measurable_code k) hs, measure_eq_zero_iff_ae_notMem, rowMeasure,
    ae_restrict_iff' (measurableSet_liveEvent D.measurable 0)]; rfl

theorem rho_apply (k : Role) {s : Set (A k)} (hs : MeasurableSet s) :
    M.rho D k s = ∫⁻ z, (M.kernel D k z) (Ico 0 1 ×ˢ s) ∂μ := by
  have e : Prod.snd ⁻¹' s ∩ offsetSlab 0 1 = Ico 0 1 ×ˢ s := by ext p; exact and_comm
  rw [rho, stripMarkMarginal, Measure.map_apply measurable_snd hs, Measure.restrict_apply (hs.preimage measurable_snd),
    e, Measure.bind_apply (measurableSet_Ico.prod hs) (M.kernel D k).measurable.aemeasurable]

variable [MeasurableConstVAdd Cell Ω]

/-- Every integer strip has the same mean, including intercepts exactly on
its left endpoint. This is vertical stationarity, not vertical ergodicity. -/
theorem rho_apply_bin (k : Role) (n : ℤ) {s : Set (A k)} (hs : MeasurableSet s) :
    M.rho D k s = ∫⁻ z, (M.kernel D k z) (Ico (n:ℝ) (n+1) ×ˢ s) ∂μ := by
  let g : Cell := (0,n)
  rw [M.rho_apply D k hs, ← (D.erg.preserving g).lintegral_comp_emb (MeasurableEquiv.vadd g).measurableEmbedding
    (fun z => M.kernel D k z (Ico 0 1 ×ˢ s))]
  have e : offsetShear (M.speed k) g ⁻¹' (Ico 0 1 ×ˢ s) = Ico (n:ℝ) (n+1) ×ˢ s := by
    ext p; simp only [g, mem_preimage, offsetShear, mem_prod, mem_Ico, Int.cast_zero, mul_zero, add_zero]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,hs'⟩ <;> exact ⟨⟨by linarith, by linarith⟩,hs'⟩
  apply lintegral_congr_ae; filter_upwards [(M.isStripKernel D k).map_shift g] with z hz
  rw [hz, Measure.map_apply (measurable_offsetShear (M.measurable_speed k) g) (measurableSet_Ico.prod hs), e]

/-- A null unit-strip mark set misses *all* live flags a.s., not only those
whose representatives happen to lie in the designated height bin. -/
theorem ae_avoid_of_rho_null (k : Role) {s : Set (A k)} (hs : MeasurableSet s) (h0 : M.rho D k s = 0) :
    ∀ᵐ z ∂μ, ∀ p, (X z).live p = true → M.mark z p k ∉ s := by
  have hn (n : ℤ) : ∀ᵐ z ∂μ, M.kernel D k z (Ico (n:ℝ) (n+1) ×ˢ s) = 0 :=
    (lintegral_eq_zero_iff ((M.kernel D k).measurable_coe (measurableSet_Ico.prod hs))).mp
      ((M.rho_apply_bin D k n hs).symm.trans h0)
  filter_upwards [ae_all_iff.mpr hn,M.ae_dirac_le_kernel D] with z hz hd p hl hm
  let h := (X z).off (p,k)
  let slab := Ico (⌊h⌋ : ℝ) ((⌊h⌋ : ℝ)+1) ×ˢ s
  have mem : (h,M.mark z p k) ∈ slab := ⟨⟨Int.floor_le h,Int.lt_floor_add_one h⟩,hm⟩
  have bad := (hd p k hl) slab
  rw [Measure.dirac_apply' _ (measurableSet_Ico.prod hs), indicator_of_mem mem, hz ⌊h⌋] at bad
  exact one_ne_zero (nonpos_iff_eq_zero.mp bad)

theorem code_ac_rho (k : Role) : (rowMeasure μ X).map (M.code k) ≪ M.rho D k :=
  .mk fun _ hs h0 => (M.code_null_iff D k hs).mpr ((M.ae_avoid_of_rho_null D k hs h0).mono fun _ h => h 0)

instance nonzero_rho (k : Role) : NeZero (M.rho D k) := by
  refine ⟨fun h => ?_⟩
  have ac := M.code_ac_rho D k; rw [h, Measure.absolutelyContinuous_zero_iff] at ac
  exact ((Measure.map_ne_zero_iff (M.measurable_code k).aemeasurable).mpr D.rowMeasure_ne_zero) ac

/-- Conversely, if a mark set misses typical true rows, it misses live slots
at every lattice cell simultaneously. In particular it misses the selected
representatives, whose cells need not be close to the root. -/
theorem ae_avoid_of_code_null (k : Role) {s : Set (A k)} (hs : MeasurableSet s)
    (h0 : (rowMeasure μ X).map (M.code k) s = 0) :
    ∀ᵐ z ∂μ, ∀ p, (X z).live p = true → M.mark z p k ∉ s := by
  have hroot := (M.code_null_iff D k hs).mp h0
  apply ae_all_iff.mpr; intro p
  filter_upwards [(D.erg.preserving p).quasiMeasurePreserving.ae hroot, D.equivariant p,M.covariant p]
    with z hz hx hm hl
  have he : M.code k (p +ᵥ z) = M.mark z p k := by
    simpa only [code,add_zero] using hm 0 k (by simpa only [add_zero] using hl)
  exact he ▸ hz (by simpa only [hx,Code.shift_live,add_zero] using hl)

/-- The reverse singleton domination required for essential spanning. -/
theorem single_ac (k : Role) : M.rho D k ≪ (rowMeasure μ X).map (M.code k) := by
  apply Measure.AbsolutelyContinuous.mk; intro s hs h0
  rw [M.rho_apply D k hs]; apply (lintegral_eq_zero_iff ((M.kernel D k).measurable_coe (measurableSet_Ico.prod hs))).mpr
  filter_upwards [M.ae_avoid_of_code_null D k hs h0] with z hz
  rw [M.kernel_apply,Measure.sum_apply _ (measurableSet_Ico.prod hs)]
  apply ENNReal.tsum_eq_zero.mpr; intro r
  exact (Measure.dirac_apply' _ (measurableSet_Ico.prod hs)).trans
    (indicator_of_notMem (fun h => hz r r.property.1 h.2) _)
end StaticMarks
end

/-! ## Retaining one deterministic tuple of speed ports -/
section
/-- Four nonempty ordered rational windows, clipped to the speed cap. -/
@[ext] structure SpeedPorts where
  lo : Role → ℚ
  hi : Role → ℚ
  lower : ∀ k, -1 ≤ (lo k : ℝ)
  ordered : ∀ k, (lo k : ℝ) ≤ hi k
  upper : ∀ k, (hi k : ℝ) ≤ 1
  apart : ∀ i j, i < j → (hi i : ℝ) < lo j

namespace SpeedPorts
instance : Countable SpeedPorts :=
  (show Function.Injective (fun P : SpeedPorts => (P.lo,P.hi)) from
    fun _ _ h => SpeedPorts.ext (congrArg Prod.fst h) (congrArg Prod.snd h)).countable

variable (P : SpeedPorts)

def window (k : Role) : Set ℝ := Icc (P.lo k : ℝ) (P.hi k : ℝ)

/-- Compact standard Borel speed marks with a deterministic default, even
when no live flag of a sample uses this role. -/
abbrev Carrier (k : Role) := ↥(Icc (P.lo k : ℝ) (P.hi k : ℝ))

instance (k : Role) : Inhabited (P.Carrier k) := ⟨⟨P.lo k,le_rfl,P.ordered k⟩⟩

/-- The bit observes the *entire* tuple at one live cell. -/
def accepts (x : Code) (p : Cell) : Prop := x.live p = true ∧ ∀ k, x.vel (p,k) ∈ P.window k

def bits (x : Code) : Keep.Bits := fun p => if P.accepts x p then true else false

@[simp] theorem bits_true (x : Code) (p : Cell) : P.bits x p = true ↔ P.accepts x p := by simp [bits]

theorem measurableSet_accepts (p : Cell) : MeasurableSet {x | P.accepts x p} := by
  change MeasurableSet (liveEvent id p ∩ {x : Code | ∀ k, x.vel (p,k) ∈ P.window k})
  rw [ofPred_forall]; exact (measurableSet_liveEvent measurable_id p).inter
    (.iInter fun k => measurableSet_Icc.preimage (Code.measurable_vel (p,k)))

@[fun_prop] theorem measurable_bits : Measurable P.bits := Measurable.of_eval fun p =>
  Measurable.ite (P.measurableSet_accepts p) measurable_const measurable_const

theorem bits_shift (x : Code) (g : Cell) : P.bits (Code.shift g x) = Keep.shift g (P.bits x) := by
  funext p; apply Bool.eq_iff_iff.mpr; simp only [bits_true,Keep.shift_apply]; rfl

def retain (x : Code) : Code := x.mask (P.bits x)

@[simp] theorem retain_live_iff (x : Code) (p : Cell) : (P.retain x).live p = true ↔ P.accepts x p := by
  rw [retain,Code.mask_live_iff,bits_true]; exact ⟨And.left,fun h => ⟨h,h.1⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}

/-- Port marks on any already localized drawing. Projecting onto the closed
interval is Borel and total; it is the identity on all live speed readings. -/
def staticMarks (D : IsDrawing μ gap X)
    (inside : ∀ᵐ z ∂μ, ∀ p k, (X z).live p = true → (X z).vel (p,k) ∈ P.window k) :
    StaticMarks μ X P.Carrier where
  mark z p k := projIcc _ _ (P.ordered k) ((X z).vel (p,k))
  measurable_mark p k := continuous_projIcc.measurable.comp ((Code.measurable_vel (p,k)).comp D.measurable)
  named := by filter_upwards [D.valid] with z v p q k h; rw [(v.same_data h).2.2.1]
  covariant g := by filter_upwards [D.equivariant g] with z hz p k _; rw [hz]; rfl
  speed _ := Subtype.val
  measurable_speed _ := measurable_subtype_coe
  speed_bound k a := abs_le.mpr ⟨(P.lower k).trans a.property.1,a.property.2.trans (P.upper k)⟩
  speed_eq := by filter_upwards [inside] with z hz p k hl; rw [projIcc_of_mem _ (hz p k hl)]
  transverse i j h a b e := (a.property.2.trans_lt ((P.apart i j h).trans_le b.property.1)).ne e

/-- No extra `inside` hypothesis for the actual whole-row mask. -/
def retainedMarks (D : IsDrawing μ gap (P.retain ∘ X)) : StaticMarks μ (P.retain ∘ X) P.Carrier :=
  P.staticMarks D (.of_forall fun z p k hl => ((P.retain_live_iff (X z) p).mp hl).2 k)
end SpeedPorts

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}

/-- A countable family covering almost every live root has a member of positive mass. -/
theorem IsDrawing.positive_member (D : IsDrawing μ gap X) {ι : Type*} [Countable ι] (E : ι → Set Ω)
    (cover : ∀ᵐ z ∂μ, (X z).live 0 = true → ∃ i, z ∈ E i) : ∃ i, μ (E i) ≠ 0 := by
  have h : liveEvent X 0 ≤ᵐ[μ] ⋃ i, E i := cover.mono fun _ hz hl => mem_iUnion.mpr (hz hl)
  by_contra! none
  exact D.liveEvent_pos.not_ge (h.measure_le.trans_eq (measure_iUnion_null none))

private theorem cover_speeds {x : Code} {gap : ℝ} (v : Valid gap x) (hg : 0 < gap) (p₀ : Cell)
    (hl : x.live p₀ = true) : ∃ P : SpeedPorts, ∀ p k, x.live p = true → x.vel (p,k) ∈ P.window k := by
  let S (k : Role) := (fun p => x.vel (p,k)) '' {p | x.live p = true}
  have ne (k) : (S k).Nonempty := ⟨_,p₀,hl,rfl⟩
  have cap (k) : S k ⊆ Icc (-1:ℝ) 1 := by rintro _ ⟨p,_,rfl⟩; exact ((x.1 p).2.2 k).property
  have lb (k) : BddBelow (S k) := ⟨-1,fun a ha => (cap k ha).1⟩
  have ub (k) : BddAbove (S k) := ⟨1,fun a ha => (cap k ha).2⟩
  have sep (i j : Role) (h : i < j) : sSup (S i) + gap ≤ sInf (S j) := by
    apply le_csInf (ne j); rintro _ ⟨q,hq,rfl⟩; apply le_sub_iff_add_le.mp
    apply csSup_le (ne i); rintro _ ⟨p,hp,rfl⟩
    linarith only [v.cross_vel (i := (p,i)) (j := (q,j)) hp hq h]
  choose l hl₁ hl₂ using fun k => exists_rat_btwn (show sInf (S k) - gap/3 < sInf (S k) by linarith)
  choose r hr₁ hr₂ using fun k => exists_rat_btwn (show sSup (S k) < sSup (S k) + gap/3 by linarith)
  let lo (k : Role) := max (-1:ℚ) (l k)
  let hi (k : Role) := min (1:ℚ) (r k)
  have low k {a} (ha : a ∈ S k) : (lo k : ℝ) ≤ a := by
    dsimp [lo]; push_cast; exact max_le (cap k ha).1 ((hl₂ k).le.trans (csInf_le (lb k) ha))
  have high k {a} (ha : a ∈ S k) : a ≤ (hi k : ℝ) := by
    dsimp [hi]; push_cast; exact le_min (cap k ha).2 ((le_csSup (ub k) ha).trans (hr₁ k).le)
  refine ⟨⟨lo,hi,fun k => ?_,fun k => (low k (ne k).choose_spec).trans (high k (ne k).choose_spec),
    fun k => ?_,fun i j hij => ?_⟩,fun p k hp => ⟨low k ⟨p,hp,rfl⟩,high k ⟨p,hp,rfl⟩⟩⟩
  · dsimp [lo]; push_cast; exact le_max_left ..
  · dsimp [hi]; push_cast; exact min_le_left ..
  · dsimp [lo,hi]; push_cast
    exact (min_le_right _ _).trans_lt ((show (r i : ℝ) < l j by linarith [sep i j hij,hr₂ i,hl₁ j]).trans_le (le_max_right _ _))

/-- No row or whole wire is discarded in localizing the four speed carriers. -/
theorem IsDrawing.full_speedPorts (D : IsDrawing μ gap X) (hg : 0 < gap) :
    ∃ P : SpeedPorts, ∀ᵐ z ∂μ, ∀ p k, (X z).live p = true → (X z).vel (p,k) ∈ P.window k := by
  let E (P : SpeedPorts) := {z | ∀ p k, (X z).live p = true → (X z).vel (p,k) ∈ P.window k}
  have me (P) : MeasurableSet (E P) := (Measurable.forall fun p => Measurable.forall fun k =>
    ((measurableSet_liveEvent D.measurable p).mem.imp
      (measurableSet_Icc.mem.comp ((Code.measurable_vel (p,k)).comp D.measurable)))).setOf
  obtain ⟨P,hP⟩ := D.positive_member E (D.valid.mono fun _ v h => cover_speeds v hg 0 h)
  have inv (g : Cell) : (g +ᵥ ·) ⁻¹' E P =ᵐ[μ] E P := by
    filter_upwards [D.equivariant g] with z hz
    change (∀ p k, (X (g +ᵥ z)).live p = true → (X (g +ᵥ z)).vel (p,k) ∈ P.window k) = _
    rw [hz]; apply propext; constructor
    · intro h p k; simpa only [Code.shift_live,Code.shift_vel,Code.moveFlag,add_neg_cancel_left] using h (-g+p) k
    · intro h p k; exact h (g+p) k
  exact ⟨P,ae_iff.mpr ((D.erg.trivial _ (me P) (inv _) (inv _)).resolve_left hP)⟩

/-- Retain one fixed rational speed tuple on positive row mass. All fields
of `IsDrawing`, including ergodicity, activity, liftability and strip moments,
are those of the real masked factor (not a new assumption about the ports). -/
theorem IsDrawing.exists_speedPorts (D : IsDrawing μ gap X) (hg : 0 < gap) :
    ∃ P : SpeedPorts, IsDrawing μ gap (P.retain ∘ X) := by
  obtain ⟨P,hP⟩ := D.full_speedPorts hg
  refine ⟨P,D.mask (P.measurable_bits.comp D.measurable) (fun g => (D.equivariant g).mono fun z hz => ?_)
    (.of_forall fun z p h => ((P.bits_true _ _).mp h).1) ?_⟩
  · rw [hz,P.bits_shift]
  · change 0 < ∫ z, Keep.score ((P.bits ∘ X) z) ∂μ
    refine D.active.trans_eq (integral_congr_ae ?_)
    filter_upwards [hP] with z hz
    have e : P.accepts (X z) 0 ↔ (X z).live 0 = true := ⟨And.left, fun h => ⟨h,fun k => hz 0 k h⟩⟩
    simp only [liveAtZero, Keep.score, Function.comp_apply, SpeedPorts.bits_true, e]

namespace StaticMarks
variable {A B : Role → Type*} [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSpace (B k)]

/-- Keep the old marks when whole rows are masked. The new name bits only
remove incidences; no invariance of the padding or choice of new representatives
is needed. Use `IsDrawing.mask` separately to prove activity of the new factor. -/
def mask (M : StaticMarks μ X A) (b : Ω → Keep.Bits) : StaticMarks μ (fun z => (X z).mask (b z)) A where
  mark := M.mark
  measurable_mark := M.measurable_mark
  named := by
    filter_upwards [M.named] with z hz p q k h
    simp only [Code.mask_same,Bool.and_eq_true] at h; exact hz _ _ _ h.2
  covariant g := (M.covariant g).mono fun _ h p k hl => h p k (Code.mask_live_iff.mp hl).2
  speed := M.speed
  measurable_speed := M.measurable_speed
  speed_bound := M.speed_bound
  speed_eq := M.speed_eq.mono fun _ h p k hl => h p k (Code.mask_live_iff.mp hl).2
  transverse := M.transverse

section Padding
end Padding

/-- Attach an arbitrary static measurable payload, e.g. coefficients or a
countable vector of readings. Products preserve standard Borel spaces and
defaults; the original speed projection (hence transversality) is unchanged. -/
def withPayload (M : StaticMarks μ X A) (label : Ω → Cell → (k : Role) → B k)
    (hm : ∀ p k, Measurable fun z => label z p k)
    (hn : ∀ᵐ z ∂μ, ∀ p q k, (X z).same (p,k) (q,k) = true → label z p k = label z q k)
    (hc : ∀ g : Cell, ∀ᵐ z ∂μ, ∀ p k, (X z).live (g+p) = true → label (g +ᵥ z) p k = label z (g+p) k) :
    StaticMarks μ X (fun k => A k × B k) where
  mark z p k := (M.mark z p k,label z p k)
  measurable_mark p k := (M.measurable_mark p k).prodMk (hm p k)
  named := by filter_upwards [M.named,hn] with z hz hl p q k h using Prod.ext (hz p q k h) (hl p q k h)
  covariant g := by filter_upwards [M.covariant g,hc g] with z hz hl p k h using Prod.ext (hz p k h) (hl p k h)
  speed k a := M.speed k a.1
  measurable_speed k := (M.measurable_speed k).comp measurable_fst
  speed_bound k a := M.speed_bound k a.1
  speed_eq := M.speed_eq
  transverse i j h a b := M.transverse i j h a.1 b.1
end StaticMarks
end

/-! ## A true row supplies a genuine pair, including at tile boundaries -/

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω}
  {gap : ℝ} {X : Ω → Code} {A : Role → Type*} [∀ k, MeasurableSpace (A k)]

/-- A half-open physical cell has diameter at most one, but each individual
pair of its points is at distance *strictly* less than one. -/
theorem Valid.eq_of_pos_mem_unit {x : Code} (v : Valid gap x) {p q : Cell}
    (hp : x.live p = true) (hq : x.live q = true) (h : x.pos p ∈ crossSquare 1) (h' : x.pos q ∈ crossSquare 1) :
    p = q := by
  by_contra ne
  have bound {a b : ℝ} (ha : a ∈ Ico 0 1) (hb : b ∈ Ico 0 1) : |a-b| < 1 :=
    abs_lt.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  apply (v.separated hp hq ne).not_gt
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
  exact ⟨bound h.1 h'.1,bound h.2 h'.2⟩

namespace StaticMarks
variable (M : StaticMarks μ X A) (D : IsDrawing μ gap X)

/-- On a live site the actual ordered pair of role atoms crosses at the stored
position. This is an inequality of measures, not an identification in law. -/
theorem ae_dirac_le_crossing (i j : Role) (hij : i ≠ j) : ∀ᵐ z ∂μ, ∀ p, (X z).live p = true →
    Measure.dirac ((X z).pos p, M.mark z p i, M.mark z p j) ≤
    crossing (M.speed i) (M.speed j) (M.kernel D i z) (M.kernel D j z) := by
  filter_upwards [M.ae_dirac_le_kernel D,M.speed_eq] with z hd hs p hl
  let a := M.mark z p i; let b := M.mark z p j
  let u := ((X z).off (p,i),a); let w := ((X z).off (p,j),b)
  have prod : (Measure.dirac u).prod (Measure.dirac w) ≤ (M.kernel D i z).prod (M.kernel D j z) :=
    Measure.prod_mono (hd p i hl) (hd p j hl)
  rw [Measure.dirac_prod_dirac] at prod
  have hm := measurable_crossMap (M.measurable_speed i) (M.measurable_speed j)
  have push := Measure.map_mono prod hm
  have pt : crossMap (M.speed i) (M.speed j) (u,w) = ((X z).pos p,a,b) := by
    refine Prod.ext ((crossPoint_iff (M.transverse_of_ne i j hij a b) _ _ _).mpr ⟨?_,?_⟩) rfl
    · dsimp [u,a]; rw [hs p i hl]; simp [Code.off]
    · dsimp [w,b]; rw [hs p j hl]; simp [Code.off]
  rwa [Measure.map_dirac' hm,pt] at push

variable [MeasurableConstVAdd Cell Ω]

/-- Unweighted comparison with the actual mean count of pairs in `[0,1)²`.
In particular no assumption about the probability of a boundary offset is needed. -/
theorem pair_le_crossMarkMean (i j : Role) (hij : i ≠ j) :
    (rowMeasure μ X).map (fun z => (M.code i z,M.code j z)) ≤
    crossMarkMean μ (M.kernel D i) (M.kernel D j) (M.speed i) (M.speed j) := by
  apply Measure.le_iff.mpr; intro s hs
  let f (p : Cell) (z : Ω) := (M.mark z p i,M.mark z p j)
  have mf p : Measurable (f p) := (M.measurable_mark p i).prodMk (M.measurable_mark p j)
  let R (g : Cell) := liveEvent X (-g) ∩ ((fun z => (X z).pos (-g)) ⁻¹' crossSquare 1 ∩ f (-g) ⁻¹' s)
  have mr g : MeasurableSet (R g) := (measurableSet_liveEvent D.measurable _).inter
    (((measurableSet_crossSquare _).preimage ((Code.continuous_pos _).measurable.comp D.measurable)).inter (hs.preimage (mf _)))
  -- Send a root at the closed right/top edge to its *next* integer cell.
  have cover : (f 0 ⁻¹' s ∩ liveEvent X 0 : Set Ω) ≤ᵐ[μ] ⋃ g : Cell, (g +ᵥ ·) ⁻¹' R g := by
    filter_upwards [ae_all_iff.mpr D.equivariant,ae_all_iff.mpr M.covariant] with z hx hc hz
    let P := (X z).pos 0
    let g : Cell := (⌊P.1⌋,⌊P.2⌋)
    have hl : (X z).live (g + -g) = true := by simpa only [add_neg_cancel] using (show (X z).live 0 = true from hz.2)
    have axis (r : ℝ) : r - ⌊r⌋ ∈ Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le r),by linarith [Int.lt_floor_add_one r]⟩
    refine mem_iUnion.mpr ⟨g, ?_, ?_, ?_⟩
    · change (X (g +ᵥ z)).live (-g) = true; rw [hx,Code.shift_live]; exact hl
    · change (X (g +ᵥ z)).pos (-g) ∈ crossSquare 1
      rw [hx,Code.shift_pos,add_neg_cancel]; exact ⟨axis P.1,axis P.2⟩
    · change (M.mark (g +ᵥ z) (-g) i,M.mark (g +ᵥ z) (-g) j) ∈ s
      rw [hc g (-g) i hl,hc g (-g) j hl,add_neg_cancel]; exact hz.1
  have disj : Pairwise (fun g h => AEDisjoint μ (R g) (R h)) := by
    intro g h ne; apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [D.valid] with z v ⟨hg,hh⟩
    exact ne (neg_injective (v.eq_of_pos_mem_unit hg.1 hh.1 hg.2.1 hh.2.1))
  change (rowMeasure μ X).map (f 0) s ≤ _
  rw [Measure.map_apply (mf 0) hs,rowMeasure,Measure.restrict_apply (hs.preimage (mf 0))]
  calc _ ≤ μ (⋃ g : Cell, (g +ᵥ ·) ⁻¹' R g) := measure_mono_ae cover
       _ ≤ ∑' g : Cell, μ ((g +ᵥ ·) ⁻¹' R g) := measure_iUnion_le _
       _ = ∑' g, μ (R g) := tsum_congr fun g => (D.erg.preserving g).measure_preimage (mr g).nullMeasurableSet
       _ = μ (⋃ g, R g) := (measure_iUnion₀ disj fun g => (mr g).nullMeasurableSet).symm
       _ ≤ crossMarkMean μ (M.kernel D i) (M.kernel D j) (M.speed i) (M.speed j) s := by
         rw [← lintegral_indicator_one (MeasurableSet.iUnion mr), (M.isStripKernel D i).crossMarkMean_apply (M.isStripKernel D j) hs]
         apply lintegral_mono_ae; filter_upwards [M.ae_dirac_le_crossing D i j hij] with z hd
         by_cases hz : z ∈ ⋃ g, R g
         · obtain ⟨g,hg⟩ := mem_iUnion.mp hz
           have mem : ((X z).pos (-g),M.mark z (-g) i,M.mark z (-g) j) ∈ crossSquare 1 ×ˢ s := hg.2
           have h := hd (-g) hg.1 (crossSquare 1 ×ˢ s)
           simpa only [Measure.dirac_apply' _ ((measurableSet_crossSquare _).prod hs),indicator_of_mem mem,indicator_of_mem hz,Pi.one_apply] using h
         · simp [hz]

variable [IsProbabilityMeasure μ]

/-- Sharp weighted domination by the product of the two finite role means. -/
theorem pair_le_crossIntensity (i j : Role) (hij : i ≠ j) :
    (rowMeasure μ X).map (fun z => (M.code i z,M.code j z)) ≤
      crossIntensity (M.speed i) (M.speed j) (M.rho D i) (M.rho D j) := by
  rw [rho,rho,← (M.isStripKernel D i).crossMarkMean_eq (M.isStripKernel D j) (M.transverse_of_ne i j hij) D.erg]
  exact M.pair_le_crossMarkMean D i j hij

theorem pair_ac (i j : Role) (hij : i ≠ j) : (rowMeasure μ X).map (fun z => (M.code i z,M.code j z)) ≪
    (M.rho D i).prod (M.rho D j) :=
  (M.pair_le_crossIntensity D i j hij).absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
end StaticMarks
end E101.Process

/-! ## Fitting-law input from the measured drawing -/
namespace E101.Process.StaticMarks
open MeasureTheory Stationary FitLaw Set
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] (M : StaticMarks μ X A) (D : IsDrawing μ gap X)
  {b : ℕ}

/-- Normal affinity is asserted only on true rows at the origin, for the
actual four designated marks and their physical velocities. -/
def AffineOnRows (feature : ∀ k, A k → Coeff b) : Prop :=
  ∀ᵐ z ∂μ, (X z).live 0 = true → ∃ U V : Coeff b, ∀ k,
    feature k (M.code k z) = V - (X z).vel (0,k) • U

/-- An honest `FitLaw.RowLaw`: neither direction of absolute continuity,
nor independence of the four designated marks, is a client hypothesis. -/
abbrev rowLaw (feature : ∀ k, A k → Coeff b) (hm : ∀ k, Measurable (feature k))
    (span : EssentiallySpans (M.rho D) feature) (aff : M.AffineOnRows feature) : RowLaw Ω A b where
  σ := rowMeasure μ X
  μ := M.rho D
  code := M.code
  speed := M.speed
  feature := feature
  mCode := M.measurable_code
  mFeature := hm
  pair_ac i j h := M.pair_ac D i j h.ne
  single_ac := M.single_ac D
  spans := span
  transverse i j h := .of_forall fun ab => M.transverse i j h ab.1 ab.2
  affine := by
    apply (ae_restrict_iff' (measurableSet_liveEvent D.measurable 0)).mpr
    filter_upwards [aff,M.speed_eq] with z hz hs hl
    obtain ⟨u,v,h⟩ := hz hl
    exact ⟨u,v,fun k => by rw [code,hs 0 k hl]; exact h k⟩

/-- Span of the supports of the actual role feature laws. In particular a
feature on a null set of marks cannot inflate the coordinate dimension. -/
def featureSpan (feature : ∀ k, A k → Coeff b) : Submodule ℝ (Coeff b) :=
  Submodule.span ℝ (⋃ k, ((M.rho D k).map (feature k)).support)

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
/-- Reduction does not lose any typical mark feature: it lies in the space
on which the coordinate readout is an equivalence. -/
theorem ae_mem_featureSpan (feature : ∀ k, A k → Coeff b) (hm : ∀ k, Measurable (feature k)) (k : Role) :
    ∀ᵐ a ∂M.rho D k, feature k a ∈ M.featureSpan D feature := by
  filter_upwards [ae_of_ae_map (hm k).aemeasurable (Measure.support_mem_ae (μ := (M.rho D k).map (feature k)))]
    with a ha using Submodule.subset_span (mem_iUnion.mpr ⟨k,ha⟩)

/-- A total linear coordinate readout. On the joint essential span it is a
linear equivalence; outside the span it is extended by a fixed projection. -/
def reduce (feature : ∀ k, A k → Coeff b) : Coeff b →ₗ[ℝ] Coeff (Module.finrank ℝ (M.featureSpan D feature)) :=
  let S := M.featureSpan D feature
  let c := S.exists_isCompl
  (Module.finBasis ℝ S).equivFun.toLinearMap.comp (S.projectionOnto c.choose c.choose_spec)

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
theorem reduce_on_span (feature : ∀ k, A k → Coeff b) (x : M.featureSpan D feature) :
    M.reduce D feature x = (Module.finBasis ℝ (M.featureSpan D feature)).equivFun x := by
  simp [reduce,Submodule.projectionOnto_apply_left]

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
theorem essentiallySpans_reduce (feature : ∀ k, A k → Coeff b) (hm : ∀ k, Measurable (feature k)) :
    EssentiallySpans (M.rho D) (fun k a => M.reduce D feature (feature k a)) := by
  intro T ht
  let L := M.reduce D feature
  have sub : M.featureSpan D feature ≤ T.comap L := by
    apply Submodule.span_le.mpr; apply iUnion_subset; intro k
    apply Measure.support_subset_of_isClosed (T.comap L).closed_of_finiteDimensional
    exact (ae_map_iff (hm k).aemeasurable (T.comap L).closed_of_finiteDimensional.measurableSet).mpr (ht k)
  apply top_unique; intro y _
  obtain ⟨x,hx⟩ := (Module.finBasis ℝ (M.featureSpan D feature)).equivFun.surjective y
  rw [← hx, ← M.reduce_on_span D]; exact sub x.property

/-- Automatic reduction for a measurable finite-dimensional feature. The
same deterministic linear map is applied to the two row witnesses, so this
also works if the feature span has dimension zero. -/
abbrev reducedRowLaw (feature : ∀ k, A k → Coeff b) (hm : ∀ k, Measurable (feature k))
    (aff : M.AffineOnRows feature) : RowLaw Ω A (Module.finrank ℝ (M.featureSpan D feature)) :=
  M.rowLaw D (fun k a => M.reduce D feature (feature k a))
    (fun k => (M.reduce D feature).continuous_of_finiteDimensional.measurable.comp (hm k))
    (M.essentiallySpans_reduce D feature hm) (by
      filter_upwards [aff] with z hz hl
      obtain ⟨u,v,h⟩ := hz hl
      exact ⟨M.reduce D feature u,M.reduce D feature v,fun k => by rw [h k,map_sub,map_smul]⟩)
end E101.Process.StaticMarks
