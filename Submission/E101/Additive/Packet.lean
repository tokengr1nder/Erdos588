/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Additive.Pivot
public import Submission.E101.Additive.SamplerTranscendental
public import Mathlib.Algebra.Module.Submodule.Union

@[expose] public noncomputable section

/-! # Outer circuit on named rows

The inner contract is linear, at the physical point only. `Parameters` supplies
`W_A,W_B`, the common generators (with `(G₄)₃=0`), and three defect coordinates;
`params` on D has private part `W_A+z W_B+t H`. Neither the contract nor gluing
assumes a path through the redraw. The second interface pulls back the local
image through *one* finite named drawing, and returns columns on the actual
representatives, not on the physical name labels.
-/
namespace E101.Terminal.Packet
open Pivot Pivot.Role Filter Topology Finset Sampler
open scoped Classical
open Set

/-- The model is equivariant under a common chart change. In particular one
can do the local analysis in the sampler's frame and the cap test in the
original lift. -/
theorem map_columns {I : Type} {p : I → Point ℝ} {Y : I → Banks}
    (h : HasColumns p Y) (L : Vec →ₗ[ℝ] Vec) :
    HasColumns p (fun i r j => L (Y i r j)) := by
  obtain ⟨G,U,glue,law,rep⟩ := h
  refine ⟨L ∘ G,fun i r => L (U i r),fun i j r hs => congrArg L (glue i j r hs),?_,?_⟩
  · intro i b; simp [law]
  · intro i r j; obtain ⟨a,ha,e⟩ := rep i r j
    exact ⟨a,ha,by simpa using congrArg L e⟩

abbrev Drawing (N : Role → Type*) := (r : Role) → N r → Vec

/-- An incidence condition on the three actual rays, with no scalar labels. -/
def OnLine (a b c : Vec) : Prop := ¬ LinearIndependent ℝ ![a,b,c]

/-- Simultaneous local representation at an arbitrary finite collection of
regular outer occurrences. `name` is a map into the original four banks;
`base` and `shared` are tests on *physical* assignments. After this, only
incidences on the *drawn names* are tested. Each outer occurrence has its
own model parameters (they need not match across occurrences). -/
theorem named_local_image {O : Type*} [Finite O] {S : Finset ℝ} {z : ℝ}
    (hz : z ≠ 0) (h1 : z ≠ 1) (zS : 0 ∈ S) (symm : ∀ x ∈ S, -x ∈ S) (kill : Kills z S)
    (q : O → Values S) (good : ∀ o, MvPolynomial.eval (q o) (gridPoly z S) ≠ 0)
    {N : Role → Type*} (T : Drawing N) (L : Vec ≃ₗ[ℝ] Vec)
    (name : O → Occ S → (r : Role) → Slot r → N r)
    (base : ∀ o i r j, T r (name o i r j) = L (physical (occurrence z (q o) i) r j))
    (shared : ∀ o i i' r, Shared (occurrence z (q o) i) (occurrence z (q o) i') r →
      name o i r = name o i' r) :
    ∀ᶠ Y in 𝓝 T, ∀ o, (∀ i b c, OnLine (Y A (name o i A (slot A c))) (Y B (name o i B (slot B c)))
      (Y (out b) (name o i (out b) (slot (out b) c)))) →
      HasColumns (occurrence z (q o)) (fun i r j => Y r (name o i r j)) := by
  apply eventually_all.mpr; intro o
  let p := occurrence z (q o)
  let pull (Y : Drawing N) (i : Occ S) (r : Role) (j : Slot r) := L.symm (Y r (name o i r j))
  have ct : Continuous pull := by
    apply continuous_pi; intro i; apply continuous_pi; intro r; apply continuous_pi; intro j
    exact L.symm.toContinuousLinearEquiv.continuous.comp ((continuous_apply _).comp (continuous_apply r))
  have atBase : pull T = fun i => physical (p i) := by funext i r j; simp [pull,base,p]
  have near := redraw_local p (local_grid_image hz h1 zS symm kill (good o))
  filter_upwards [ct.continuousAt.tendsto (atBase ▸ near)] with Y hy
  intro rows
  have h := hy (fun i i' r hs j => ⟨1,one_ne_zero,by simp [pull,shared o i i' r hs]⟩) ?_
  · simpa [pull] using map_columns h L.toLinearMap
  intro i b c
  by_contra ne
  have li := Matrix.linearIndependent_rows_of_det_ne_zero ne
  apply rows i b c
  have hu := li.map' L.toLinearMap L.ker
  convert! hu using 1
  funext k; fin_cases k <;> exact (L.apply_symm_apply _).symm

/-! ## A private scale from five named mate pairs -/
section
open Submodule
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Same homogeneous representative up to *nonzero* scale. -/
def Rep (x y : V) : Prop := ∃ a : ℝ, a ≠ 0 ∧ a • x = y

namespace Rep
protected theorem symm {x y : V} (h : Rep x y) : Rep y x := by
  obtain ⟨a,ha,rfl⟩ := h; exact ⟨a⁻¹,inv_ne_zero ha,inv_smul_smul₀ ha _⟩
protected theorem trans {x y z : V} (h : Rep x y) (h' : Rep y z) : Rep x z := by
  obtain ⟨a,ha,rfl⟩ := h; obtain ⟨b,hb,rfl⟩ := h'; exact ⟨b*a,mul_ne_zero hb ha,mul_smul ..⟩
theorem nonzero {x y : V} (h : Rep x y) (hx : x ≠ 0) : y ≠ 0 := by
  obtain ⟨a,ha,rfl⟩ := h; exact smul_ne_zero ha hx
theorem mem {x y : V} (h : Rep x y) {P : Submodule ℝ V} (hx : x ∈ P) : y ∈ P := by
  obtain ⟨a,_,rfl⟩ := h; exact P.smul_mem _ hx
end Rep

/-- The vector two-space over a projective line. This definition also
allows a degenerate pair of spanning vectors. -/
def plane (x d : V) := span ℝ (Set.range ![x,d])

/-- Cap on *lifted* named rays within one bank. No mixed-bank cap is needed. -/
structure BankCap {N : Type*} [Fintype N] (Y : N → V) : Prop where
  nonzero : ∀ n, Y n ≠ 0
  separate : ∀ {n m}, Rep (Y n) (Y m) → n = m
  bound : ∀ x d : V, (univ.filter fun n => Y n ∈ plane x d).card ≤ ambientCap

/-- A list of eligible names, not an a priori choice of an off-line square. -/
@[ext] structure Mates (N : Type*) where
  lo : Fin 5 → N
  hi : Fin 5 → N
  distinct : Function.Injective lo
  moved : lo 0 ≠ hi 0

/-- In this occurrence, the five labelled mates differ by the *same* `d`.
The low slot numbered 0 reads the designated base. -/
def Fits {N : Type*} (m : Mates N) (Y : N → V) (x d : V) : Prop :=
  ∃ y : Fin 5 → V, y 0 = x ∧ (∀ i, Rep (Y (m.lo i)) (y i)) ∧ (∀ i, Rep (Y (m.hi i)) (y i+d))

namespace Fits
variable {N : Type*} [Fintype N] {m : Mates N} {Y : N → V} {x d : V}

omit [Fintype N] in
theorem base (h : Fits m Y x d) : Rep (Y (m.lo 0)) x := by obtain ⟨y,h,lo,_⟩ := h; exact h ▸ lo 0

theorem independent (h : Fits m Y x d) (cap : BankCap Y) : LinearIndependent ℝ ![x,d] := by
  obtain ⟨y,h0,lo,hi⟩ := h
  have X := h0 ▸ lo 0; have X' : Rep (Y (m.hi 0)) (x+d) := h0 ▸ hi 0
  apply (LinearIndependent.pair_iff' (X.nonzero (cap.nonzero _))).mpr
  intro a ha
  have sum : (1+a) • x = x+d := by rw [add_smul,one_smul,ha]
  have non : 1+a ≠ 0 := by intro e; exact X'.nonzero (cap.nonzero _) (by rw [← sum,e,zero_smul])
  exact m.moved (cap.separate ((X.trans ⟨_,non,sum⟩).trans X'.symm))

/-- Any two admissible readings of these SAME drawn names differ by just
one common scalar, simultaneously on the base and the mate difference. -/
theorem rigid (cap : BankCap Y)
    (outside : Y (m.lo 1) ∉ plane (Y (m.lo 0)) (Y (m.hi 0)))
    (h : Fits m Y x d) {x' d' : V} (h' : Fits m Y x' d') :
    ∃ a : ℝ, a ≠ 0 ∧ a • x = x' ∧ a • d = d' := by
  have li := h.independent cap
  obtain ⟨y,hy,lo,hi⟩ := h; obtain ⟨y',hy',lo',hi'⟩ := h'
  let P := plane (Y (m.lo 0)) (Y (m.hi 0))
  have hx : x ∈ P := hy ▸ (lo 0).mem (Submodule.subset_span ⟨0,rfl⟩ : Y (m.lo 0) ∈ P)
  have hd : d ∈ P := by
    have hxd : x+d ∈ P := hy ▸ (hi 0).mem (Submodule.subset_span ⟨1,rfl⟩ : Y (m.hi 0) ∈ P)
    simpa using P.sub_mem hxd hx
  have le : plane x d ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩; fin_cases k <;> assumption
  have off : y 1 ∉ plane x d := fun hmem => outside ((lo 1).symm.mem (le hmem))
  have tri : LinearIndependent ℝ ![x,d,y 1] := by
    convert! li.finSnoc off using 1
    funext k; fin_cases k <;> rfl
  obtain ⟨a,ha,ea⟩ := (lo 0).symm.trans (lo' 0); rw [hy,hy'] at ea
  obtain ⟨b,_,eb⟩ := (hi 0).symm.trans (hi' 0); rw [hy,hy'] at eb
  obtain ⟨c,_,ec⟩ := (lo 1).symm.trans (lo' 1)
  obtain ⟨e,_,ee⟩ := (hi 1).symm.trans (hi' 1)
  have hab := square_scales x d (y 1) tri a b c e (by rw [ea,eb,ec,ee]; abel)
  rw [← hab,smul_add,ea] at eb
  exact ⟨a,ha,ea,add_left_cancel eb⟩
end Fits

def normalize (f : V →ₗ[ℝ] ℝ) (d x : V) := (f d)⁻¹ • x

theorem normalize_eq {N : Type*} [Fintype N] {m : Mates N} {Y : N → V} (cap : BankCap Y)
    (outside : Y (m.lo 1) ∉ plane (Y (m.lo 0)) (Y (m.hi 0)))
    {x d x' d' : V} (h : Fits m Y x d) (h' : Fits m Y x' d') (f : V →ₗ[ℝ] ℝ) :
    normalize f d x = normalize f d' x' := by
  obtain ⟨a,ha,rfl,rfl⟩ := h.rigid cap outside h'
  simp [normalize,smul_smul,ha]

/-- An affine line of readouts lies over a vector two-space in the *drawn*
bank. Injectivity of the assignment to names controls multiplicities. -/
theorem lineCap_of_reps {N : Type*} [Fintype N] {Y : N → V} (cap : BankCap Y) {T : Finset V}
    (name : T → N) (inj : Function.Injective name) (rep : ∀ v : T, Rep (Y (name v)) v.val) :
    Sampler.LineCap T := by
  intro x d _
  let U := T.filter (fun v => ∃ a : ℝ, v = x+a • d)
  let b (v : U) : T := ⟨v.val,(mem_filter.mp v.property).1⟩
  have maps (v : U) : Y (name (b v)) ∈ plane x d := by
    obtain ⟨a,e⟩ := (mem_filter.mp v.property).2
    apply (rep (b v)).symm.mem; change v.val ∈ _; rw [e]
    exact (plane x d).add_mem (subset_span ⟨0,rfl⟩) ((plane x d).smul_mem _ (subset_span ⟨1,rfl⟩))
  have bound := card_le_card_of_injOn (s := (univ : Finset U)) (t := univ.filter (fun n => Y n ∈ plane x d))
    (name ∘ b) (fun v _ => mem_filter.mpr ⟨mem_univ _,maps v⟩)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun v : T => v.val) (inj h)))
  simpa only [card_univ,Fintype.card_coe] using bound.trans (cap.bound x d)

/-- Factor normalized values through private keys. `same` concerns only
names, and `identify` only the designated low name; none of the `x,d` is
assumed private. The common functional is chosen by the caller *after*
selecting the finitely many representations. -/
theorem private_read {I K N : Type*} [Fintype I] [Fintype N] (key : I → K) (m : I → Mates N)
    (same : ∀ i j, key i = key j → m i = m j)
    (identify : ∀ i j, (m i).lo 0 = (m j).lo 0 → key i = key j)
    {Y : N → V} (cap : BankCap Y)
    (outside : ∀ i, Y ((m i).lo 1) ∉ plane (Y ((m i).lo 0)) (Y ((m i).hi 0)))
    (x d : I → V) (fit : ∀ i, Fits (m i) Y (x i) (d i))
    (f : V →ₗ[ℝ] ℝ) (nz : ∀ i, f (d i) ≠ 0) :
    ∃ R : K → V, (∀ i, R (key i) = normalize f (d i) (x i)) ∧ (Set.range key).InjOn R ∧
      Sampler.LineCap (univ.image (R ∘ key)) := by
  classical
  let v i := normalize f (d i) (x i)
  let R (k : K) := if h : ∃ i, key i=k then v h.choose else 0
  have atKey (i : I) : R (key i) = v i := by
    let h : ∃ j, key j=key i := ⟨i,rfl⟩
    simp only [R,dite_eq_left h]
    exact normalize_eq cap (outside i) ((same _ _ h.choose_spec) ▸ fit h.choose) (fit i) f
  have reads (i : I) : Rep (Y ((m i).lo 0)) (R (key i)) := by
    rw [atKey]; exact (fit i).base.trans ⟨_,inv_ne_zero (nz i),rfl⟩
  refine ⟨R,atKey,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    exact identify i j (cap.separate ((h ▸ reads i).trans (reads j).symm))
  · let T := Finset.univ.image (R ∘ key)
    have pre (a : T) : ∃ i, R (key i)=a.val := (mem_image.mp a.property).imp fun _ h => h.2
    let idx (a : T) := (pre a).choose
    have eqn (a : T) : R (key (idx a))=a.val := (pre a).choose_spec
    apply lineCap_of_reps cap (fun a : T => (m (idx a)).lo 0)
    · intro a b h; exact Subtype.ext ((eqn a).symm.trans ((congrArg R (identify _ _ h)).trans (eqn b)))
    · intro a; exact eqn a ▸ reads (idx a)
end

/-! Five actual surviving low slots, starting with the zero key, and their
fourth-generator mates in each designated bank. All checks are on *formal
keys* and use kernel reduction, independently of the real specialization. -/

/-- The first three banks. -/
abbrev Bank := Fin 3
def role (b : Bank) : Role := ![A,B,C] b
def idx (b : Bank) (i : Fin 5) := if b=2 then (![0,1,4,8,9] : Fin 5 → Nat) i
  else (![0,1,4,7,8] : Fin 5 → Nat) i
def mateIdx (b : Bank) (i : Fin 5) := if b=2 then (![2,3,6,10,11] : Fin 5 → Nat) i
  else (![2,3,6,9,10] : Fin 5 → Nat) i

def low (b : Bank) (i : Fin 5) : Slot (role b) := ⟨idx b i,by revert b i; decide +kernel⟩
def high (b : Bank) (i : Fin 5) : Slot (role b) := ⟨mateIdx b i,by revert b i; decide +kernel⟩

theorem low_injective (b : Bank) : Function.Injective (low b) := by intro i j; revert b i j; decide +kernel
theorem low_moved (b : Bank) : low b 0 ≠ high b 0 := by revert b; decide +kernel
theorem low_zero (b : Bank) (f : Factor) : key (role b) (low b 0) f = .zero := by revert b f; decide +kernel

private theorem key_pair (b : Bank) (i : Fin 5) (f : Factor) :
    if f=3 then key (role b) (low b i) f = .zero ∧ key (role b) (high b i) f = .one
    else key (role b) (low b i) f = key (role b) (high b i) f := by revert b i f; decide +kernel

theorem phi_low (p : Point ℝ) (b : Bank) (f : Factor) : p.eval (phi (role b) (low b 0) f)=0 := by
  rw [phi,low_zero]; rfl

theorem phi_pair (p : Point ℝ) (b : Bank) (i : Fin 5) (f : Factor) :
    p.eval (phi (role b) (high b i) f) = p.eval (phi (role b) (low b i) f) + if f=3 then 1 else 0 := by
  have h := key_pair b i f
  by_cases e : f=3
  · rw [ite_eq_left e] at h; rw [ite_eq_left e,phi,phi,h.1,h.2]; exact (zero_add _).symm
  · rw [ite_eq_right e] at h; rw [ite_eq_right e,add_zero,phi,phi,h]

theorem level_low (p : Point ℝ) (b : Bank) : p.eval (level (role b) (low b 0)) = p.eval (start (role b)) := by
  simp [level,levelAt,sum5,phi_low]

private theorem low_one_key (b : Bank) (f : Factor) :
    key (role b) (low b 1) f = if f = 4 then .one else .zero := by revert b f; decide +kernel

theorem level_low_one (p : Point ℝ) (b : Bank) :
    p.eval (level (role b) (low b 1)) = p.eval (start (role b)) + p.h 4 := by
  simp +decide [level,levelAt,sum5,phi,low_one_key,Atom.val,Point.eval]

theorem level_high_zero (p : Point ℝ) (b : Bank) :
    p.eval (level (role b) (high b 0)) = p.eval (start (role b)) + p.h 3 := by
  simp +decide [level,levelAt,sum5,phi_pair,phi_low,Point.eval]

/-! ## Return from sampled cells to the original names -/
section
variable {N : Role → Type*} [∀ r, Fintype (N r)] {z : ℝ} {k n : ℕ}
abbrev Named (N : Role → Type*) [∀ r, Fintype (N r)] (z : ℝ) (k n : ℕ) := Names (N A) (N B) (N C) (N D) z k n

def source (T : Named N z k n) : Drawing N
  | A => T.a | B => T.b | C => T.c | D => T.d

def rowName (T : Named N z k n) (w : N A × N B) : (r : Role) → N r
  | A => w.1 | B => w.2 | C => T.sumKey w | D => T.mixKey w

/-- The only equations required of the lift: both marked triples use the
actual witness names on the same assigned pair. -/
def Realizes (T : Named N z k n) (Y : Drawing N) : Prop := ∀ w ∈ T.pairs, ∀ b,
  OnLine (Y A w.1) (Y B w.2) (Y (out b) (rowName T w (out b)))

variable {I : Type*} {p : I → Point ℝ} {L : Vec ≃ₗ[ℝ] Vec}

/-- The address part of the handoff; independent of approximate lifts. -/
structure Placement (T : Named N z k n) (p : I → Point ℝ) (L : Vec ≃ₗ[ℝ] Vec) where
  name : I → (r : Role) → Slot r → N r
  base : ∀ i r j, source T r (name i r j) = L (physical (p i) r j)
  assigned : ∀ i c, ∃ w ∈ T.pairs, ∀ r, name i r (slot r c) = rowName T w r

/-- Every occupied slot has a (trimmed) row. No lookup using a lift's
physical coordinates and no off-domain output key is used. -/
theorem placement {T : Named N z k n} (unique : ∀ r, Function.Injective (source T r))
    {s u g : Col} (F : Frame s u g) {B₀ : Finset ℝ} (ratio : ∀ i, (p i).z=z)
    (passed : ∀ i c, ((p i).eval (x c),(p i).eval (y c)) ∈ patch T.table B₀ s u g) :
    Nonempty (Placement T p F.toPhysical) := by
  have rows (i c) : ∃ w ∈ T.pairs, ∀ r, source T r (rowName T w r) = F.toPhysical (physical (p i) r (slot r c)) := by
    obtain ⟨w,hw,ha,hb,hc,hd⟩ := T.named_cell F (passed i c)
    refine ⟨w,hw,?_⟩; intro r
    have lc : (p i).eval (level C (slot C c)) = (p i).eval (x c)+(p i).eval (y c) := by
      simpa [out,rho] using level_law (p i) false c
    have ld : (p i).eval (level D (slot D c)) = (p i).eval (x c)+z*(p i).eval (y c) := by
      simpa [out,rho,Point.eval,ratio] using level_law (p i) true c
    cases r with
    | A => simpa +decide [source,rowName,physical,wire_origin,pWire,qWire,x] using ha
    | B => simpa +decide [source,rowName,physical,wire_origin,pWire,qWire,y] using hb
    | C => simpa +decide [source,rowName,physical,wire_origin,pWire,qWire,lc] using hc
    | D => simpa +decide [source,rowName,physical,wire_origin,pWire,qWire,ld,Point.eval,ratio] using hd
  choose w hw eqn using rows
  have sites (r) (j : Slot r) : ∃ c, slot r c=j := by obtain ⟨i,_,_,e,_⟩ := core_stable r j; exact ⟨i,e⟩
  choose c site using sites
  let name (i : I) (r : Role) (j : Slot r) := rowName T (w i (c r j)) r
  have base (i r j) : source T r (name i r j) = F.toPhysical (physical (p i) r j) := by
    dsimp only [name]; rw [eqn,site]
  refine ⟨⟨name,base,fun i u => ⟨_,hw i u,fun r => unique r ((base ..).trans (eqn i u r).symm)⟩⟩⟩

namespace Placement
variable {T : Named N z k n} (P : Placement T p L)

theorem shared (unique : ∀ r, Function.Injective (source T r)) {i i' r} (h : Shared (p i) (p i') r) :
    P.name i r = P.name i' r := by
  funext j; apply unique r; rw [P.base,P.base]; apply congrArg L
  cases r <;> simp +decide [physical,wire_origin,pWire,qWire,h.level,h.1,Point.eval]

theorem level_eq {i i' r} {j j' : Slot r} (h : P.name i r j = P.name i' r j') :
    (p i).eval (level r j) = (p i').eval (level r j') := by
  have e := congrArg (source T r) h; rw [P.base,P.base] at e
  simpa [physical,wire_origin] using congrFun (L.injective e) 2

theorem injective {i} (reg : Regular (p i)) (r) : Function.Injective (P.name i r) :=
  fun _ _ h => reg.levels r (P.level_eq h)

theorem marked_names {Y} (realized : Realizes T Y) (i b c) :
    OnLine (Y A (P.name i A (slot A c))) (Y B (P.name i B (slot B c)))
      (Y (out b) (P.name i (out b) (slot (out b) c))) := by
  obtain ⟨w,hw,eqn⟩ := P.assigned i c
  rw [eqn,eqn,eqn]; exact realized w hw b
end Placement
end

/-! ## One addition on the actual redraw -/

def matesOf {N : Type*} (b : Bank) (name : Slot (role b) → N) (inj : Function.Injective name) : Mates N where
  lo := name ∘ low b
  hi := name ∘ high b
  distinct := inj.comp (low_injective b)
  moved := fun h => low_moved b (inj h)

/-- Hypothesis at the designated tile only. `HasColumns` is much stronger:
it gives this same law and common generators throughout its outer occurrence. -/
def Designated {N : Role → Type*} (p : Point ℝ) (Y : Drawing N) (n : (r : Role) → Slot r → N r) : Prop :=
  ∃ (G : Factor → Vec) (U : Role → Vec), U C = U A + U B ∧
    ∀ b j, Rep (Y (role b) (n (role b) j)) (U (role b) + ∑ f, p.eval (phi (role b) j f) • G f)

theorem designated_of_columns {I : Type} {N : Role → Type*} {p : I → Point ℝ} {Y : Drawing N}
    {n : I → (r : Role) → Slot r → N r} (h : HasColumns p (fun i r j => Y r (n i r j))) (i : I) :
    Designated (p i) Y (n i) := by
  obtain ⟨G,U,_,law,rep⟩ := h
  exact ⟨G,U i,by simpa [out,rho] using law i false,fun b j => rep i _ j⟩

private theorem fits_model {N : Type*} {Y : N → Vec} (p : Point ℝ) (b : Bank) (name : Slot (role b) → N)
    (inj : Function.Injective name) (G : Factor → Vec) (x : Vec)
    (rep : ∀ j, Rep (Y (name j)) (x + ∑ f, p.eval (phi (role b) j f) • G f)) :
    Fits (matesOf b name inj) Y x (G 3) := by
  let y (i : Fin 5) := x + ∑ f, p.eval (phi (role b) (low b i) f) • G f
  refine ⟨y,by simp [y,phi_low],fun i => rep _,?_⟩
  intro i
  convert! rep (high b i) using 1
  simp [y,phi_pair,add_smul,Finset.sum_add_distrib,ite_smul,add_assoc]

/-- A synchronized readout per private scalar key; the range/injectivity
and line-count conclusions apply to the used keys only. In particular the
sums are on nonzero representatives of the **lifted** zero slots. -/
theorem synchronized {O : Type*} [Fintype O] {N : Role → Type*} [∀ r, Fintype (N r)]
    (p : O → Point ℝ) (Y : Drawing N) (name : O → (r : Role) → Slot r → N r)
    (key : Bank → O → ℝ) (inj : ∀ o b, Function.Injective (name o (role b)))
    (same : ∀ b i j, key b i = key b j → name i (role b) = name j (role b))
    (identify : ∀ b i j, name i (role b) (low b 0) = name j (role b) (low b 0) → key b i = key b j)
    (cap : ∀ b, BankCap (Y (role b)))
    (outside : ∀ b o, Y (role b) (name o (role b) (low b 1)) ∉
      plane (Y (role b) (name o (role b) (low b 0))) (Y (role b) (name o (role b) (high b 0))))
    (model : ∀ o, Designated (p o) Y (name o)) :
    ∃ R : Bank → ℝ → Vec, (∀ o, R 0 (key 0 o) + R 1 (key 1 o) = R 2 (key 2 o)) ∧
      (∀ b, (Set.range (key b)).InjOn (R b)) ∧
      ∀ b, Sampler.LineCap (univ.image (R b ∘ key b)) := by
  choose G U law rep using model
  let m (b : Bank) o := matesOf b (name o (role b)) (inj o b)
  have fit (b o) : Fits (m b o) (Y (role b)) (U o (role b)) (G o 3) :=
    fits_model (p o) b _ _ _ _ (rep o b)
  obtain ⟨f,nz⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (fun o => G o 3)
    (fun o => ((fit 0 o).independent (cap 0)).ne_zero 1)
  have priv (b i j) (h : key b i = key b j) : m b i = m b j := by
    apply Mates.ext <;> funext k <;> exact congrFun (same b i j h) _
  choose R eqn ir lc using fun b => private_read (key b) (m b) (priv b) (identify b) (cap b) (outside b)
    (fun o => U o (role b)) (fun o => G o 3) (fit b) f nz
  refine ⟨R,?_,ir,?_⟩
  · intro o; rw [eqn,eqn,eqn]; change _ = (f (G o 3))⁻¹ • U o C
    rw [law,smul_add]; rfl
  · intro b; convert! lc b using 1; ext v; simp

/-! ## Typed addressing of the six sampled triangles -/

variable {S : Finset ℝ} {r : ℕ}

/-- Order of scalar variables: outer step, five inner steps, left starts, right starts. -/
def layout (e : Triple S ≃ Fin r) : Variable S ≃ Fin (6+(r+r)) :=
  (Equiv.sumCongr (finSuccEquiv 5).symm ((Equiv.sumCongr e e).trans finSumFinEquiv)).trans finSumFinEquiv

def values (e : Triple S ≃ Fin r) (h : Fin 6 → ℝ) (s : Fin (r+r) → ℝ) : Values S :=
  Sum.elim (fun v => v.elim (h 0) (fun f => h f.succ))
    (Sum.elim (fun a => s ((e a).castAdd r)) (fun b => s (Fin.natAdd r (e b))))

private theorem layout_apply (e : Triple S ≃ Fin r) (h : Fin 6 → ℝ) (s : Fin (r+r) → ℝ) :
    (Fin.append h s) ∘ layout e = values e h s := by
  funext v; rcases v with (_|f)|(a|b) <;> simp [layout,values]

def exception (z : ℝ) (e : Triple S ≃ Fin r) := MvPolynomial.rename (layout e) (gridPoly z S)

theorem exception_ne {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) (e : Triple S ≃ Fin r) : exception z e ≠ 0 :=
  fun he => gridPoly_ne hz h1 S ((MvPolynomial.rename_injective _ (layout e).injective) (he.trans (map_zero _).symm))

/-- A six-word displacement in the real scalar coordinates of `fixed_steps`. -/
def column (z : ℝ) (e : Triple S ≃ Fin r) (d : Fin 3) (i : Fin 6) : Fin (r+r) → ℝ :=
  Fin.cases (Fin.append (fun a => offset (e.symm a) d) (fun b => -offset (e.symm b) d))
    (fun f => Fin.append (fun _ => (corner z f d).1) (fun _ => (corner z f d).2)) i

theorem column_field {z : ℝ} (e : Triple S ≃ Fin r) (inK : ∀ x ∈ S, x ∈ Coeff z) (d i j) :
    column z e d i j ∈ Coeff z := by
  have zK : z ∈ Coeff z := Subfield.subset_closure (by simp)
  have sig (a : Triple S) (l : Fin 3) : signal a l ∈ Coeff z := inK _ (a.val l).property
  have off (a : Triple S) : offset a d ∈ Coeff z := by
    fin_cases d
    · exact zero_mem _
    · exact sig a 0
    · exact add_mem (sig a 0) (sig a 1)
  have corn (f : Factor) : (corner z f d).1 ∈ Coeff z ∧ (corner z f d).2 ∈ Coeff z := by
    fin_cases f <;> fin_cases d <;> simp [corner,zK,neg_mem_iff]
  apply Fin.cases (motive := fun i => column z e d i j ∈ Coeff z) _ _ i
  · apply Fin.addCases (motive := fun j => column z e d 0 j ∈ Coeff z) _ _ j
    · intro a; simpa [column] using off (e.symm a)
    · intro b; simpa only [column,Fin.cases_zero,Fin.append_right] using neg_mem (off (e.symm b))
  · intro f; apply Fin.addCases (motive := fun j => column z e d f.succ j ∈ Coeff z) _ _ j
    · intro a; simpa [column] using (corn f).1
    · intro b; simpa only [column,Fin.cases_succ,Fin.append_right] using (corn f).2

private theorem column_zero (z : ℝ) (e : Triple S ≃ Fin r) (i : Fin 6) : column z e 0 i = 0 := by
  apply Fin.cases (motive := fun i => column z e 0 i = 0) _ _ i
  · funext j; apply Fin.addCases (motive := fun j => column z e 0 0 j = 0) _ _ j <;> intro k
    · rw [column,Fin.cases_zero,Fin.append_left]; rfl
    · rw [column,Fin.cases_zero,Fin.append_right]; exact neg_zero
  · intro f; funext j; apply Fin.addCases (motive := fun j => column z e 0 f.succ j = 0) _ _ j <;> intro k
    · rw [column,Fin.cases_succ,Fin.append_left]; rfl
    · rw [column,Fin.cases_succ,Fin.append_right]; rfl

private theorem choose_column (z : ℝ) (e : Triple S ≃ Fin r) (d : Fin 3) (i : Fin 6) :
    ![0,column z e 1 i,column z e 2 i] d = column z e d i := by
  fin_cases d <;> first | rfl | exact (column_zero ..).symm

/-- All 225 core cells of every tile in every sampled outer occurrence
are in the *assigned* set. This is the place where the inner word order,
state signs, start enumeration, and common five steps must agree. -/
theorem core_assigned {z : ℝ} (e : Triple S ≃ Fin r) {B E M}
    (F : Family B E (column z e 1) (column z e 2) (exception z e) M) (s : F.starts) (i : Occ S) (c : Cell) :
    let p := occurrence z (values e F.steps s.val) i
    (p.eval (x c),p.eval (y c)) ∈ E := by
  intro p
  let w : Fin 6 → Fin 3 := Fin.cons i.2.2 (Pivot.digit (word c))
  let Δ := Displacement (column z e 1) (column z e 2) F.steps w
  have hs := F.assigned s.val s.property w (e i.1) (e i.2.1)
  change ((s.val+Δ) ((e i.1).castAdd r),(s.val+Δ) (Fin.natAdd r (e i.2.1))) ∈ E at hs
  obtain ⟨hx,hy⟩ := physical_site p c
  have hd : Δ = ∑ k, F.steps k • column z e (w k) k := by simp only [Δ,Displacement,choose_column]
  convert! hs using 1
  apply Prod.ext
  · rw [hx,hd]; simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_succ (n := 5),
      column,Fin.cases_zero,Fin.cases_succ,Fin.append_left,w,Fin.cons_zero,Fin.cons_succ,Equiv.symm_apply_apply]
    change _ + offset i.1 i.2.2 * F.steps 0 + _ = _
    simp [p,occurrence,grid,leftStart,values,add_assoc,mul_comm]
  · rw [hy,hd]; simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_succ (n := 5),
      column,Fin.cases_zero,Fin.cases_succ,Fin.append_right,w,Fin.cons_zero,Fin.cons_succ,Equiv.symm_apply_apply]
    simp [p,occurrence,grid,rightStart,values,add_assoc,mul_comm,sub_eq_add_neg]

theorem family_good {z : ℝ} (e : Triple S ≃ Fin r) {B E M}
    (F : Family B E (column z e 1) (column z e 2) (exception z e) M) (s : F.starts) :
    MvPolynomial.eval (values e F.steps s.val) (gridPoly z S) ≠ 0 := by
  simpa only [exception,MvPolynomial.eval_rename,layout_apply] using F.generic _ s.property
end E101.Terminal.Packet

/-! ## Contradiction on a single sampled family -/
namespace E101.Terminal.Packet
open Filter Topology
open scoped Classical
open Pivot Pivot.Role Sampler Finset Set

/-- Exactly the negative conclusion of `Sampler.no_private_readouts`. -/
def NoRead (pairs : Finset (ℝ × ℝ)) : Prop := ∀ a b c : ℝ → Vec,
  (pairs.image Prod.fst : Set ℝ).InjOn a → (pairs.image Prod.snd : Set ℝ).InjOn b →
  LineCap ((pairs.image Prod.fst).image a) → (∀ w ∈ pairs, a w.1 + b w.2 = c (w.1+w.2)) → False

private theorem count_finish {O : Type*} [Fintype O] {key : Bank → O → ℝ} {R : Bank → ℝ → Vec}
    (key_sum : ∀ o, key 2 o = key 0 o + key 1 o) (add : ∀ o, R 0 (key 0 o) + R 1 (key 1 o) = R 2 (key 2 o))
    (inj : ∀ b, (Set.range (key b)).InjOn (R b)) (cap : LineCap (univ.image (R 0 ∘ key 0)))
    {pairs : Finset (ℝ × ℝ)} (paired : ∀ w, w ∈ pairs ↔ ∃ o, (key 0 o,key 1 o) = w) (ban : NoRead pairs) : False := by
  have inA : (pairs.image Prod.fst : Set ℝ) ⊆ Set.range (key 0) := by
    rintro t ht; obtain ⟨w,hw,rfl⟩ := mem_image.mp ht; obtain ⟨o,rfl⟩ := (paired w).mp hw; exact ⟨o,rfl⟩
  have inB : (pairs.image Prod.snd : Set ℝ) ⊆ Set.range (key 1) := by
    rintro t ht; obtain ⟨w,hw,rfl⟩ := mem_image.mp ht; obtain ⟨o,rfl⟩ := (paired w).mp hw; exact ⟨o,rfl⟩
  apply ban (R 0) (R 1) (R 2) ((inj 0).mono inA) ((inj 1).mono inB)
  · intro x g hg; refine le_trans (card_le_card ?_) (cap x g hg); intro v hv
    obtain ⟨h,e⟩ := mem_filter.mp hv; obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨o,rfl⟩ := inA hs; exact mem_filter.mpr ⟨mem_image_of_mem (R 0 ∘ key 0) (mem_univ o),e⟩
  · intro w hw; obtain ⟨o,rfl⟩ := (paired w).mp hw; exact (add o).trans (congrArg (R 2) (key_sum o))

section
variable {N : Role → Type*} [∀ r, Fintype (N r)]

def readName {ι : Type*} (X Y : ι → Vec) (v : Vec) := if h : ∃ n, X n = v then Y h.choose else 0

private theorem readName_eq {ι : Type*} {X : ι → Vec} (Y : ι → Vec)
    (inj : Function.Injective X) (n : ι) : readName X Y (X n) = Y n := by
  have h : ∃ m, X m = X n := ⟨n,rfl⟩
  rw [readName,dite_eq_left h,inj h.choose_spec]

/-- Given the scalar origin and the fourth inner step, the two base
names determine a plane in the redraw. List the fifth steps for which
the next low name could land in that same plane. -/
def forbidden (X Y : Drawing N) (L : Vec ≃ₗ[ℝ] Vec)
    (p : Point ℝ) (t : ℝ) (b : Bank) : Finset ℝ :=
  let r := role b
  let x := p.eval (start r)
  let readAt v := readName (X r) (Y r) (L ![p.eval (pWire r),p.eval (qWire r),v])
  let U := Finset.univ.filter fun n => Y r n ∈ plane (readAt x) (readAt (x+t))
  U.image fun n => (L.symm (X r n)) 2 - x

def excluded (X Y : Drawing N) (L : Vec ≃ₗ[ℝ] Vec) (p : Point ℝ) (t : ℝ) :=
  Finset.univ.biUnion (forbidden X Y L p t)

theorem excluded_card (X Y : Drawing N) (L : Vec ≃ₗ[ℝ] Vec) (p : Point ℝ) (t : ℝ)
    (cap : ∀ b, BankCap (Y (role b))) : (excluded X Y L p t).card ≤ 3*ambientCap := by
  simpa [Bank, excluded] using Finset.card_biUnion_le_card_mul Finset.univ (forbidden X Y L p t) ambientCap
    (fun b _ => Finset.card_image_le.trans ((cap b).bound _ _))

private def initial (p : Point ℝ) : Point ℝ := ⟨p.z,0,p.s,p.t⟩

private theorem off_from_exclusion {X Y : Drawing N} (inj : ∀ r, Function.Injective (X r))
    {L : Vec ≃ₗ[ℝ] Vec} {p : Point ℝ} (b : Bank) (name : Slot (role b) → N (role b))
    (base : ∀ j, X (role b) (name j) = L (physical p (role b) j))
    (avoid : p.h 4 ∉ excluded X Y L (initial p) (p.h 3)) :
    Y (role b) (name (low b 1)) ∉
      plane (Y (role b) (name (low b 0))) (Y (role b) (name (high b 0))) := by
  have start_eq (r) : (initial p).eval (start r) = p.eval (start r) := by cases r <;> rfl
  have p_eq (r) : (initial p).eval (pWire r) = p.eval (pWire r) := by cases r <;> rfl
  have q_eq (r) : (initial p).eval (qWire r) = p.eval (qWire r) := by cases r <;> rfl
  have read (j) : readName (X (role b)) (Y (role b))
      (L ![p.eval (pWire (role b)),p.eval (qWire (role b)),p.eval (level (role b) j)]) =
        Y (role b) (name j) := by
    have eqn := base j
    rw [physical,wire_origin] at eqn
    rw [← eqn,readName_eq _ (inj _)]
  have lo := read (low b 0)
  have hi := read (high b 0)
  rw [level_low] at lo
  rw [level_high_zero] at hi
  intro inside
  apply avoid
  refine Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,?_⟩
  simp only [forbidden,start_eq,p_eq,q_eq,lo,hi]
  refine Finset.mem_image.mpr ⟨name (low b 1),Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside⟩,?_⟩
  rw [base,L.symm_apply_apply,physical,wire_origin]
  change p.eval (level (role b) (low b 1)) - p.eval (start (role b)) = p.h 4
  rw [level_low_one,add_sub_cancel_left]
end

/-- A neighborhood in the original product of named banks, for this fixed
finite crop. Only the first three redraw banks need to be capped. -/
theorem family_obstruction {S : Finset ℝ} {r M : ℕ} {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1)
    (zS : 0 ∈ S) (symm : ∀ x ∈ S, -x ∈ S) (kill : Kills z S) (e : Triple S ≃ Fin r)
    {N : Role → Type*} [∀ r, Fintype (N r)] {k n : ℕ} (T : Named N z k n)
    (unique : ∀ r, Function.Injective (source T r)) {s u g : Col} (frame : Frame s u g) {B₀ : Finset ℝ}
    (F : Family B₀ (patch T.table B₀ s u g) (column z e 1) (column z e 2) (exception z e) M)
    (a b : Triple S) (ban : NoRead (F.starts.image (fun v => (v ((e a).castAdd r),v (Fin.natAdd r (e b)))))) :
    ∀ᶠ Y in 𝓝 (source T), Realizes T Y → (∀ b, BankCap (Y (role b))) →
      (∀ v ∈ F.starts, F.steps 5 ∉ excluded (source T) Y frame.toPhysical
        (occurrence z (values e 0 v) (a,b,0)) (F.steps 4)) → False := by
  let q (o : F.starts) := values e F.steps o.val
  let p (oi : F.starts × Occ S) := occurrence z (q oi.1) oi.2
  obtain ⟨P⟩ := placement (p := p) unique frame (fun _ => rfl) (fun oi => core_assigned e F oi.1 oi.2)
  have good (o) : MvPolynomial.eval (q o) (gridPoly z S) ≠ 0 := family_good e F o
  have near := named_local_image hz h1 zS symm kill q good (source T) frame.toPhysical
    (fun o i => P.name (o,i)) (fun o i => P.base (o,i)) (fun o i j r => P.shared unique (i := (o,i)) (i' := (o,j)) (r := r))
  filter_upwards [near] with Y model
  intro rows cap avoid
  let i : Occ S := (a,b,0)
  let key (v : Bank) (o : F.starts) := (p (o,i)).eval (start (role v))
  have outside (v : Bank) (o : F.starts) :
      Y (role v) (P.name (o,i) (role v) (low v 1)) ∉
        plane (Y (role v) (P.name (o,i) (role v) (low v 0)))
          (Y (role v) (P.name (o,i) (role v) (high v 0))) := by
    apply off_from_exclusion (p := p (o,i)) unique v _ (P.base (o,i) (role v))
    have h : initial (p (o,i)) = occurrence z (values e 0 o.val) (a,b,0) := by
      simp [initial,p,q,i,occurrence,grid,leftStart,rightStart,offset,values]
      rfl
    rw [h]
    exact avoid o.val o.property
  obtain ⟨R,add,inj,lc⟩ := synchronized (fun o => p (o,i)) Y (fun o => P.name (o,i)) key
    (fun o v => P.injective ((regular_grid hz h1 (good o)).2 i) (role v))
    (fun _ _ _ eqn => P.shared unique ⟨rfl,rfl,eqn⟩)
    (fun v _ _ eqn => by simpa only [level_low] using P.level_eq (r := role v) eqn) cap outside
    (fun o => designated_of_columns (model o (fun j => P.marked_names rows (o,j))) i)
  have k0 (o : F.starts) : key 0 o = o.val ((e a).castAdd r) := by simp [key,p,q,i,occurrence,grid,leftStart,offset,values,role,start,Point.eval]
  have k1 (o : F.starts) : key 1 o = o.val (Fin.natAdd r (e b)) := by simp [key,p,q,i,occurrence,grid,rightStart,offset,values,role,start,Point.eval]
  apply count_finish (key := key) (fun _ => rfl) add inj (lc 0) _ ban
  intro w; constructor
  · intro hw; obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact ⟨⟨v,hv⟩,Prod.ext (k0 _) (k1 _)⟩
  · rintro ⟨o,rfl⟩; rw [k0,k1]; exact mem_image_of_mem _ o.property
end E101.Terminal.Packet

/-! Produce the simple integral root witness from the algebraic scalar itself. -/
namespace E101.Terminal.Packet
open Polynomial

theorem simple_root {z : ℝ} (alg : IsIntegral ℚ z) :
    ∃ P : ℤ[X], P.eval₂ (Int.castRingHom ℝ) z = 0 ∧ P.derivative.eval₂ (Int.castRingHom ℝ) z ≠ 0 := by
  let m := minpoly ℚ z
  have root : aeval z m = 0 := minpoly.aeval ℚ z
  have simple : aeval z m.derivative ≠ 0 := (minpoly.irreducible alg).separable.aeval_derivative_ne_zero root
  let P := IsLocalization.integerNormalization (nonZeroDivisors ℤ) m
  obtain ⟨b,hb,(he : P.map (algebraMap ℤ ℚ) = b • m)⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) m
  refine ⟨P,IsLocalization.integerNormalization_aeval_eq_zero _ m root,?_⟩
  change aeval z P.derivative ≠ 0
  rw [← aeval_map_algebraMap ℚ,← derivative_map,he,derivative_smul,map_zsmul,zsmul_eq_mul]
  exact mul_ne_zero (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hb)) simple

/-! ## Uniform crop threshold, nonuniform redraw precision -/
open Pivot Pivot.Role Sampler Finset Filter Topology
open scoped Classical

/-- The calibrated terminal bound. `Named` is `Sampler.Names`: its size,
density, two physical laws, true rank-two pencils, and distinct assigned
pencils are on the physical data. On a sufficiently close simultaneous
redraw only marked collinearities and the independent role caps are used.
No numerical labels are prescribed on the redraw. -/
theorem terminal_bound {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) {k : ℕ} (hk : 0 < k) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (N : Role → Type*) [∀ r, Fintype (N r)] (T : Named N z k n),
      (∀ r, Function.Injective (source T r)) →
      ∀ᶠ Y in 𝓝 (source T), Realizes T Y → (∀ b, BankCap (Y (role b))) → False := by
  by_cases alg : IsIntegral ℚ z
  · obtain ⟨P,root,simple⟩ := simple_root alg
    obtain ⟨S,inK,zS,symm,kill⟩ := three_state_circuit z P root simple
    let a := zeroTrip zS
    let : Nonempty (Triple S) := ⟨a⟩
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := Triple S))
    let e : Triple S ≃ Fin (r+1) := Fintype.equivFinOfCardEq hr
    let d := (minpoly ℚ z).natDegree
    obtain ⟨M,hM,sample⟩ := fixed_steps alg (column z e 1) (column z e 2) (column_field e inK 1)
      (column_field e inK 2) (K := boxCost k d) (by unfold boxCost restrictionCost; positivity) (3*ambientCap) 4 5 (by decide)
    obtain ⟨L₀,hL₀,fam⟩ := sample (exception z e) (exception_ne hz h1 e)
    obtain ⟨L₁,_,finish⟩ := no_private_readouts (V := Vec) alg hM
    let L := max L₀ L₁
    have pos : 0 < L := hL₀.trans_le (le_max_left ..)
    refine ⟨cropSize k d L,?_⟩
    intro n large N inst T unique
    obtain ⟨s,u,g,_,⟨frame⟩,mass⟩ := normal_box hz alg hk L pos T.table T.pencils large
    let B₀ := powerBox z d L
    let Families := Family B₀ (patch T.table B₀ s u g) (column z e 1) (column z e 2) (exception z e) M
    let origin v := occurrence z (values e 0 v) (a,a,0)
    have all : ∀ᶠ Y in 𝓝 (source T), ∀ F : Families,
        Realizes T Y → (∀ b, BankCap (Y (role b))) →
        (∀ v ∈ F.starts, F.steps 5 ∉ excluded (source T) Y frame.toPhysical (origin v) (F.steps 4)) →
        False := by
      apply eventually_all.mpr
      intro F
      apply family_obstruction hz h1 zS symm kill e T unique frame F a a
      intro A' B' C' ia ib cap law
      apply finish L (le_max_right ..) F (e a) (e a) A' B' C' ia ib _ law
      convert! cap using 1; ext; simp
    filter_upwards [all] with Y deny
    intro rows cap
    obtain ⟨F,outside⟩ := fam L (le_max_left ..) (patch T.table B₀ s u g)
      (fun _ h => (mem_patch.mp h).1) (by rw [powerBox_card]; exact mass)
      (fun v t => excluded (source T) Y frame.toPhysical (origin v) t)
      (fun v t => excluded_card _ _ _ _ _ cap)
    exact deny F rows cap outside
  · let K := restrictionCost k
    refine ⟨cropSize k ((K^2)^3+1) 2,?_⟩
    intro n large N inst T
    exact False.elim ((transcendental_bound (mt isAlgebraic_iff_isIntegral.mp alg) hk T.table).not_ge large)
end E101.Terminal.Packet
