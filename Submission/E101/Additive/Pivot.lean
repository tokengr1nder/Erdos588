/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Additive.PivotPhysical
public import Submission.E101.Additive.PivotAxisCert
public import Submission.E101.Additive.PivotMinors
public import Submission.E101.Additive.TerminalLocal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Submission.E101.Additive.Terminal
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public noncomputable section

/-! Two readings per named wire are actual projective normal coordinates.
This module identifies the entire single-packet kernel, not only a lower
bound for an unrelated evaluation matrix. -/
namespace E101.Terminal.Pivot
open Role Matrix Check LinearMap Module Filter Set Topology
open scoped Classical

@[simp] theorem Point.ev_zero {R} [CommRing R] (p : Point R) : p.eval 0 = 0 := rfl
@[simp] theorem Point.ev_one {R} [CommRing R] (p : Point R) : p.eval 1 = 1 := rfl

abbrev Raw := Fin 21 → ℝ
abbrev Vec := Fin 3 → ℝ

def den (p : Point ℝ) := p.z*(p.z-1)
def nrm (v : Vec) (X Y : ℝ) := v 2-X*v 0-Y*v 1
def block (Q : Raw) (n : Nat) : Vec := fun k => Q (Fin.ofNat 21 (3*n+k.val))
def read (p : Point ℝ) (r) (j : Slot r) (X Y : Expr) (Q : Raw) :=
  ∑ c, p.eval (reading r j X Y c)*Q c

/-- The matrix recipes are exactly formula (1). Its physical `(τ,u,v)` is
`den p • block Q 6` and `c = Q 20 − z*Q 19`. -/
theorem read_eq (p : Point ℝ) (r) (j : Slot r) (X Y : Expr) (Q : Raw) :
    read p r j X Y Q = nrm (block Q 0) (p.eval X) (p.eval Y) +
      sum5 (fun f => p.eval (phi r j f)*nrm (block Q (f.val+1)) (p.eval X) (p.eval Y)) +
      den p*(Q 18+Q 19*p.eval X+Q 20*p.eval Y)*(p.eval (derivKey r j)-p.eval (dq r)*p.eval Y) +
      (Q 20-p.z*Q 19)*(p.eval (pWire r)*p.eval X^2-p.eval (qWire r)*p.eval Y^2) := by
  simp [read,Fin.sum_univ_succ,reading,nrm,block,sum5,den,Point.eval,Fin.ofNat]; ring

def endIdx {r} (j : Slot r) (k : Fin 2) : Fin (2*r.count) := ⟨2*j.val+k.val, by omega⟩
def atWire (p : Point ℝ) (r) (j : Slot r) (w : Expr) (Q : Raw) :=
  let v := chart r (level r j) w
  read p r j v.1 v.2 Q

theorem packet_end (p : Point ℝ) (r) (j : Slot r) (k : Fin 2) (Q : Raw) :
    (matrix p (packet r)).mulVec Q (endIdx j k) = atWire p r j (if k=0 then 0 else 1) Q := by
  have h : (⟨(endIdx j k).val/2,by have := (endIdx j k).isLt; omega⟩ : Slot r) = j := Fin.ext (by dsimp [endIdx]; omega)
  have m : (endIdx j k).val%2=0 ↔ k=0 := by change (2*j.val+k.val)%2=0 ↔ k=0; omega
  simp only [matrix,mulVec,dotProduct,packet,packetAt,h,m,atWire,level,read]

theorem atWire_affine (p : Point ℝ) (r) (j : Slot r) (w : Expr) (Q : Raw) :
    atWire p r j w Q = (1-p.eval w)*atWire p r j 0 Q + p.eval w*atWire p r j 1 Q := by
  simp only [atWire,read,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro c _
  cases r <;> simp +decide [chart,qWire,pWire,dq,reading] <;>
    split_ifs <;> simp [Point.eval] <;> ring

def scale (p : Point ℝ) (r : Role) (c : Fin 21) : ℝ :=
  if c=0 then p.eval (pWire r) else if c=1 then p.eval (qWire r) else if c=2 then p.eval (start r)
  else if c.val<18 ∧ c.val%3=2 then p.h (Fin.ofNat 5 (c.val/3-1)) else 0

theorem scale_zero (p : Point ℝ) (r) : (matrix p (packet r)).mulVec (scale p r) = 0 := by
  funext i
  let j : Slot r := ⟨i.val/2,by omega⟩
  let k : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩
  have hi : endIdx j k = i := Fin.ext (by dsimp [j,k,endIdx]; omega)
  rw [← hi,packet_end]; change atWire .. = (0:ℝ)
  unfold atWire; rw [read_eq]
  generalize (if k=0 then (0:Expr) else 1) = w
  cases r <;> simp +decide [nrm,block,scale,chart,qWire,pWire,dq,level,levelAt,sum5,Point.eval,
    Fin.ofNat] <;> ring

theorem packet_kernel {p : Point ℝ} (h : Regular p) (r) :
    (matrix p (packet r)).mulVecLin.ker = Submodule.span ℝ {scale p r} := by
  have non : scale p r ≠ 0 := fun e => h.h4 (congrFun e 14)
  have le : Submodule.span ℝ {scale p r} ≤ (matrix p (packet r)).mulVecLin.ker :=
    Submodule.span_le.mpr (by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact scale_zero p r)
  have hr := (matrix p (packet r)).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at hr
  have hrank := h.packetRank r
  change 20 ≤ Module.finrank ℝ _ at hrank
  apply (Submodule.eq_of_le_of_finrank_le le ?_).symm
  rw [finrank_span_singleton non]; omega

/-- Fixing `(G₄)₃` makes the private vector, *all* generator velocities and
the three defect coordinates recoverable from just this one packet. -/
theorem packet_unique {p : Point ℝ} (h : Regular p) (r) {U V : Raw} (g : U 14 = V 14)
    (he : (matrix p (packet r)).mulVec U = (matrix p (packet r)).mulVec V) : U = V := by
  have hk : U-V ∈ (matrix p (packet r)).mulVecLin.ker := by
    change (matrix p (packet r)).mulVecLin (U-V) = 0; rw [map_sub,sub_eq_zero]; exact he
  rw [packet_kernel h,Submodule.mem_span_singleton] at hk
  obtain ⟨a,e⟩ := hk
  have e0 := congrFun e 14
  change a * p.h 3 = U 14-V 14 at e0
  have za : a=0 := (mul_eq_zero.mp (e0.trans (sub_eq_zero.mpr g))).resolve_right h.h4
  exact sub_eq_zero.mp (e.symm.trans (by rw [za,zero_smul]))

/-! The linearized marked incidences in affine charts for **all 198 wires**.
Eliminating output profiles here is a bound on the kernel of this map:
no assumption about dimensions of a realization variety is used. -/
section
set_option maxRecDepth 8000
abbrev State := (r : Role) → Fin (2*r.count) → ℝ
abbrev Equations := Bool → Cell → ℝ

def endL (r) (j : Slot r) (k : Fin 2) : State →ₗ[ℝ] ℝ :=
  (LinearMap.proj (φ := fun _ : Fin (2*r.count) => ℝ) (endIdx j k)).comp
    (LinearMap.proj (φ := fun r : Role => Fin (2*r.count) → ℝ) r)
def along (r) (j : Slot r) (w : ℝ) := (1-w) • endL r j 0 + w • endL r j 1
def site (p : Point ℝ) (r : Role) (i : Cell) :=
  along r (slot r i) (if r=B then p.eval (x i) else p.eval (y i))
def jac (p : Point ℝ) : State →ₗ[ℝ] Equations := LinearMap.pi fun b =>
  LinearMap.pi fun i => site p (out b) i - site p A i - p.eval (rho b) • site p B i

theorem jac_zero_iff (p : Point ℝ) (v : State) : v ∈ (jac p).ker ↔
    ∀ b i, site p (out b) i v = site p A i v + p.eval (rho b)*site p B i v := by
  change ((jac p) v = 0) ↔ _
  simp only [funext_iff,jac,LinearMap.pi_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,Pi.zero_apply]; grind

def axisPick (r) (j : Slot r) (k : Fin 2) :=
  if k=0 then endL r j 0 else endL r j 1 - endL r j 0

def restrictAxis : State →ₗ[ℝ] (Fin 180 → ℝ) := LinearMap.pi fun c =>
  if c.val<90 then axisPick A (Fin.ofNat 45 (c.val/2)) (Fin.ofNat 2 c.val)
  else axisPick B (Fin.ofNat 45 ((c.val-90)/2)) (Fin.ofNat 2 c.val)

theorem pick_a (v : State) (j k) : restrictAxis v (ai j k) = axisPick A j k v := by
  have hj := j.isLt; change _ < 45 at hj
  have e : Fin.ofNat 45 ((ai j k).val/2) = j := Fin.ext (by change ((2*j.val+k.val)/2)%45=j.val; omega)
  have f : Fin.ofNat 2 (ai j k).val = k := Fin.ext (by change (2*j.val+k.val)%2=k.val; omega)
  simp only [restrictAxis,LinearMap.pi_apply,ite_eq_left (show (ai j k).val<90 by dsimp [ai]; omega),e,f]

theorem pick_b (v : State) (j k) : restrictAxis v (bi j k) = axisPick B j k v := by
  have hj := j.isLt; change _ < 45 at hj
  have e : Fin.ofNat 45 (((bi j k).val-90)/2) = j := Fin.ext (by change (((90+2*j.val+k.val)-90)/2)%45=j.val; omega)
  have f : Fin.ofNat 2 (bi j k).val = k := Fin.ext (by change (90+2*j.val+k.val)%2=k.val; omega)
  simp only [restrictAxis,LinearMap.pi_apply,ite_eq_right (show ¬(bi j k).val<90 by dsimp [bi]; omega),e,f]

private theorem row_action {ι : Type} [Fintype ι] [DecidableEq ι] (p : Point ℝ) (v : ι → ℝ) (l : List (ι × Expr)) :
    ∑ j, p.eval (entry j l)*v j = (l.map (fun t => p.eval t.2 * v t.1)).sum := by
  induction l with
  | nil => simp [entry]
  | cons t l ih =>
    obtain ⟨k,e⟩ := t
    simp only [List.map_cons,List.sum_cons,← ih,entry]
    have he : p.eval e * v k = ∑ j, if k=j then p.eval e * v j else 0 := by simp
    rw [he,← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp_all [add_mul]

private theorem site_action (p : Point ℝ) (b : Bool) (i : Cell) (v : State) (w : Expr) :
    ((siteRow b i w).map (fun t => p.eval t.2*restrictAxis v t.1)).sum =
      p.eval w * (site p A i v + p.eval (rho b)*site p B i v) := by
  simp +decide [siteRow,site,axisPick,pick_a,pick_b,along]; ring

theorem axis_of_motion (p : Point ℝ) {v : State} (hv : v ∈ (jac p).ker) :
    restrictAxis v ∈ (matrix p axis).mulVecLin.ker := by
  apply funext; intro n
  change ∑ j, p.eval (entry j (axisRow n)) * restrictAxis v j = 0
  rw [row_action]; unfold axisRow
  have hs := triple_spec n
  generalize hg : triple n = g at hs ⊢
  obtain ⟨b,i,j,k⟩ := g
  simp only [List.map_append,List.sum_append,site_action,← (jac_zero_iff p v).mp hv]
  have ob : out b ≠ B := by cases b <;> decide
  simp [site,along,ob,hs.1,hs.2]; ring

private theorem ends_zero (p : Point ℝ) {v : State} (h : Regular p) (hv : v ∈ (jac p).ker)
    (ha : restrictAxis v = 0) : v=0 := by
  have za (j : Slot A) : endL A j 0 v = 0 ∧ endL A j 1 v = 0 := by
    have a := congrFun ha (ai j 0); have b := congrFun ha (ai j 1)
    rw [pick_a] at a b; simp [axisPick] at a b; exact ⟨a,by linarith⟩
  have zb (j : Slot B) : endL B j 0 v = 0 ∧ endL B j 1 v = 0 := by
    have a := congrFun ha (bi j 0); have b := congrFun ha (bi j 1)
    rw [pick_b] at a b; simp [axisPick] at a b; exact ⟨a,by linarith⟩
  have zo (b : Bool) (j : Slot (out b)) : endL (out b) j 0 v = 0 ∧ endL (out b) j 1 v = 0 := by
    have H := (jac_zero_iff p v).mp hv b
    obtain ⟨i,k,hh⟩ : ∃ i k, slot (out b) i=j ∧ slot (out b) k=j ∧ slot B i ≠ slot B k :=
      ⟨_,_,pairSites_spec b j⟩
    have neq : p.eval (y i) ≠ p.eval (y k) := fun e => hh.2.2 (h.levels B e)
    have hi := H i; have hk := H k
    simp [site,along,show out b ≠ B by cases b <;> decide,hh, (za _).1,(za _).2,(zb _).1,(zb _).2] at hi hk
    have d : (p.eval (y i)-p.eval (y k)) * (endL (out b) j 1 v - endL (out b) j 0 v)=0 := by linear_combination hi-hk
    have e := sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_left (sub_ne_zero.mpr neq))
    rw [e] at hi; constructor <;> nlinarith only [hi,e]
  funext r n
  let j : Slot r := ⟨n.val/2,by omega⟩
  let k : Fin 2 := ⟨n.val%2,by omega⟩
  have he : endIdx j k = n := Fin.ext (by dsimp [j,k,endIdx]; omega)
  rw [← he]; change endL r j k v = 0
  have pair : endL r j 0 v = 0 ∧ endL r j 1 v = 0 := by cases r; exacts [za j,zb j,zo false j,zo true j]
  rcases (show k=0 ∨ k=1 by omega) with e | e
  · simpa only [e] using pair.1
  · simpa only [e] using pair.2

theorem dim_motion_le_axis {p : Point ℝ} (h : Regular p) :
    finrank ℝ (jac p).ker ≤ finrank ℝ (matrix p axis).mulVecLin.ker := by
  let F := (restrictAxis.comp (jac p).ker.subtype).codRestrict (matrix p axis).mulVecLin.ker
    (fun v => axis_of_motion p v.property)
  apply LinearMap.finrank_le_finrank_of_injective (f := F)
  apply LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr ?_
  intro v e; exact Subtype.ext (ends_zero p h v.property (congrArg Subtype.val e))
end

/-! Transfer a checked one-variable minor to a proper polynomial exception
in **seven free scalar variables**. Distinctness tests are separate factors:
the rank witness need not itself have distinct physical levels. -/
section
open MvPolynomial
abbrev Free := MvPolynomial (Fin 7) ℝ

def coords {R} (z : R) (v : Fin 7 → R) : Point R := ⟨z,fun i => v (i.castAdd 2),v 5,v 6⟩
def symbolic (z : ℝ) : Point Free := coords (C z) X

theorem eval_recipe (z : ℝ) (v : Fin 7 → ℝ) (e : Expr) :
    eval v ((symbolic z).eval e) = (coords z v).eval e := by
  induction e <;> simp_all [Point.eval,symbolic,coords]

def minorPoly {m n d} (z : ℝ) (a : Fin m → Fin n → Expr) (c : Cert m n d) : Free :=
  ((matrix (symbolic z) a).submatrix c.rows c.cols).det

theorem eval_minor {m n d} (z : ℝ) (v : Fin 7 → ℝ) (a : Fin m → Fin n → Expr) (c : Cert m n d) :
    eval v (minorPoly z a c) = ((matrix (coords z v) a).submatrix c.rows c.cols).det := by
  rw [minorPoly,RingHom.map_det]; congr 1; ext i j; exact eval_recipe ..

theorem proper_minor {m n d} {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) {a : Fin m → Fin n → Expr}
    {c : Cert m n d} (h : Valid a c) : minorPoly z a c ≠ 0 := by
  let v : Fin 7 → ℝ := ![1,-1,1,-1,1,0,0]
  have e : coords z v = witness z := by unfold coords witness; congr 1; funext i; fin_cases i <;> rfl
  intro eqn; have H := eval_minor z v a c; rw [eqn,map_zero,e] at H; exact h.det_ne hz h1 H.symm

theorem rank_at_minor {m n d} {z : ℝ} {v : Fin 7 → ℝ} {a : Fin m → Fin n → Expr} {c : Cert m n d}
    (h : eval v (minorPoly z a c) ≠ 0) : d ≤ (matrix (coords z v) a).rank := by
  rw [eval_minor] at h
  simpa [Matrix.rank_of_det_ne_zero h] using (matrix (coords z v) a).rank_submatrix_le c.rows c.cols

def sep (z : ℝ) (r) (i j : Slot r) : Free :=
  if i=j then 1 else (symbolic z).eval (level r i - level r j)

private theorem coordinate_level (z : ℝ) (r) (j : Slot r) (f : Factor) :
    let v : Fin 7 → ℝ := Pi.single (f.castAdd 2) 1
    (coords z v).eval (level r j) = (coords z v).eval (phi r j f) := by
  intro v; have hs : (coords z v).eval (start r) = 0 := by
    cases r <;> fin_cases f <;> simp [start,v,coords,Pi.single_apply,Point.eval]
  simp only [level,levelAt,Point.ev_add,hs,zero_add,sum5,Point.ev_mul]
  fin_cases f <;> simp [v,coords,Point.eval,Pi.single_apply]

theorem proper_sep {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) (r) (i j : Slot r) : sep z r i j ≠ 0 := by
  classical
  by_cases h : i=j
  · simp [sep,h]
  have hf : ∃ f, key r i f ≠ key r j f := by by_contra! he; exact h (key_inj r he)
  obtain ⟨f,hf⟩ := hf
  let v : Fin 7 → ℝ := Pi.single (f.castAdd 2) 1
  have hn := tag_separates (coords z v) hz h1 r f _ _ hf
  intro eqn
  have e := congrArg (eval v) eqn
  rw [sep,ite_eq_right h,eval_recipe,Point.ev_sub,map_zero] at e
  exact hn ((coordinate_level z r i f).symm.trans ((sub_eq_zero.mp e).trans (coordinate_level z r j f)))

/-! Simultaneous exact rank lower bounds on the real locus, for every
`λ ≠ 0,1`, with no algebraicity hypothesis. -/

/-- Variables 0,…,4 are the common steps; 5 and 6 are the two starts. -/
def goodPoly (z : ℝ) : Free := X 3 * minorPoly z axis axisCert *
  (∏ r, minorPoly z (packet r) (packetCert r)) * ∏ r, ∏ i, ∏ j, sep z r i j

theorem goodPoly_ne {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) : goodPoly z ≠ 0 := by
  unfold goodPoly
  simp only [mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies]
  exact ⟨⟨⟨X_ne_zero _,proper_minor hz h1 validAxis⟩,fun r => proper_minor hz h1 (validPacket r)⟩,
    proper_sep hz h1⟩

theorem regular_of_generic {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) {v : Fin 7 → ℝ}
    (h : eval v (goodPoly z) ≠ 0) : Regular (coords z v) := by
  simp only [goodPoly,map_mul,map_prod,eval_X,mul_ne_zero_iff,Finset.prod_ne_zero_iff,
    Finset.mem_univ,true_implies] at h
  refine ⟨hz,h1,h.1.1.1,?_,rank_at_minor h.1.1.2,fun r => rank_at_minor (h.1.2 r)⟩
  intro r i j e
  by_contra n
  have H := h.2 r i j; rw [sep,ite_eq_right n,eval_recipe,Point.ev_sub] at H
  exact H (sub_eq_zero.mpr e)

end

/-! Image = tangent for the actual inner core. Parameters 0–2 are the A
private vector, 3–19 are the common generator and defect coordinates (the
fourth generator's last coordinate is omitted), and 20–22 are the B vector. -/

abbrev Parameters := Fin 23 → ℝ
abbrev Form := Parameters →ₗ[ℝ] ℝ

def common (c : Fin 21) : Form := if c=14 then 0 else LinearMap.proj (Fin.ofNat 23 (if c.val<14 then c.val else c.val-1))
def wa (k : Fin 3) : Form := LinearMap.proj (Fin.ofNat 23 k.val)
def wb (k : Fin 3) : Form := LinearMap.proj (Fin.ofNat 23 (20+k.val))
def defect (p : Point ℝ) (k : Fin 3) : Form := den p • ![-common 19,-common 20,common 18] k

def privateW (p : Point ℝ) (r : Role) (k : Fin 3) : Form := match r with
  | A => wa k | B => wb k | C => wa k+wb k | D => wa k+p.z • wb k+p.t • defect p k

def params (p : Point ℝ) (r : Role) : Parameters →ₗ[ℝ] Raw := LinearMap.pi fun c =>
  if c.val<3 then privateW p r (Fin.ofNat 3 c.val) else common c

def profiles (p : Point ℝ) : Parameters →ₗ[ℝ] State := LinearMap.pi fun r =>
  (matrix p (packet r)).mulVecLin.comp (params p r)

def generator (v : Parameters) (f : Factor) : Vec := fun k => common (Fin.ofNat 21 (3*(f.val+1)+k.val)) v

theorem base_block (p : Point ℝ) (v : Parameters) (r) : block (params p r v) 0 = fun k => privateW p r k v := by
  funext k; fin_cases k <;> rfl

theorem gen_block (p : Point ℝ) (v : Parameters) (r) (f : Factor) : block (params p r v) (f.val+1) = generator v f := by
  funext k; fin_cases f <;> fin_cases k <;> rfl

theorem site_profiles (p : Point ℝ) (r : Role) (i : Cell) (v : Parameters) :
    site p r i (profiles p v) = read p r (slot r i) (x i) (y i) (params p r v) := by
  let w := if r=B then x i else y i
  let j := slot r i
  have e : (if r=B then p.eval (x i) else p.eval (y i)) = p.eval w := by dsimp [w]; split <;> rfl
  change (1-_)* (matrix p (packet r)).mulVec _ (endIdx j 0) + _*(matrix p (packet r)).mulVec _ (endIdx j 1) = _
  rw [e,packet_end,packet_end]; simp only [ite_true,show (1:Fin 2) ≠ 0 by decide,ite_false]
  rw [← atWire_affine]; unfold atWire
  have hx : p.eval (chart r (level r j) w).1 = p.eval (x i) := by
    cases r <;> simp +decide [chart,w,j,qWire,x]
    · have hc := level_law p false i; simp [out,rho,x] at hc; linarith
    · have hd := level_law p true i; simp [out,rho,x] at hd; linarith
  have hy : p.eval (chart r (level r j) w).2 = p.eval (y i) := by cases r <;> simp +decide [chart,w,j,y]
  simp only [read_eq,hx,hy,j]

theorem profiles_tangent (p : Point ℝ) : (profiles p).range ≤ (jac p).ker := by
  rintro _ ⟨v,rfl⟩; apply (jac_zero_iff ..).mpr; intro b i
  simp only [site_profiles,read_eq,base_block,gen_block,phi_law,deriv_law]
  cases b <;> simp +decide [out,rho,dq,pWire,qWire,privateW,nrm,defect,sum5,Point.eval,
    show ∀ r, params p r v 18 = common 18 v by intro; rfl,
    show ∀ r, params p r v 19 = common 19 v by intro; rfl,
    show ∀ r, params p r v 20 = common 20 v by intro; rfl] <;> ring

theorem profiles_injective {p : Point ℝ} (h : Regular p) : Function.Injective (profiles p) := by
  apply LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr ?_
  intro v he
  have Z (r : Role) : params p r v = 0 := packet_unique h r rfl (by
    rw [Matrix.mulVec_zero]; exact congrFun he r)
  funext k
  let r := if k.val<20 then A else B
  let c := Fin.ofNat 21 (if k.val<14 then k.val else if k.val<20 then k.val+1 else k.val-20)
  have pick : params p r v c = v k := by dsimp only [r,c]; fin_cases k <;> rfl
  exact pick.symm.trans (congrFun (Z r) c)

/-- Rank-nullity now closes both inequalities, without assuming that the true
point is smooth or that motions arise by differentiating a path of redraws. -/
theorem image_eq_tangent {p : Point ℝ} (h : Regular p) : (profiles p).range = (jac p).ker := by
  have da := (matrix p axis).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at da
  have ra := h.axisRank; change 157 ≤ finrank ℝ (matrix p axis).mulVecLin.range at ra
  have dm := dim_motion_le_axis h
  apply Submodule.eq_of_le_of_finrank_le (profiles_tangent _) ?_
  rw [finrank_range_of_inj (profiles_injective h),finrank_fin_fun]; omega

theorem unique_parameters {p : Point ℝ} (h : Regular p) {w : State} (hw : jac p w = 0) :
    ∃! v, profiles p v = w := by
  obtain ⟨v,e⟩ := (image_eq_tangent h).ge (show w ∈ (jac p).ker from hw)
  exact ⟨v,e,fun q hq => profiles_injective h (hq.trans e.symm)⟩

/-! Select independent equations and complementary coordinates *from the
linear maps*. Unlike `local_model_of_pivots`, this promotion lemma requires
neither a preselected invertible minor nor a parameter slice as input. -/
section
variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

theorem local_of_tangent {f : E → F} {model : P → E} {p : P}
    {J : E →L[ℝ] F} {M : P →L[ℝ] E} (hf : HasStrictFDerivAt f J (model p))
    (hm : HasStrictFDerivAt model M p) (ht : J.ker ≤ M.range)
    (sol : ∀ᶠ q in 𝓝 p, f (model q) = f (model p)) :
    ∀ᶠ x in 𝓝 (model p), f x = f (model p) → x ∈ range model := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let K := J.ker
  let R := J.range
  obtain ⟨K',hK⟩ := K.exists_isCompl
  obtain ⟨R',hR⟩ := R.exists_isCompl
  let a := (K.projectionOnto K' hK).toContinuousLinearMap
  let b := (R.projectionOnto R' hR).toContinuousLinearMap
  have eqJ : (b.comp J).toLinearMap = J.toLinearMap.rangeRestrict := by
    ext x; exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hR (J.toLinearMap.rangeRestrict x))
  have hc : IsCompl a.ker (b.comp J).ker := by
    change IsCompl (K.projectionOnto K' hK).ker (b.comp J).toLinearMap.ker
    rw [Submodule.ker_projectionOnto hK,eqJ,ker_rangeRestrict]; exact hK.symm
  let D := (equivProdOfSurjectiveOfIsCompl a.toLinearMap (b.comp J).toLinearMap
    (Submodule.range_projectionOnto hK) (by rw [eqJ]; exact LinearMap.range_rangeRestrict _) hc).toContinuousLinearEquiv
  have onto : (a.comp M).range = ⊤ := by
    apply range_eq_top.mpr; intro k
    obtain ⟨q,hq⟩ := ht k.property; use q
    change M q = k at hq; change a (M q) = k; rw [hq]; exact Submodule.projectionOnto_apply_left hK k
  have h := E101.Terminal.local_model_of_pivots model a (b ∘ f) p D
    (a.hasStrictFDerivAt.prodMk (b.hasStrictFDerivAt.comp _ hf)) _ (a.hasStrictFDerivAt.comp _ hm)
    onto a.continuous.continuousAt hm.continuousAt _ (sol.mono fun q e => congrArg b e)
  exact h.mono fun x hx eqn => hx (congrArg b eqn)
end

/-! The actual nonlinear chart. The origin represents `(p,q,k)` on each
physical wire, and the two residuals on each marked cell are its A,B,C and
A,B,D triple determinants. There is no equation for an unmarked incidence. -/

def slope (r) (j : Slot r) := endL r j 1 - endL r j 0

/-- Affine chart normalized by the first normal coefficient, except for B
where the second is normalized. This is a chart on rays, not a choice of a
common homogeneous scale for the redraw. -/
def wire (p : Point ℝ) (v : State) (r) (j : Slot r) : Vec :=
  if r=B then ![-slope r j v,1,p.eval (level r j)+endL r j 0 v]
  else ![1,p.eval (qWire r)-slope r j v,p.eval (level r j)+endL r j 0 v]

def incidences (p : Point ℝ) (v : State) : Equations := fun b i =>
  Matrix.det (Matrix.of ![wire p v A (slot A i),wire p v B (slot B i),wire p v (out b) (slot (out b) i)])

theorem wire_origin (p : Point ℝ) (r) (j : Slot r) : wire p 0 r j = ![p.eval (pWire r),p.eval (qWire r),p.eval (level r j)] := by
  cases r <;> simp +decide [wire,pWire,qWire]

private theorem det_formula (p : Point ℝ) (v : State) (b : Bool) (i : Cell) :
    let a := slot A i; let d := slot B i; let o := slot (out b) i
    let X := p.eval (x i)+endL A a 0 v; let Y := p.eval (y i)+endL B d 0 v
    incidences p v b i = (1-slope A a v*slope B d v)*(p.eval (level (out b) o)+endL (out b) o 0 v) -
      (X+slope A a v*Y) - (p.eval (rho b)-slope (out b) o v)*(Y+slope B d v*X) := by
  dsimp only; rw [incidences,Matrix.det_fin_three]; cases b <;> simp +decide [wire,out,qWire,rho,x,y] <;> ring

@[simp] theorem incidences_origin (p : Point ℝ) : incidences p 0 = 0 := by
  funext b i; rw [det_formula]; simp [level_law]

theorem incidence_derivative (p : Point ℝ) : HasStrictFDerivAt (incidences p) (jac p).toContinuousLinearMap 0 := by
  apply hasStrictFDerivAt_pi''; intro b; apply hasStrictFDerivAt_pi''; intro i
  let a := slot A i; let d := slot B i; let o := slot (out b) i
  let c (n : ℝ) := hasStrictFDerivAt_const (𝕜 := ℝ) n (0:State)
  let sl (r) (j : Slot r) := (slope r j).toContinuousLinearMap.hasStrictFDerivAt (x := (0:State))
  let off (r) (j : Slot r) := (c (p.eval (level r j))).add ((endL r j 0).toContinuousLinearMap.hasStrictFDerivAt)
  have H := (((c 1).sub ((sl A a).mul (sl B d))).mul (off (out b) o)).sub
    ((off A a).add ((sl A a).mul (off B d)))
  have T := H.sub (((c (p.eval (rho b))).sub (sl (out b) o)).mul ((off B d).add ((sl B d).mul (off A a))))
  convert! T using 1
  · funext v; exact det_formula p v b i
  · ext v
    have ob : out b ≠ B := by cases b <;> decide
    simp +decide [jac,site,along,ob,slope,a,d,o,x,y]; ring

/-! The exact homogeneous model and its differential. Divisions are only
used on the neighborhood where the indicated chart normalizers are nonzero.
The inner tile alone has three extra tangent directions; it is *not* claimed
that its fixed-ratio additive model fills a neighborhood. -/

def Shared (p q : Point ℝ) (r : Role) : Prop := p.z=q.z ∧ p.h=q.h ∧ p.eval (start r)=q.eval (start r)

private theorem atom_congr {p q : Point ℝ} (hz : p.z=q.z) (a : Atom) :
    p.eval a.val=q.eval a.val ∧ p.eval a.der=q.eval a.der := by cases a <;> simp [Atom.val,Atom.der,Point.eval,hz]

theorem Shared.phi {p q : Point ℝ} {r} (h : Shared p q r) (j f) : p.eval (phi r j f)=q.eval (phi r j f) :=
  (atom_congr h.1 _).1

theorem Shared.level {p q : Point ℝ} {r} (h : Shared p q r) (j) : p.eval (level r j)=q.eval (level r j) := by
  simp [Pivot.level,levelAt,sum5,h.phi,h.2.2,Point.eval,h.2.1]

/-- The private measurement does not need either of the other starts. -/
theorem Shared.packet {p q : Point ℝ} {r} (h : Shared p q r) : matrix p (packet r) = matrix q (packet r) := by
  have D (j) : p.eval (derivKey r j) = q.eval (derivKey r j) := by
    simp [derivKey,sum5,(atom_congr h.1 _).2,Point.eval,h.2.1]
  have L (j) : p.eval (levelAt (start r) r j) = q.eval (levelAt (start r) r j) := h.level j
  apply Matrix.ext; intro i c
  simp only [matrix,Pivot.packet,packetAt]
  cases r <;> simp +decide [chart,reading,qWire,pWire,dq] <;> split_ifs <;>
    simp [Point.eval,h.1,h.phi,L,D]

theorem shared_unique {p q : Point ℝ} (hp : Regular p) {r} (S : Shared p q r) {a b}
    (e : profiles p a r = profiles q b r) : params p r a = params q r b := by
  apply packet_unique hp r (U := params p r a) (V := params q r b) rfl
  change (matrix p (packet r)).mulVec _ = (matrix q (packet r)).mulVec _ at e
  rwa [← S.packet] at e

def shift (p : Point ℝ) (r) (j : Slot r) (Q : Raw) : Vec := fun k =>
  block Q 0 k + sum5 (fun f => p.eval (phi r j f)*block Q (f.val+1) k)

def ordinary (v : Parameters) : Prop := common 18 v=0 ∧ common 19 v=0 ∧ common 20 v=0

theorem ordinary_read (p : Point ℝ) (r) (j : Slot r) (X Y v) (hv : ordinary v) :
    read p r j X Y (params p r v) = nrm (shift p r j (params p r v)) (p.eval X) (p.eval Y) := by
  rw [read_eq]; simp [shift,nrm,sum5,show params p r v 18 = 0 from hv.1,
    show params p r v 19 = 0 from hv.2.1,show params p r v 20 = 0 from hv.2.2]; ring

def homogeneous (p : Point ℝ) (v : Parameters) (r) (j : Slot r) := wire p 0 r j + shift p r j (params p r v)
def normIndex (r : Role) : Fin 3 := if r=B then 1 else 0

def normFactor (p : Point ℝ) (v : Parameters) (r) (j : Slot r) := 1+shift p r j (params p r v) (normIndex r)
def chartOK (p : Point ℝ) (v : Parameters) : Prop := ∀ r j, normFactor p v r j ≠ 0

private def scaleForm (p : Point ℝ) (r) (j : Slot r) : Form :=
  let k := normIndex r
  privateW p r k + sum5 (fun f => p.eval (phi r j f) • common (Fin.ofNat 21 (3*(f.val+1)+k.val)))

private theorem norm_eq (p : Point ℝ) (v : Parameters) (r) (j : Slot r) :
    normFactor p v r j = 1+scaleForm p r j v := by
  simp only [normFactor,shift,base_block,gen_block]; simp [scaleForm,generator,sum5]

@[simp] theorem norm_zero (p : Point ℝ) (r) (j : Slot r) : normFactor p 0 r j = 1 := by simp [norm_eq]

theorem chart_near (p : Point ℝ) : ∀ᶠ v in 𝓝 0, chartOK p v := by
  apply eventually_all.mpr; intro r; apply eventually_all.mpr; intro j
  simp only [norm_eq]; apply ContinuousAt.eventually_ne
  · exact continuousAt_const.add (scaleForm p r j).toContinuousLinearMap.continuous.continuousAt
  · simp

def draw (p : Point ℝ) (v : Parameters) : State := fun r i =>
  profiles p v r i / normFactor p v r ⟨i.val/2,by omega⟩

@[simp] theorem draw_zero (p : Point ℝ) : draw p 0 = 0 := by funext r i; simp [draw]

theorem draw_derivative (p : Point ℝ) : HasStrictFDerivAt (draw p) (profiles p).toContinuousLinearMap 0 := by
  apply hasStrictFDerivAt_pi''; intro r; apply hasStrictFDerivAt_pi''; intro i
  let j : Slot r := ⟨i.val/2,by omega⟩
  let L := ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.proj r).comp (profiles p).toContinuousLinearMap))
  let D := (scaleForm p r j).toContinuousLinearMap
  have hd := (hasStrictFDerivAt_const (𝕜 := ℝ) 1 (0:Parameters)).add D.hasStrictFDerivAt
  have hh := L.hasStrictFDerivAt.mul ((hasStrictFDerivAt_inv' (𝕜 := ℝ) (x := (1 + D 0 : ℝ)) (by simp)).comp 0 hd)
  simpa [draw,div_eq_mul_inv,norm_eq,L,D,j,Function.comp_def,Pi.mul_def] using! hh

/-- A redraw in the model really has the claimed representative at *every*
named slot, with a nonzero normalization on the chart neighborhood. -/
theorem homogeneous_eq (p : Point ℝ) (v : Parameters) (hv : ordinary v) (ok : chartOK p v)
    (r) (j : Slot r) : normFactor p v r j • wire p (draw p v) r j = homogeneous p v r j := by
  have E (k : Fin 2) : endL r j k (draw p v) =
      nrm (shift p r j (params p r v)) (p.eval (chart r (level r j) (if k=0 then 0 else 1)).1)
        (p.eval (chart r (level r j) (if k=0 then 0 else 1)).2) / normFactor p v r j := by
    have eqj : (⟨(endIdx j k).val/2,by have := (endIdx j k).isLt; omega⟩ : Slot r)=j := Fin.ext (by dsimp [endIdx]; omega)
    change (matrix p (packet r)).mulVec _ (endIdx j k) / _ = _
    rw [packet_end,eqj]; exact congrArg (·/normFactor p v r j) (ordinary_read p r j _ _ v hv)
  have hn := ok r j
  rw [homogeneous,wire_origin]
  generalize he : shift p r j (params p r v) = T at E ⊢
  have hu : normFactor p v r j = 1+T (normIndex r) := by rw [normFactor,he]
  rw [hu] at hn E ⊢
  cases r <;> funext k <;> fin_cases k <;> simp +decide [wire,slope,E,chart,normIndex,nrm,pWire,qWire] at hn ⊢ <;>
    field_simp [hn] <;> ring

theorem homogeneous_law (p : Point ℝ) (v : Parameters) (hv : ordinary v) (b : Bool) (i : Cell) :
    homogeneous p v (out b) (slot (out b) i) = homogeneous p v A (slot A i) +
      p.eval (rho b) • homogeneous p v B (slot B i) := by
  funext k
  simp only [homogeneous,wire_origin,shift,base_block,gen_block,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,phi_law,level_law]
  cases b <;> fin_cases k <;> simp +decide [out,rho,privateW,defect,hv.1,hv.2.1,hv.2.2,
    qWire,pWire,x,y,sum5,Point.eval] <;> ring

private theorem triple_vanish (a b c : Vec) (u v w z : ℝ) (hn : w≠0) (h : w • c = u • a + z • (v • b)) :
    Matrix.det (Matrix.of ![a,b,c]) = 0 := by
  have e : c = w⁻¹ • (u • a + z • (v • b)) := by rw [← h,inv_smul_smul₀ hn]
  rw [e,Matrix.det_fin_three]; simp; ring

theorem draw_exact (p : Point ℝ) (v : Parameters) (hv : ordinary v) (ok : chartOK p v) : incidences p (draw p v) = 0 := by
  funext b i
  apply triple_vanish _ _ _ (normFactor p v A (slot A i)) (normFactor p v B (slot B i)) _ (p.eval (rho b)) (ok (out b) (slot (out b) i))
  simp only [homogeneous_eq p v hv ok]; exact homogeneous_law p v hv b i

/-! Exact promotion for a finite gluing of actual cores. The only remaining
linear input here is an outer **signal** test (that compatible private
parameters have zero defect), not an assumption on a derivative or on
nearby realizations. Repeated packets are imposed as equalities of whole
charts. Adding more coincidences to the redraw only restricts the conclusion. -/
section
variable {I : Type} [Fintype I]

/-- Private labels with equal starts carry the same redraw. -/
def Agrees (p : I → Point ℝ) (v : I → State) := ∀ i j r, Shared (p i) (p j) r → v i r = v j r

def compatible (p : I → Point ℝ) : Submodule ℝ (I → Parameters) where
  carrier := {w | ∀ i j r, Shared (p i) (p j) r → params (p i) r (w i) = params (p j) r (w j)}
  zero_mem' := by simp
  add_mem' := by intro u v hu hv i j r hs; simp only [Pi.add_apply,map_add,hu i j r hs,hv i j r hs]
  smul_mem' := by intro a v hv i j r hs; simp only [Pi.smul_apply,map_smul,hv i j r hs]

def Pinned (p : I → Point ℝ) := ∀ w : compatible p, ∀ i, ordinary (w.val i)

private def glueMap (p : I → Point ℝ) : (I → State) →ₗ[ℝ] (I → I → State) := by
  classical
  exact LinearMap.pi fun i => LinearMap.pi fun j => LinearMap.pi fun r =>
    if Shared (p i) (p j) r then
      (LinearMap.proj (φ := fun r => Fin (2*r.count) → ℝ) r).comp (LinearMap.proj (R := ℝ) (φ := fun _ : I => State) i - LinearMap.proj j) else 0

omit [Fintype I] in
private theorem glue_zero (p : I → Point ℝ) (v) : glueMap p v = 0 ↔ Agrees p v := by
  classical
  constructor
  · intro e i j r hs; have H := congrFun (congrFun (congrFun e i) j) r
    simpa [glueMap,hs,sub_eq_zero] using H
  · intro H; funext i j r; by_cases hs : Shared (p i) (p j) r
    · simp [glueMap,hs,H i j r hs]
    · simp [glueMap,hs]

private def eqPatch (p : I → Point ℝ) (v : I → State) := (fun i => incidences (p i) (v i), glueMap p v)
private def jacPatch (p : I → Point ℝ) := (LinearMap.pi fun i => (jac (p i)).comp (LinearMap.proj i)).prod (glueMap p)
private theorem der_eqPatch (p : I → Point ℝ) :
    HasStrictFDerivAt (eqPatch p) (jacPatch p).toContinuousLinearMap 0 := by
  have a := hasStrictFDerivAt_pi.mpr (fun i : I => (incidence_derivative (p i)).comp (0 : I → State)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => State) i).hasStrictFDerivAt)
  exact a.prodMk (glueMap p).toContinuousLinearMap.hasStrictFDerivAt

private def part (p : I → Point ℝ) (i : I) := (LinearMap.proj i).comp (compatible p).subtype
private def modelPatch (p : I → Point ℝ) (w : compatible p) := fun i => draw (p i) (w.val i)
private def linPatch (p : I → Point ℝ) := LinearMap.pi fun i => (profiles (p i)).comp (part p i)
private theorem der_modelPatch (p : I → Point ℝ) : HasStrictFDerivAt (modelPatch p) (linPatch p).toContinuousLinearMap 0 := by
  apply hasStrictFDerivAt_pi''; intro i
  exact (draw_derivative (p i)).comp 0 (part p i).toContinuousLinearMap.hasStrictFDerivAt

omit [Fintype I] in
private theorem patch_tangent (p : I → Point ℝ) (h : ∀ i, Regular (p i)) :
    (jacPatch p).ker ≤ (linPatch p).range := by
  intro v hv
  have J : ∀ i, jac (p i) (v i) = 0 := fun i => congrFun (congrArg Prod.fst hv) i
  have G := (glue_zero p v).mp (congrArg Prod.snd hv)
  choose w hw using fun i => (unique_parameters (h i) (J i)).exists
  have good : w ∈ compatible p := by
    intro i j r hs; exact shared_unique (h i) hs (by rw [hw,hw]; exact G i j r hs)
  exact ⟨⟨w,good⟩,funext hw⟩

omit [Fintype I] in
private theorem model_agrees (p : I → Point ℝ) (w : compatible p) : Agrees p (modelPatch p w) := by
  intro i j r hs; have e := w.property i j r hs
  have v : profiles (p i) (w.val i) r = profiles (p j) (w.val j) r := by
    change (matrix (p i) (packet r)).mulVec (params (p i) r _) = (matrix (p j) (packet r)).mulVec (params (p j) r _); rw [hs.packet,e]
  funext n; simp [modelPatch,draw,v,normFactor,shift,e,sum5,hs.phi]

/-- Every sufficiently close simultaneous realization has an exact chart-safe
model, not just the same tangent space. The parameters can then be used in
`homogeneous_eq` on every private slot. -/
theorem local_pinned (p : I → Point ℝ) (h : ∀ i, Regular (p i)) (pin : Pinned p) :
    ∀ᶠ v in 𝓝 (0 : I → State), Agrees p v → (∀ i, incidences (p i) (v i) = 0) →
      ∃ w : compatible p, (∀ i, chartOK (p i) (w.val i)) ∧ ∀ i, draw (p i) (w.val i) = v i := by
  classical
  let ok (w : compatible p) := ∀ i, chartOK (p i) (w.val i)
  have near : ∀ᶠ w in 𝓝 (0 : compatible p), ok w := eventually_all.mpr fun i =>
    ((part p i).toContinuousLinearMap.continuous.tendsto 0) (chart_near (p i))
  have ok0 : ok 0 := mem_of_mem_nhds near
  let safe (w : compatible p) := if ok w then modelPatch p w else 0
  have he : modelPatch p =ᶠ[𝓝 0] safe := near.mono fun w hw => (ite_eq_left hw).symm
  have base : safe 0 = 0 := by rw [show safe 0 = modelPatch p 0 from ite_eq_left ok0]; funext i; exact draw_zero _
  have sol : ∀ᶠ w in 𝓝 (0 : compatible p), eqPatch p (safe w) = eqPatch p (safe 0) := by
    filter_upwards [near,he] with w hw eqn
    rw [base,← eqn]; apply Prod.ext
    · funext i; exact (draw_exact _ _ (pin w i) (hw i)).trans (incidences_origin _).symm
    · change glueMap p _ = glueMap p 0; rw [map_zero]; exact (glue_zero ..).mpr (model_agrees p w)
  have prom := local_of_tangent (p := 0) (f := eqPatch p) (model := safe) (J := (jacPatch p).toContinuousLinearMap)
    (by rw [base]; exact der_eqPatch p) ((der_modelPatch p).congr_of_eventuallyEq he) (patch_tangent p h) sol
  rw [base] at prom
  filter_upwards [prom] with v hv; intro agree eqn
  obtain ⟨w,hw⟩ := hv (Prod.ext (funext fun i => (eqn i).trans (incidences_origin _).symm)
    (((glue_zero ..).mpr agree).trans (map_zero _).symm))
  by_cases pass : ok w
  · exact ⟨w,pass,fun i => congrFun ((ite_eq_left pass).symm.trans hw) i⟩
  · have z : v = 0 := hw.symm.trans (ite_eq_right pass)
    exact ⟨0,ok0,fun i => by rw [z]; exact draw_zero _⟩
end

/-! Scalar version of the finite cyclic gluing argument. No polynomial
identity is differentiated on the number field. -/
section
open Polynomial
abbrev Triple (S : Finset ℝ) := {a : Fin 3 → S // (a 0 : ℝ) + a 1 + a 2 = 0}
abbrev Occ (S : Finset ℝ) := Triple S × Triple S × Fin 3

def signal {S} (a : Triple S) (l : Fin 3) : ℝ := a.val l

def tripleOf {S : Finset ℝ} {x y z : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (e : x+y+z=0) : Triple S :=
  ⟨![⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩],e⟩

def zeroTrip {S : Finset ℝ} (z : 0 ∈ S) := tripleOf z z z (by ring)
def next (l : Fin 3) := l+1
def offset {S} (a : Triple S) (l : Fin 3) : ℝ := ![0,signal a 0,signal a 0 + signal a 1] l

theorem offset_zero {S} (z : 0 ∈ S) (l : Fin 3) : offset (zeroTrip z) l = 0 := by
  fin_cases l <;> simp [offset,zeroTrip,tripleOf,signal]

theorem offset_step {S} (a : Triple S) (l : Fin 3) : offset a (next l) = offset a l + signal a l := by
  have eqn : signal a 0 + signal a 1 + signal a 2 = 0 := a.property
  fin_cases l <;> simp [next,offset]; linarith

/-- The linear condition installed by the separable three-state alphabet. -/
def Kills (z : ℝ) (S : Finset ℝ) := ∀ (F G J : ℝ → ℝ) (b : ℝ), F 0=0 → G 0=0 → J 0=0 →
    (∀ x ∈ S, ∀ y ∈ S, ∀ w ∈ S, x+y+w=0 → F x+G y+J w=0) →
    (∀ x ∈ S, z*x ∈ S → F (z*x)=z*F x+x*b) → b=0

theorem cyclic_pin {z H : ℝ} {S : Finset ℝ} (hs : 0 ∈ S) (symm : ∀ x ∈ S, -x ∈ S) (kill : Kills z S)
    (A B : Triple S → Fin 3 → ℝ)
    (zero : ∀ a l, signal a l = 0 → A a (next l) = A a l)
    (sum : ∀ a b l, signal a l = signal b l → A a (next l)-A a l = B b l-B b (next l))
    (mix : ∀ a b l, signal a l = z*signal b l →
      A a (next l)-A a l = z*(B b l-B b (next l))+signal b l*H) : H=0 := by
  classical
  have ex (x : ℝ) (hx : x ∈ S) (l : Fin 3) : ∃ a : Triple S, signal a l = x := by
    fin_cases l
    · exact ⟨tripleOf hx (symm _ hx) hs (by ring),rfl⟩
    · exact ⟨tripleOf (symm _ hx) hx hs (by ring),rfl⟩
    · exact ⟨tripleOf (symm _ hx) hs hx (by ring),rfl⟩
  let rep (l : Fin 3) (x : ℝ) := if hx : x ∈ S then (ex x hx l).choose else zeroTrip hs
  have val (l : Fin 3) (x : ℝ) (hx : x ∈ S) : signal (rep l x) l = x := by dsimp only [rep]; rw [dite_eq_left hx]; exact (ex x hx l).choose_spec
  let F (l : Fin 3) (x : ℝ) := A (rep l x) (next l)-A (rep l x) l
  have right (l) (b : Triple S) : F l (signal b l) = B b l-B b (next l) := sum _ _ _ (val l _ (b.val l).property)
  have left (l) (a : Triple S) : F l (signal a l) = A a (next l)-A a l := (right l a).trans (sum a a l rfl).symm
  have fz (l) : F l 0 = 0 := sub_eq_zero.mpr (zero _ _ (val l 0 hs))
  apply kill (F 0) (F 1) (F 2) H (fz _) (fz _) (fz _)
  · intro x hx y hy w hw e
    let a := tripleOf hx hy hw e
    change F 0 (signal a 0) + F 1 (signal a 1) + F 2 (signal a 2) = 0
    rw [left,left,left]; change A a 1-A a 0+(A a 2-A a 1)+(A a 0-A a 2)=0; ring
  · intro x hx hz
    let a := rep 0 (z*x); let b := rep 0 x
    have ha : signal a 0=z*x := val 0 _ hz
    have hb : signal b 0=x := val 0 _ hx
    rw [← ha,← hb,left,right]
    exact mix a b 0 (by rw [ha,hb])

end

/-! Instantiate the finite gluing and the local rank argument on the actual
three-state array. Equalities used below are equalities of physical packet
starts. No genericity of an *infinitesimal change of the starts* is used. -/
section
variable {S : Finset ℝ}

def leftStart (s : Triple S → ℝ) (h : ℝ) (a l) := s a + offset a l*h
def rightStart (t : Triple S → ℝ) (h : ℝ) (b l) := t b - offset b l*h

def grid (z : ℝ) (h : Factor → ℝ) (u : ℝ) (s t : Triple S → ℝ) (i : Occ S) : Point ℝ :=
  ⟨z,h,leftStart s u i.1 i.2.2,rightStart t u i.2.1 i.2.2⟩

private theorem left_next (s : Triple S → ℝ) (h a l) :
    leftStart s h a (next l) = leftStart s h a l + signal a l*h := by simp only [leftStart,offset_step]; ring
private theorem right_next (t : Triple S → ℝ) (h b l) :
    rightStart t h b (next l) = rightStart t h b l - signal b l*h := by simp only [rightStart,offset_step]; ring

variable {z : ℝ} {h : Factor → ℝ} {u : ℝ} {s t : Triple S → ℝ}
local notation "P" => grid z h u s t

private theorem private_eq (w : compatible P) {i j r} (hs : Shared (P i) (P j) r) (k) :
    privateW (P i) r k (w.val i) = privateW (P j) r k (w.val j) := by
  have e := congrArg (fun Q => block Q 0 k) (w.property i j r hs); simpa only [base_block] using e

/-- One shared A hop and one shared B hop suffice to compare to the zero
triple at state zero, including for the defect and every generator column. -/
theorem grid_common (zS : 0 ∈ S) (w : compatible P) (c : Fin 21) (hc : 3 ≤ c.val) (i : Occ S) :
    common c (w.val i) = common c (w.val (zeroTrip zS,zeroTrip zS,0)) := by
  let O := zeroTrip zS
  obtain ⟨a,b,l⟩ := i
  have eqn {i j r} (hs : Shared (P i) (P j) r) : common c (w.val i) = common c (w.val j) := by
    simpa only [params,LinearMap.pi_apply,ite_eq_right (not_lt.mpr hc)] using congrFun (w.property i j r hs) c
  trans common c (w.val (a,O,l))
  · exact eqn (r := A) ⟨rfl,rfl,rfl⟩
  · apply eqn (r := B); refine ⟨rfl,rfl,?_⟩
    simp [start,Point.eval,grid,rightStart,O,offset_zero]

theorem grid_pinned (hz : z ≠ 0) (h1 : z ≠ 1) (hu : u ≠ 0) (zS : 0 ∈ S)
    (symm : ∀ x ∈ S, -x ∈ S) (kill : Kills z S) : Pinned P := by
  intro w i
  let O := zeroTrip zS
  let ref : Occ S := (O,O,0)
  have killed (k : Fin 3) : defect (P ref) k (w.val ref) = 0 := by
    let H := defect (P ref) k (w.val ref)
    let L (a : Triple S) (l : Fin 3) := wa k (w.val (a,O,l))
    let R (b : Triple S) (l : Fin 3) := wb k (w.val (O,b,l))
    have la (a b l) : wa k (w.val (a,b,l)) = L a l := private_eq w (i := (a,b,l)) (j := (a,O,l)) (r := A) ⟨rfl,rfl,rfl⟩ k
    have rb (a b l) : wb k (w.val (a,b,l)) = R b l := private_eq w (i := (a,b,l)) (j := (O,b,l)) (r := B) ⟨rfl,rfl,rfl⟩ k
    have hd (j : Occ S) : defect (P j) k (w.val j) = H := by
      fin_cases k <;> simp [defect,H,den,grid,grid_common zS w _ (by decide : 3 ≤ (19:Fin 21).val) j,
        grid_common zS w _ (by decide : 3 ≤ (20:Fin 21).val) j, grid_common zS w _ (by decide : 3 ≤ (18:Fin 21).val) j,ref,O]
    have oc (a b l) : privateW (P (a,b,l)) C k (w.val (a,b,l)) = L a l+R b l := by simp [privateW,la,rb]
    have od (a b l) : privateW (P (a,b,l)) D k (w.val (a,b,l)) = L a l+z*R b l+rightStart t u b l*H := by
      simp only [privateW,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,la,rb,hd]; rfl
    have pin : u*H=0 := by
      apply cyclic_pin zS symm kill L R
      · intro a l e
        apply private_eq w (r := A) (i := (a,O,next l)) (j := (a,O,l)) _ k
        exact ⟨rfl,rfl,show leftStart s u a (next l)=leftStart s u a l by rw [left_next,e]; ring⟩
      · intro a b l e
        have hs : Shared (P (a,b,next l)) (P (a,b,l)) C := by
          refine ⟨rfl,rfl,?_⟩; change leftStart s u a (next l)+rightStart t u b (next l) = _
          rw [left_next,right_next,e]; change _ = leftStart s u a l+rightStart t u b l; ring
        have eqn := private_eq w hs k; rw [oc,oc] at eqn; linarith
      · intro a b l e
        have hs : Shared (P (a,b,next l)) (P (a,b,l)) D := by
          refine ⟨rfl,rfl,?_⟩; change leftStart s u a (next l)+z*rightStart t u b (next l) = _
          rw [left_next,right_next,e]; change _ = leftStart s u a l+z*rightStart t u b l; ring
        have eqn := private_eq w hs k; rw [od,od,right_next] at eqn; linear_combination eqn
    exact (mul_eq_zero.mp pin).resolve_left hu
  have non : den (P ref) ≠ 0 := mul_ne_zero hz (sub_ne_zero.mpr h1)
  have f := killed 0; have g := killed 1; have k := killed 2
  change den (P ref) * -common 19 (w.val ref) = 0 at f
  change den (P ref) * -common 20 (w.val ref) = 0 at g
  change den (P ref) * common 18 (w.val ref) = 0 at k
  have H (c : Fin 21) (hc : 3 ≤ c.val) : common c (w.val i) = common c (w.val ref) := grid_common zS w c hc i
  exact ⟨(H 18 (by decide)).trans ((mul_eq_zero.mp k).resolve_left non),
    (H 19 (by decide)).trans (neg_eq_zero.mp ((mul_eq_zero.mp f).resolve_left non)),
    (H 20 (by decide)).trans (neg_eq_zero.mp ((mul_eq_zero.mp g).resolve_left non))⟩
end

/-! Proper simultaneous exceptions for the three-state array. Pullback at
any one copy has a polynomial left inverse: set the outer step to zero and
send every left/right start to the corresponding independent inner start.
Only *after* this argument is the outer nonzero-step factor imposed. -/
section
open MvPolynomial
abbrev Variable (S : Finset ℝ) := Option Factor ⊕ (Triple S ⊕ Triple S)
abbrev Values (S : Finset ℝ) := Variable S → ℝ
variable {S : Finset ℝ}

def occurrence (z : ℝ) (v : Values S) := grid z (fun f => v (.inl (some f))) (v (.inl none))
  (fun a => v (.inr (.inl a))) (fun b => v (.inr (.inr b)))

def substitution (i : Occ S) : Fin 7 → MvPolynomial (Variable S) ℝ :=
  let h (f : Factor) := X (Sum.inl (some f))
  ![h 0,h 1,h 2,h 3,h 4,X (.inr (.inl i.1))+C (offset i.1 i.2.2)*X (.inl none),
    X (.inr (.inr i.2.1))-C (offset i.2.1 i.2.2)*X (.inl none)]

private def retract : Variable S → Free
  | .inl none => 0 | .inl (some f) => X (f.castAdd 2) | .inr (.inl _) => X 5 | .inr (.inr _) => X 6

private theorem retract_sub (i : Occ S) : (fun j => bind₁ retract (substitution i j)) = X := by
  funext j; fin_cases j <;> simp [substitution,retract]

def gridPoly (z : ℝ) (S : Finset ℝ) : MvPolynomial (Variable S) ℝ :=
  X (.inl none) * ∏ i : Occ S, bind₁ (substitution i) (goodPoly z)

theorem gridPoly_ne {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) (S : Finset ℝ) : gridPoly z S ≠ 0 := by
  classical
  apply mul_ne_zero (X_ne_zero _) <| Finset.prod_ne_zero_iff.mpr ?_
  intro i _ h
  have e := congrArg (bind₁ (retract (S := S))) h
  simp only [bind₁_bind₁,retract_sub,bind₁_X_left,AlgHom.coe_id,id_eq,map_zero,goodPoly_ne hz h1] at e

theorem regular_grid {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) {v : Values S} (h : eval v (gridPoly z S) ≠ 0) :
    v (.inl none) ≠ 0 ∧ ∀ i, Regular (occurrence z v i) := by
  classical
  simp only [gridPoly,map_mul,map_prod,eval_X,mul_ne_zero_iff,Finset.prod_ne_zero_iff,
    Finset.mem_univ,true_implies] at h
  refine ⟨h.1,fun i => ?_⟩
  let localV (j) := eval v (substitution i j)
  have e : eval localV (goodPoly z) ≠ 0 := by
    have H := h.2 i
    rwa [show eval v (bind₁ (substitution i) (goodPoly z)) = eval localV (goodPoly z) from
      eval₂Hom_bind₁ (RingHom.id ℝ) v _ _] at H
  have pt : coords z localV = occurrence z v i := by
    unfold coords occurrence grid; congr 1
    · funext f; fin_cases f <;> simp [localV,substitution]
    · simp [localV,substitution,leftStart]
    · simp [localV,substitution,rightStart]
  exact pt ▸ regular_of_generic hz h1 e
end

/-! # Terminal inner pivots and local additive image

`inner_certificate` is uniform over the real punctured ratio line. For a
single core the tangent has **three more** directions than the ordinary
fixed-ratio additive parametrization. `terminal_local_image` is the exact
neighborhood result for that parametrization, after the three-state circuit
has removed those directions. `motion_packet_data` exposes (1) in physical
units, and `regular_in_box` gives occurrences even on independently prescribed
infinite lists of steps and starts. All assertions concern the marked triples at
the given physical configuration; no limit of derivatives of redraws occurs.
-/

def baseColumn (p : Point ℝ) (v : Parameters) (r : Role) : Vec :=
  ![p.eval (pWire r),p.eval (qWire r),p.eval (start r)] + fun k => privateW p r k v

def genColumn (p : Point ℝ) (v : Parameters) (f : Factor) : Vec := ![0,0,p.h f] + generator v f

theorem homogeneous_form (p : Point ℝ) (v) (r) (j : Slot r) :
    homogeneous p v r j = baseColumn p v r + ∑ f : Factor, p.eval (phi r j f) • genColumn p v f := by
  funext k
  simp only [homogeneous,wire_origin,Pi.add_apply,shift,base_block,gen_block]
  fin_cases k <;> simp [baseColumn,genColumn,vecHead,vecTail,Fin.sum_univ_succ,sum5,level,levelAt,Point.eval] <;> ring

theorem base_law (p : Point ℝ) (v : Parameters) (h : ordinary v) (b : Bool) :
    baseColumn p v (out b) = baseColumn p v A + p.eval (rho b) • baseColumn p v B := by
  funext k; cases b <;> fin_cases k <;> simp +decide [baseColumn,vecHead,vecTail,out,qWire,pWire,start,rho,privateW,
    defect,h.1,h.2.1,h.2.2,Point.eval] <;> ring

theorem base_shared {p q : Point ℝ} {v w r} (h : Shared p q r) (e : params p r v = params q r w) :
    baseColumn p v r = baseColumn q w r := by
  have eqn := congrArg (block · 0) e; rw [base_block,base_block] at eqn
  unfold baseColumn; rw [eqn,h.2.2]; cases r <;> simp [pWire,qWire,Point.eval,h.1]

abbrev Banks := (r : Role) → Slot r → Vec

/-- Formula (5) on all named projective columns. `G` is global. `U` is
private to a packet start and satisfies both **exact** outer laws. -/
def HasColumns {I : Type} (p : I → Point ℝ) (Y : I → Banks) : Prop :=
  ∃ (G : Factor → Vec) (U : I → Role → Vec),
    (∀ i j r, Shared (p i) (p j) r → U i r = U j r) ∧
    (∀ i b, U i (out b) = U i A + (p i).eval (rho b) • U i B) ∧
    ∀ i r (j : Slot r), ∃ a : ℝ, a ≠ 0 ∧ a • Y i r j =
      U i r + ∑ f : Factor, (p i).eval (phi r j f) • G f

def AdditiveImage {I : Type} (p : I → Point ℝ) (v : I → State) := HasColumns p (fun i => wire (p i) (v i))

theorem local_grid_image {S : Finset ℝ} {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1)
    (zS : 0 ∈ S) (symm : ∀ x ∈ S, -x ∈ S) (kill : Kills z S) {v : Values S}
    (good : MvPolynomial.eval v (gridPoly z S) ≠ 0) :
    let p := occurrence z v
    ∀ᶠ w in 𝓝 (0 : Occ S → State), Agrees p w → (∀ i, incidences (p i) (w i) = 0) → AdditiveImage p w := by
  intro p
  obtain ⟨h0,reg⟩ := regular_grid hz h1 good
  have pin : Pinned p := grid_pinned hz h1 h0 zS symm kill
  filter_upwards [local_pinned p reg pin] with w hw; intro agree inc
  obtain ⟨a,ok,eqn⟩ := hw agree inc
  let ref : Occ S := (zeroTrip zS,zeroTrip zS,0)
  have gen (i : Occ S) (f : Factor) : genColumn (p i) (a.val i) f = genColumn (p ref) (a.val ref) f := by
    funext k; change _ + common _ (a.val i) = _ + common _ (a.val ref)
    have hc : 3 ≤ (Fin.ofNat 21 (3*(f.val+1)+k.val)).val := by revert f k; decide
    rw [grid_common zS a _ hc i]; rfl
  refine ⟨genColumn (p ref) (a.val ref),fun i => baseColumn (p i) (a.val i),
    fun i j r hs => base_shared hs (a.property i j r hs),fun i => base_law _ _ (pin a i),?_⟩
  intro i r j; refine ⟨_,ok i r j,?_⟩
  dsimp only
  rw [← eqn i,homogeneous_eq _ _ (pin a i) (ok i),homogeneous_form]; simp only [gen i]

/-! A homogeneous-representative interface to the local chart theorem. The
redraw need not use the chart normalization; only the actual marked ray
incidences and equality of rays on shared packets are tested. -/

def physical (p : Point ℝ) : Banks := wire p 0

def fromColumns (p : Point ℝ) (Y : Banks) : State := fun r i =>
  let j : Slot r := ⟨i.val/2,by omega⟩
  let v := chart r (level r j) (if i.val%2=0 then 0 else 1)
  nrm (Y r j) (p.eval v.1) (p.eval v.2) / Y r j (normIndex r)

@[simp] theorem physical_normal (p : Point ℝ) (r) (j : Slot r) : physical p r j (normIndex r)=1 := by
  cases r <;> simp +decide [physical,wire_origin,normIndex,pWire,qWire]

@[simp] theorem from_physical (p : Point ℝ) : fromColumns p (physical p) = 0 := by
  funext r i; unfold fromColumns; dsimp only
  generalize (if i.val%2=0 then (0:Expr) else 1)=w
  rw [physical_normal,div_one]; cases r <;> simp +decide [physical,wire_origin,nrm,pWire,qWire,chart]; ring

private theorem eval_cont (r) (j : Slot r) (k : Fin 3) : Continuous (fun Y : Banks => Y r j k) :=
  (continuous_apply k).comp ((continuous_apply j).comp (continuous_apply r))

theorem from_continuous (p : Point ℝ) : ContinuousAt (fromColumns p) (physical p) := by
  apply continuousAt_pi.mpr; intro r; apply continuousAt_pi.mpr; intro i
  unfold fromColumns nrm; dsimp only; apply ContinuousAt.div
  · fun_prop
  · exact (eval_cont ..).continuousAt
  · simp

theorem from_normalize (p : Point ℝ) (Y : Banks) (r) (j : Slot r) (nz : Y r j (normIndex r) ≠ 0) :
    Y r j (normIndex r) • wire p (fromColumns p Y) r j = Y r j := by
  have E (k : Fin 2) : endL r j k (fromColumns p Y) =
      let v := chart r (level r j) (if k=0 then 0 else 1)
      nrm (Y r j) (p.eval v.1) (p.eval v.2) / Y r j (normIndex r) := by
    change fromColumns p Y r (endIdx j k) = _; unfold fromColumns
    have e : (⟨(endIdx j k).val/2,by have := (endIdx j k).isLt; omega⟩ : Slot r)=j := Fin.ext (by dsimp [endIdx]; omega)
    have f : (endIdx j k).val%2=0 ↔ k=0 := by change (2*j.val+k.val)%2=0 ↔ k=0; omega
    simp only [e,f]
  cases r <;> funext k <;> fin_cases k <;> simp +decide [wire,slope,E,chart,normIndex,nrm,qWire] at nz ⊢ <;>
    field_simp [nz] <;> ring

/-- Chart coordinates are unchanged by independent nonzero ray scalings. -/
theorem from_shared {p q : Point ℝ} {Y Z : Banks} {r} (h : Shared p q r)
    (same : ∀ j, ∃ a : ℝ, a ≠ 0 ∧ Z r j = a • Y r j) : fromColumns p Y r = fromColumns q Z r := by
  funext i; let j : Slot r := ⟨i.val/2,by omega⟩
  obtain ⟨a,ha,e⟩ := same j
  unfold fromColumns; dsimp only; change _ = nrm (Z r j) _ _ / Z r j (normIndex r)
  have scal (X Y' : ℝ) : nrm (a • Y r j) X Y' = a * nrm (Y r j) X Y' := by simp [nrm]; ring
  rw [e,scal,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ ha]
  by_cases k : i.val%2=0 <;> cases r <;> simp +decide [chart,qWire,Point.eval,h.level,h.1,j,k]

private theorem det_scale (a b c : Vec) (x y z : ℝ) : Matrix.det (Matrix.of ![x • a,y • b,z • c]) =
    x*y*z * Matrix.det (Matrix.of ![a,b,c]) := by rw [det_fin_three,det_fin_three]; simp; ring

def marked (Y : Banks) := ∀ b i, Matrix.det (Matrix.of ![Y A (slot A i), Y B (slot B i), Y (out b) (slot (out b) i)]) = 0

theorem marked_from {p : Point ℝ} {Y : Banks} (nz : ∀ r j, Y r j (normIndex r) ≠ 0) (h : marked Y) :
    incidences p (fromColumns p Y) = 0 := by
  funext b i; have e := h b i
  rw [← from_normalize p Y A _ (nz A _),← from_normalize p Y B _ (nz B _),
    ← from_normalize p Y (out b) _ (nz (out b) _),det_scale] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (mul_ne_zero (nz _ _) (nz _ _)) (nz _ _))

/-- Transfer the model image without fixing the scales in the input redraw. -/
theorem redraw_local {I : Type} [Fintype I] (p : I → Point ℝ)
    (localImage : ∀ᶠ w in 𝓝 (0 : I → State), Agrees p w → (∀ i, incidences (p i) (w i)=0) → AdditiveImage p w) :
    ∀ᶠ Y in 𝓝 (fun i => physical (p i)),
      (∀ i j r, Shared (p i) (p j) r → ∀ k, ∃ a : ℝ, a ≠ 0 ∧ Y j r k = a • Y i r k) →
      (∀ i, marked (Y i)) → HasColumns p Y := by
  let F (Y : I → Banks) (i) := fromColumns (p i) (Y i)
  have hc : ContinuousAt F (fun i => physical (p i)) := continuousAt_pi.mpr fun i =>
    (from_continuous (p i)).comp_of_eq (continuous_apply (A := fun _ : I => Banks) i).continuousAt rfl
  have b : F (fun i => physical (p i)) = 0 := funext fun _ => from_physical _
  have hn : ∀ᶠ Y in 𝓝 (fun i => physical (p i)), ∀ i r j, Y i r j (normIndex r) ≠ 0 := by
    apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro r; apply eventually_all.mpr; intro j
    apply ContinuousAt.eventually_ne
    · exact ((eval_cont r j _).comp (continuous_apply i)).continuousAt
    · simp
  filter_upwards [hn,hc.tendsto (b ▸ localImage)] with Y nz loc; intro same inc
  obtain ⟨G,U,glue,laws,rep⟩ := loc (fun i j r hs => from_shared hs (same i j r hs))
    (fun i => marked_from (nz i) (inc i))
  refine ⟨G,U,glue,laws,?_⟩; intro i r j
  obtain ⟨a,ha,e⟩ := rep i r j
  refine ⟨a / Y i r j (normIndex r),div_ne_zero ha (nz i r j),?_⟩
  conv_lhs => arg 2; rw [← from_normalize (p i) (Y i) r j (nz i r j)]
  rwa [smul_smul,div_mul_cancel₀ _ (nz i r j)]
end E101.Terminal.Pivot
