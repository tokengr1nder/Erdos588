/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Mathlib.Tactic
public import Mathlib.Combinatorics.Additive.Corner.Roth

@[expose] public noncomputable section

/-!
# Finite separability circuit for a terminal additive defect

The functions need only obey the linear tests *on the specified finite list*.
In `notes/terminal-circuit.md` the defect is a three-vector; apply this scalar
lemma to its coordinates. No extension of a Freiman map to a derivation is used.
-/

namespace E101.Terminal
open Polynomial
open scoped Classical

/-- Add, negate, and dilate on this finite list of signals. -/
structure CircuitTests (t : ℝ) (S : Finset ℝ) (F : ℝ → ℝ) (b : ℝ) : Prop where
  zero : F 0 = 0
  add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S → F (x+y) = F x + F y
  neg : ∀ x ∈ S, -x ∈ S → F (-x) = -F x
  dil : ∀ x ∈ S, t*x ∈ S → F (t*x) = t*F x + x*b

private theorem CircuitTests.restrict {t b : ℝ} {S T : Finset ℝ} {F : ℝ → ℝ}
    (h : CircuitTests t T F b) (sub : S ⊆ T) : CircuitTests t S F b :=
  ⟨h.zero, fun _ hx _ hy hz => h.add _ (sub hx) _ (sub hy) (sub hz),
    fun _ hx hy => h.neg _ (sub hx) (sub hy), fun _ hx hy => h.dil _ (sub hx) (sub hy)⟩

private abbrev coeff (t : ℝ) := Subfield.closure ({t} : Set ℝ)

private def Certified (t x dx : ℝ) : Prop :=
  ∃ S : Finset ℝ, (∀ y ∈ S, y ∈ coeff t) ∧ x ∈ S ∧ ∀ F b, CircuitTests t S F b → F x = x * F 1 + dx*b

private theorem cert_zero (t : ℝ) : Certified t 0 0 :=
  ⟨{0}, by simp, by simp, fun _ _ h => by simpa using h.zero⟩

private theorem cert_one (t : ℝ) : Certified t 1 0 := ⟨{1}, by simp, by simp, fun _ _ _ => by simp⟩

private theorem cert_add {t x y dx dy : ℝ} (hx : Certified t x dx) (hy : Certified t y dy) :
    Certified t (x+y) (dx+dy) := by
  obtain ⟨S, hs, hx, ex⟩ := hx
  obtain ⟨T, ht, hy, ey⟩ := hy
  refine ⟨insert (x+y) (S ∪ T), ?_, by simp, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact (coeff t).add_mem (hs _ hx) (ht _ hy)
    · exact (Finset.mem_union.mp h).elim (hs z) (ht z)
  intro F b H
  have s : S ⊆ insert (x+y) (S ∪ T) := Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert ..)
  have u : T ⊆ insert (x+y) (S ∪ T) := Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert ..)
  rw [H.add x (s hx) y (u hy) (by simp), ex F b (H.restrict s), ey F b (H.restrict u)]
  ring

private theorem cert_neg {t x dx : ℝ} (h : Certified t x dx) : Certified t (-x) (-dx) := by
  obtain ⟨S, hs, hx, ex⟩ := h
  refine ⟨insert (-x) S, ?_, by simp, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact (coeff t).neg_mem (hs _ hx)
    · exact hs _ h
  intro F b H
  have s := Finset.subset_insert (-x) S
  rw [H.neg x (s hx) (by simp), ex F b (H.restrict s)]
  ring

private theorem cert_dil {t x dx : ℝ} (h : Certified t x dx) : Certified t (t*x) (x+t*dx) := by
  obtain ⟨S, hs, hx, ex⟩ := h
  refine ⟨insert (t*x) S, ?_, by simp, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact (coeff t).mul_mem (Subfield.subset_closure (by simp)) (hs _ hx)
    · exact hs _ h
  intro F b H
  have s := Finset.subset_insert (t*x) S
  rw [H.dil x (s hx) (by simp), ex F b (H.restrict s)]
  ring

private theorem cert_nat (t : ℝ) (n : ℕ) : Certified t (n : ℝ) 0 := by
  induction n with
  | zero => simpa using cert_zero t
  | succ n ih => simpa using cert_add ih (cert_one t)

private theorem cert_int (t : ℝ) (n : ℤ) : Certified t (n : ℝ) 0 := by
  cases n with
  | ofNat n => simpa using cert_nat t n
  | negSucc n => simpa using cert_neg (cert_nat t (n+1))

private abbrev val (t : ℝ) (p : ℤ[X]) := p.eval₂ (Int.castRingHom ℝ) t

private theorem cert_poly (t : ℝ) (p : ℤ[X]) : Certified t (val t p) (val t p.derivative) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simpa [val, derivative_add, eval₂_add] using cert_add hf hg
  | monomial n a =>
    induction n with
    | zero =>
      change Certified t (val t (C a)) (val t (C a).derivative)
      simpa only [val, eval₂_C, derivative_C, eval₂_zero, Int.coe_castRingHom] using cert_int t a
    | succ n ih =>
      rw [← Polynomial.X_mul_monomial]
      simpa only [val, derivative_mul, eval₂_mul, eval₂_add, derivative_X, eval₂_one,
        one_mul, eval₂_X] using cert_dil ih

/-- A simple algebraic root admits a *finite* list of tests killing the defect.
The certificate is independent of the trial function and its defect value. -/
theorem finite_separability_circuit (t : ℝ) (p : ℤ[X])
    (hp : p.eval₂ (Int.castRingHom ℝ) t = 0)
    (hs : p.derivative.eval₂ (Int.castRingHom ℝ) t ≠ 0) :
    ∃ S : Finset ℝ, (∀ x ∈ S, x ∈ Subfield.closure ({t} : Set ℝ)) ∧
      ∀ (F : ℝ → ℝ) (b : ℝ), CircuitTests t S F b → b = 0 := by
  obtain ⟨S, hS, _, e⟩ := cert_poly t p
  refine ⟨S, hS, fun F b H => ?_⟩
  have he := e F b H
  change F (p.eval₂ _ t) = p.eval₂ _ t * F 1 + p.derivative.eval₂ _ t * b at he
  rw [hp, H.zero, zero_mul, zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hs

/-! The three oriented increments around the states in the outer circuit. -/

/-- Permuting `(x,-x,0)` synchronizes three colored signals; then all zero-sum
triangles test addition. Only triples in the one finite list are queried. -/
theorem tests_of_three_states {t b : ℝ} {S : Finset ℝ} (h0 : 0 ∈ S)
    (hn : ∀ x ∈ S, -x ∈ S) (F G J : ℝ → ℝ) (zF : F 0 = 0) (zG : G 0 = 0) (zJ : J 0 = 0)
    (tr : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+y+z=0 → F x+G y+J z=0)
    (dil : ∀ x ∈ S, t*x ∈ S → F (t*x) = t*F x+x*b) : CircuitTests t S F b := by
  have sync (x : ℝ) (hx : x ∈ S) : F x = G x ∧ F x = J x ∧ F (-x) = -F x := by grind
  refine ⟨zF, ?_, fun x hx _ => (sync x hx).2.2, dil⟩
  intro x hx y hy hz
  have s := tr x hx y hy (-(x+y)) (hn _ hz) (by ring)
  have h₁ := (sync y hy).1
  have h₂ := (sync _ (hn _ hz)).2.1
  have h₃ := (sync _ hz).2.2
  linarith

/-- The alphabet can be chosen in `Q(t)` and symmetric before seeing any
of the three signals or the defect. Apply to each real defect coordinate. -/
theorem three_state_circuit (t : ℝ) (p : ℤ[X])
    (hp : p.eval₂ (Int.castRingHom ℝ) t = 0)
    (hs : p.derivative.eval₂ (Int.castRingHom ℝ) t ≠ 0) :
    ∃ S : Finset ℝ, (∀ x ∈ S, x ∈ Subfield.closure ({t} : Set ℝ)) ∧ 0 ∈ S ∧
      (∀ x ∈ S, -x ∈ S) ∧ ∀ (F G J : ℝ → ℝ) (b : ℝ), F 0=0 → G 0=0 → J 0=0 →
        (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+y+z=0 → F x+G y+J z=0) →
        (∀ x ∈ S, t*x ∈ S → F (t*x)=t*F x+x*b) → b=0 := by
  obtain ⟨S, inK, pin⟩ := finite_separability_circuit t p hp hs
  let U := insert (0 : ℝ) S
  let V := U ∪ U.image Neg.neg
  have memV (x : ℝ) : x ∈ V ↔ x ∈ U ∨ -x ∈ U := by simp [V, neg_eq_iff_eq_neg]
  have symmV (x : ℝ) (hx : x ∈ V) : -x ∈ V := by simpa only [memV, neg_neg, or_comm] using (memV x).mp hx
  have inU (x : ℝ) (hx : x ∈ U) : x ∈ Subfield.closure ({t} : Set ℝ) := by
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact zero_mem _
    exact inK _ h
  have sub : S ⊆ V := fun x hx => (memV x).mpr (.inl (by simp [U, hx]))
  have z : 0 ∈ V := (memV _).mpr (.inl (by simp [U]))
  refine ⟨V, ?_, z, symmV, ?_⟩
  · intro x hx
    rcases (memV _).mp hx with h | h
    · exact inU x h
    · simpa using (Subfield.closure ({t} : Set ℝ)).neg_mem (inU _ h)
  intro F G J b zF zG zJ tr dil
  have H := tests_of_three_states z symmV F G J zF zG zJ tr dil
  exact pin F b ⟨zF, fun x hx y hy h => H.add x (sub hx) y (sub hy) (sub h),
    fun x hx h => H.neg x (sub hx) (sub h), fun x hx h => dil x (sub hx) (sub h)⟩

/-! Uniqueness of the vector readout from a four-slot projective parallelogram. -/

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The first two scales on a lifted parallelogram must coincide. -/
theorem square_scales (x d y : V) (hi : LinearIndependent ℝ ![x, d, y])
    (a b c e : ℝ) (h : a • x + e • (y+d) = b • (x+d) + c • y) :
    a = b := by
  let z : Fin 3 → ℝ := ![a-b, e-b, e-c]
  have zero : ∑ i, z i • (![x,d,y] : Fin 3 → V) i = 0 := by
    rw [Fin.sum_univ_three]
    change (a-b) • x + (e-b) • d + (e-c) • y = 0
    rw [← sub_eq_zero.mpr h]
    simp only [sub_smul, smul_add]
    abel
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hi z zero 0)
end

/-! ## Corner supersaturation in three small lists of an arbitrary additive group -/
open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
variable {A B C G : Type*} [Fintype A] [Fintype B] [Fintype C] [AddCommGroup G]

/-- The three parts may be taken as the subtypes of three unrelated finite lists. -/
theorem corner_words (X : A → G) (Y : B → G) (Z : C → G)
    (iX : Function.Injective X) (iY : Function.Injective Y) (iZ : Function.Injective Z)
    (T : Finset (A × B × C)) (sum : ∀ a b c, (a,b,c) ∈ T → Z c = X a + Y b)
    (ε : ℝ) (dense : ε * (((Fintype.card A + Fintype.card B + Fintype.card C)^2 : ℕ) : ℝ) ≤ T.card) :
    let cells := T.image (fun u => (X u.1, Y u.2.1))
    ∃ W : Finset (G × G × G),
      triangleRemovalBound ε * ((Fintype.card A + Fintype.card B + Fintype.card C : ℕ) : ℝ)^3 ≤ W.card ∧
        ∀ x y h, (x,y,h) ∈ W → (x,y) ∈ cells ∧ (x+h,y) ∈ cells ∧ (x,y+h) ∈ cells := by
  classical
  let _ : ExplicitDisjoint T := {
    inj₀ _ _ _ _ hab hcb := iX (add_right_cancel ((sum _ _ _ hab).symm.trans (sum _ _ _ hcb)))
    inj₁ _ _ _ _ hab hcb := iY (add_left_cancel ((sum _ _ _ hab).symm.trans (sum _ _ _ hcb)))
    inj₂ _ _ _ _ hab hcb := iZ ((sum _ _ _ hab).trans (sum _ _ _ hcb).symm) }
  let U : Finset (A × B × C) := univ.filter (fun u => (∃ c, (u.1,u.2.1,c) ∈ T) ∧
    (∃ b, (u.1,b,u.2.2) ∈ T) ∧ (∃ a, (a,u.2.1,u.2.2) ∈ T))
  let word (u : A × B × C) := (X u.1, Y u.2.1, Z u.2.2-X u.1-Y u.2.1)
  have inj : Function.Injective word := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ e
    simp only [word,Prod.mk.injEq,iX.eq_iff,iY.eq_iff] at e
    obtain ⟨rfl,rfl,h⟩ := e
    rw [iZ (sub_left_inj.mp (sub_left_inj.mp h))]
  refine ⟨U.image word, ?_, ?_⟩
  · have lean_bound := (farFromTriangleFree T dense).le_card_cliqueFinset
    have sub : (graph T).cliqueFinset 3 ⊆ U.map toTriangle := by
      intro v hv
      have htri : (graph T).IsNClique 3 v := by simpa using hv
      obtain ⟨x,y,z,e₁,e₂,e₃,rfl⟩ := SimpleGraph.is3Clique_iff.mp htri
      obtain ⟨a,b,c,es,ab,ac,bc⟩ := graph_triple e₁ e₂ e₃
      exact mem_map.mpr ⟨(a,b,c), mem_filter.mpr ⟨mem_univ _, Graph.in₀₁_iff.mp ab,
        Graph.in₀₂_iff.mp ac,Graph.in₁₂_iff.mp bc⟩, es⟩
    have co := card_le_card sub
    rw [card_map] at co
    rw [card_image_of_injective _ inj]
    exact (by simpa only [Fintype.card_sum, add_assoc] using lean_bound :
      triangleRemovalBound ε * ((Fintype.card A + Fintype.card B + Fintype.card C : ℕ) : ℝ)^3 ≤
        ((graph T).cliqueFinset 3).card).trans (by exact_mod_cast co)
  · rintro x y h hw
    obtain ⟨⟨a,b,c⟩, hu, ew⟩ := mem_image.mp hw
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj ew |>.imp_right Prod.mk.inj
    obtain ⟨⟨c', hc'⟩, ⟨b',hb'⟩, ⟨a',ha'⟩⟩ := (mem_filter.mp hu).2
    refine ⟨mem_image.mpr ⟨(a,b,c'), hc', rfl⟩, mem_image.mpr ⟨(a',b,c), ha', ?_⟩,
      mem_image.mpr ⟨(a,b',c), hb', ?_⟩⟩
    · dsimp [word]; rw [sum _ _ _ ha']; congr 1; abel
    · dsimp [word]; rw [sum _ _ _ hb']; congr 1; abel
end E101.Terminal
