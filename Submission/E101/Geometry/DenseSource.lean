/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Geometry.Pencil
public import Submission.E101.Geometry.Restart

@[expose] public noncomputable section

/-! Data interface between the finite extremal problem and the plane process.
No ambient coordinates or velocity gap are hypothesized in `DenseAt`. -/
namespace E101
open Finset
namespace Restart

/-- Finite bootstrapped source in common physical mesh units. -/
structure Sample (gap c B : ℝ) where
  W : Type
  R : Type
  [finW : Fintype W]
  [finR : Fintype R]
  L : ℕ
  D : FourDiagram W R
  good : Restarted D gap c B L

attribute [instance] Sample.finW Sample.finR

/-- The visible finite sequence is a consequence of *unrestricted* quadratic
density, not a dispersion or a shape hypothesis on the extremizing input. -/
theorem unbounded_samples_of_denseFailure (h : DenseFailure) :
    ∃ gap > 0, ∃ c > 0, ∃ B > 0, ∀ k : ℕ, ∃ S : Sample gap c B, k ≤ S.L := by
  classical
  obtain ⟨δ,hδ,raw⟩ := h
  obtain ⟨g,hg,γ,hγ,N,charted⟩ := FourDiagram.exists_port_chart.{0,0} hδ
  choose n hn m hm diagrams using fun i : ℕ => raw (max N i)
  let D i := (diagrams i).some
  have many (i : ℕ) : δ*(Fintype.card (Fin (n i)):ℝ)^2 ≤ (univ : Finset (Fin (m i))).card := by
    simpa only [card_univ, Fintype.card_fin] using hm i
  have hn' i : N ≤ Fintype.card (Fin (n i)) := Fintype.card_fin _ ▸ (le_max_left ..).trans (hn i)
  choose E A _sub mass ports charts using fun i : ℕ => charted (D i) univ (hn' i) (many i)
  obtain ⟨c,hc,results⟩ := finite_restart_of_diagrams E A hg hγ (fun i => (ports i).some) mass
    (fun k => ⟨k,Fintype.card_fin _ ▸ (le_max_right ..).trans (hn k)⟩)
  have hB : (0:ℝ) < cap γ := zero_lt_one.trans_le (le_max_left ..)
  have hK : (0:ℝ) < ambientCap :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : (0:ℕ) < 4) ambientCap_four)
  refine ⟨g,hg,c,hc,16 * (ambientCap : ℝ) * cap γ,by positivity,?_⟩
  intro k
  obtain ⟨L,hL,i,_,Z,_,o,u,hu,good⟩ := results k
  exact ⟨⟨_,_,L,frame (E i) Z o u hu,good⟩,hL⟩

end Restart
end E101
