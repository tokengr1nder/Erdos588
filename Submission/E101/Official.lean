/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
The Apache notice above covers the Formal Conjectures statement.
The proof and other original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.From588
public import Submission.E101.Solution

@[expose] public section

/-!
The theorem signature is reproduced verbatim from FormalConjectures/ErdosProblems/588.lean
at e028240a61822d970c933f4656f51da025cf200b. The catalogue attributes
are omitted. The wire construction now uses the Euclidean plane directly.
-/

open EuclideanGeometry Filter Asymptotics

namespace Erdos588

theorem erdos_588 :
    ∀ k : ℕ, 4 ≤ k →
      (fun n : ℕ ↦ (numLinesWithPointsMax k n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  intro k hk
  by_contra h
  exact E101.not_denseFailure (E101.denseFailure_of_cap (E101.ambientCap_of_failure ⟨k,hk,h⟩))

end Erdos588
