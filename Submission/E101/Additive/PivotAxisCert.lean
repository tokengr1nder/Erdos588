/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Additive.PivotFactors

@[expose] public section

/-! Kernel replay of the 157-pivot factorization. Row-sized checks bound
peak reduction memory; the numerical values of `λ` are never enumerated. -/
namespace E101.Terminal.Pivot.Check
set_option maxRecDepth 200000

set_option Elab.async false

verify_range axisDiagonal for diagonalOK axisCert : 157 by 1
verify_range axisProduct for entryOK axis axisCert : 157 by 157 rows

theorem validAxis : Valid axis axisCert := ⟨axisProduct, axisDiagonal⟩

end E101.Terminal.Pivot.Check
