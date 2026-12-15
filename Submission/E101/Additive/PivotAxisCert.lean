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
