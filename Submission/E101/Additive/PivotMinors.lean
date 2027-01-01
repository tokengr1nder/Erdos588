/-
Material from Epoch Research’s Erdős 101 proof is licensed under CC BY 4.0 (see README.md).
Original contributions are licensed under the GNU General Public License, version 3.
Copyright 2026 Tokengrinder.
SPDX-License-Identifier: GPL-3.0-only
-/
module

public import Submission.E101.Additive.PivotFactors

@[expose] public section

/-! Ground reduction checks, separated from the algebraic soundness proof. -/
namespace E101.Terminal.Pivot
open Check Role
set_option maxRecDepth 200000

def packetCert : (r : Role) → Cert (2*r.count) 21 20
  | A => certA | B => certB | C => certC | D => certD

private def packetEntry (r : Role) := entryOK (packet r) (packetCert r)
private def packetDiag (r : Role) := diagonalOK (packetCert r)

verify_range prodA for packetEntry A : 20 by 20 rows
verify_range prodB for packetEntry B : 20 by 20 rows
verify_range prodC for packetEntry C : 20 by 20 rows
verify_range prodD for packetEntry D : 20 by 20 rows
verify_range diagA for packetDiag A : 20 by 4
verify_range diagB for packetDiag B : 20 by 4
verify_range diagC for packetDiag C : 20 by 4
verify_range diagD for packetDiag D : 20 by 4

theorem validPacket (r : Role) : Valid (packet r) (packetCert r) := by
  constructor
  · cases r; exacts [prodA, prodB, prodC, prodD]
  · cases r; exacts [diagA, diagB, diagC, diagD]

end E101.Terminal.Pivot
