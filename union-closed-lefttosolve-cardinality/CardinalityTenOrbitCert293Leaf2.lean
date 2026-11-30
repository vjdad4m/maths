import CardinalityTenOrbitCert293Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpNode293_2 : ShapeUnsat 10 tenOrbitShape293 lpAssume293_2 := .leaf lpCombo293_2
  (by decide +kernel)

#print axioms lpNode293_2

end UnionClosedBoundary.FiniteMask
