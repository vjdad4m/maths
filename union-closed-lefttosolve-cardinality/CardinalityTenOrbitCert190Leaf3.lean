import CardinalityTenOrbitCert190Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpNode190_3 : ShapeUnsat 10 tenOrbitShape190 lpAssume190_3 := .leaf lpCombo190_3
  (by decide +kernel)

#print axioms lpNode190_3

end UnionClosedBoundary.FiniteMask
