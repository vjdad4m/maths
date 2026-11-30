import CardinalityTenOrbitCert190Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpNode190_2 : ShapeUnsat 10 tenOrbitShape190 lpAssume190_2 := .leaf lpCombo190_2
  (by decide +kernel)

#print axioms lpNode190_2

end UnionClosedBoundary.FiniteMask
