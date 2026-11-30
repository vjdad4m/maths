import CardinalityTenOrbitCert5Data
import CardinalityTenLPSparse
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpNode5_2 : ShapeUnsat 10 tenOrbitShape5 lpAssume5_2 := .leaf lpCombo5_2
  (by decide +kernel)

#print axioms lpNode5_2

end UnionClosedBoundary.FiniteMask
