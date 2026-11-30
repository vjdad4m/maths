import CardinalityTenOrbitCert147Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpNode147_3 : ShapeUnsat 10 tenOrbitShape147 lpAssume147_3 := .leaf lpCombo147_3
  (by decide +kernel)

#print axioms lpNode147_3

end UnionClosedBoundary.FiniteMask
