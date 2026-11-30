import CardinalityTenOrbitCert321Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpNode321_3 : ShapeUnsat 10 tenOrbitShape321 lpAssume321_3 := .leaf lpCombo321_3
  (by decide +kernel)

#print axioms lpNode321_3

end UnionClosedBoundary.FiniteMask
