import CardinalityTenOrbitCert321Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpNode321_2 : ShapeUnsat 10 tenOrbitShape321 lpAssume321_2 := .leaf lpCombo321_2
  (by decide +kernel)

#print axioms lpNode321_2

end UnionClosedBoundary.FiniteMask
