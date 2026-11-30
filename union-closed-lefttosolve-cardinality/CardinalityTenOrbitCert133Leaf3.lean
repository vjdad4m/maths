import CardinalityTenOrbitCert133Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpNode133_3 : ShapeUnsat 10 tenOrbitShape133 lpAssume133_3 := .leaf lpCombo133_3
  (by decide +kernel)

#print axioms lpNode133_3

end UnionClosedBoundary.FiniteMask
