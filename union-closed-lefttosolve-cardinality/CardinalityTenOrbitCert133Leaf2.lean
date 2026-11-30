import CardinalityTenOrbitCert133Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpNode133_2 : ShapeUnsat 10 tenOrbitShape133 lpAssume133_2 := .leaf lpCombo133_2
  (by decide +kernel)

#print axioms lpNode133_2

end UnionClosedBoundary.FiniteMask
