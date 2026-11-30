import CardinalityTenOrbitCert222Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpNode222_2 : ShapeUnsat 10 tenOrbitShape222 lpAssume222_2 := .leaf lpCombo222_2
  (by decide +kernel)

#print axioms lpNode222_2

end UnionClosedBoundary.FiniteMask
