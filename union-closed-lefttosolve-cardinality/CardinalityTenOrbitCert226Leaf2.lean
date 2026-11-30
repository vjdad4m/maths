import CardinalityTenOrbitCert226Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpNode226_2 : ShapeUnsat 10 tenOrbitShape226 lpAssume226_2 := .leaf lpCombo226_2
  (by decide +kernel)

#print axioms lpNode226_2

end UnionClosedBoundary.FiniteMask
