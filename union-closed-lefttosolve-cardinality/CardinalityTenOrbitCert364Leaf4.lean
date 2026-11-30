import CardinalityTenOrbitCert364Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpNode364_4 : ShapeUnsat 10 tenOrbitShape364 lpAssume364_4 := .leaf lpCombo364_4
  (by decide +kernel)

#print axioms lpNode364_4

end UnionClosedBoundary.FiniteMask
