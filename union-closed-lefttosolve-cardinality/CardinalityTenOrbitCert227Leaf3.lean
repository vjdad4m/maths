import CardinalityTenOrbitCert227Data
import CardinalityTenLPChunks
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpNode227_3 : ShapeUnsat 10 tenOrbitShape227 lpAssume227_3 := .leaf lpCombo227_3
  (by decide +kernel)

#print axioms lpNode227_3

end UnionClosedBoundary.FiniteMask
