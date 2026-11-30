import CardinalityTenOrbitCert4Data
import CardinalityTenOrbitCert4Orbit1
import CardinalityTenOrbitCert4Leaf2
import CardinalityTenOrbitCert4Leaf3

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode4_1 : ShapeUnsat 10 tenOrbitShape4 lpAssume4_1 := .orbit 7 lpWires4_1 lpOrbitOk4_1 lpNode4_2 lpNode4_3

def tenOrbitProof4 : ShapeUnsat 10 tenOrbitShape4 [] := lpNode4_1

end UnionClosedBoundary.FiniteMask
