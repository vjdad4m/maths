import CardinalityTenOrbitCert13Data
import CardinalityTenOrbitCert13Orbit1
import CardinalityTenOrbitCert13Orbit2
import CardinalityTenOrbitCert13Leaf3
import CardinalityTenOrbitCert13Leaf4
import CardinalityTenOrbitCert13Leaf5

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode13_2 : ShapeUnsat 10 tenOrbitShape13 lpAssume13_2 := .orbit 263 lpWires13_2 lpOrbitOk13_2 lpNode13_3 lpNode13_4
private def lpNode13_1 : ShapeUnsat 10 tenOrbitShape13 lpAssume13_1 := .orbit 259 lpWires13_1 lpOrbitOk13_1 lpNode13_2 lpNode13_5

def tenOrbitProof13 : ShapeUnsat 10 tenOrbitShape13 [] := lpNode13_1

end UnionClosedBoundary.FiniteMask
