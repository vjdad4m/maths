import CardinalityTenOrbitCert5Data
import CardinalityTenOrbitCert5Orbit1
import CardinalityTenOrbitCert5Leaf2
import CardinalityTenOrbitCert5Leaf3

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode5_1 : ShapeUnsat 10 tenOrbitShape5 lpAssume5_1 := .orbit 7 lpWires5_1 lpOrbitOk5_1 lpNode5_2 lpNode5_3

def tenOrbitProof5 : ShapeUnsat 10 tenOrbitShape5 [] := lpNode5_1

end UnionClosedBoundary.FiniteMask
