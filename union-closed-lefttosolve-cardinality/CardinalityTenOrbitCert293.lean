import CardinalityTenOrbitCert293Data
import CardinalityTenOrbitCert293Orbit1
import CardinalityTenOrbitCert293Leaf2
import CardinalityTenOrbitCert293Leaf3

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode293_1 : ShapeUnsat 10 tenOrbitShape293 lpAssume293_1 := .orbit 224 lpWires293_1 lpOrbitOk293_1 lpNode293_2 lpNode293_3

def tenOrbitProof293 : ShapeUnsat 10 tenOrbitShape293 [] := lpNode293_1

end UnionClosedBoundary.FiniteMask
