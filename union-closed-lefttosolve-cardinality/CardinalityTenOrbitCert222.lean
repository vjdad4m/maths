import CardinalityTenOrbitCert222Data
import CardinalityTenOrbitCert222Orbit1
import CardinalityTenOrbitCert222Leaf2
import CardinalityTenOrbitCert222Leaf3

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode222_1 : ShapeUnsat 10 tenOrbitShape222 lpAssume222_1 := .orbit 13 lpWires222_1 lpOrbitOk222_1 lpNode222_2 lpNode222_3

def tenOrbitProof222 : ShapeUnsat 10 tenOrbitShape222 [] := lpNode222_1

end UnionClosedBoundary.FiniteMask
