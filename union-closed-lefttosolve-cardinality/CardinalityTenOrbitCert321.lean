import CardinalityTenOrbitCert321Data
import CardinalityTenOrbitCert321Orbit1
import CardinalityTenOrbitCert321Leaf2
import CardinalityTenOrbitCert321Leaf3

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode321_1 : ShapeUnsat 10 tenOrbitShape321 lpAssume321_1 := .orbit 56 lpWires321_1 lpOrbitOk321_1 lpNode321_2 lpNode321_3

def tenOrbitProof321 : ShapeUnsat 10 tenOrbitShape321 [] := lpNode321_1

end UnionClosedBoundary.FiniteMask
