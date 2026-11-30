import CardinalityTenOrbitCert190Data
import CardinalityTenOrbitCert190Orbit1
import CardinalityTenOrbitCert190Leaf2
import CardinalityTenOrbitCert190Leaf3

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode190_1 : ShapeUnsat 10 tenOrbitShape190 lpAssume190_1 := .orbit 97 lpWires190_1 lpOrbitOk190_1 lpNode190_2 lpNode190_3

def tenOrbitProof190 : ShapeUnsat 10 tenOrbitShape190 [] := lpNode190_1

end UnionClosedBoundary.FiniteMask
