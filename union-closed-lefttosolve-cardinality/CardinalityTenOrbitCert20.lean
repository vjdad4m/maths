import CardinalityTenOrbitCert20Data
import CardinalityTenOrbitCert20Orbit1
import CardinalityTenOrbitCert20Leaf2
import CardinalityTenOrbitCert20Leaf3

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode20_1 : ShapeUnsat 10 tenOrbitShape20 lpAssume20_1 := .orbit 131 lpWires20_1 lpOrbitOk20_1 lpNode20_2 lpNode20_3

def tenOrbitProof20 : ShapeUnsat 10 tenOrbitShape20 [] := lpNode20_1

end UnionClosedBoundary.FiniteMask
