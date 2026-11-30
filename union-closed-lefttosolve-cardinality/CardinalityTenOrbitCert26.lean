import CardinalityTenOrbitCert26Data
import CardinalityTenOrbitCert26Orbit1
import CardinalityTenOrbitCert26Orbit2
import CardinalityTenOrbitCert26Leaf3
import CardinalityTenOrbitCert26Leaf4
import CardinalityTenOrbitCert26Leaf5

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode26_2 : ShapeUnsat 10 tenOrbitShape26 lpAssume26_2 := .orbit 387 lpWires26_2 lpOrbitOk26_2 lpNode26_3 lpNode26_4
private def lpNode26_1 : ShapeUnsat 10 tenOrbitShape26 lpAssume26_1 := .orbit 131 lpWires26_1 lpOrbitOk26_1 lpNode26_2 lpNode26_5

def tenOrbitProof26 : ShapeUnsat 10 tenOrbitShape26 [] := lpNode26_1

end UnionClosedBoundary.FiniteMask
