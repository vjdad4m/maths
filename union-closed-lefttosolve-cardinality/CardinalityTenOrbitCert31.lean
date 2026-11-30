import CardinalityTenOrbitCert31Data
import CardinalityTenOrbitCert31Orbit1
import CardinalityTenOrbitCert31Orbit2
import CardinalityTenOrbitCert31Leaf3
import CardinalityTenOrbitCert31Leaf4
import CardinalityTenOrbitCert31Leaf5

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode31_2 : ShapeUnsat 10 tenOrbitShape31 lpAssume31_2 := .orbit 289 lpWires31_2 lpOrbitOk31_2 lpNode31_3 lpNode31_4
private def lpNode31_1 : ShapeUnsat 10 tenOrbitShape31 lpAssume31_1 := .orbit 291 lpWires31_1 lpOrbitOk31_1 lpNode31_2 lpNode31_5

def tenOrbitProof31 : ShapeUnsat 10 tenOrbitShape31 [] := lpNode31_1

end UnionClosedBoundary.FiniteMask
