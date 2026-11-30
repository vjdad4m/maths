import CardinalityTenOrbitCert7Data
import CardinalityTenOrbitCert7Orbit1
import CardinalityTenOrbitCert7Orbit2
import CardinalityTenOrbitCert7Orbit3
import CardinalityTenOrbitCert7Leaf4
import CardinalityTenOrbitCert7Leaf5
import CardinalityTenOrbitCert7Leaf6
import CardinalityTenOrbitCert7Leaf7

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode7_3 : ShapeUnsat 10 tenOrbitShape7 lpAssume7_3 := .orbit 775 lpWires7_3 lpOrbitOk7_3 lpNode7_4 lpNode7_5
private def lpNode7_2 : ShapeUnsat 10 tenOrbitShape7 lpAssume7_2 := .orbit 135 lpWires7_2 lpOrbitOk7_2 lpNode7_3 lpNode7_6
private def lpNode7_1 : ShapeUnsat 10 tenOrbitShape7 lpAssume7_1 := .orbit 7 lpWires7_1 lpOrbitOk7_1 lpNode7_2 lpNode7_7

def tenOrbitProof7 : ShapeUnsat 10 tenOrbitShape7 [] := lpNode7_1

end UnionClosedBoundary.FiniteMask
