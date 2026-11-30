import CardinalityTenOrbitCert6Data
import CardinalityTenOrbitCert6Orbit1
import CardinalityTenOrbitCert6Orbit2
import CardinalityTenOrbitCert6Orbit3
import CardinalityTenOrbitCert6Orbit4
import CardinalityTenOrbitCert6Leaf5
import CardinalityTenOrbitCert6Leaf6
import CardinalityTenOrbitCert6Leaf7
import CardinalityTenOrbitCert6Leaf8
import CardinalityTenOrbitCert6Leaf9

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode6_4 : ShapeUnsat 10 tenOrbitShape6 lpAssume6_4 := .orbit 775 lpWires6_4 lpOrbitOk6_4 lpNode6_5 lpNode6_6
private def lpNode6_3 : ShapeUnsat 10 tenOrbitShape6 lpAssume6_3 := .orbit 135 lpWires6_3 lpOrbitOk6_3 lpNode6_4 lpNode6_7
private def lpNode6_2 : ShapeUnsat 10 tenOrbitShape6 lpAssume6_2 := .orbit 519 lpWires6_2 lpOrbitOk6_2 lpNode6_3 lpNode6_8
private def lpNode6_1 : ShapeUnsat 10 tenOrbitShape6 lpAssume6_1 := .orbit 7 lpWires6_1 lpOrbitOk6_1 lpNode6_2 lpNode6_9

def tenOrbitProof6 : ShapeUnsat 10 tenOrbitShape6 [] := lpNode6_1

end UnionClosedBoundary.FiniteMask
