import CardinalityTenOrbitCert66Data
import CardinalityTenOrbitCert66Orbit1
import CardinalityTenOrbitCert66Orbit2
import CardinalityTenOrbitCert66Leaf3
import CardinalityTenOrbitCert66Leaf4
import CardinalityTenOrbitCert66Leaf5

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode66_2 : ShapeUnsat 10 tenOrbitShape66 lpAssume66_2 := .orbit 51 lpWires66_2 lpOrbitOk66_2 lpNode66_3 lpNode66_4
private def lpNode66_1 : ShapeUnsat 10 tenOrbitShape66 lpAssume66_1 := .orbit 49 lpWires66_1 lpOrbitOk66_1 lpNode66_2 lpNode66_5

def tenOrbitProof66 : ShapeUnsat 10 tenOrbitShape66 [] := lpNode66_1

end UnionClosedBoundary.FiniteMask
