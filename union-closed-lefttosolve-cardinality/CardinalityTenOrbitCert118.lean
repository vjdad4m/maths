import CardinalityTenOrbitCert118Data
import CardinalityTenOrbitCert118Orbit1
import CardinalityTenOrbitCert118Orbit2
import CardinalityTenOrbitCert118Leaf3
import CardinalityTenOrbitCert118Leaf4
import CardinalityTenOrbitCert118Leaf5

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode118_2 : ShapeUnsat 10 tenOrbitShape118 lpAssume118_2 := .orbit 393 lpWires118_2 lpOrbitOk118_2 lpNode118_3 lpNode118_4
private def lpNode118_1 : ShapeUnsat 10 tenOrbitShape118 lpAssume118_1 := .orbit 137 lpWires118_1 lpOrbitOk118_1 lpNode118_2 lpNode118_5

def tenOrbitProof118 : ShapeUnsat 10 tenOrbitShape118 [] := lpNode118_1

end UnionClosedBoundary.FiniteMask
