import CardinalityTenOrbitCert111Data
import CardinalityTenOrbitCert111Orbit1
import CardinalityTenOrbitCert111Orbit2
import CardinalityTenOrbitCert111Orbit3
import CardinalityTenOrbitCert111Leaf4
import CardinalityTenOrbitCert111Leaf5
import CardinalityTenOrbitCert111Leaf6
import CardinalityTenOrbitCert111Leaf7

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode111_3 : ShapeUnsat 10 tenOrbitShape111 lpAssume111_3 := .orbit 200 lpWires111_3 lpOrbitOk111_3 lpNode111_4 lpNode111_5
private def lpNode111_2 : ShapeUnsat 10 tenOrbitShape111 lpAssume111_2 := .orbit 73 lpWires111_2 lpOrbitOk111_2 lpNode111_3 lpNode111_6
private def lpNode111_1 : ShapeUnsat 10 tenOrbitShape111 lpAssume111_1 := .orbit 201 lpWires111_1 lpOrbitOk111_1 lpNode111_2 lpNode111_7

def tenOrbitProof111 : ShapeUnsat 10 tenOrbitShape111 [] := lpNode111_1

end UnionClosedBoundary.FiniteMask
