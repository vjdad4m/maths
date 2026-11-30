import CardinalityTenOrbitCert179Data
import CardinalityTenOrbitCert179Orbit1
import CardinalityTenOrbitCert179Orbit2
import CardinalityTenOrbitCert179Orbit3
import CardinalityTenOrbitCert179Leaf4
import CardinalityTenOrbitCert179Leaf5
import CardinalityTenOrbitCert179Leaf6
import CardinalityTenOrbitCert179Leaf7

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode179_3 : ShapeUnsat 10 tenOrbitShape179 lpAssume179_3 := .orbit 49 lpWires179_3 lpOrbitOk179_3 lpNode179_4 lpNode179_5
private def lpNode179_2 : ShapeUnsat 10 tenOrbitShape179 lpAssume179_2 := .orbit 113 lpWires179_2 lpOrbitOk179_2 lpNode179_3 lpNode179_6
private def lpNode179_1 : ShapeUnsat 10 tenOrbitShape179 lpAssume179_1 := .orbit 112 lpWires179_1 lpOrbitOk179_1 lpNode179_2 lpNode179_7

def tenOrbitProof179 : ShapeUnsat 10 tenOrbitShape179 [] := lpNode179_1

end UnionClosedBoundary.FiniteMask
