import CardinalityTenOrbitCert9Data
import CardinalityTenOrbitCert9Orbit1
import CardinalityTenOrbitCert9Orbit2
import CardinalityTenOrbitCert9Leaf3
import CardinalityTenOrbitCert9Leaf4
import CardinalityTenOrbitCert9Leaf5

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode9_2 : ShapeUnsat 10 tenOrbitShape9 lpAssume9_2 := .orbit 775 lpWires9_2 lpOrbitOk9_2 lpNode9_3 lpNode9_4
private def lpNode9_1 : ShapeUnsat 10 tenOrbitShape9 lpAssume9_1 := .orbit 7 lpWires9_1 lpOrbitOk9_1 lpNode9_2 lpNode9_5

def tenOrbitProof9 : ShapeUnsat 10 tenOrbitShape9 [] := lpNode9_1

end UnionClosedBoundary.FiniteMask
