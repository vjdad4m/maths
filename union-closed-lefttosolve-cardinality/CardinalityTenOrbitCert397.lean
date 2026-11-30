import CardinalityTenOrbitCert397Data
import CardinalityTenOrbitCert397Orbit1
import CardinalityTenOrbitCert397Orbit2
import CardinalityTenOrbitCert397Orbit3
import CardinalityTenOrbitCert397Leaf4
import CardinalityTenOrbitCert397Leaf5
import CardinalityTenOrbitCert397Leaf6
import CardinalityTenOrbitCert397Leaf7

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode397_3 : ShapeUnsat 10 tenOrbitShape397 lpAssume397_3 := .orbit 70 lpWires397_3 lpOrbitOk397_3 lpNode397_4 lpNode397_5
private def lpNode397_2 : ShapeUnsat 10 tenOrbitShape397 lpAssume397_2 := .orbit 194 lpWires397_2 lpOrbitOk397_2 lpNode397_3 lpNode397_6
private def lpNode397_1 : ShapeUnsat 10 tenOrbitShape397 lpAssume397_1 := .orbit 198 lpWires397_1 lpOrbitOk397_1 lpNode397_2 lpNode397_7

def tenOrbitProof397 : ShapeUnsat 10 tenOrbitShape397 [] := lpNode397_1

end UnionClosedBoundary.FiniteMask
