import CardinalityTenOrbitCert384Data
import CardinalityTenOrbitCert384Orbit1
import CardinalityTenOrbitCert384Orbit2
import CardinalityTenOrbitCert384Leaf3
import CardinalityTenOrbitCert384Leaf4
import CardinalityTenOrbitCert384Leaf5

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode384_2 : ShapeUnsat 10 tenOrbitShape384 lpAssume384_2 := .orbit 226 lpWires384_2 lpOrbitOk384_2 lpNode384_3 lpNode384_4
private def lpNode384_1 : ShapeUnsat 10 tenOrbitShape384 lpAssume384_1 := .orbit 98 lpWires384_1 lpOrbitOk384_1 lpNode384_2 lpNode384_5

def tenOrbitProof384 : ShapeUnsat 10 tenOrbitShape384 [] := lpNode384_1

end UnionClosedBoundary.FiniteMask
