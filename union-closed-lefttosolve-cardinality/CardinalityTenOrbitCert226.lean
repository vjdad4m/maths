import CardinalityTenOrbitCert226Data
import CardinalityTenOrbitCert226Orbit1
import CardinalityTenOrbitCert226Leaf2
import CardinalityTenOrbitCert226Leaf3

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode226_1 : ShapeUnsat 10 tenOrbitShape226 lpAssume226_1 := .orbit 28 lpWires226_1 lpOrbitOk226_1 lpNode226_2 lpNode226_3

def tenOrbitProof226 : ShapeUnsat 10 tenOrbitShape226 [] := lpNode226_1

end UnionClosedBoundary.FiniteMask
