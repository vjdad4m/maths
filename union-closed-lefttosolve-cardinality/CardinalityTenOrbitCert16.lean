import CardinalityTenOrbitCert16Data
import CardinalityTenOrbitCert16Orbit1
import CardinalityTenOrbitCert16Orbit2
import CardinalityTenOrbitCert16Leaf3
import CardinalityTenOrbitCert16Leaf4
import CardinalityTenOrbitCert16Leaf5

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode16_2 : ShapeUnsat 10 tenOrbitShape16 lpAssume16_2 := .orbit 71 lpWires16_2 lpOrbitOk16_2 lpNode16_3 lpNode16_4
private def lpNode16_1 : ShapeUnsat 10 tenOrbitShape16 lpAssume16_1 := .orbit 67 lpWires16_1 lpOrbitOk16_1 lpNode16_2 lpNode16_5

def tenOrbitProof16 : ShapeUnsat 10 tenOrbitShape16 [] := lpNode16_1

end UnionClosedBoundary.FiniteMask
