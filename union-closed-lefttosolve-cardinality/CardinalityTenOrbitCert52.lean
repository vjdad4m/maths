import CardinalityTenOrbitCert52Data
import CardinalityTenOrbitCert52Orbit1
import CardinalityTenOrbitCert52Orbit2
import CardinalityTenOrbitCert52Leaf3
import CardinalityTenOrbitCert52Leaf4
import CardinalityTenOrbitCert52Leaf5

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode52_2 : ShapeUnsat 10 tenOrbitShape52 lpAssume52_2 := .orbit 195 lpWires52_2 lpOrbitOk52_2 lpNode52_3 lpNode52_4
private def lpNode52_1 : ShapeUnsat 10 tenOrbitShape52 lpAssume52_1 := .orbit 193 lpWires52_1 lpOrbitOk52_1 lpNode52_2 lpNode52_5

def tenOrbitProof52 : ShapeUnsat 10 tenOrbitShape52 [] := lpNode52_1

end UnionClosedBoundary.FiniteMask
