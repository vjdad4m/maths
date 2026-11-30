import CardinalityTenOrbitCert42Data
import CardinalityTenOrbitCert42Orbit1
import CardinalityTenOrbitCert42Orbit2
import CardinalityTenOrbitCert42Leaf3
import CardinalityTenOrbitCert42Leaf4
import CardinalityTenOrbitCert42Leaf5

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode42_2 : ShapeUnsat 10 tenOrbitShape42 lpAssume42_2 := .orbit 193 lpWires42_2 lpOrbitOk42_2 lpNode42_3 lpNode42_4
private def lpNode42_1 : ShapeUnsat 10 tenOrbitShape42 lpAssume42_1 := .orbit 195 lpWires42_1 lpOrbitOk42_1 lpNode42_2 lpNode42_5

def tenOrbitProof42 : ShapeUnsat 10 tenOrbitShape42 [] := lpNode42_1

end UnionClosedBoundary.FiniteMask
