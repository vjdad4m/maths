import CardinalityTenOrbitCert59Data
import CardinalityTenOrbitCert59Orbit1
import CardinalityTenOrbitCert59Orbit2
import CardinalityTenOrbitCert59Leaf3
import CardinalityTenOrbitCert59Leaf4
import CardinalityTenOrbitCert59Leaf5

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode59_2 : ShapeUnsat 10 tenOrbitShape59 lpAssume59_2 := .orbit 147 lpWires59_2 lpOrbitOk59_2 lpNode59_3 lpNode59_4
private def lpNode59_1 : ShapeUnsat 10 tenOrbitShape59 lpAssume59_1 := .orbit 145 lpWires59_1 lpOrbitOk59_1 lpNode59_2 lpNode59_5

def tenOrbitProof59 : ShapeUnsat 10 tenOrbitShape59 [] := lpNode59_1

end UnionClosedBoundary.FiniteMask
