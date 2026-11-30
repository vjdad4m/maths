import CardinalityTenOrbitCert133Data
import CardinalityTenOrbitCert133Orbit1
import CardinalityTenOrbitCert133Leaf2
import CardinalityTenOrbitCert133Leaf3

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode133_1 : ShapeUnsat 10 tenOrbitShape133 lpAssume133_1 := .orbit 193 lpWires133_1 lpOrbitOk133_1 lpNode133_2 lpNode133_3

def tenOrbitProof133 : ShapeUnsat 10 tenOrbitShape133 [] := lpNode133_1

end UnionClosedBoundary.FiniteMask
