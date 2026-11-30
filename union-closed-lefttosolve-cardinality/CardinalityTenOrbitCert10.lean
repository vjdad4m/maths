import CardinalityTenOrbitCert10Data
import CardinalityTenOrbitCert10Orbit1
import CardinalityTenOrbitCert10Leaf2
import CardinalityTenOrbitCert10Leaf3

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode10_1 : ShapeUnsat 10 tenOrbitShape10 lpAssume10_1 := .orbit 263 lpWires10_1 lpOrbitOk10_1 lpNode10_2 lpNode10_3

def tenOrbitProof10 : ShapeUnsat 10 tenOrbitShape10 [] := lpNode10_1

end UnionClosedBoundary.FiniteMask
