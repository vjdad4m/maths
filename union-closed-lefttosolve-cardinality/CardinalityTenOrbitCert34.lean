import CardinalityTenOrbitCert34Data
import CardinalityTenOrbitCert34Orbit1
import CardinalityTenOrbitCert34Orbit2
import CardinalityTenOrbitCert34Leaf3
import CardinalityTenOrbitCert34Leaf4
import CardinalityTenOrbitCert34Leaf5

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode34_2 : ShapeUnsat 10 tenOrbitShape34 lpAssume34_2 := .orbit 99 lpWires34_2 lpOrbitOk34_2 lpNode34_3 lpNode34_4
private def lpNode34_1 : ShapeUnsat 10 tenOrbitShape34 lpAssume34_1 := .orbit 35 lpWires34_1 lpOrbitOk34_1 lpNode34_2 lpNode34_5

def tenOrbitProof34 : ShapeUnsat 10 tenOrbitShape34 [] := lpNode34_1

end UnionClosedBoundary.FiniteMask
