import CardinalityTenOrbitCert322Data
import CardinalityTenOrbitCert322Orbit1
import CardinalityTenOrbitCert322Orbit2
import CardinalityTenOrbitCert322Leaf3
import CardinalityTenOrbitCert322Leaf4
import CardinalityTenOrbitCert322Orbit5
import CardinalityTenOrbitCert322Leaf6
import CardinalityTenOrbitCert322Leaf7

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode322_2 : ShapeUnsat 10 tenOrbitShape322 lpAssume322_2 := .orbit 120 lpWires322_2 lpOrbitOk322_2 lpNode322_3 lpNode322_4
private def lpNode322_5 : ShapeUnsat 10 tenOrbitShape322 lpAssume322_5 := .orbit 200 lpWires322_5 lpOrbitOk322_5 lpNode322_6 lpNode322_7
private def lpNode322_1 : ShapeUnsat 10 tenOrbitShape322 lpAssume322_1 := .orbit 56 lpWires322_1 lpOrbitOk322_1 lpNode322_2 lpNode322_5

def tenOrbitProof322 : ShapeUnsat 10 tenOrbitShape322 [] := lpNode322_1

end UnionClosedBoundary.FiniteMask
