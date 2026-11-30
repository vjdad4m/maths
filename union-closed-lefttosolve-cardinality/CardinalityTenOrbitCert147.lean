import CardinalityTenOrbitCert147Data
import CardinalityTenOrbitCert147Orbit1
import CardinalityTenOrbitCert147Orbit2
import CardinalityTenOrbitCert147Leaf3
import CardinalityTenOrbitCert147Leaf4
import CardinalityTenOrbitCert147Orbit5
import CardinalityTenOrbitCert147Leaf6
import CardinalityTenOrbitCert147Leaf7

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode147_2 : ShapeUnsat 10 tenOrbitShape147 lpAssume147_2 := .orbit 49 lpWires147_2 lpOrbitOk147_2 lpNode147_3 lpNode147_4
private def lpNode147_5 : ShapeUnsat 10 tenOrbitShape147 lpAssume147_5 := .orbit 400 lpWires147_5 lpOrbitOk147_5 lpNode147_6 lpNode147_7
private def lpNode147_1 : ShapeUnsat 10 tenOrbitShape147 lpAssume147_1 := .orbit 113 lpWires147_1 lpOrbitOk147_1 lpNode147_2 lpNode147_5

def tenOrbitProof147 : ShapeUnsat 10 tenOrbitShape147 [] := lpNode147_1

end UnionClosedBoundary.FiniteMask
