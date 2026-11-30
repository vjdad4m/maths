import CardinalityTenOrbitCert202Data
import CardinalityTenOrbitCert202Orbit1
import CardinalityTenOrbitCert202Orbit2
import CardinalityTenOrbitCert202Orbit3
import CardinalityTenOrbitCert202Orbit4
import CardinalityTenOrbitCert202Leaf5
import CardinalityTenOrbitCert202Leaf6
import CardinalityTenOrbitCert202Leaf7
import CardinalityTenOrbitCert202Leaf8
import CardinalityTenOrbitCert202Leaf9

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode202_4 : ShapeUnsat 10 tenOrbitShape202 lpAssume202_4 := .orbit 224 lpWires202_4 lpOrbitOk202_4 lpNode202_5 lpNode202_6
private def lpNode202_3 : ShapeUnsat 10 tenOrbitShape202 lpAssume202_3 := .orbit 228 lpWires202_3 lpOrbitOk202_3 lpNode202_4 lpNode202_7
private def lpNode202_2 : ShapeUnsat 10 tenOrbitShape202 lpAssume202_2 := .orbit 101 lpWires202_2 lpOrbitOk202_2 lpNode202_3 lpNode202_8
private def lpNode202_1 : ShapeUnsat 10 tenOrbitShape202 lpAssume202_1 := .orbit 100 lpWires202_1 lpOrbitOk202_1 lpNode202_2 lpNode202_9

def tenOrbitProof202 : ShapeUnsat 10 tenOrbitShape202 [] := lpNode202_1

end UnionClosedBoundary.FiniteMask
