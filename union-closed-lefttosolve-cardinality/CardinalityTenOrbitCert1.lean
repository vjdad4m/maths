import CardinalityTenOrbitCert1Data
import CardinalityTenOrbitCert1Orbit1
import CardinalityTenOrbitCert1Orbit2
import CardinalityTenOrbitCert1Leaf3
import CardinalityTenOrbitCert1Leaf4
import CardinalityTenOrbitCert1Orbit5
import CardinalityTenOrbitCert1Orbit6
import CardinalityTenOrbitCert1Orbit7
import CardinalityTenOrbitCert1Leaf8
import CardinalityTenOrbitCert1Leaf9
import CardinalityTenOrbitCert1Leaf10
import CardinalityTenOrbitCert1Orbit11
import CardinalityTenOrbitCert1Orbit12
import CardinalityTenOrbitCert1Leaf13
import CardinalityTenOrbitCert1Leaf14
import CardinalityTenOrbitCert1Leaf15

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode1_2 : ShapeUnsat 10 tenOrbitShape1 lpAssume1_2 := .orbit 7 lpWires1_2 lpOrbitOk1_2 lpNode1_3 lpNode1_4
private def lpNode1_7 : ShapeUnsat 10 tenOrbitShape1 lpAssume1_7 := .orbit 19 lpWires1_7 lpOrbitOk1_7 lpNode1_8 lpNode1_9
private def lpNode1_6 : ShapeUnsat 10 tenOrbitShape1 lpAssume1_6 := .orbit 49 lpWires1_6 lpOrbitOk1_6 lpNode1_7 lpNode1_10
private def lpNode1_12 : ShapeUnsat 10 tenOrbitShape1 lpAssume1_12 := .orbit 84 lpWires1_12 lpOrbitOk1_12 lpNode1_13 lpNode1_14
private def lpNode1_11 : ShapeUnsat 10 tenOrbitShape1 lpAssume1_11 := .orbit 85 lpWires1_11 lpOrbitOk1_11 lpNode1_12 lpNode1_15
private def lpNode1_5 : ShapeUnsat 10 tenOrbitShape1 lpAssume1_5 := .orbit 51 lpWires1_5 lpOrbitOk1_5 lpNode1_6 lpNode1_11
private def lpNode1_1 : ShapeUnsat 10 tenOrbitShape1 lpAssume1_1 := .orbit 15 lpWires1_1 lpOrbitOk1_1 lpNode1_2 lpNode1_5

def tenOrbitProof1 : ShapeUnsat 10 tenOrbitShape1 [] := lpNode1_1

end UnionClosedBoundary.FiniteMask
