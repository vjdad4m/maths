import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitCert2Orbit1
import CardinalityTenOrbitCert2Orbit2
import CardinalityTenOrbitCert2Leaf3
import CardinalityTenOrbitCert2Leaf4
import CardinalityTenOrbitCert2Orbit5
import CardinalityTenOrbitCert2Orbit6
import CardinalityTenOrbitCert2Orbit7
import CardinalityTenOrbitCert2Leaf8
import CardinalityTenOrbitCert2Leaf9
import CardinalityTenOrbitCert2Leaf10
import CardinalityTenOrbitCert2Orbit11
import CardinalityTenOrbitCert2Orbit12
import CardinalityTenOrbitCert2Orbit13
import CardinalityTenOrbitCert2Leaf14
import CardinalityTenOrbitCert2Leaf15
import CardinalityTenOrbitCert2Leaf16
import CardinalityTenOrbitCert2Leaf17

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode2_2 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_2 := .orbit 7 lpWires2_2 lpOrbitOk2_2 lpNode2_3 lpNode2_4
private def lpNode2_7 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_7 := .orbit 19 lpWires2_7 lpOrbitOk2_7 lpNode2_8 lpNode2_9
private def lpNode2_6 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_6 := .orbit 49 lpWires2_6 lpOrbitOk2_6 lpNode2_7 lpNode2_10
private def lpNode2_13 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_13 := .orbit 81 lpWires2_13 lpOrbitOk2_13 lpNode2_14 lpNode2_15
private def lpNode2_12 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_12 := .orbit 84 lpWires2_12 lpOrbitOk2_12 lpNode2_13 lpNode2_16
private def lpNode2_11 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_11 := .orbit 85 lpWires2_11 lpOrbitOk2_11 lpNode2_12 lpNode2_17
private def lpNode2_5 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_5 := .orbit 51 lpWires2_5 lpOrbitOk2_5 lpNode2_6 lpNode2_11
private def lpNode2_1 : ShapeUnsat 10 tenOrbitShape2 lpAssume2_1 := .orbit 15 lpWires2_1 lpOrbitOk2_1 lpNode2_2 lpNode2_5

def tenOrbitProof2 : ShapeUnsat 10 tenOrbitShape2 [] := lpNode2_1

end UnionClosedBoundary.FiniteMask
