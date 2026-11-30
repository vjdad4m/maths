import CardinalityTenOrbitCert3Data
import CardinalityTenOrbitCert3Orbit1
import CardinalityTenOrbitCert3Orbit2
import CardinalityTenOrbitCert3Orbit3
import CardinalityTenOrbitCert3Orbit4
import CardinalityTenOrbitCert3Leaf5
import CardinalityTenOrbitCert3Leaf6
import CardinalityTenOrbitCert3Leaf7
import CardinalityTenOrbitCert3Orbit8
import CardinalityTenOrbitCert3Leaf9
import CardinalityTenOrbitCert3Leaf10
import CardinalityTenOrbitCert3Orbit11
import CardinalityTenOrbitCert3Orbit12
import CardinalityTenOrbitCert3Leaf13
import CardinalityTenOrbitCert3Leaf14
import CardinalityTenOrbitCert3Leaf15

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode3_4 : ShapeUnsat 10 tenOrbitShape3 lpAssume3_4 := .orbit 7 lpWires3_4 lpOrbitOk3_4 lpNode3_5 lpNode3_6
private def lpNode3_3 : ShapeUnsat 10 tenOrbitShape3 lpAssume3_3 := .orbit 259 lpWires3_3 lpOrbitOk3_3 lpNode3_4 lpNode3_7
private def lpNode3_8 : ShapeUnsat 10 tenOrbitShape3 lpAssume3_8 := .orbit 19 lpWires3_8 lpOrbitOk3_8 lpNode3_9 lpNode3_10
private def lpNode3_2 : ShapeUnsat 10 tenOrbitShape3 lpAssume3_2 := .orbit 271 lpWires3_2 lpOrbitOk3_2 lpNode3_3 lpNode3_8
private def lpNode3_12 : ShapeUnsat 10 tenOrbitShape3 lpAssume3_12 := .orbit 537 lpWires3_12 lpOrbitOk3_12 lpNode3_13 lpNode3_14
private def lpNode3_11 : ShapeUnsat 10 tenOrbitShape3 lpAssume3_11 := .orbit 25 lpWires3_11 lpOrbitOk3_11 lpNode3_12 lpNode3_15
private def lpNode3_1 : ShapeUnsat 10 tenOrbitShape3 lpAssume3_1 := .orbit 263 lpWires3_1 lpOrbitOk3_1 lpNode3_2 lpNode3_11

def tenOrbitProof3 : ShapeUnsat 10 tenOrbitShape3 [] := lpNode3_1

end UnionClosedBoundary.FiniteMask
