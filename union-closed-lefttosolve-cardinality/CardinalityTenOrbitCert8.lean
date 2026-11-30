import CardinalityTenOrbitCert8Data
import CardinalityTenOrbitCert8Orbit1
import CardinalityTenOrbitCert8Orbit2
import CardinalityTenOrbitCert8Orbit3
import CardinalityTenOrbitCert8Orbit4
import CardinalityTenOrbitCert8Leaf5
import CardinalityTenOrbitCert8Leaf6
import CardinalityTenOrbitCert8Leaf7
import CardinalityTenOrbitCert8Leaf8
import CardinalityTenOrbitCert8Orbit9
import CardinalityTenOrbitCert8Orbit10
import CardinalityTenOrbitCert8Orbit11
import CardinalityTenOrbitCert8Leaf12
import CardinalityTenOrbitCert8Leaf13
import CardinalityTenOrbitCert8Leaf14
import CardinalityTenOrbitCert8Leaf15

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode8_4 : ShapeUnsat 10 tenOrbitShape8 lpAssume8_4 := .orbit 387 lpWires8_4 lpOrbitOk8_4 lpNode8_5 lpNode8_6
private def lpNode8_3 : ShapeUnsat 10 tenOrbitShape8 lpAssume8_3 := .orbit 391 lpWires8_3 lpOrbitOk8_3 lpNode8_4 lpNode8_7
private def lpNode8_2 : ShapeUnsat 10 tenOrbitShape8 lpAssume8_2 := .orbit 131 lpWires8_2 lpOrbitOk8_2 lpNode8_3 lpNode8_8
private def lpNode8_11 : ShapeUnsat 10 tenOrbitShape8 lpAssume8_11 := .orbit 281 lpWires8_11 lpOrbitOk8_11 lpNode8_12 lpNode8_13
private def lpNode8_10 : ShapeUnsat 10 tenOrbitShape8 lpAssume8_10 := .orbit 393 lpWires8_10 lpOrbitOk8_10 lpNode8_11 lpNode8_14
private def lpNode8_9 : ShapeUnsat 10 tenOrbitShape8 lpAssume8_9 := .orbit 265 lpWires8_9 lpOrbitOk8_9 lpNode8_10 lpNode8_15
private def lpNode8_1 : ShapeUnsat 10 tenOrbitShape8 lpAssume8_1 := .orbit 135 lpWires8_1 lpOrbitOk8_1 lpNode8_2 lpNode8_9

def tenOrbitProof8 : ShapeUnsat 10 tenOrbitShape8 [] := lpNode8_1

end UnionClosedBoundary.FiniteMask
