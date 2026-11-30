import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitCert17Orbit1
import CardinalityTenOrbitCert17Orbit2
import CardinalityTenOrbitCert17Orbit3
import CardinalityTenOrbitCert17Orbit4
import CardinalityTenOrbitCert17Leaf5
import CardinalityTenOrbitCert17Leaf6
import CardinalityTenOrbitCert17Leaf7
import CardinalityTenOrbitCert17Orbit8
import CardinalityTenOrbitCert17Orbit9
import CardinalityTenOrbitCert17Orbit10
import CardinalityTenOrbitCert17Orbit11
import CardinalityTenOrbitCert17Leaf12
import CardinalityTenOrbitCert17Leaf13
import CardinalityTenOrbitCert17Leaf14
import CardinalityTenOrbitCert17Leaf15
import CardinalityTenOrbitCert17Orbit16
import CardinalityTenOrbitCert17Leaf17
import CardinalityTenOrbitCert17Leaf18
import CardinalityTenOrbitCert17Orbit19
import CardinalityTenOrbitCert17Orbit20
import CardinalityTenOrbitCert17Orbit21
import CardinalityTenOrbitCert17Orbit22
import CardinalityTenOrbitCert17Orbit23
import CardinalityTenOrbitCert17Leaf24
import CardinalityTenOrbitCert17Leaf25
import CardinalityTenOrbitCert17Leaf26
import CardinalityTenOrbitCert17Leaf27
import CardinalityTenOrbitCert17Orbit28
import CardinalityTenOrbitCert17Leaf29
import CardinalityTenOrbitCert17Leaf30
import CardinalityTenOrbitCert17Orbit31
import CardinalityTenOrbitCert17Leaf32
import CardinalityTenOrbitCert17Leaf33

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode17_4 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_4 := .orbit 71 lpWires17_4 lpOrbitOk17_4 lpNode17_5 lpNode17_6
private def lpNode17_3 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_3 := .orbit 67 lpWires17_3 lpOrbitOk17_3 lpNode17_4 lpNode17_7
private def lpNode17_11 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_11 := .orbit 73 lpWires17_11 lpOrbitOk17_11 lpNode17_12 lpNode17_13
private def lpNode17_10 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_10 := .orbit 265 lpWires17_10 lpOrbitOk17_10 lpNode17_11 lpNode17_14
private def lpNode17_9 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_9 := .orbit 321 lpWires17_9 lpOrbitOk17_9 lpNode17_10 lpNode17_15
private def lpNode17_16 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_16 := .orbit 769 lpWires17_16 lpOrbitOk17_16 lpNode17_17 lpNode17_18
private def lpNode17_8 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_8 := .orbit 331 lpWires17_8 lpOrbitOk17_8 lpNode17_9 lpNode17_16
private def lpNode17_2 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_2 := .orbit 199 lpWires17_2 lpOrbitOk17_2 lpNode17_3 lpNode17_8
private def lpNode17_23 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_23 := .orbit 69 lpWires17_23 lpOrbitOk17_23 lpNode17_24 lpNode17_25
private def lpNode17_22 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_22 := .orbit 261 lpWires17_22 lpOrbitOk17_22 lpNode17_23 lpNode17_26
private def lpNode17_21 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_21 := .orbit 324 lpWires17_21 lpOrbitOk17_21 lpNode17_22 lpNode17_27
private def lpNode17_28 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_28 := .orbit 772 lpWires17_28 lpOrbitOk17_28 lpNode17_29 lpNode17_30
private def lpNode17_20 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_20 := .orbit 333 lpWires17_20 lpOrbitOk17_20 lpNode17_21 lpNode17_28
private def lpNode17_31 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_31 := .orbit 776 lpWires17_31 lpOrbitOk17_31 lpNode17_32 lpNode17_33
private def lpNode17_19 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_19 := .orbit 325 lpWires17_19 lpOrbitOk17_19 lpNode17_20 lpNode17_31
private def lpNode17_1 : ShapeUnsat 10 tenOrbitShape17 lpAssume17_1 := .orbit 195 lpWires17_1 lpOrbitOk17_1 lpNode17_2 lpNode17_19

def tenOrbitProof17 : ShapeUnsat 10 tenOrbitShape17 [] := lpNode17_1

end UnionClosedBoundary.FiniteMask
