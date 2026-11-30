import CardinalityTenOrbitCert125Data
import CardinalityTenOrbitCert125Orbit1
import CardinalityTenOrbitCert125Orbit2
import CardinalityTenOrbitCert125Orbit3
import CardinalityTenOrbitCert125Orbit4
import CardinalityTenOrbitCert125Leaf5
import CardinalityTenOrbitCert125Leaf6
import CardinalityTenOrbitCert125Leaf7
import CardinalityTenOrbitCert125Leaf8
import CardinalityTenOrbitCert125Leaf9

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode125_4 : ShapeUnsat 10 tenOrbitShape125 lpAssume125_4 := .orbit 56 lpWires125_4 lpOrbitOk125_4 lpNode125_5 lpNode125_6
private def lpNode125_3 : ShapeUnsat 10 tenOrbitShape125 lpAssume125_3 := .orbit 793 lpWires125_3 lpOrbitOk125_3 lpNode125_4 lpNode125_7
private def lpNode125_2 : ShapeUnsat 10 tenOrbitShape125 lpAssume125_2 := .orbit 57 lpWires125_2 lpOrbitOk125_2 lpNode125_3 lpNode125_8
private def lpNode125_1 : ShapeUnsat 10 tenOrbitShape125 lpAssume125_1 := .orbit 25 lpWires125_1 lpOrbitOk125_1 lpNode125_2 lpNode125_9

def tenOrbitProof125 : ShapeUnsat 10 tenOrbitShape125 [] := lpNode125_1

end UnionClosedBoundary.FiniteMask
