import CardinalityTenOrbitCert97Data
import CardinalityTenOrbitCert97Orbit1
import CardinalityTenOrbitCert97Orbit2
import CardinalityTenOrbitCert97Orbit3
import CardinalityTenOrbitCert97Orbit4
import CardinalityTenOrbitCert97Leaf5
import CardinalityTenOrbitCert97Leaf6
import CardinalityTenOrbitCert97Leaf7
import CardinalityTenOrbitCert97Leaf8
import CardinalityTenOrbitCert97Leaf9

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode97_4 : ShapeUnsat 10 tenOrbitShape97 lpAssume97_4 := .orbit 224 lpWires97_4 lpOrbitOk97_4 lpNode97_5 lpNode97_6
private def lpNode97_3 : ShapeUnsat 10 tenOrbitShape97 lpAssume97_3 := .orbit 109 lpWires97_3 lpOrbitOk97_3 lpNode97_4 lpNode97_7
private def lpNode97_2 : ShapeUnsat 10 tenOrbitShape97 lpAssume97_2 := .orbit 225 lpWires97_2 lpOrbitOk97_2 lpNode97_3 lpNode97_8
private def lpNode97_1 : ShapeUnsat 10 tenOrbitShape97 lpAssume97_1 := .orbit 97 lpWires97_1 lpOrbitOk97_1 lpNode97_2 lpNode97_9

def tenOrbitProof97 : ShapeUnsat 10 tenOrbitShape97 [] := lpNode97_1

end UnionClosedBoundary.FiniteMask
