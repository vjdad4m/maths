import CardinalityTenOrbitCert215Data
import CardinalityTenOrbitCert215Orbit1
import CardinalityTenOrbitCert215Orbit2
import CardinalityTenOrbitCert215Orbit3
import CardinalityTenOrbitCert215Orbit4
import CardinalityTenOrbitCert215Leaf5
import CardinalityTenOrbitCert215Leaf6
import CardinalityTenOrbitCert215Leaf7
import CardinalityTenOrbitCert215Leaf8
import CardinalityTenOrbitCert215Leaf9

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode215_4 : ShapeUnsat 10 tenOrbitShape215 lpAssume215_4 := .orbit 76 lpWires215_4 lpOrbitOk215_4 lpNode215_5 lpNode215_6
private def lpNode215_3 : ShapeUnsat 10 tenOrbitShape215 lpAssume215_3 := .orbit 197 lpWires215_3 lpOrbitOk215_3 lpNode215_4 lpNode215_7
private def lpNode215_2 : ShapeUnsat 10 tenOrbitShape215 lpAssume215_2 := .orbit 204 lpWires215_2 lpOrbitOk215_2 lpNode215_3 lpNode215_8
private def lpNode215_1 : ShapeUnsat 10 tenOrbitShape215 lpAssume215_1 := .orbit 196 lpWires215_1 lpOrbitOk215_1 lpNode215_2 lpNode215_9

def tenOrbitProof215 : ShapeUnsat 10 tenOrbitShape215 [] := lpNode215_1

end UnionClosedBoundary.FiniteMask
