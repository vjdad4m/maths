import CardinalityTenOrbitCert364Data
import CardinalityTenOrbitCert364Orbit1
import CardinalityTenOrbitCert364Orbit2
import CardinalityTenOrbitCert364Orbit3
import CardinalityTenOrbitCert364Leaf4
import CardinalityTenOrbitCert364Leaf5
import CardinalityTenOrbitCert364Leaf6
import CardinalityTenOrbitCert364Orbit7
import CardinalityTenOrbitCert364Leaf8
import CardinalityTenOrbitCert364Leaf9

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode364_3 : ShapeUnsat 10 tenOrbitShape364 lpAssume364_3 := .orbit 112 lpWires364_3 lpOrbitOk364_3 lpNode364_4 lpNode364_5
private def lpNode364_2 : ShapeUnsat 10 tenOrbitShape364 lpAssume364_2 := .orbit 50 lpWires364_2 lpOrbitOk364_2 lpNode364_3 lpNode364_6
private def lpNode364_7 : ShapeUnsat 10 tenOrbitShape364 lpAssume364_7 := .orbit 400 lpWires364_7 lpOrbitOk364_7 lpNode364_8 lpNode364_9
private def lpNode364_1 : ShapeUnsat 10 tenOrbitShape364 lpAssume364_1 := .orbit 114 lpWires364_1 lpOrbitOk364_1 lpNode364_2 lpNode364_7

def tenOrbitProof364 : ShapeUnsat 10 tenOrbitShape364 [] := lpNode364_1

end UnionClosedBoundary.FiniteMask
