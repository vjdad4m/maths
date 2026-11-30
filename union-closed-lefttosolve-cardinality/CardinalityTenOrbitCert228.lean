import CardinalityTenOrbitCert228Data
import CardinalityTenOrbitCert228Orbit1
import CardinalityTenOrbitCert228Orbit2
import CardinalityTenOrbitCert228Orbit3
import CardinalityTenOrbitCert228Leaf4
import CardinalityTenOrbitCert228Leaf5
import CardinalityTenOrbitCert228Leaf6
import CardinalityTenOrbitCert228Leaf7

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode228_3 : ShapeUnsat 10 tenOrbitShape228 lpAssume228_3 := .orbit 13 lpWires228_3 lpOrbitOk228_3 lpNode228_4 lpNode228_5
private def lpNode228_2 : ShapeUnsat 10 tenOrbitShape228 lpAssume228_2 := .orbit 29 lpWires228_2 lpOrbitOk228_2 lpNode228_3 lpNode228_6
private def lpNode228_1 : ShapeUnsat 10 tenOrbitShape228 lpAssume228_1 := .orbit 28 lpWires228_1 lpOrbitOk228_1 lpNode228_2 lpNode228_7

def tenOrbitProof228 : ShapeUnsat 10 tenOrbitShape228 [] := lpNode228_1

end UnionClosedBoundary.FiniteMask
