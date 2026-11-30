import CardinalityTenOrbitCert227Data
import CardinalityTenOrbitCert227Orbit1
import CardinalityTenOrbitCert227Leaf2
import CardinalityTenOrbitCert227Leaf3

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode227_1 : ShapeUnsat 10 tenOrbitShape227 lpAssume227_1 := .orbit 28 lpWires227_1 lpOrbitOk227_1 lpNode227_2 lpNode227_3

def tenOrbitProof227 : ShapeUnsat 10 tenOrbitShape227 [] := lpNode227_1

end UnionClosedBoundary.FiniteMask
