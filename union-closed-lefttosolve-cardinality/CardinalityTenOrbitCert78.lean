import CardinalityTenOrbitCert78Data
import CardinalityTenOrbitCert78Orbit1
import CardinalityTenOrbitCert78Orbit2
import CardinalityTenOrbitCert78Leaf3
import CardinalityTenOrbitCert78Leaf4
import CardinalityTenOrbitCert78Leaf5

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

private def lpNode78_2 : ShapeUnsat 10 tenOrbitShape78 lpAssume78_2 := .orbit 225 lpWires78_2 lpOrbitOk78_2 lpNode78_3 lpNode78_4
private def lpNode78_1 : ShapeUnsat 10 tenOrbitShape78 lpAssume78_1 := .orbit 97 lpWires78_1 lpOrbitOk78_1 lpNode78_2 lpNode78_5

def tenOrbitProof78 : ShapeUnsat 10 tenOrbitShape78 [] := lpNode78_1

end UnionClosedBoundary.FiniteMask
