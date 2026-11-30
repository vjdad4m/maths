import CardinalityTenStrongOrbitCert501Data
import CardinalityTenStrongOrbitCert501Orbit1
import CardinalityTenStrongStreamLeaf3
import CardinalityTenStrongOrbitCert501Orbit3
import CardinalityTenStrongStreamLeaf5
import CardinalityTenStrongStreamLeaf6

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 20000000
set_option maxRecDepth 55000
private def lpNodes501_2 : StrongShapeUnsat 10 tenStrongOrbitShape501 lpAssumes501_2 := strongStreamLeaf3
private def lpNodes501_4 : StrongShapeUnsat 10 tenStrongOrbitShape501 lpAssumes501_4 := strongStreamLeaf5
private def lpNodes501_5 : StrongShapeUnsat 10 tenStrongOrbitShape501 lpAssumes501_5 := strongStreamLeaf6

private def lpNodes501_3 : StrongShapeUnsat 10 tenStrongOrbitShape501 lpAssumes501_3 := .orbit 49 lpWiress501_3 lpOrbitOks501_3 lpNodes501_4 lpNodes501_5
private def lpNodes501_1 : StrongShapeUnsat 10 tenStrongOrbitShape501 lpAssumes501_1 := .orbit 15 lpWiress501_1 lpOrbitOks501_1 lpNodes501_2 lpNodes501_3

def tenStrongOrbitProof501 : StrongShapeUnsat 10 tenStrongOrbitShape501 lpAssumes501_1 := lpNodes501_1

end UnionClosedBoundary.FiniteMask
