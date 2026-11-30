import CardinalityTenStrongOrbitCert0Data
import CardinalityTenStrongOrbitCert0Orbit1
import CardinalityTenStrongOrbitCert501
import CardinalityTenStrongOrbitCert0Orbit3
import CardinalityTenStrongOrbitCert0Orbit4
import CardinalityTenStrongOrbitCert0Orbit5
import CardinalityTenStrongOrbitCert0Orbit6
import CardinalityTenStrongOrbitCert0Orbit7
import CardinalityTenStrongResumeLeaf16
import CardinalityTenStrongResumeLeaf17
import CardinalityTenStrongResumeLeaf18
import CardinalityTenStrongOrbitCert0Leaf11
import CardinalityTenStrongOrbitCert0Orbit12
import CardinalityTenStrongOrbitCert0Orbit13
import CardinalityTenStrongOrbitCert0Orbit14
import CardinalityTenStrongOrbitCert0Leaf15
import CardinalityTenStrongOrbitCert0Leaf16
import CardinalityTenStrongOrbitCert0Leaf17
import CardinalityTenStrongOrbitCert0Leaf18
import CardinalityTenStrongOrbitCert0Orbit19
import CardinalityTenStrongOrbitCert0Orbit20
import CardinalityTenStrongOrbitCert0Orbit21
import CardinalityTenStrongOrbitCert0Orbit22
import CardinalityTenStrongOrbitCert0Orbit23
import CardinalityTenStrongOrbitCert0Leaf24
import CardinalityTenStrongOrbitCert0Leaf25
import CardinalityTenStrongOrbitCert0Leaf26
import CardinalityTenStrongOrbitCert0Leaf27
import CardinalityTenStrongOrbitCert0Orbit28
import CardinalityTenStrongOrbitCert0Leaf29
import CardinalityTenStrongOrbitCert0Leaf30
import CardinalityTenStrongOrbitCert0Orbit31
import CardinalityTenStrongOrbitCert0Orbit32
import CardinalityTenStrongOrbitCert0Orbit33
import CardinalityTenStrongOrbitCert0Orbit34
import CardinalityTenStrongOrbitCert0Leaf35
import CardinalityTenStrongOrbitCert0Leaf36
import CardinalityTenStrongOrbitCert0Leaf37
import CardinalityTenStrongOrbitCert0Leaf38
import CardinalityTenStrongOrbitCert0Leaf39

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxRecDepth 55000
set_option maxHeartbeats 20000000
private def lpNodes0_2 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_2 := tenStrongOrbitProof501
private def lpNodes0_8 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_8 := strongResumeLeaf16
private def lpNodes0_9 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_9 := strongResumeLeaf17
private def lpNodes0_7 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_7 := .orbit 35 lpWiress0_7 lpOrbitOks0_7 lpNodes0_8 lpNodes0_9
private def lpNodes0_10 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_10 := strongResumeLeaf18
private def lpNodes0_6 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_6 := .orbit 97 lpWiress0_6 lpOrbitOks0_6 lpNodes0_7 lpNodes0_10
private def lpNodes0_5 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_5 := .orbit 103 lpWiress0_5 lpOrbitOks0_5 lpNodes0_6 lpNodes0_11
private def lpNodes0_14 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_14 := .orbit 37 lpWiress0_14 lpOrbitOks0_14 lpNodes0_15 lpNodes0_16
private def lpNodes0_13 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_13 := .orbit 301 lpWiress0_13 lpOrbitOks0_13 lpNodes0_14 lpNodes0_17
private def lpNodes0_12 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_12 := .orbit 357 lpWiress0_12 lpOrbitOks0_12 lpNodes0_13 lpNodes0_18
private def lpNodes0_4 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_4 := .orbit 227 lpWiress0_4 lpOrbitOks0_4 lpNodes0_5 lpNodes0_12
private def lpNodes0_23 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_23 := .orbit 164 lpWiress0_23 lpOrbitOks0_23 lpNodes0_24 lpNodes0_25
private def lpNodes0_22 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_22 := .orbit 389 lpWiress0_22 lpOrbitOks0_22 lpNodes0_23 lpNodes0_26
private def lpNodes0_21 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_21 := .orbit 173 lpWiress0_21 lpOrbitOks0_21 lpNodes0_22 lpNodes0_27
private def lpNodes0_28 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_28 := .orbit 648 lpWiress0_28 lpOrbitOks0_28 lpNodes0_29 lpNodes0_30
private def lpNodes0_20 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_20 := .orbit 421 lpWiress0_20 lpOrbitOks0_20 lpNodes0_21 lpNodes0_28
private def lpNodes0_34 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_34 := .orbit 268 lpWiress0_34 lpOrbitOks0_34 lpNodes0_35 lpNodes0_36
private def lpNodes0_33 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_33 := .orbit 296 lpWiress0_33 lpOrbitOks0_33 lpNodes0_34 lpNodes0_37
private def lpNodes0_32 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_32 := .orbit 328 lpWiress0_32 lpOrbitOks0_32 lpNodes0_33 lpNodes0_38
private def lpNodes0_31 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_31 := .orbit 392 lpWiress0_31 lpOrbitOks0_31 lpNodes0_32 lpNodes0_39
private def lpNodes0_19 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_19 := .orbit 165 lpWiress0_19 lpOrbitOks0_19 lpNodes0_20 lpNodes0_31
private def lpNodes0_3 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_3 := .orbit 99 lpWiress0_3 lpOrbitOks0_3 lpNodes0_4 lpNodes0_19
private def lpNodes0_1 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_1 := .orbit 31 lpWiress0_1 lpOrbitOks0_1 lpNodes0_2 lpNodes0_3

def tenStrongOrbitProof0 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_1 := lpNodes0_1

end UnionClosedBoundary.FiniteMask
