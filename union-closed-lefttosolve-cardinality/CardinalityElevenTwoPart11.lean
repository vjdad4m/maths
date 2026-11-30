import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape49 : OmissionShape := [(1,0), (1,0), (7,2)]
private def elevenTwoCombo49 : ShapeLPCombo 11 := [
  (1, .score 9),
  (1, .score 10),
  (38, .known 2047),
  (34, .known 2046),
  (24, .known 2045)
]
def elevenTwoProof49 : ShapeUnsat 11 elevenTwoShape49 [] := .leaf elevenTwoCombo49 (by decide +kernel)

def elevenTwoShape50 : OmissionShape := [(1,0), (1,0), (8,1)]
private def elevenTwoCombo50 : ShapeLPCombo 11 := [
  (1, .score 2),
  (2, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof50 : ShapeUnsat 11 elevenTwoShape50 [] := .leaf elevenTwoCombo50 (by decide +kernel)

def elevenTwoShape51 : OmissionShape := [(1,0), (1,0), (9,0)]
private def elevenTwoCombo51 : ShapeLPCombo 11 := [
  (3, .score 2),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof51 : ShapeUnsat 11 elevenTwoShape51 [] := .leaf elevenTwoCombo51 (by decide +kernel)

def elevenTwoShape52 : OmissionShape := [(1,0), (1,1), (2,0), (2,0), (2,0), (2,0)]
private def elevenTwoCombo52 : ShapeLPCombo 11 := [
  (24, .union 7 480),
  (24, .union 25 1540),
  (13, .union 25 1542),
  (7, .union 28 385),
  (1, .union 28 1560),
  (16, .union 28 1632),
  (2, .union 29 481),
  (25, .union 30 385),
  (3, .union 30 408),
  (16, .union 97 388),
  (1, .union 97 504),
  (6, .union 97 1920),
  (14, .union 97 1921),
  (1, .union 100 120),
  (4, .union 100 408),
  (12, .union 100 1560),
  (1, .union 100 1632),
  (7, .union 100 2016),
  (2, .union 101 2016),
  (28, .union 102 1920),
  (7, .union 120 388),
  (8, .union 120 409),
  (21, .union 120 1537),
  (9, .union 120 1542),
  (10, .union 121 408),
  (10, .union 121 1920),
  (5, .union 385 1656),
  (1, .union 388 1920),
  (2, .union 389 1944),
  (28, .union 390 1560),
  (2, .union 408 481),
  (13, .union 408 1632),
  (13, .union 408 2016),
  (13, .union 409 1632),
  (20, .union 480 1561),
  (17, .union 481 1656),
  (20, .union 504 1633),
  (16, .union 1537 1944),
  (2, .union 1541 1921),
  (3, .union 1542 1632),
  (3, .union 1542 1944),
  (4, .union 1560 1921),
  (3, .score 0),
  (5, .score 2),
  (3, .score 3),
  (3, .score 5),
  (3, .score 7),
  (3, .score 9),
  (216, .known 2047),
  (135, .known 2046),
  (197, .known 2045)
]
def elevenTwoProof52 : ShapeUnsat 11 elevenTwoShape52 [] := .leaf elevenTwoCombo52 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
