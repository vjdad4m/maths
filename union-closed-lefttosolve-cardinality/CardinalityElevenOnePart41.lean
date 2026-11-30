import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape188 : OmissionShape := [(1,3), (5,2)]
private def elevenOneCombo188 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 3),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof188 : ShapeUnsat 11 elevenOneShape188 [] := .leaf elevenOneCombo188 (by decide +kernel)

def elevenOneShape189 : OmissionShape := [(1,3), (6,1)]
private def elevenOneCombo189 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof189 : ShapeUnsat 11 elevenOneShape189 [] := .leaf elevenOneCombo189 (by decide +kernel)

def elevenOneShape193 : OmissionShape := [(1,4), (2,0), (3,1)]
private def elevenOneCombo193 : ShapeLPCombo 11 := [
  (8, .union 14 102),
  (15, .union 14 116),
  (2, .union 14 1120),
  (10, .union 14 1920),
  (3, .union 22 112),
  (9, .union 22 1922),
  (22, .union 22 1924),
  (27, .union 26 100),
  (2, .union 26 112),
  (25, .union 28 102),
  (9, .union 28 1928),
  (11, .union 98 1120),
  (28, .union 98 1920),
  (13, .union 98 1936),
  (5, .union 100 114),
  (10, .union 100 1922),
  (16, .union 100 1924),
  (16, .union 104 114),
  (8, .union 104 1924),
  (28, .union 104 1928),
  (8, .union 108 112),
  (25, .union 108 1920),
  (11, .union 112 1120),
  (8, .union 112 1920),
  (20, .union 112 1936),
  (4, .union 114 1936),
  (19, .union 116 1922),
  (4, .score 1),
  (3, .score 2),
  (4, .score 3),
  (4, .score 4),
  (5, .score 5),
  (8, .score 10),
  (319, .known 2047),
  (290, .known 2046)
]
def elevenOneProof193 : ShapeUnsat 11 elevenOneShape193 [] := .leaf elevenOneCombo193 (by decide +kernel)

def elevenOneShape194 : OmissionShape := [(1,4), (2,0), (4,0)]
private def elevenOneCombo194 : ShapeLPCombo 11 := [
  (18, .union 14 104),
  (14, .union 14 114),
  (7, .union 22 116),
  (24, .union 22 1920),
  (4, .union 26 100),
  (11, .union 26 1922),
  (16, .union 26 1928),
  (6, .union 28 98),
  (11, .union 28 104),
  (14, .union 28 1920),
  (30, .union 98 1928),
  (14, .union 98 2016),
  (47, .union 100 1936),
  (25, .union 102 1922),
  (22, .union 104 2016),
  (3, .union 108 112),
  (21, .union 108 1924),
  (22, .union 112 1920),
  (25, .union 112 1924),
  (11, .union 114 1922),
  (17, .union 116 1920),
  (4, .score 1),
  (4, .score 2),
  (4, .score 3),
  (4, .score 4),
  (5, .score 5),
  (8, .score 7),
  (319, .known 2047),
  (290, .known 2046)
]
def elevenOneProof194 : ShapeUnsat 11 elevenOneShape194 [] := .leaf elevenOneCombo194 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
