import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape120 : OmissionShape := [(1,1), (2,4), (3,0)]
private def elevenOneCombo120 : ShapeLPCombo 11 := [
  (297, .union 19 1792),
  (37, .union 19 1824),
  (298, .union 35 1792),
  (34, .union 35 1920),
  (321, .union 67 1856),
  (106, .union 112 1792),
  (163, .union 112 1824),
  (80, .union 112 1920),
  (167, .union 131 1808),
  (212, .union 131 1920),
  (76, .union 147 1824),
  (247, .union 176 1856),
  (160, .union 176 1920),
  (182, .union 208 1808),
  (213, .union 208 1824),
  (211, .union 224 1808),
  (123, .union 224 1824),
  (29, .union 224 1856),
  (31, .union 224 1920),
  (96, .union 240 1792),
  (53, .union 1794 1808),
  (156, .union 1794 1920),
  (86, .score 1),
  (41, .score 4),
  (41, .score 5),
  (43, .score 6),
  (34, .score 7),
  (60, .score 8),
  (3354, .known 2047),
  (3049, .known 2046)
]
def elevenOneProof120 : ShapeUnsat 11 elevenOneShape120 [] := .leaf elevenOneCombo120 (by decide +kernel)

def elevenOneShape122 : OmissionShape := [(1,1), (3,0), (3,0), (3,0)]
private def elevenOneCombo122 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 5),
  (1, .score 8),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof122 : ShapeUnsat 11 elevenOneShape122 [] := .leaf elevenOneCombo122 (by decide +kernel)

def elevenOneShape123 : OmissionShape := [(1,1), (3,0), (3,3)]
private def elevenOneCombo123 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof123 : ShapeUnsat 11 elevenOneShape123 [] := .leaf elevenOneCombo123 (by decide +kernel)

def elevenOneShape124 : OmissionShape := [(1,1), (3,0), (4,2)]
private def elevenOneCombo124 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof124 : ShapeUnsat 11 elevenOneShape124 [] := .leaf elevenOneCombo124 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
