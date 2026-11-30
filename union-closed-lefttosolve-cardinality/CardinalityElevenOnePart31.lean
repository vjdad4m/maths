import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape143 : OmissionShape := [(1,2), (2,0), (2,0), (4,0)]
private def elevenOneCombo143 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 3),
  (1, .score 5),
  (1, .score 7),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof143 : ShapeUnsat 11 elevenOneShape143 [] := .leaf elevenOneCombo143 (by decide +kernel)

def elevenOneShape144 : OmissionShape := [(1,2), (2,0), (2,1), (2,1)]
private def elevenOneCombo144 : ShapeLPCombo 11 := [
  (31, .union 7 152),
  (1, .union 7 224),
  (8, .union 7 248),
  (18, .union 7 1048),
  (9, .union 26 224),
  (9, .union 26 228),
  (32, .union 26 1796),
  (9, .union 26 1816),
  (19, .union 28 226),
  (5, .union 28 1248),
  (23, .union 28 1792),
  (5, .union 28 1920),
  (6, .union 30 248),
  (20, .union 30 1792),
  (28, .union 31 1816),
  (13, .union 224 1048),
  (42, .union 224 1794),
  (22, .union 226 1792),
  (1, .union 226 1796),
  (23, .union 228 248),
  (2, .union 248 1816),
  (4, .score 1),
  (5, .score 2),
  (5, .score 3),
  (8, .score 7),
  (8, .score 10),
  (337, .known 2047),
  (306, .known 2046)
]
def elevenOneProof144 : ShapeUnsat 11 elevenOneShape144 [] := .leaf elevenOneCombo144 (by decide +kernel)

def elevenOneShape145 : OmissionShape := [(1,2), (2,0), (2,1), (3,0)]
private def elevenOneCombo145 : ShapeLPCombo 11 := [
  (5, .score 1),
  (8, .score 2),
  (8, .score 3),
  (13, .score 7),
  (12, .score 8),
  (500, .known 2047),
  (455, .known 2046)
]
def elevenOneProof145 : ShapeUnsat 11 elevenOneShape145 [] := .leaf elevenOneCombo145 (by decide +kernel)

def elevenOneShape147 : OmissionShape := [(1,2), (2,0), (3,0), (3,0)]
private def elevenOneCombo147 : ShapeLPCombo 11 := [
  (11, .score 1),
  (4, .score 2),
  (10, .score 3),
  (10, .score 5),
  (10, .score 8),
  (500, .known 2047),
  (455, .known 2046)
]
def elevenOneProof147 : ShapeUnsat 11 elevenOneShape147 [] := .leaf elevenOneCombo147 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
