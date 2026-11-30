import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape174 : OmissionShape := [(1,3), (2,0), (2,0), (3,0)]
private def elevenOneCombo174 : ShapeLPCombo 11 := [
  (19, .union 14 1840),
  (21, .union 15 50),
  (25, .union 50 200),
  (3, .union 50 204),
  (9, .union 52 194),
  (15, .union 52 198),
  (9, .union 52 200),
  (11, .union 52 202),
  (3, .union 52 204),
  (22, .union 54 1984),
  (7, .union 56 198),
  (13, .union 56 204),
  (5, .union 56 1794),
  (24, .union 56 1984),
  (22, .union 58 244),
  (22, .union 60 194),
  (3, .union 194 204),
  (14, .union 194 1796),
  (39, .union 196 1800),
  (9, .union 196 1840),
  (14, .union 200 1840),
  (11, .union 202 1792),
  (1, .union 204 1798),
  (1, .union 204 1804),
  (34, .union 240 1794),
  (25, .union 240 1796),
  (25, .union 242 1792),
  (3, .union 244 1840),
  (25, .union 248 1792),
  (1, .union 1802 1840),
  (4, .score 1),
  (4, .score 2),
  (4, .score 3),
  (4, .score 4),
  (4, .score 6),
  (6, .score 8),
  (284, .known 2047),
  (258, .known 2046)
]
def elevenOneProof174 : ShapeUnsat 11 elevenOneShape174 [] := .leaf elevenOneCombo174 (by decide +kernel)

def elevenOneShape176 : OmissionShape := [(1,3), (2,0), (3,2)]
private def elevenOneCombo176 : ShapeLPCombo 11 := [
  (5, .score 1),
  (5, .score 2),
  (5, .score 3),
  (10, .score 4),
  (10, .score 9),
  (10, .score 10),
  (500, .known 2047),
  (455, .known 2046)
]
def elevenOneProof176 : ShapeUnsat 11 elevenOneShape176 [] := .leaf elevenOneCombo176 (by decide +kernel)

def elevenOneShape177 : OmissionShape := [(1,3), (2,0), (4,1)]
private def elevenOneCombo177 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 3),
  (1, .score 4),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof177 : ShapeUnsat 11 elevenOneShape177 [] := .leaf elevenOneCombo177 (by decide +kernel)

def elevenOneShape178 : OmissionShape := [(1,3), (2,0), (5,0)]
private def elevenOneCombo178 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 3),
  (1, .score 4),
  (2, .score 6),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof178 : ShapeUnsat 11 elevenOneShape178 [] := .leaf elevenOneCombo178 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
