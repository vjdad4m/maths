import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape169 : OmissionShape := [(1,2), (5,3)]
private def elevenOneCombo169 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof169 : ShapeUnsat 11 elevenOneShape169 [] := .leaf elevenOneCombo169 (by decide +kernel)

def elevenOneShape170 : OmissionShape := [(1,2), (6,2)]
private def elevenOneCombo170 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 9),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof170 : ShapeUnsat 11 elevenOneShape170 [] := .leaf elevenOneCombo170 (by decide +kernel)

def elevenOneShape171 : OmissionShape := [(1,2), (7,1)]
private def elevenOneCombo171 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 3),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof171 : ShapeUnsat 11 elevenOneShape171 [] := .leaf elevenOneCombo171 (by decide +kernel)

def elevenOneShape173 : OmissionShape := [(1,3), (2,0), (2,0), (2,1)]
private def elevenOneCombo173 : ShapeLPCombo 11 := [
  (110, .union 14 50),
  (134, .union 14 240),
  (104, .union 15 50),
  (174, .union 15 240),
  (12, .union 50 60),
  (202, .union 50 200),
  (57, .union 50 1792),
  (127, .union 52 194),
  (3, .union 52 204),
  (355, .union 52 1800),
  (171, .union 54 204),
  (75, .union 54 240),
  (9, .union 54 248),
  (287, .union 56 1216),
  (57, .union 56 1792),
  (67, .union 56 1796),
  (75, .union 56 1984),
  (59, .union 58 198),
  (196, .union 58 1792),
  (118, .union 60 196),
  (81, .union 60 204),
  (44, .union 60 1794),
  (230, .union 194 1072),
  (128, .union 194 1796),
  (46, .union 196 1034),
  (321, .union 196 1840),
  (123, .union 198 200),
  (73, .union 198 1792),
  (57, .union 200 1792),
  (104, .union 200 1796),
  (255, .union 202 1794),
  (57, .union 240 1072),
  (124, .union 240 1792),
  (246, .union 248 1984),
  (57, .union 1794 1984),
  (57, .union 1796 1840),
  (37, .score 1),
  (37, .score 2),
  (37, .score 3),
  (39, .score 4),
  (39, .score 6),
  (65, .score 10),
  (2804, .known 2047),
  (2549, .known 2046)
]
def elevenOneProof173 : ShapeUnsat 11 elevenOneShape173 [] := .leaf elevenOneCombo173 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
