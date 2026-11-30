import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape48 : OmissionShape := [(1,0), (7,2)]
private def tenOneFix48_1 : List (ℕ × Bool) := []
private def tenOneCombo48_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (20, .score 1),
  (27, .score 8),
  (476, .known 1023),
  (429, .known 1022)
]
private def tenOneBranch48_1 : LPProof 10 tenOneShape48 (shapeKnown 10 tenOneShape48) tenOneFix48_1 := .leaf tenOneCombo48_1 (by decide +kernel)
def tenOneProof48 : LPProof 10 tenOneShape48 (shapeKnown 10 tenOneShape48) [] := tenOneBranch48_1
def tenOneShape49 : OmissionShape := [(1,0), (8,1)]
private def tenOneFix49_1 : List (ℕ × Bool) := []
private def tenOneCombo49_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (48, .score 1),
  (476, .known 1023),
  (429, .known 1022)
]
private def tenOneBranch49_1 : LPProof 10 tenOneShape49 (shapeKnown 10 tenOneShape49) tenOneFix49_1 := .leaf tenOneCombo49_1 (by decide +kernel)
def tenOneProof49 : LPProof 10 tenOneShape49 (shapeKnown 10 tenOneShape49) [] := tenOneBranch49_1
def tenOneShape50 : OmissionShape := [(1,0), (9,0)]
private def tenOneFix50_1 : List (ℕ × Bool) := []
private def tenOneCombo50_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (48, .score 1),
  (476, .known 1023),
  (429, .known 1022)
]
private def tenOneBranch50_1 : LPProof 10 tenOneShape50 (shapeKnown 10 tenOneShape50) tenOneFix50_1 := .leaf tenOneCombo50_1 (by decide +kernel)
def tenOneProof50 : LPProof 10 tenOneShape50 (shapeKnown 10 tenOneShape50) [] := tenOneBranch50_1
def tenOneShape51 : OmissionShape := [(1,1), (2,0), (2,0), (2,0), (2,0)]
private def tenOneFix51_1 : List (ℕ × Bool) := []
private def tenOneCombo51_1 : ShapeLPCombo 10 := [
  (34, .unit 0),
  (26, .union 14 816),
  (29, .union 15 960),
  (26, .union 50 204),
  (26, .union 51 240),
  (3, .union 51 960),
  (29, .union 60 195),
  (29, .union 60 771),
  (3, .union 60 960),
  (26, .union 194 780),
  (34, .union 204 816),
  (34, .union 240 780),
  (26, .union 770 960),
  (10, .score 1),
  (6, .score 2),
  (6, .score 4),
  (6, .score 6),
  (6, .score 8),
  (339, .known 1023),
  (305, .known 1022)
]
private def tenOneBranch51_1 : LPProof 10 tenOneShape51 (shapeKnown 10 tenOneShape51) tenOneFix51_1 := .leaf tenOneCombo51_1 (by decide +kernel)
def tenOneProof51 : LPProof 10 tenOneShape51 (shapeKnown 10 tenOneShape51) [] := tenOneBranch51_1

end UnionClosedBoundary.FiniteMask
