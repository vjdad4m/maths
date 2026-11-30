import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape52 : OmissionShape := [(2,3), (3,2)]
private def tenFix52_1 : List (ℕ × Bool) := []
private def tenCombo52_1 : ShapeLPCombo 10 := [
  (81, .unit 0),
  (31, .union 28 992),
  (25, .union 31 992),
  (14, .score 2),
  (14, .score 3),
  (14, .score 4),
  (2, .score 5),
  (18, .score 8),
  (18, .score 9),
  (783, .known 1023)
]
private def tenBranch52_1 : LPProof 10 tenShape52 [1023] tenFix52_1 := .leaf tenCombo52_1 (by decide +kernel)
def tenProof52 : LPProof 10 tenShape52 [1023] [] := tenBranch52_1
def tenShape53 : OmissionShape := [(2,3), (4,1)]
private def tenFix53_1 : List (ℕ × Bool) := []
private def tenCombo53_1 : ShapeLPCombo 10 := [
  (81, .unit 0),
  (31, .union 28 992),
  (25, .union 31 992),
  (14, .score 2),
  (14, .score 3),
  (14, .score 4),
  (21, .score 5),
  (18, .score 9),
  (783, .known 1023)
]
private def tenBranch53_1 : LPProof 10 tenShape53 [1023] tenFix53_1 := .leaf tenCombo53_1 (by decide +kernel)
def tenProof53 : LPProof 10 tenShape53 [1023] [] := tenBranch53_1
def tenShape54 : OmissionShape := [(2,3), (5,0)]
private def tenFix54_1 : List (ℕ × Bool) := []
private def tenCombo54_1 : ShapeLPCombo 10 := [
  (81, .unit 0),
  (31, .union 28 992),
  (25, .union 31 992),
  (4, .score 2),
  (33, .score 3),
  (4, .score 4),
  (39, .score 5),
  (783, .known 1023)
]
private def tenBranch54_1 : LPProof 10 tenShape54 [1023] tenFix54_1 := .leaf tenCombo54_1 (by decide +kernel)
def tenProof54 : LPProof 10 tenShape54 [1023] [] := tenBranch54_1
def tenShape55 : OmissionShape := [(2,4), (3,1)]
private def tenFix55_1 : List (ℕ × Bool) := []
private def tenCombo55_1 : ShapeLPCombo 10 := [
  (69, .unit 0),
  (52, .union 28 960),
  (38, .union 44 56),
  (8, .union 44 960),
  (6, .union 44 968),
  (46, .union 52 960),
  (6, .union 52 992),
  (1, .union 56 960),
  (6, .union 56 964),
  (6, .union 56 976),
  (11, .score 2),
  (11, .score 3),
  (11, .score 4),
  (11, .score 5),
  (8, .score 6),
  (18, .score 9),
  (691, .known 1023)
]
private def tenBranch55_1 : LPProof 10 tenShape55 [1023] tenFix55_1 := .leaf tenCombo55_1 (by decide +kernel)
def tenProof55 : LPProof 10 tenShape55 [1023] [] := tenBranch55_1

end UnionClosedBoundary.FiniteMask
