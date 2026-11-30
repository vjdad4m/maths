import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape24 : OmissionShape := [(2,0), (3,1), (3,1)]
private def tenFix24_1 : List (ℕ × Bool) := []
private def tenCombo24_1 : ShapeLPCombo 10 := [
  (76, .unit 0),
  (18, .union 35 515),
  (65, .union 60 960),
  (6, .score 0),
  (35, .score 5),
  (35, .score 9),
  (765, .known 1023)
]
private def tenBranch24_1 : LPProof 10 tenShape24 [1023] tenFix24_1 := .leaf tenCombo24_1 (by decide +kernel)
def tenProof24 : LPProof 10 tenShape24 [1023] [] := tenBranch24_1
def tenShape25 : OmissionShape := [(2,0), (3,1), (4,0)]
private def tenFix25_1 : List (ℕ × Bool) := []
private def tenCombo25_1 : ShapeLPCombo 10 := [
  (77, .unit 0),
  (6, .union 35 60),
  (9, .union 35 960),
  (60, .union 60 960),
  (6, .score 0),
  (36, .score 5),
  (35, .score 6),
  (771, .known 1023)
]
private def tenBranch25_1 : LPProof 10 tenShape25 [1023] tenFix25_1 := .leaf tenCombo25_1 (by decide +kernel)
def tenProof25 : LPProof 10 tenShape25 [1023] [] := tenBranch25_1
def tenShape26 : OmissionShape := [(2,0), (3,5)]
private def tenFix26_1 : List (ℕ × Bool) := []
private def tenCombo26_1 : ShapeLPCombo 10 := [
  (52, .unit 0),
  (1, .union 35 416),
  (30, .union 35 608),
  (15, .union 35 704),
  (13, .union 35 832),
  (31, .union 67 416),
  (29, .union 67 800),
  (13, .union 131 224),
  (46, .union 131 352),
  (33, .union 224 832),
  (13, .union 259 704),
  (46, .union 259 896),
  (14, .union 416 448),
  (32, .union 448 515),
  (16, .union 515 608),
  (12, .union 515 672),
  (17, .union 672 704),
  (17, .union 672 800),
  (13, .score 0),
  (8, .score 5),
  (8, .score 6),
  (8, .score 7),
  (8, .score 8),
  (8, .score 9),
  (518, .known 1023)
]
private def tenBranch26_1 : LPProof 10 tenShape26 [1023] tenFix26_1 := .leaf tenCombo26_1 (by decide +kernel)
def tenProof26 : LPProof 10 tenShape26 [1023] [] := tenBranch26_1
def tenShape27 : OmissionShape := [(2,0), (4,0), (4,0)]
private def tenFix27_1 : List (ℕ × Bool) := []
private def tenCombo27_1 : ShapeLPCombo 10 := [
  (78, .unit 0),
  (66, .union 60 960),
  (6, .score 0),
  (36, .score 2),
  (36, .score 6),
  (778, .known 1023)
]
private def tenBranch27_1 : LPProof 10 tenShape27 [1023] tenFix27_1 := .leaf tenCombo27_1 (by decide +kernel)
def tenProof27 : LPProof 10 tenShape27 [1023] [] := tenBranch27_1

end UnionClosedBoundary.FiniteMask
