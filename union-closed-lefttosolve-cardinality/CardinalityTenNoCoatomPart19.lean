import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape76 : OmissionShape := [(4,0), (6,0)]
private def tenFix76_1 : List (ℕ × Bool) := []
private def tenCombo76_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 15 1008),
  (42, .score 0),
  (42, .score 4),
  (792, .known 1023)
]
private def tenBranch76_1 : LPProof 10 tenShape76 [1023] tenFix76_1 := .leaf tenCombo76_1 (by decide +kernel)
def tenProof76 : LPProof 10 tenShape76 [1023] [] := tenBranch76_1
def tenShape77 : OmissionShape := [(4,1), (4,1)]
private def tenFix77_1 : List (ℕ × Bool) := []
private def tenCombo77_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 31 992),
  (38, .score 0),
  (3, .score 4),
  (38, .score 5),
  (3, .score 9),
  (792, .known 1023)
]
private def tenBranch77_1 : LPProof 10 tenShape77 [1023] tenFix77_1 := .leaf tenCombo77_1 (by decide +kernel)
def tenProof77 : LPProof 10 tenShape77 [1023] [] := tenBranch77_1
def tenShape78 : OmissionShape := [(4,1), (5,0)]
private def tenFix78_1 : List (ℕ × Bool) := []
private def tenCombo78_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 31 992),
  (38, .score 0),
  (3, .score 4),
  (42, .score 5),
  (792, .known 1023)
]
private def tenBranch78_1 : LPProof 10 tenShape78 [1023] tenFix78_1 := .leaf tenCombo78_1 (by decide +kernel)
def tenProof78 : LPProof 10 tenShape78 [1023] [] := tenBranch78_1
def tenShape79 : OmissionShape := [(4,6)]
private def tenFix79_1 : List (ℕ × Bool) := []
private def tenCombo79_1 : ShapeLPCombo 10 := [
  (59, .unit 0),
  (15, .union 112 448),
  (29, .union 112 800),
  (11, .union 208 896),
  (19, .union 224 336),
  (1, .union 304 608),
  (39, .union 304 832),
  (26, .union 336 352),
  (5, .union 336 448),
  (18, .union 352 592),
  (14, .union 352 608),
  (6, .union 400 832),
  (14, .union 416 832),
  (5, .union 448 784),
  (34, .union 560 608),
  (26, .union 592 784),
  (4, .union 608 896),
  (9, .union 672 784),
  (19, .union 704 800),
  (10, .score 4),
  (9, .score 5),
  (8, .score 6),
  (14, .score 7),
  (8, .score 8),
  (9, .score 9),
  (588, .known 1023)
]
private def tenBranch79_1 : LPProof 10 tenShape79 [1023] tenFix79_1 := .leaf tenCombo79_1 (by decide +kernel)
def tenProof79 : LPProof 10 tenShape79 [1023] [] := tenBranch79_1

end UnionClosedBoundary.FiniteMask
