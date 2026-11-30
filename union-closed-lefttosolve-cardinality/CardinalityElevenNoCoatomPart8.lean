import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape32 : OmissionShape := [(2,0), (2,4), (3,0)]
private def elevenFix32_1 : List (ℕ × Bool) := []
private def elevenFix32_2 : List (ℕ × Bool) := [(112,false)]
private def elevenFix32_3 : List (ℕ × Bool) := [(35,false), (112,false)]
private def elevenFix32_4 : List (ℕ × Bool) := [(131,false), (35,false), (112,false)]
private def elevenCombo32_4 : ShapeLPCombo 11 := [
  (356, .unit 0),
  (171, .union 19 163),
  (171, .union 19 195),
  (17, .union 19 224),
  (267, .union 19 1792),
  (323, .union 51 1920),
  (163, .union 67 1795),
  (463, .union 67 1824),
  (171, .union 83 99),
  (18, .union 83 163),
  (55, .union 83 240),
  (80, .union 83 1856),
  (116, .union 99 208),
  (36, .union 99 224),
  (5, .union 147 224),
  (51, .union 147 1792),
  (267, .union 147 1856),
  (135, .union 163 224),
  (417, .union 176 1792),
  (12, .union 195 1856),
  (140, .union 195 1920),
  (62, .union 208 1795),
  (240, .union 208 1808),
  (224, .union 224 1808),
  (104, .union 1795 1856),
  (66, .score 0),
  (48, .score 4),
  (48, .score 5),
  (48, .score 6),
  (48, .score 7),
  (98, .score 8),
  (3912, .known 2047),
  (417, .fixed 112 false),
  (626, .fixed 35 false),
  (626, .fixed 131 false)
]
private def elevenBranch32_4 : LPProof 11 elevenShape32 [2047] elevenFix32_4 := .leaf elevenCombo32_4 (by decide +kernel)
private def elevenFix32_5 : List (ℕ × Bool) := [(131,true), (35,false), (112,false)]
private def elevenCombo32_5 : ShapeLPCombo 11 := [
  (12, .unit 0),
  (15, .union 19 131),
  (11, .union 51 131),
  (15, .union 67 131),
  (9, .union 83 131),
  (11, .union 99 131),
  (3, .union 115 131),
  (15, .union 131 176),
  (13, .union 131 208),
  (15, .union 131 224),
  (9, .union 131 240),
  (11, .union 131 252),
  (33, .union 131 1792),
  (2, .union 131 1795),
  (33, .union 131 1808),
  (35, .union 131 1824),
  (32, .union 131 1840),
  (33, .union 131 1856),
  (29, .union 131 1872),
  (32, .union 131 1888),
  (25, .union 131 1904),
  (9, .union 131 1920),
  (3, .union 131 1952),
  (4, .score 0),
  (1, .score 4),
  (1, .score 5),
  (1, .score 6),
  (4, .score 7),
  (2, .score 8),
  (137, .known 2047),
  (33, .fixed 112 false),
  (16, .fixed 35 false),
  (396, .fixed 131 true)
]
private def elevenBranch32_5 : LPProof 11 elevenShape32 [2047] elevenFix32_5 := .leaf elevenCombo32_5 (by decide +kernel)
private def elevenBranch32_3 : LPProof 11 elevenShape32 [2047] elevenFix32_3 := .split 131 elevenBranch32_4 elevenBranch32_5
private def elevenFix32_6 : List (ℕ × Bool) := [(35,true), (112,false)]
private def elevenCombo32_6 : ShapeLPCombo 11 := [
  (12, .unit 0),
  (13, .union 19 35),
  (13, .union 35 67),
  (8, .union 35 83),
  (13, .union 35 131),
  (8, .union 35 147),
  (15, .union 35 176),
  (8, .union 35 195),
  (32, .union 35 208),
  (15, .union 35 224),
  (10, .union 35 240),
  (13, .union 35 252),
  (32, .union 35 1792),
  (32, .union 35 1808),
  (10, .union 35 1824),
  (3, .union 35 1840),
  (32, .union 35 1856),
  (30, .union 35 1872),
  (3, .union 35 1888),
  (32, .union 35 1920),
  (30, .union 35 1936),
  (3, .union 35 1952),
  (30, .union 35 1984),
  (24, .union 35 2000),
  (1, .union 240 1824),
  (4, .score 0),
  (1, .score 4),
  (3, .score 5),
  (1, .score 6),
  (1, .score 7),
  (2, .score 8),
  (133, .known 2047),
  (15, .fixed 112 false),
  (415, .fixed 35 true)
]
private def elevenBranch32_6 : LPProof 11 elevenShape32 [2047] elevenFix32_6 := .leaf elevenCombo32_6 (by decide +kernel)
private def elevenBranch32_2 : LPProof 11 elevenShape32 [2047] elevenFix32_2 := .split 35 elevenBranch32_3 elevenBranch32_6
private def elevenFix32_7 : List (ℕ × Bool) := [(112,true)]
private def elevenCombo32_7 : ShapeLPCombo 11 := [
  (16, .unit 0),
  (25, .union 19 1824),
  (13, .union 35 112),
  (12, .union 35 1808),
  (25, .union 67 112),
  (35, .union 112 131),
  (16, .union 112 147),
  (7, .union 112 176),
  (15, .union 112 195),
  (7, .union 112 208),
  (7, .union 112 224),
  (46, .union 112 1792),
  (45, .union 112 1795),
  (9, .union 112 1811),
  (9, .union 112 1827),
  (9, .union 112 1859),
  (45, .union 112 1920),
  (32, .union 112 1923),
  (14, .union 112 1936),
  (18, .union 112 1984),
  (1, .union 131 1824),
  (2, .union 131 1856),
  (16, .union 163 1856),
  (1, .union 195 1792),
  (2, .union 1808 1824),
  (2, .union 1808 1856),
  (14, .union 1808 1952),
  (2, .union 1824 1856),
  (4, .union 1856 1936),
  (4, .union 1856 1952),
  (2, .score 0),
  (3, .score 4),
  (3, .score 5),
  (3, .score 6),
  (1, .score 7),
  (2, .score 8),
  (175, .known 2047),
  (358, .fixed 112 true)
]
private def elevenBranch32_7 : LPProof 11 elevenShape32 [2047] elevenFix32_7 := .leaf elevenCombo32_7 (by decide +kernel)
private def elevenBranch32_1 : LPProof 11 elevenShape32 [2047] elevenFix32_1 := .split 112 elevenBranch32_2 elevenBranch32_7
def elevenProof32 : LPProof 11 elevenShape32 [2047] [] := elevenBranch32_1
def elevenShape33 : OmissionShape := [(2,0), (3,0), (3,0), (3,0)]
private def elevenFix33_1 : List (ℕ × Bool) := []
private def elevenCombo33_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 2),
  (2, .score 5),
  (2, .score 8),
  (92, .known 2047)
]
private def elevenBranch33_1 : LPProof 11 elevenShape33 [2047] elevenFix33_1 := .leaf elevenCombo33_1 (by decide +kernel)
def elevenProof33 : LPProof 11 elevenShape33 [2047] [] := elevenBranch33_1
def elevenShape34 : OmissionShape := [(2,0), (3,0), (3,3)]
private def elevenFix34_1 : List (ℕ × Bool) := []
private def elevenCombo34_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 2),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch34_1 : LPProof 11 elevenShape34 [2047] elevenFix34_1 := .leaf elevenCombo34_1 (by decide +kernel)
def elevenProof34 : LPProof 11 elevenShape34 [2047] [] := elevenBranch34_1
def elevenShape35 : OmissionShape := [(2,0), (3,0), (4,2)]
private def elevenFix35_1 : List (ℕ × Bool) := []
private def elevenCombo35_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (3, .score 2),
  (2, .score 9),
  (2, .score 10),
  (92, .known 2047)
]
private def elevenBranch35_1 : LPProof 11 elevenShape35 [2047] elevenFix35_1 := .leaf elevenCombo35_1 (by decide +kernel)
def elevenProof35 : LPProof 11 elevenShape35 [2047] [] := elevenBranch35_1

end UnionClosedBoundary.FiniteMask
