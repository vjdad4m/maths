import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourShape21 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (2,0), (4,0)]
private def elevenFourCombo21 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (6, .score 4),
  (4, .score 5),
  (6, .score 7),
  (238, .known 2047),
  (175, .known 2046),
  (175, .known 2045),
  (175, .known 2043),
  (216, .known 2039)
]
def elevenFourProof21 : ShapeUnsat 11 elevenFourShape21 [] := .leaf elevenFourCombo21 (by decide +kernel)

def elevenFourShape22 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (2,1), (2,1)]
private def elevenFourCombo22 : ShapeLPCombo 11 := [
  (11, .union 7 152),
  (11, .union 7 1048),
  (5, .union 7 1808),
  (13, .union 19 225),
  (2, .union 19 1792),
  (14, .union 21 226),
  (4, .union 22 240),
  (11, .union 22 1795),
  (11, .union 25 1794),
  (14, .union 25 1796),
  (14, .union 26 228),
  (5, .union 26 240),
  (3, .union 26 1027),
  (3, .union 26 1792),
  (2, .union 27 131),
  (14, .union 27 1793),
  (5, .union 28 224),
  (2, .union 28 1027),
  (14, .union 28 1029),
  (5, .union 28 1796),
  (16, .union 29 224),
  (14, .union 30 226),
  (2, .union 30 227),
  (11, .union 131 1248),
  (14, .union 133 1794),
  (4, .union 134 1792),
  (10, .union 134 1796),
  (13, .union 224 1797),
  (5, .union 225 248),
  (4, .union 225 1794),
  (7, .union 225 1795),
  (15, .union 227 1793),
  (6, .union 228 1030),
  (8, .union 228 1792),
  (17, .union 229 1798),
  (17, .union 230 1792),
  (4, .union 240 1797),
  (9, .union 248 1027),
  (7, .union 1030 1808),
  (1, .score 0),
  (1, .score 1),
  (1, .score 2),
  (3, .score 4),
  (3, .score 7),
  (3, .score 10),
  (158, .known 2047),
  (113, .known 2046),
  (113, .known 2045),
  (113, .known 2043),
  (144, .known 2039)
]
private def elevenFourMask22 : ℕ := 32316514871651511394307025436404390755671730942130126764222421560254966803947304919860443078068410759318805664172457461560228914152709413808059005653379672324391246328588308823404470161166965914415430766016751056149773425329225434265394848299907761133767584122544890974044867057597808892352043120314159977852759693531822862303195021180697578308137188009855443849828373330792708326949170588173840189714525600982897514670328333078246731385925900931945787402383092913754008732635251604579040212579826941849527499456717749610548754368622624939526367543028498839892180536591627898632836988201504515477480235347987613089921
private theorem elevenFourMask22_checked : binaryLPSlots 11 elevenFourShape22 elevenFourMask22 := by decide +kernel
def elevenFourProof22 : ShapeUnsat 11 elevenFourShape22 [] := .leaf elevenFourCombo22 (lpPass_from_binaryGeneric elevenFourShape22 (shapeKnown 11 elevenFourShape22) [] elevenFourCombo22 elevenFourMask22 elevenFourMask22_checked (by decide +kernel) (by decide +kernel))

def elevenFourShape23 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (2,1), (3,0)]
private def elevenFourCombo23 : ShapeLPCombo 11 := [
  (3, .union 7 152),
  (1, .union 7 240),
  (5, .union 7 1808),
  (13, .union 7 1920),
  (9, .union 7 2016),
  (12, .union 19 1792),
  (9, .union 21 1794),
  (3, .union 21 1797),
  (10, .union 22 226),
  (1, .union 22 1792),
  (1, .union 23 1793),
  (18, .union 25 224),
  (3, .union 25 1798),
  (8, .union 26 224),
  (1, .union 26 1792),
  (3, .union 26 1797),
  (9, .union 26 1799),
  (2, .union 27 227),
  (11, .union 27 1797),
  (1, .union 28 229),
  (20, .union 28 1793),
  (10, .union 29 226),
  (3, .union 29 1793),
  (13, .union 30 1796),
  (12, .union 131 1792),
  (12, .union 133 1797),
  (10, .union 134 1793),
  (2, .union 134 1798),
  (4, .union 224 1798),
  (25, .union 225 1794),
  (3, .union 226 1794),
  (1, .union 226 1795),
  (13, .union 227 1796),
  (13, .union 228 1795),
  (12, .union 228 1798),
  (13, .union 229 1792),
  (4, .union 230 1793),
  (11, .union 230 1796),
  (14, .union 1795 1816),
  (9, .union 1798 1808),
  (7, .union 1799 2016),
  (1, .score 0),
  (1, .score 1),
  (1, .score 2),
  (4, .score 4),
  (4, .score 7),
  (3, .score 8),
  (159, .known 2047),
  (117, .known 2046),
  (117, .known 2045),
  (117, .known 2043),
  (144, .known 2039)
]
def elevenFourProof23 : ShapeUnsat 11 elevenFourShape23 [] := .leaf elevenFourCombo23 (by decide +kernel)

def elevenFourShape25 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (3,0), (3,0)]
private def elevenFourCombo25 : ShapeLPCombo 11 := [
  (3, .score 0),
  (2, .score 1),
  (2, .score 2),
  (5, .score 4),
  (5, .score 5),
  (5, .score 8),
  (243, .known 2047),
  (156, .known 2046),
  (179, .known 2045),
  (179, .known 2043),
  (220, .known 2039)
]
def elevenFourProof25 : ShapeUnsat 11 elevenFourShape25 [] := .leaf elevenFourCombo25 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
