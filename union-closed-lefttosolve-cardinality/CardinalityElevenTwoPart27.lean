import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape124 : OmissionShape := [(1,0), (1,5), (4,0)]
private def elevenTwoCombo124 : ShapeLPCombo 11 := [
  (108, .union 13 1929),
  (187, .union 13 1936),
  (51, .union 21 89),
  (83, .union 21 105),
  (108, .union 21 1921),
  (53, .union 21 1929),
  (83, .union 25 100),
  (212, .union 25 1984),
  (51, .union 28 73),
  (14, .union 28 76),
  (109, .union 28 97),
  (142, .union 29 1985),
  (54, .union 37 56),
  (133, .union 37 88),
  (2, .union 37 1920),
  (107, .union 37 1921),
  (83, .union 41 76),
  (99, .union 41 81),
  (5, .union 41 85),
  (108, .union 41 1920),
  (14, .union 44 56),
  (142, .union 44 112),
  (18, .union 44 1952),
  (52, .union 45 49),
  (90, .union 45 1920),
  (7, .union 49 89),
  (108, .union 49 1920),
  (84, .union 49 1925),
  (44, .union 49 1928),
  (14, .union 52 84),
  (159, .union 52 1924),
  (142, .union 53 1953),
  (10, .union 56 112),
  (95, .union 56 1928),
  (142, .union 57 1921),
  (87, .union 69 1936),
  (208, .union 69 1952),
  (4, .union 73 84),
  (108, .union 73 1928),
  (132, .union 73 1937),
  (14, .union 76 104),
  (62, .union 76 1984),
  (22, .union 77 105),
  (26, .union 77 1928),
  (93, .union 77 1937),
  (108, .union 81 1921),
  (88, .union 81 1925),
  (155, .union 84 104),
  (54, .union 85 1925),
  (84, .union 85 1985),
  (36, .union 88 101),
  (4, .union 88 104),
  (84, .union 89 1953),
  (108, .union 97 1920),
  (78, .union 97 1924),
  (65, .union 100 1929),
  (26, .union 100 1952),
  (106, .union 101 113),
  (37, .union 105 1920),
  (22, .union 112 1952),
  (36, .union 113 1924),
  (6, .score 0),
  (24, .score 2),
  (24, .score 3),
  (24, .score 4),
  (24, .score 5),
  (24, .score 6),
  (43, .score 7),
  (1847, .known 2047),
  (1546, .known 2046),
  (1679, .known 2045)
]
private def elevenTwoMask124 : ℕ := 30701155767745456935679132854236454362402903307193552002242734183409245387926357854410404317598207599238165029618463911744392423711302154037099154997448272984723117743626334543307857255173785635440857263947177750307283212731361217284774867754972507590637071357798065918404541939781120935983744898473171648432399525316453699886892485535358119423722909134077271651936104433358432452781491313293424195007346770778439085281849660458083345041431942248291396612819537710479487988711006596642967789237931798033590162023442217140036725405450280712303270096141793761466846245505935319472473057273082023357934410096156151390209
private theorem elevenTwoMask124_checked : binaryLPSlots 11 elevenTwoShape124 elevenTwoMask124 := by decide +kernel
def elevenTwoProof124 : ShapeUnsat 11 elevenTwoShape124 [] := .leaf elevenTwoCombo124 (lpPass_from_binaryGeneric elevenTwoShape124 (shapeKnown 11 elevenTwoShape124) [] elevenTwoCombo124 elevenTwoMask124 elevenTwoMask124_checked (by decide +kernel) (by decide +kernel))

def elevenTwoShape129 : OmissionShape := [(1,1), (1,1), (2,0), (2,0), (2,1)]
private def elevenTwoCombo129 : ShapeLPCombo 11 := [
  (7, .score 1),
  (7, .score 3),
  (3, .score 4),
  (7, .score 6),
  (7, .score 10),
  (344, .known 2047),
  (312, .known 2046),
  (312, .known 2043)
]
def elevenTwoProof129 : ShapeUnsat 11 elevenTwoShape129 [] := .leaf elevenTwoCombo129 (by decide +kernel)

def elevenTwoShape130 : OmissionShape := [(1,1), (1,1), (2,0), (2,0), (3,0)]
private def elevenTwoCombo130 : ShapeLPCombo 11 := [
  (7, .score 1),
  (7, .score 3),
  (3, .score 4),
  (7, .score 6),
  (7, .score 8),
  (344, .known 2047),
  (312, .known 2046),
  (312, .known 2043)
]
def elevenTwoProof130 : ShapeUnsat 11 elevenTwoShape130 [] := .leaf elevenTwoCombo130 (by decide +kernel)

def elevenTwoShape131 : OmissionShape := [(1,1), (1,1), (2,0), (2,3)]
private def elevenTwoCombo131 : ShapeLPCombo 11 := [
  (6, .union 11 560),
  (10, .union 11 1792),
  (14, .union 14 304),
  (2, .union 14 1292),
  (6, .union 15 268),
  (5, .union 15 1292),
  (7, .union 15 1538),
  (20, .union 50 1036),
  (1, .union 51 56),
  (21, .union 51 1984),
  (19, .union 56 771),
  (6, .union 60 1027),
  (17, .union 60 1792),
  (13, .union 259 780),
  (20, .union 259 1072),
  (7, .union 268 560),
  (20, .union 268 1328),
  (8, .union 304 524),
  (12, .union 304 1292),
  (2, .union 304 1984),
  (6, .union 515 524),
  (14, .union 515 1584),
  (2, .union 515 1792),
  (10, .union 515 1984),
  (9, .union 524 1584),
  (10, .union 524 1984),
  (6, .union 560 780),
  (17, .union 560 1027),
  (7, .union 816 1538),
  (16, .union 816 1539),
  (6, .union 1027 1036),
  (4, .union 1027 1328),
  (2, .union 1036 1539),
  (5, .union 1036 1792),
  (17, .union 1072 1288),
  (2, .union 1538 1984),
  (5, .score 1),
  (5, .score 3),
  (4, .score 4),
  (2, .score 8),
  (2, .score 9),
  (2, .score 10),
  (224, .known 2047),
  (204, .known 2046),
  (204, .known 2043)
]
def elevenTwoProof131 : ShapeUnsat 11 elevenTwoShape131 [] := .leaf elevenTwoCombo131 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
