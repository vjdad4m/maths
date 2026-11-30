import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape10 : OmissionShape := [(1,0), (1,0), (1,0), (2,0), (5,1)]
private def elevenThreeCombo10 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 10),
  (28, .known 2047),
  (23, .known 2046),
  (23, .known 2045),
  (23, .known 2043)
]
def elevenThreeProof10 : ShapeUnsat 11 elevenThreeShape10 [] := .leaf elevenThreeCombo10 (by decide +kernel)

def elevenThreeShape11 : OmissionShape := [(1,0), (1,0), (1,0), (2,0), (6,0)]
private def elevenThreeCombo11 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 5),
  (26, .known 2047),
  (24, .known 2046),
  (24, .known 2045),
  (24, .known 2043)
]
def elevenThreeProof11 : ShapeUnsat 11 elevenThreeShape11 [] := .leaf elevenThreeCombo11 (by decide +kernel)

def elevenThreeShape12 : OmissionShape := [(1,0), (1,0), (1,0), (2,1), (2,3)]
private def elevenThreeCombo12 : ShapeLPCombo 11 := [
  (43, .union 7 568),
  (116, .union 7 770),
  (56, .union 7 1283),
  (108, .union 7 1984),
  (149, .union 35 261),
  (117, .union 37 259),
  (18, .union 37 1029),
  (135, .union 38 1029),
  (114, .union 56 519),
  (34, .union 56 1027),
  (60, .union 56 1029),
  (85, .union 56 1285),
  (38, .union 56 1540),
  (89, .union 57 515),
  (120, .union 57 1030),
  (78, .union 57 1538),
  (16, .union 58 515),
  (155, .union 58 1031),
  (97, .union 58 1281),
  (19, .union 58 1538),
  (85, .union 59 1286),
  (106, .union 59 1792),
  (182, .union 60 262),
  (47, .union 60 1283),
  (40, .union 60 1284),
  (136, .union 61 263),
  (33, .union 61 1539),
  (66, .union 62 261),
  (103, .union 62 1542),
  (112, .union 259 1540),
  (33, .union 262 1540),
  (3, .union 263 1539),
  (42, .union 289 1030),
  (28, .union 292 518),
  (108, .union 312 518),
  (8, .union 312 769),
  (8, .union 312 1030),
  (25, .union 312 1284),
  (152, .union 515 1080),
  (73, .union 517 568),
  (170, .union 517 1282),
  (108, .union 518 1057),
  (47, .union 519 569),
  (1, .union 519 1281),
  (12, .union 519 1537),
  (68, .union 568 1029),
  (19, .union 569 1027),
  (66, .union 570 1027),
  (142, .union 769 1027),
  (33, .union 770 1030),
  (46, .union 771 1031),
  (7, .union 771 1541),
  (17, .union 772 1030),
  (22, .union 772 1031),
  (97, .union 772 1538),
  (36, .union 774 1027),
  (60, .union 1030 1080),
  (1, .union 1030 1792),
  (94, .union 1060 1537),
  (22, .union 1080 1538),
  (103, .union 1082 1539),
  (23, .union 1082 1541),
  (90, .union 1281 1541),
  (18, .union 1282 1537),
  (92, .union 1284 1537),
  (18, .union 1284 1540),
  (17, .union 1542 1984),
  (13, .score 0),
  (13, .score 1),
  (15, .score 2),
  (40, .score 5),
  (28, .score 8),
  (24, .score 9),
  (19, .score 10),
  (1675, .known 2047),
  (1251, .known 2046),
  (1251, .known 2045),
  (1209, .known 2043)
]
private def elevenThreeMask12 : ℕ := 32190769685064226885268488386708772097533023332950874897823093610542935641769632705268073054112757012517627597435769748849134850608851507561447650969530022536283666972252136171691381518259837419394555029669416855954412803531334128665440503000113356696958568139216204117640324922447173016555946616334772617436187585509819162341350497013452600768076203620315812160777527284042956464535615513169510835208748067695520342310379672073511945276834173139145518282572165469606382842069355726554085604594529206800569128348884945494862923009853320525468195648911614403193537939895103163278274139701599139149638227311357792878721
private theorem elevenThreeMask12_checked : binaryLPSlots 11 elevenThreeShape12 elevenThreeMask12 := by decide +kernel
def elevenThreeProof12 : ShapeUnsat 11 elevenThreeShape12 [] := .leaf elevenThreeCombo12 (lpPass_from_binaryGeneric elevenThreeShape12 (shapeKnown 11 elevenThreeShape12) [] elevenThreeCombo12 elevenThreeMask12 elevenThreeMask12_checked (by decide +kernel) (by decide +kernel))

def elevenThreeShape13 : OmissionShape := [(1,0), (1,0), (1,0), (2,1), (3,2)]
private def elevenThreeCombo13 : ShapeLPCombo 11 := [
  (1, .score 0),
  (3, .score 1),
  (3, .score 2),
  (9, .score 5),
  (6, .score 9),
  (6, .score 10),
  (295, .known 2047),
  (249, .known 2046),
  (215, .known 2045),
  (215, .known 2043)
]
def elevenThreeProof13 : ShapeUnsat 11 elevenThreeShape13 [] := .leaf elevenThreeCombo13 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
