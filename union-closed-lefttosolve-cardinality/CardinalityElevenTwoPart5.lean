import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape23 : OmissionShape := [(1,0), (1,0), (2,1), (4,2)]
private def elevenTwoCombo23 : ShapeLPCombo 11 := [
  (1, .score 4),
  (1, .score 9),
  (1, .score 10),
  (38, .known 2047),
  (29, .known 2046),
  (29, .known 2045)
]
def elevenTwoProof23 : ShapeUnsat 11 elevenTwoShape23 [] := .leaf elevenTwoCombo23 (by decide +kernel)

def elevenTwoShape24 : OmissionShape := [(1,0), (1,0), (2,1), (5,1)]
private def elevenTwoCombo24 : ShapeLPCombo 11 := [
  (1, .score 4),
  (2, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof24 : ShapeUnsat 11 elevenTwoShape24 [] := .leaf elevenTwoCombo24 (by decide +kernel)

def elevenTwoShape25 : OmissionShape := [(1,0), (1,0), (2,1), (6,0)]
private def elevenTwoCombo25 : ShapeLPCombo 11 := [
  (1, .score 4),
  (2, .score 5),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof25 : ShapeUnsat 11 elevenTwoShape25 [] := .leaf elevenTwoCombo25 (by decide +kernel)

def elevenTwoShape26 : OmissionShape := [(1,0), (1,0), (2,2), (2,3)]
private def elevenTwoCombo26 : ShapeLPCombo 11 := [
  (66, .union 19 769),
  (151, .union 19 1058),
  (110, .union 19 1792),
  (14, .union 35 531),
  (120, .union 35 1042),
  (154, .union 35 1538),
  (106, .union 49 769),
  (14, .union 49 1059),
  (30, .union 49 1793),
  (23, .union 50 259),
  (60, .union 50 547),
  (67, .union 50 1552),
  (76, .union 60 515),
  (89, .union 60 1282),
  (135, .union 60 1537),
  (180, .union 61 1027),
  (39, .union 62 1043),
  (141, .union 62 1281),
  (25, .union 259 531),
  (173, .union 259 546),
  (129, .union 259 1537),
  (173, .union 273 545),
  (39, .union 273 1552),
  (97, .union 274 529),
  (37, .union 274 530),
  (78, .union 274 1027),
  (44, .union 275 771),
  (45, .union 275 1084),
  (22, .union 275 1539),
  (83, .union 289 1041),
  (61, .union 289 1539),
  (30, .union 289 1794),
  (34, .union 290 1042),
  (83, .union 290 1059),
  (17, .union 290 1538),
  (40, .union 290 1792),
  (35, .union 304 1538),
  (94, .union 515 1057),
  (180, .union 515 1984),
  (115, .union 529 1027),
  (176, .union 530 1282),
  (71, .union 531 1539),
  (35, .union 560 1041),
  (64, .union 769 1072),
  (5, .union 770 1027),
  (123, .union 770 1041),
  (107, .union 770 1057),
  (96, .union 771 1296),
  (98, .union 784 1283),
  (59, .union 800 1538),
  (87, .union 1042 1568),
  (108, .union 1043 1281),
  (30, .union 1058 1296),
  (20, .union 1058 1552),
  (15, .union 1281 1539),
  (79, .union 1283 1312),
  (8, .union 1312 1539),
  (15, .score 0),
  (15, .score 1),
  (35, .score 4),
  (40, .score 5),
  (31, .score 8),
  (31, .score 9),
  (27, .score 10),
  (2144, .known 2047),
  (1634, .known 2046),
  (1634, .known 2045)
]
private def elevenTwoMask26 : ℕ := 30304590080403236432380591257788558978806303587036422333327859790089431268798915426128844713985677063379564703556349926125575628022456234022087533748567531042199633777734792387206980992133021152043377218805756016243362002478982768191128788958857951481072848462972352261394805742965077001362318624598636510429474706162498362079207262538336053674811027355745633019503677203337124990250603568063911285862830667927376575101447896933443867107218707170726683226053996920303526631735807872300865145109917868465649013250624138663087964019208782107763381597505734567526425509193095068006570644815148652575552476566006794813441
private theorem elevenTwoMask26_checked : binaryLPSlots 11 elevenTwoShape26 elevenTwoMask26 := by decide +kernel
def elevenTwoProof26 : ShapeUnsat 11 elevenTwoShape26 [] := .leaf elevenTwoCombo26 (lpPass_from_binaryGeneric elevenTwoShape26 (shapeKnown 11 elevenTwoShape26) [] elevenTwoCombo26 elevenTwoMask26 elevenTwoMask26_checked (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
