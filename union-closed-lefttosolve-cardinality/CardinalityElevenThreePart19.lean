import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape92 : OmissionShape := [(1,0), (1,1), (1,2), (3,2)]
private def elevenThreeCombo92 : ShapeLPCombo 11 := [
  (2, .score 0),
  (5, .score 2),
  (4, .score 4),
  (4, .score 5),
  (4, .score 9),
  (4, .score 10),
  (271, .known 2047),
  (211, .known 2046),
  (247, .known 2045),
  (247, .known 2039)
]
def elevenThreeProof92 : ShapeUnsat 11 elevenThreeShape92 [] := .leaf elevenThreeCombo92 (by decide +kernel)

def elevenThreeShape93 : OmissionShape := [(1,0), (1,1), (1,2), (4,1)]
private def elevenThreeCombo93 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 10),
  (28, .known 2047),
  (19, .known 2046),
  (25, .known 2045),
  (25, .known 2039)
]
def elevenThreeProof93 : ShapeUnsat 11 elevenThreeShape93 [] := .leaf elevenThreeCombo93 (by decide +kernel)

def elevenThreeShape94 : OmissionShape := [(1,0), (1,1), (1,2), (5,0)]
private def elevenThreeCombo94 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 6),
  (27, .known 2047),
  (20, .known 2046),
  (25, .known 2045),
  (25, .known 2039)
]
def elevenThreeProof94 : ShapeUnsat 11 elevenThreeShape94 [] := .leaf elevenThreeCombo94 (by decide +kernel)

def elevenThreeShape96 : OmissionShape := [(1,0), (1,1), (1,3), (2,2)]
private def elevenThreeCombo96 : ShapeLPCombo 11 := [
  (45, .union 7 113),
  (19, .union 7 592),
  (61, .union 7 1089),
  (142, .union 7 1936),
  (64, .union 21 97),
  (13, .union 21 577),
  (74, .union 21 1920),
  (15, .union 22 120),
  (46, .union 22 1031),
  (133, .union 22 1072),
  (43, .union 23 518),
  (119, .union 23 561),
  (12, .union 23 1136),
  (104, .union 37 529),
  (37, .union 37 1057),
  (38, .union 38 112),
  (61, .union 38 545),
  (61, .union 38 1029),
  (24, .union 38 1089),
  (15, .union 39 97),
  (55, .union 39 1537),
  (91, .union 39 1952),
  (29, .union 49 71),
  (124, .union 49 519),
  (109, .union 49 1920),
  (19, .union 52 529),
  (49, .union 52 593),
  (67, .union 54 112),
  (115, .union 69 560),
  (26, .union 69 1120),
  (25, .union 70 112),
  (98, .union 70 121),
  (61, .union 70 577),
  (121, .union 71 592),
  (12, .union 71 1041),
  (55, .union 81 102),
  (1, .union 81 1029),
  (1, .union 81 1600),
  (160, .union 81 1921),
  (46, .union 81 1952),
  (30, .union 86 1089),
  (37, .union 86 1920),
  (67, .union 97 529),
  (107, .union 97 1921),
  (58, .union 100 577),
  (49, .union 112 1041),
  (111, .union 113 1600),
  (92, .union 120 577),
  (18, .union 120 1062),
  (86, .union 120 1984),
  (43, .union 121 1057),
  (35, .union 121 1920),
  (112, .union 517 1568),
  (3, .union 518 529),
  (109, .union 518 1057),
  (40, .union 529 1089),
  (30, .union 534 1920),
  (113, .union 545 1041),
  (50, .union 545 1089),
  (36, .union 560 1030),
  (29, .union 580 1537),
  (18, .union 582 593),
  (10, .union 592 1936),
  (34, .union 593 1057),
  (18, .union 593 1937),
  (60, .union 608 1041),
  (37, .union 608 1120),
  (44, .union 608 1552),
  (50, .union 1029 1984),
  (119, .union 1030 1073),
  (79, .union 1031 1104),
  (39, .union 1044 1537),
  (18, .union 1072 1089),
  (72, .union 1104 1537),
  (78, .union 1120 1552),
  (69, .union 1569 1937),
  (6, .score 0),
  (34, .score 2),
  (17, .score 4),
  (18, .score 5),
  (18, .score 6),
  (22, .score 9),
  (22, .score 10),
  (1504, .known 2047),
  (1238, .known 2046),
  (1367, .known 2045),
  (1367, .known 2039)
]
private def elevenThreeMask96 : ℕ := 30795737701248752036190333999157249507144413291180922293958984502802172195940883781870533605502733258150933583686180948607893959794752493128819525714619722151209849961703312594789478957750998007533144917658015550022678041873016706642824392870327296859547920460189264523071396711034808882163376162421888060159300434615070755402362873190106591841890632642678573070742710630418493236006340973854242666119957390414216974366883371452349598590183666296949915610662226915667455172417269881425745723229789385434380260303935664629586693218508876858491617715028439333683300963778309044061984432938605357427647896745505835712641
private theorem elevenThreeMask96_checked : binaryLPSlots 11 elevenThreeShape96 elevenThreeMask96 := by decide +kernel
def elevenThreeProof96 : ShapeUnsat 11 elevenThreeShape96 [] := .leaf elevenThreeCombo96 (lpPass_from_binaryGeneric elevenThreeShape96 (shapeKnown 11 elevenThreeShape96) [] elevenThreeCombo96 elevenThreeMask96 elevenThreeMask96_checked (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
