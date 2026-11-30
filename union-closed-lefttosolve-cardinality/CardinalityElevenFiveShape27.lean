import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape27 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (1,1), (2,2)]
def elevenFiveShapeMask27 : ℕ := 32316514879175786352523496892932805130819629389100723235888233824127450907162401096512774470507167550922547930210057903484248241850551187414118237954465447976149246537385352402566153187036804602075290077251844279359180482760526859709544353964296732880244500663936000402159985315597011449044628976694853824750403449884869734090981406093687780277106016851879206709391423818608127180423716722820268124635899964470642527863097434409834617466912331935720537603889264318934141360294738141497403678277526999808044260152543930883975028571075491268960415928374447705661843139778614767067679788174516549970366139633702139330689
private theorem elevenFiveShapeMaskOK27 : binaryLPSlots 11 elevenFiveShape27 elevenFiveShapeMask27 := by
  decide +kernel

private def elevenFiveShapeRows27 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (24, .score 4), (22, .score 6),
  (13, .score 9), (12, .score 10), (14, .union 67 19), (98, .union 67 21), (44, .union 71 29),
  (11, .union 81 7), (11, .union 82 7), (11, .union 84 7), (3, .union 88 7), (76, .union 88 70),
  (133, .union 97 26), (18, .union 97 28), (27, .union 97 29), (32, .union 98 19), (147, .union 98 28),
  (26, .union 99 19), (13, .union 99 25), (90, .union 99 30), (26, .union 100 23), (101, .union 100 25),
  (52, .union 100 27), (98, .union 101 22), (32, .union 101 26), (45, .union 102 25), (43, .union 102 27),
  (41, .union 102 29), (26, .union 103 19), (17, .union 103 27), (78, .union 112 7), (62, .union 1052 519),
  (29, .union 1052 1031), (40, .union 1089 515), (56, .union 1089 1030), (26, .union 1090 517), (8, .union 1090 518),
  (62, .union 1090 536), (23, .union 1091 1029), (96, .union 1092 515), (13, .union 1093 519), (10, .union 1093 1031),
  (23, .union 1094 515), (147, .union 1120 517), (16, .union 1120 518), (10, .union 1121 515), (30, .union 1121 519),
  (12, .union 1121 540), (58, .union 1121 1030), (53, .union 1122 518), (56, .union 1122 1029), (17, .union 1123 519),
  (95, .union 1124 518), (14, .union 1124 1050), (5, .union 1125 515), (12, .union 1125 580), (17, .union 1126 120),
  (21, .union 1537 30), (20, .union 1537 31), (54, .union 1537 530), (5, .union 1537 1043), (55, .union 1537 1044),
  (41, .union 1538 529), (47, .union 1538 538), (12, .union 1538 578), (26, .union 1538 610), (30, .union 1538 1042),
  (9, .union 1539 580), (91, .union 1539 1049), (85, .union 1540 69), (36, .union 1540 70), (9, .union 1540 579),
  (26, .union 1540 608), (27, .union 1541 69), (19, .union 1541 580), (5, .union 1541 608), (49, .union 1541 1042),
  (95, .union 1542 609), (5, .union 1542 1046), (6, .union 1543 580), (53, .union 1552 1027), (2, .union 1552 1029),
  (56, .union 1560 1031), (69, .union 1600 1030), (74, .union 1632 1027), (30, .union 1920 529), (17, .union 1920 530),
  (54, .union 1920 532), (39, .union 1920 577), (39, .union 1920 578), (39, .union 1920 580), (53, .union 1920 1050),
  (6, .union 1921 25), (70, .union 1921 120), (77, .union 1921 537), (35, .union 1921 1041), (5, .union 1921 1045),
  (24, .union 1921 1050), (30, .union 1922 538), (29, .union 1922 540), (9, .union 1922 581), (53, .union 1922 610),
  (95, .union 1922 612), (77, .union 1923 536), (4, .union 1923 1042), (15, .union 1923 1044), (27, .union 1923 1048),
  (46, .union 1924 577), (34, .union 1924 578), (9, .union 1924 582), (53, .union 1924 608), (16, .union 1924 610),
  (47, .union 1924 1041), (11, .union 1924 1044), (122, .union 1925 1048), (17, .union 1926 532), (37, .union 1926 540),
  (68, .union 1926 608), (19, .union 1936 1027), (39, .union 1936 1031), (59, .union 1944 1029), (37, .union 1984 1027),
  (42, .union 1984 1029), (85, .union 2016 7), (1100, .known 2047), (799, .known 2046), (799, .known 2045),
  (799, .known 2043), (1000, .known 2039), (1000, .known 2015)]

def elevenFiveShapeProof27 : ShapeUnsat 11 elevenFiveShape27 [] :=
  .leaf elevenFiveShapeRows27 (lpPass_from_binaryGeneric elevenFiveShape27 _
    [] elevenFiveShapeRows27 elevenFiveShapeMask27 elevenFiveShapeMaskOK27
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof27
end UnionClosedBoundary.FiniteMask
