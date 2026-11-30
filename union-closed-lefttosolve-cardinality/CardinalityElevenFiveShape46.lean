import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape46 : OmissionShape := [(1,1), (1,1), (1,1), (1,1), (1,2)]
def elevenFiveShapeMask46 : ℕ := 27905501734090599249409052039661907493031373090952801405380788760062853353843393593658945746664696831454830757113483056710919455167660634387149061670668924946484523905670236449839530140101842275921581075330163589718351657984470470679769649909657070164235308139258901358152054769062901894125934739040010704851905550415040493105203884763893821156264708797132139104466058604733923176173415301807266262410784988908206271164929141850478061608487472442286833812624044051427409731641824275753142211248512458294326826815688026667840969594050660754576620665075949510111329163851222551790210436747737702862184201846128078014465
private theorem elevenFiveShapeMaskOK46 : binaryLPSlots 11 elevenFiveShape46 elevenFiveShapeMask46 := by
  decide +kernel

private def elevenFiveShapeRows46 : ShapeLPCombo 11 := [
  (19, .score 1), (19, .score 3), (19, .score 5), (19, .score 7), (17, .score 9),
  (9, .score 10), (11, .union 35 14), (11, .union 56 35), (11, .union 138 50), (130, .union 140 50),
  (11, .union 140 56), (11, .union 162 56), (11, .union 194 14), (41, .union 194 56), (23, .union 200 35),
  (11, .union 200 56), (22, .union 204 60), (6, .union 707 240), (14, .union 712 688), (6, .union 716 526),
  (6, .union 752 572), (11, .union 1027 42), (56, .union 1027 56), (63, .union 1027 176), (3, .union 1035 568),
  (11, .union 1036 168), (78, .union 1036 176), (97, .union 1036 224), (22, .union 1036 552), (16, .union 1039 240),
  (44, .union 1058 224), (28, .union 1058 524), (86, .union 1059 195), (75, .union 1064 200), (3, .union 1064 524),
  (39, .union 1068 1039), (59, .union 1072 131), (104, .union 1072 515), (22, .union 1072 648), (33, .union 1074 195),
  (11, .union 1075 568), (83, .union 1075 1035), (69, .union 1084 560), (14, .union 1084 652), (6, .union 1084 704),
  (26, .union 1154 14), (32, .union 1154 200), (8, .union 1154 546), (8, .union 1155 15), (69, .union 1155 524),
  (78, .union 1160 1027), (21, .union 1184 35), (12, .union 1184 1154), (14, .union 1200 643), (130, .union 1216 11),
  (78, .union 1216 1034), (48, .union 1218 204), (39, .union 1218 1039), (11, .union 1219 204), (83, .union 1219 1080),
  (18, .union 1224 524), (6, .union 1224 527), (53, .union 1224 1074), (9, .union 1224 1155), (89, .union 1228 704),
  (5, .union 1228 1084), (33, .union 1248 60), (53, .union 1248 560), (47, .union 1264 515), (33, .union 1264 524),
  (14, .union 1264 562), (11, .union 1538 11), (78, .union 1538 14), (86, .union 1539 204), (14, .union 1539 556),
  (15, .union 1544 14), (74, .union 1544 35), (67, .union 1548 51), (33, .union 1548 195), (22, .union 1568 44),
  (22, .union 1568 672), (45, .union 1568 1184), (22, .union 1584 522), (14, .union 1584 523), (8, .union 1584 526),
  (56, .union 1584 704), (89, .union 1664 194), (100, .union 1728 15), (119, .union 1792 44), (22, .union 1792 642),
  (6, .union 1792 1058), (72, .union 1792 1200), (14, .union 1794 195), (86, .union 1794 1164), (86, .union 1795 1038),
  (22, .union 1795 1072), (3, .union 1795 1080), (58, .union 1800 15), (14, .union 1800 546), (14, .union 1800 706),
  (14, .union 1800 736), (81, .union 1804 131), (30, .union 1804 560), (100, .union 1824 51), (111, .union 1840 60),
  (33, .union 1920 240), (14, .union 1920 547), (6, .union 1920 563), (47, .union 1920 1068), (111, .union 1984 240),
  (1100, .known 2047), (1000, .known 2046), (1000, .known 2043), (1000, .known 2031), (1000, .known 1983),
  (1000, .known 1791)]

def elevenFiveShapeProof46 : ShapeUnsat 11 elevenFiveShape46 [] :=
  .leaf elevenFiveShapeRows46 (lpPass_from_binaryGeneric elevenFiveShape46 _
    [] elevenFiveShapeRows46 elevenFiveShapeMask46 elevenFiveShapeMaskOK46
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof46
end UnionClosedBoundary.FiniteMask
