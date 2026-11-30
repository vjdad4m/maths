import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape87 : OmissionShape := [(1,0), (1,2), (2,0), (2,3)]
private def elevenTwoCombo87 : ShapeLPCombo 11 := [
  (865, .union 13 305),
  (142, .union 13 561),
  (955, .union 13 1537),
  (344, .union 14 49),
  (189, .union 14 265),
  (672, .union 14 308),
  (1308, .union 14 560),
  (551, .union 14 1284),
  (1681, .union 15 304),
  (409, .union 15 305),
  (189, .union 15 524),
  (671, .union 49 526),
  (487, .union 49 772),
  (131, .union 49 777),
  (537, .union 49 1038),
  (1394, .union 49 1288),
  (131, .union 49 1289),
  (131, .union 49 1541),
  (131, .union 49 1545),
  (160, .union 52 57),
  (506, .union 52 568),
  (1466, .union 52 769),
  (1053, .union 52 1584),
  (1921, .union 53 521),
  (513, .union 53 1281),
  (707, .union 56 524),
  (982, .union 56 816),
  (1496, .union 56 1792),
  (1715, .union 57 1029),
  (559, .union 57 1584),
  (1441, .union 60 1073),
  (281, .union 62 560),
  (1292, .union 62 1036),
  (402, .union 261 1073),
  (726, .union 261 1076),
  (936, .union 261 1080),
  (589, .union 265 561),
  (1286, .union 265 1072),
  (495, .union 268 305),
  (797, .union 268 1281),
  (691, .union 270 1038),
  (464, .union 270 1072),
  (262, .union 270 1793),
  (395, .union 304 524),
  (1211, .union 304 1537),
  (636, .union 305 1080),
  (160, .union 305 1585),
  (770, .union 308 312),
  (131, .union 308 1285),
  (803, .union 312 1076),
  (2020, .union 517 1033),
  (44, .union 517 1584),
  (143, .union 521 1072),
  (700, .union 526 769),
  (47, .union 526 1584),
  (856, .union 560 1281),
  (843, .union 560 1284),
  (131, .union 561 773),
  (310, .union 561 1328),
  (1394, .union 561 1540),
  (1572, .union 564 1984),
  (906, .union 568 772),
  (160, .union 568 1329),
  (1394, .union 776 1072),
  (722, .union 816 1073),
  (160, .union 817 1029),
  (189, .union 1029 1038),
  (44, .union 1033 1076),
  (1394, .union 1328 1544),
  (158, .score 0),
  (268, .score 2),
  (268, .score 3),
  (251, .score 4),
  (253, .score 8),
  (253, .score 9),
  (253, .score 10),
  (18739, .known 2047),
  (13728, .known 2046),
  (17035, .known 2045)
]
private def elevenTwoMask87 : ℕ := 30701057144069811274446155025347060551475778201966562574836809447819111951655402651891383845377578705531296941332032270313876316779529781706677774369727568987637803523230939903891116960144090869253020608626275150026554730984132011031949603414999707514617747714952082388441724047317997136921547002783960251027130543908933582139394678462940219203767687296553125288839559875757849998871856391396654708431558825924430350475093058859840627772082589717121116429288126658079647663626045278509122410598583492044435078717017615949618381169266954814533732164163418659469186266229653557777241013816542692990942687302187634188289
private theorem elevenTwoMask87_checked : binaryLPSlots 11 elevenTwoShape87 elevenTwoMask87 := by decide +kernel
def elevenTwoProof87 : ShapeUnsat 11 elevenTwoShape87 [] := .leaf elevenTwoCombo87 (lpPass_from_binaryGeneric elevenTwoShape87 (shapeKnown 11 elevenTwoShape87) [] elevenTwoCombo87 elevenTwoMask87 elevenTwoMask87_checked (by decide +kernel) (by decide +kernel))

def elevenTwoShape88 : OmissionShape := [(1,0), (1,2), (2,0), (3,2)]
private def elevenTwoCombo88 : ShapeLPCombo 11 := [
  (2, .score 0),
  (6, .score 2),
  (6, .score 3),
  (6, .score 4),
  (6, .score 9),
  (6, .score 10),
  (361, .known 2047),
  (277, .known 2046),
  (328, .known 2045)
]
def elevenTwoProof88 : ShapeUnsat 11 elevenTwoShape88 [] := .leaf elevenTwoCombo88 (by decide +kernel)

def elevenTwoShape89 : OmissionShape := [(1,0), (1,2), (2,0), (4,1)]
private def elevenTwoCombo89 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 3),
  (1, .score 4),
  (1, .score 10),
  (35, .known 2047),
  (30, .known 2046),
  (32, .known 2045)
]
def elevenTwoProof89 : ShapeUnsat 11 elevenTwoShape89 [] := .leaf elevenTwoCombo89 (by decide +kernel)

def elevenTwoShape90 : OmissionShape := [(1,0), (1,2), (2,0), (5,0)]
private def elevenTwoCombo90 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 3),
  (1, .score 4),
  (1, .score 6),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof90 : ShapeUnsat 11 elevenTwoShape90 [] := .leaf elevenTwoCombo90 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
