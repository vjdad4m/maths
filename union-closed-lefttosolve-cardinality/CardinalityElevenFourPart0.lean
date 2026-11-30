import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourShape1 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (2,0), (2,0), (3,0)]
private def elevenFourCombo1 : ShapeLPCombo 11 := [
  (92, .union 7 58),
  (372, .union 7 200),
  (957, .union 7 240),
  (878, .union 7 1801),
  (1121, .union 11 196),
  (1179, .union 11 244),
  (898, .union 13 240),
  (1203, .union 13 242),
  (130, .union 13 1793),
  (460, .union 14 240),
  (234, .union 14 1793),
  (1606, .union 14 1984),
  (413, .union 15 51),
  (86, .union 15 242),
  (166, .union 15 1792),
  (876, .union 15 1793),
  (505, .union 49 197),
  (1630, .union 49 198),
  (697, .union 49 1798),
  (375, .union 50 196),
  (375, .union 50 200),
  (121, .union 50 204),
  (865, .union 50 1796),
  (300, .union 50 1797),
  (865, .union 50 1800),
  (375, .union 51 195),
  (662, .union 51 200),
  (865, .union 51 1794),
  (1249, .union 52 201),
  (230, .union 52 1797),
  (618, .union 52 1801),
  (735, .union 52 1802),
  (784, .union 53 1792),
  (958, .union 53 1800),
  (482, .union 53 1804),
  (828, .union 54 200),
  (1179, .union 54 248),
  (308, .union 54 1793),
  (343, .union 55 203),
  (241, .union 55 204),
  (596, .union 55 1802),
  (505, .union 56 193),
  (505, .union 56 196),
  (808, .union 56 1795),
  (1014, .union 56 1804),
  (1926, .union 57 194),
  (299, .union 57 196),
  (513, .union 58 197),
  (1709, .union 58 1796),
  (1179, .union 59 204),
  (605, .union 60 195),
  (880, .union 60 1793),
  (739, .union 60 1794),
  (292, .union 61 201),
  (777, .union 61 1798),
  (966, .union 62 1797),
  (213, .union 62 1802),
  (557, .union 193 1794),
  (799, .union 193 1795),
  (440, .union 193 1800),
  (132, .union 194 1798),
  (311, .union 194 1800),
  (146, .union 195 1793),
  (504, .union 195 1794),
  (523, .union 197 1792),
  (63, .union 200 1802),
  (1630, .union 202 1792),
  (137, .score 0),
  (127, .score 1),
  (137, .score 2),
  (137, .score 3),
  (188, .score 4),
  (264, .score 6),
  (286, .score 8),
  (14049, .known 2047),
  (9893, .known 2046),
  (10103, .known 2045),
  (9893, .known 2043),
  (9893, .known 2039)
]
private def elevenFourMask1 : ℕ := 32316512952932348445539259698776395593263064367655739384537662139816339834429348572763806683480615179604451485732098730063442786105566769077623791835346704395959428680867187645966260884365921772631437310058514754592328052029531766690871432140577084790357043462108375278859153167917479480018968166078299836711961330705350600759492296545005460767504259854737496865088129414501967116573005210935725097325077534847677367910992404368712903703269053967165592739360386462190924289068085333768512660160454717408222599947062515018387535372022561694596997093378271963727108217817502770137065734303917882223909249856716950005889
private theorem elevenFourMask1_checked : binaryLPSlots 11 elevenFourShape1 elevenFourMask1 := by decide +kernel
def elevenFourProof1 : ShapeUnsat 11 elevenFourShape1 [] := .leaf elevenFourCombo1 (lpPass_from_binaryGeneric elevenFourShape1 (shapeKnown 11 elevenFourShape1) [] elevenFourCombo1 elevenFourMask1 elevenFourMask1_checked (by decide +kernel) (by decide +kernel))

def elevenFourShape3 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (2,0), (3,2)]
private def elevenFourCombo3 : ShapeLPCombo 11 := [
  (1, .union 7 524),
  (2, .union 7 560),
  (13, .union 7 1033),
  (5, .union 7 1984),
  (5, .union 7 1985),
  (15, .union 11 560),
  (8, .union 11 1072),
  (8, .union 11 1540),
  (14, .union 13 50),
  (1, .union 13 51),
  (4, .union 13 560),
  (12, .union 13 1544),
  (2, .union 14 515),
  (15, .union 14 568),
  (6, .union 14 1072),
  (5, .union 14 1985),
  (21, .union 15 1984),
  (7, .union 49 522),
  (10, .union 49 524),
  (11, .union 49 1036),
  (12, .union 50 524),
  (6, .union 51 517),
  (9, .union 51 1034),
  (18, .union 52 515),
  (4, .union 52 518),
  (4, .union 52 521),
  (6, .union 53 521),
  (11, .union 53 522),
  (15, .union 54 521),
  (3, .union 56 522),
  (2, .union 56 524),
  (13, .union 56 1027),
  (12, .union 56 1030),
  (15, .union 57 518),
  (3, .union 57 522),
  (6, .union 57 1033),
  (14, .union 58 517),
  (7, .union 58 1036),
  (14, .union 60 1029),
  (8, .union 60 1034),
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (1, .score 3),
  (3, .score 4),
  (2, .score 9),
  (3, .score 10),
  (165, .known 2047),
  (118, .known 2046),
  (113, .known 2045),
  (115, .known 2043),
  (129, .known 2039)
]
def elevenFourProof3 : ShapeUnsat 11 elevenFourShape3 [] := .leaf elevenFourCombo3 (by decide +kernel)

def elevenFourShape4 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (2,0), (4,1)]
private def elevenFourCombo4 : ShapeLPCombo 11 := [
  (1, .score 4),
  (1, .score 10),
  (24, .known 2047),
  (18, .known 2046),
  (18, .known 2045),
  (18, .known 2043),
  (18, .known 2039)
]
def elevenFourProof4 : ShapeUnsat 11 elevenFourShape4 [] := .leaf elevenFourCombo4 (by decide +kernel)

def elevenFourShape5 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (2,0), (5,0)]
private def elevenFourCombo5 : ShapeLPCombo 11 := [
  (1, .score 4),
  (1, .score 6),
  (24, .known 2047),
  (18, .known 2046),
  (18, .known 2045),
  (18, .known 2043),
  (18, .known 2039)
]
def elevenFourProof5 : ShapeUnsat 11 elevenFourShape5 [] := .leaf elevenFourCombo5 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
