import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape108 : OmissionShape := [(1,0), (1,2), (1,3), (3,0)]
private def elevenThreeCombo108 : ShapeLPCombo 11 := [
  (63, .union 13 104),
  (2, .union 13 165),
  (83, .union 13 240),
  (44, .union 14 101),
  (36, .union 14 193),
  (125, .union 14 1793),
  (13, .union 14 1800),
  (43, .union 15 161),
  (49, .union 15 1800),
  (79, .union 15 1856),
  (42, .union 37 1797),
  (151, .union 37 1856),
  (131, .union 41 69),
  (62, .union 41 1857),
  (95, .union 44 137),
  (4, .union 46 104),
  (41, .union 46 1792),
  (36, .union 46 1924),
  (21, .union 46 1953),
  (62, .union 69 1921),
  (125, .union 73 161),
  (68, .union 73 1888),
  (35, .union 76 224),
  (60, .union 76 1800),
  (102, .union 78 1824),
  (112, .union 97 1797),
  (56, .union 97 1921),
  (69, .union 97 1952),
  (15, .union 100 240),
  (21, .union 100 241),
  (82, .union 100 1793),
  (20, .union 100 1824),
  (25, .union 101 193),
  (71, .union 104 1857),
  (16, .union 105 1864),
  (53, .union 105 1921),
  (122, .union 133 1825),
  (71, .union 133 1888),
  (38, .union 137 241),
  (60, .union 137 1920),
  (95, .union 140 1984),
  (13, .union 141 1800),
  (102, .union 142 1792),
  (69, .union 161 1928),
  (139, .union 164 1793),
  (14, .union 165 1857),
  (53, .union 165 1864),
  (15, .union 168 240),
  (69, .union 168 1832),
  (54, .union 168 1856),
  (69, .union 169 1800),
  (175, .union 193 1796),
  (139, .union 196 1792),
  (48, .union 197 1857),
  (21, .union 197 1889),
  (139, .union 200 1920),
  (69, .union 201 1801),
  (78, .union 224 1792),
  (69, .union 224 1860),
  (76, .union 225 1825),
  (6, .union 225 1920),
  (43, .union 225 1984),
  (101, .union 240 1824),
  (79, .union 241 1920),
  (8, .union 1793 1924),
  (52, .union 1796 1921),
  (25, .union 1800 1825),
  (36, .union 1801 1824),
  (27, .union 1801 1857),
  (21, .union 1801 1985),
  (25, .union 1824 1924),
  (69, .union 1828 1952),
  (10, .score 0),
  (24, .score 2),
  (24, .score 3),
  (18, .score 5),
  (18, .score 6),
  (18, .score 7),
  (28, .score 8),
  (1521, .known 2047),
  (1173, .known 2046),
  (1382, .known 2045),
  (1382, .known 2031)
]
private def elevenThreeMask108 : ℕ := 30701525605024768392704883736182267495535997064920470351555768242352951182446394469636370129645452515023438949899629417615715071621956732448265167517375576963919114011216762767670136967156558606901096404849466335925119408532459165923910759680032904122604560162555187805837337868795386148255977247878433418670185071795829364839521016269790753120497645420355778135674405557646806970847387723264203717026485410086684981817778629619810528970292687604552736702149834451533203256452376278178970552978171140910708940764251727695781310729179429241595644941789648166651217138399205167561127310428348195568428588895963311038465
private theorem elevenThreeMask108_checked : binaryLPSlots 11 elevenThreeShape108 elevenThreeMask108 := by decide +kernel
def elevenThreeProof108 : ShapeUnsat 11 elevenThreeShape108 [] := .leaf elevenThreeCombo108 (lpPass_from_binaryGeneric elevenThreeShape108 (shapeKnown 11 elevenThreeShape108) [] elevenThreeCombo108 elevenThreeMask108 elevenThreeMask108_checked (by decide +kernel) (by decide +kernel))

def elevenThreeShape114 : OmissionShape := [(1,1), (1,1), (1,1), (2,0), (2,1)]
private def elevenThreeCombo114 : ShapeLPCombo 11 := [
  (5, .score 1),
  (5, .score 3),
  (5, .score 5),
  (2, .score 6),
  (6, .score 10),
  (262, .known 2047),
  (238, .known 2046),
  (238, .known 2043),
  (238, .known 2031)
]
def elevenThreeProof114 : ShapeUnsat 11 elevenThreeShape114 [] := .leaf elevenThreeCombo114 (by decide +kernel)

def elevenThreeShape115 : OmissionShape := [(1,1), (1,1), (1,1), (2,0), (3,0)]
private def elevenThreeCombo115 : ShapeLPCombo 11 := [
  (5, .score 1),
  (5, .score 3),
  (5, .score 5),
  (2, .score 6),
  (5, .score 8),
  (262, .known 2047),
  (238, .known 2046),
  (238, .known 2043),
  (238, .known 2031)
]
def elevenThreeProof115 : ShapeUnsat 11 elevenThreeShape115 [] := .leaf elevenThreeCombo115 (by decide +kernel)

def elevenThreeShape116 : OmissionShape := [(1,1), (1,1), (1,1), (2,3)]
private def elevenThreeCombo116 : ShapeLPCombo 11 := [
  (14, .union 11 35),
  (14, .union 14 1288),
  (3, .union 15 51),
  (11, .union 15 1792),
  (3, .union 15 1984),
  (7, .union 44 1283),
  (7, .union 44 1539),
  (2, .union 50 515),
  (12, .union 50 1544),
  (2, .union 51 259),
  (12, .union 51 1984),
  (14, .union 56 1792),
  (5, .union 60 259),
  (11, .union 60 780),
  (14, .union 259 1328),
  (5, .union 259 1984),
  (9, .union 268 1027),
  (18, .union 268 1072),
  (18, .union 304 515),
  (9, .union 304 1036),
  (5, .union 515 776),
  (1, .union 515 816),
  (1, .union 515 1312),
  (18, .union 524 1027),
  (5, .union 524 1283),
  (2, .union 524 1328),
  (2, .union 524 1792),
  (14, .union 560 770),
  (7, .union 560 771),
  (5, .union 560 1282),
  (8, .union 771 1568),
  (8, .union 776 816),
  (2, .union 776 1984),
  (5, .union 780 1984),
  (2, .union 816 1568),
  (5, .union 816 1984),
  (9, .union 1036 1312),
  (9, .union 1036 1539),
  (9, .union 1072 1282),
  (1, .union 1282 1312),
  (4, .union 1283 1568),
  (4, .union 1312 1984),
  (2, .union 1544 1984),
  (16, .union 1548 1584),
  (4, .score 1),
  (4, .score 3),
  (4, .score 5),
  (2, .score 8),
  (2, .score 9),
  (2, .score 10),
  (175, .known 2047),
  (159, .known 2046),
  (159, .known 2043),
  (159, .known 2031)
]
private def elevenThreeMask116 : ℕ := 27905501734090599247896291759441955544308654341127632661117877765582163924910590645431650934258015795120779176516155274655755885367921070156921885072421183791995799464108734085551460795349665467652249843878756423016722621565732523358760878394019433523453443942276767090633410409958171701503353045107478872613646617774732540081228954893764468121359100562084107530917667079100554630710403615055427493540776933284348453092564839677985435882341935586956234780835044168104344433162232125955027162548067771604403217490890173917998999951010565063892036231694474444184460232813131868429632575815528530277391518629446641829889
private theorem elevenThreeMask116_checked : binaryLPSlots 11 elevenThreeShape116 elevenThreeMask116 := by decide +kernel
def elevenThreeProof116 : ShapeUnsat 11 elevenThreeShape116 [] := .leaf elevenThreeCombo116 (lpPass_from_binaryGeneric elevenThreeShape116 (shapeKnown 11 elevenThreeShape116) [] elevenThreeCombo116 elevenThreeMask116 elevenThreeMask116_checked (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
