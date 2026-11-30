import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape177 : OmissionShape := [(1,2), (1,2), (4,1)]
private def elevenTwoCombo177 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 4),
  (1, .score 5),
  (1, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2039)
]
def elevenTwoProof177 : ShapeUnsat 11 elevenTwoShape177 [] := .leaf elevenTwoCombo177 (by decide +kernel)

def elevenTwoShape178 : OmissionShape := [(1,2), (1,2), (5,0)]
private def elevenTwoCombo178 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 4),
  (1, .score 5),
  (1, .score 6),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2039)
]
def elevenTwoProof178 : ShapeUnsat 11 elevenTwoShape178 [] := .leaf elevenTwoCombo178 (by decide +kernel)

def elevenTwoShape180 : OmissionShape := [(1,2), (1,3), (2,2)]
private def elevenTwoCombo180 : ShapeLPCombo 11 := [
  (26, .union 7 52),
  (19, .union 7 98),
  (176, .union 7 120),
  (65, .union 7 548),
  (58, .union 7 1092),
  (5, .union 22 50),
  (174, .union 22 98),
  (110, .union 23 592),
  (96, .union 23 1922),
  (101, .union 38 1920),
  (79, .union 38 1922),
  (111, .union 39 1120),
  (95, .union 39 1568),
  (92, .union 50 580),
  (74, .union 50 1060),
  (21, .union 50 1072),
  (16, .union 52 82),
  (21, .union 52 560),
  (21, .union 52 1072),
  (108, .union 52 1924),
  (124, .union 70 1552),
  (60, .union 70 1568),
  (154, .union 71 112),
  (57, .union 71 1120),
  (167, .union 82 1058),
  (13, .union 82 1984),
  (5, .union 84 560),
  (16, .union 84 1044),
  (66, .union 84 1920),
  (109, .union 84 1936),
  (2, .union 98 1060),
  (44, .union 100 1924),
  (152, .union 100 1952),
  (54, .union 112 1060),
  (17, .union 120 530),
  (19, .union 120 560),
  (31, .union 120 1552),
  (24, .union 519 1044),
  (150, .union 519 1920),
  (38, .union 530 608),
  (16, .union 530 1072),
  (98, .union 530 1092),
  (146, .union 532 608),
  (21, .union 532 1538),
  (143, .union 546 1540),
  (25, .union 546 1920),
  (103, .union 548 1984),
  (50, .union 560 578),
  (80, .union 560 580),
  (5, .union 560 1030),
  (122, .union 578 1072),
  (32, .union 592 1104),
  (42, .union 592 1952),
  (37, .union 1030 1060),
  (69, .union 1030 1538),
  (45, .union 1030 1600),
  (152, .union 1031 1104),
  (22, .union 1031 1924),
  (53, .union 1042 1538),
  (115, .union 1042 1600),
  (127, .union 1044 1090),
  (44, .union 1090 1920),
  (16, .union 1092 1120),
  (85, .union 1936 1984),
  (25, .score 1),
  (25, .score 2),
  (23, .score 4),
  (23, .score 5),
  (23, .score 6),
  (27, .score 9),
  (27, .score 10),
  (1919, .known 2047),
  (1745, .known 2046),
  (1745, .known 2039)
]
private def elevenTwoMask180 : ℕ := 26993794775168659192216218690619317469225349921899326949025776539493262048293861092750714641860420510231065240021220337668647791918857123606743041058493830230034260223093942079368974638483700363134824811071970252529132720005065064859364508678308604982313650841799691015531127010608662255357818472230056573342636666900738217745845166657376652634497694588309391579644139116682905712748805829604080188638405805592102963255637185260901816278697007951701762513810643681448261985367728841860292273615891884359745029576729883075329541187491972756750366222083991604502569405449974620015689743569803557859678629033554604982401
private theorem elevenTwoMask180_checked : binaryLPSlots 11 elevenTwoShape180 elevenTwoMask180 := by decide +kernel
def elevenTwoProof180 : ShapeUnsat 11 elevenTwoShape180 [] := .leaf elevenTwoCombo180 (lpPass_from_binaryGeneric elevenTwoShape180 (shapeKnown 11 elevenTwoShape180) [] elevenTwoCombo180 elevenTwoMask180 elevenTwoMask180_checked (by decide +kernel) (by decide +kernel))

def elevenTwoShape181 : OmissionShape := [(1,2), (1,3), (3,1)]
private def elevenTwoCombo181 : ShapeLPCombo 11 := [
  (5, .score 1),
  (5, .score 2),
  (4, .score 4),
  (4, .score 5),
  (4, .score 6),
  (9, .score 10),
  (344, .known 2047),
  (312, .known 2046),
  (312, .known 2039)
]
def elevenTwoProof181 : ShapeUnsat 11 elevenTwoShape181 [] := .leaf elevenTwoCombo181 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
