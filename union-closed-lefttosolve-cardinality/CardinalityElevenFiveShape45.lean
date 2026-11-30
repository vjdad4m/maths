import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape45 : OmissionShape := [(1,0), (1,1), (1,1), (1,2), (1,2)]
def elevenFiveShapeMask45 : ℕ := 30795737708391043465345920568559496654075176241399407558884692888636673549932370229716454556268009385261357078154871314996180306989048754155999850479261603722921272765821638575636867041332443097254162967190819841922111744467095483157395052026756661443284417313591617223830820940801230042493444361920553111174022938794340921860887511993811810267192281869243054095183408290608448782031813759752792695423636724558735169436358382924220325587064265863986593124258075152885587242911854208639719609467127989899313683047983704227659886824313641959862527934259564838830895724225424948705275246651325179746558973172624251682945
private theorem elevenFiveShapeMaskOK45 : binaryLPSlots 11 elevenFiveShape45 elevenFiveShapeMask45 := by
  decide +kernel

private def elevenFiveShapeRows45 : ShapeLPCombo 11 := [
  (9, .score 0), (21, .score 2), (21, .score 4), (12, .score 6), (12, .score 7),
  (12, .score 9), (12, .score 10), (100, .union 81 70), (18, .union 84 25), (88, .union 133 22),
  (15, .union 133 25), (167, .union 134 88), (9, .union 150 69), (9, .union 156 71), (6, .union 193 22),
  (18, .union 193 148), (9, .union 197 30), (52, .union 198 153), (9, .union 224 7), (9, .union 224 25),
  (3, .union 240 70), (5, .union 248 69), (12, .union 248 135), (118, .union 518 25), (48, .union 518 224),
  (3, .union 519 81), (106, .union 519 225), (6, .union 577 152), (17, .union 577 198), (64, .union 580 536),
  (64, .union 592 70), (18, .union 592 580), (55, .union 600 225), (64, .union 644 577), (29, .union 656 193),
  (33, .union 656 224), (20, .union 656 577), (27, .union 705 25), (58, .union 737 153), (103, .union 1029 536),
  (56, .union 1030 641), (111, .union 1030 704), (15, .union 1031 228), (97, .union 1041 641), (9, .union 1046 153),
  (114, .union 1048 193), (3, .union 1048 1031), (9, .union 1052 581), (53, .union 1089 152), (23, .union 1089 198),
  (73, .union 1089 529), (18, .union 1089 1044), (14, .union 1092 641), (82, .union 1094 736), (9, .union 1094 737),
  (14, .union 1104 577), (50, .union 1104 1092), (9, .union 1105 230), (15, .union 1112 228), (9, .union 1112 645),
  (89, .union 1153 69), (30, .union 1153 529), (14, .union 1153 646), (64, .union 1156 145), (9, .union 1157 600),
  (91, .union 1158 736), (82, .union 1168 7), (2, .union 1176 224), (9, .union 1216 228), (103, .union 1216 517),
  (33, .union 1216 1048), (58, .union 1217 30), (33, .union 1217 31), (36, .union 1248 23), (118, .union 1248 1049),
  (70, .union 1249 582), (108, .union 1537 152), (50, .union 1537 196), (2, .union 1540 28), (80, .union 1540 224),
  (9, .union 1541 593), (39, .union 1542 225), (52, .union 1542 228), (47, .union 1552 577), (35, .union 1552 704),
  (9, .union 1553 519), (91, .union 1560 135), (39, .union 1600 145), (18, .union 1600 532), (18, .union 1600 1092),
  (18, .union 1600 1104), (33, .union 1600 1153), (18, .union 1600 1156), (42, .union 1601 30), (48, .union 1601 224),
  (97, .union 1664 7), (24, .union 1664 196), (18, .union 1664 644), (6, .union 1664 1041), (91, .union 1665 230),
  (48, .union 1728 89), (15, .union 1728 135), (45, .union 1760 537), (21, .union 1760 646), (39, .union 1792 21),
  (102, .union 1792 28), (8, .union 1792 196), (82, .union 1792 208), (9, .union 1793 30), (18, .union 1793 71),
  (83, .union 1793 248), (89, .union 1793 1176), (73, .union 1796 537), (18, .union 1796 1248), (9, .union 1798 209),
  (9, .union 1798 657), (64, .union 1798 705), (9, .union 1798 1169), (9, .union 1798 1537), (91, .union 1808 71),
  (91, .union 1816 216), (9, .union 1816 1093), (36, .union 1856 29), (56, .union 1856 646), (33, .union 1856 737),
  (17, .union 1856 1048), (30, .union 1856 1249), (9, .union 1857 22), (91, .union 1857 664), (9, .union 1920 86),
  (9, .union 1920 92), (88, .union 1920 240), (9, .union 1920 534), (9, .union 1920 540), (21, .union 1920 582),
  (27, .union 1920 600), (100, .union 1921 1031), (67, .union 1984 1112), (70, .union 2016 89), (1100, .known 2047),
  (809, .known 2046), (1000, .known 2045), (1000, .known 2039), (1000, .known 2015), (1000, .known 1791)]

def elevenFiveShapeProof45 : ShapeUnsat 11 elevenFiveShape45 [] :=
  .leaf elevenFiveShapeRows45 (lpPass_from_binaryGeneric elevenFiveShape45 _
    [] elevenFiveShapeRows45 elevenFiveShapeMask45 elevenFiveShapeMaskOK45
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof45
end UnionClosedBoundary.FiniteMask
