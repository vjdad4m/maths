import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape30 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (1,2), (2,1)]
def elevenFiveShapeMask30 : ℕ := 32316514879175786352523496892932805130819629389122835092656776488075521626471961273647657347276354465507015641469982672930098261751603220536639744638451392040404537149469913417825972995829788771680739830130211276332203361198542080561888798398036450516997946585441424904775516483740337462927688519919713936222642959705191213342958313513705779918537869373621613254074875838696421236297390637986371923935093896622474282279054177672878953805353299077091439250061543162388125767485453006963911427781276531052478148997667493425039687626942477804981334338104188600903471721428636682334341965209267956632308246884557991182465
private theorem elevenFiveShapeMaskOK30 : binaryLPSlots 11 elevenFiveShape30 elevenFiveShapeMask30 := by
  decide +kernel

private def elevenFiveShapeRows30 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (23, .score 4), (15, .score 6),
  (15, .score 7), (24, .score 10), (52, .union 67 21), (18, .union 83 7), (92, .union 88 7),
  (58, .union 131 21), (10, .union 131 22), (29, .union 131 28), (77, .union 131 81), (15, .union 131 82),
  (1, .union 131 89), (62, .union 133 82), (77, .union 133 84), (34, .union 133 89), (25, .union 134 27),
  (18, .union 134 86), (50, .union 134 89), (85, .union 134 92), (11, .union 134 94), (18, .union 135 85),
  (37, .union 135 88), (85, .union 135 90), (11, .union 135 91), (11, .union 135 93), (2, .union 145 7),
  (74, .union 145 70), (77, .union 146 70), (18, .union 147 67), (65, .union 148 67), (12, .union 148 71),
  (9, .union 149 69), (9, .union 149 71), (18, .union 150 69), (54, .union 152 67), (75, .union 152 69),
  (27, .union 153 7), (57, .union 153 71), (85, .union 154 71), (85, .union 156 69), (2, .union 157 69),
  (9, .union 157 70), (11, .union 158 7), (33, .union 193 22), (76, .union 193 25), (24, .union 193 26),
  (76, .union 194 26), (57, .union 194 28), (59, .union 195 25), (32, .union 195 26), (14, .union 196 22),
  (43, .union 196 26), (76, .union 196 28), (17, .union 1090 133), (58, .union 1090 1029), (15, .union 1091 1029),
  (75, .union 1092 22), (15, .union 1093 31), (15, .union 1094 31), (75, .union 1153 19), (32, .union 1154 19),
  (43, .union 1154 1031), (15, .union 1155 29), (26, .union 1156 19), (49, .union 1156 25), (15, .union 1157 7),
  (15, .union 1158 7), (19, .union 1216 1029), (10, .union 1248 7), (9, .union 1792 26), (9, .union 1792 28),
  (89, .union 1792 225), (127, .union 1792 226), (31, .union 1793 27), (70, .union 1793 30), (91, .union 1793 197),
  (29, .union 1793 227), (87, .union 1794 30), (15, .union 1794 227), (100, .union 1794 228), (18, .union 1794 1044),
  (51, .union 1795 29), (58, .union 1795 228), (13, .union 1795 231), (55, .union 1795 1048), (43, .union 1796 23),
  (68, .union 1796 31), (13, .union 1796 216), (29, .union 1796 224), (30, .union 1796 225), (18, .union 1796 1041),
  (9, .union 1796 1049), (9, .union 1796 1050), (23, .union 1797 21), (4, .union 1797 28), (19, .union 1797 199),
  (21, .union 1797 208), (79, .union 1797 224), (30, .union 1797 226), (76, .union 1798 224), (100, .union 1798 229),
  (90, .union 1799 29), (13, .union 1799 198), (76, .union 1808 1027), (44, .union 1816 1027), (38, .union 1816 1029),
  (9, .union 1856 28), (1, .union 1856 135), (38, .union 1856 225), (100, .union 1856 230), (89, .union 1857 1030),
  (18, .union 1858 7), (56, .union 1858 227), (15, .union 1858 1048), (78, .union 1860 198), (11, .union 1860 1027),
  (29, .union 1920 27), (44, .union 1920 1031), (75, .union 1920 1089), (29, .union 1921 70), (41, .union 1921 1030),
  (18, .union 1921 1042), (71, .union 1922 27), (13, .union 1922 240), (5, .union 1922 248), (33, .union 1924 7),
  (47, .union 1924 23), (9, .union 1924 1052), (2, .union 1984 7), (1100, .known 2047), (845, .known 2046),
  (845, .known 2045), (845, .known 2043), (1000, .known 2039), (1000, .known 2015)]

def elevenFiveShapeProof30 : ShapeUnsat 11 elevenFiveShape30 [] :=
  .leaf elevenFiveShapeRows30 (lpPass_from_binaryGeneric elevenFiveShape30 _
    [] elevenFiveShapeRows30 elevenFiveShapeMask30 elevenFiveShapeMaskOK30
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof30
end UnionClosedBoundary.FiniteMask
