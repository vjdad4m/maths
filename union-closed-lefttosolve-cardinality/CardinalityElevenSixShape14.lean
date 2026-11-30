import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenSixShape14 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,1), (1,1), (2,1)]
def elevenSixShapeMask14 : ℕ := 32317006063786732789235049663702187837845005840633194438877343501223189922849158059820296845214769770099162698840325263633033736372902512313083229760496501046455217746498681338900319560040400129773943440659081853551435791504401057994770209967287662046353897844593788087098527863951700616260370875390381610683714773575113281798036043238795348073869149447421474977488507932034141259385192255045086097621960445289719473475926582338312234001861911199426725062884574891084982684055496179750050872084221206957962139485019058873716124960954525455860633266627186190472655213581695830059079871266944657433824735107813923154049
private theorem elevenSixShapeMaskOK14 : binaryLPSlots 11 elevenSixShape14 elevenSixShapeMask14 := by
  decide +kernel

private def elevenSixShapeRows14 : ShapeLPCombo 11 := [
  (8, .score 0), (7, .score 1), (7, .score 2), (8, .score 3), (23, .score 5),
  (23, .score 7), (23, .score 10), (67, .union 133 49), (59, .union 133 50), (1, .union 134 41),
  (131, .union 134 42), (24, .union 135 58), (15, .union 138 50), (107, .union 138 52), (84, .union 139 60),
  (79, .union 140 52), (19, .union 161 11), (23, .union 162 11), (23, .union 164 13), (18, .union 168 11),
  (73, .union 176 13), (10, .union 177 14), (15, .union 178 15), (15, .union 180 15), (9, .union 184 11),
  (110, .union 193 56), (63, .union 194 56), (13, .union 195 46), (142, .union 195 53), (76, .union 196 44),
  (85, .union 197 43), (13, .union 197 51), (75, .union 198 51), (11, .union 199 59), (136, .union 200 38),
  (37, .union 200 51), (73, .union 224 7), (10, .union 225 14), (15, .union 226 13), (5, .union 228 7),
  (10, .union 228 11), (9, .union 232 14), (21, .union 240 13), (59, .union 240 15), (2, .union 241 7),
  (7, .union 242 15), (7, .union 244 15), (123, .union 1027 41), (10, .union 1027 138), (6, .union 1029 45),
  (113, .union 1029 50), (13, .union 1029 143), (32, .union 1030 131), (52, .union 1030 140), (53, .union 1030 193),
  (91, .union 1031 201), (77, .union 1033 194), (50, .union 1033 205), (4, .union 1034 134), (127, .union 1034 137),
  (13, .union 1035 53), (72, .union 1035 199), (56, .union 1036 44), (62, .union 1036 135), (14, .union 1036 193),
  (85, .union 1037 198), (32, .union 1038 35), (58, .union 1038 197), (16, .union 1057 14), (4, .union 1057 15),
  (23, .union 1058 11), (23, .union 1060 13), (18, .union 1064 11), (74, .union 1072 13), (11, .union 1073 11),
  (15, .union 1074 11), (15, .union 1076 11), (9, .union 1080 15), (19, .union 1153 7), (23, .union 1154 7),
  (23, .union 1156 7), (18, .union 1160 7), (74, .union 1216 7), (11, .union 1217 11), (15, .union 1218 14),
  (15, .union 1220 15), (9, .union 1224 13), (100, .union 1792 35), (9, .union 1792 56), (21, .union 1792 62),
  (100, .union 1792 131), (6, .union 1792 207), (160, .union 1793 54), (54, .union 1793 55), (7, .union 1793 193),
  (150, .union 1794 57), (76, .union 1794 58), (46, .union 1795 55), (54, .union 1795 58), (70, .union 1795 60),
  (10, .union 1795 203), (13, .union 1796 47), (92, .union 1796 61), (17, .union 1796 199), (59, .union 1796 201),
  (44, .union 1796 202), (76, .union 1797 46), (6, .union 1797 63), (97, .union 1797 202), (89, .union 1798 142),
  (13, .union 1798 202), (83, .union 1798 203), (4, .union 1799 59), (77, .union 1799 62), (28, .union 1799 204),
  (78, .union 1800 45), (6, .union 1800 133), (9, .union 1800 200), (126, .union 1800 204), (4, .union 1801 135),
  (40, .union 1801 196), (42, .union 1801 205), (85, .union 1801 206), (132, .union 1802 37), (46, .union 1802 194),
  (30, .union 1803 51), (70, .union 1803 196), (93, .union 1804 49), (85, .union 1804 141), (22, .union 1805 49),
  (78, .union 1805 59), (91, .union 1806 39), (4, .union 1806 41), (13, .union 1806 206), (80, .union 1824 14),
  (2, .union 1825 13), (8, .union 1826 7), (8, .union 1828 14), (87, .union 1840 14), (67, .union 1920 11),
  (13, .union 1920 1039), (2, .union 1921 15), (8, .union 1922 15), (8, .union 1924 14), (87, .union 1984 15),
  (1100, .known 2047), (838, .known 2046), (849, .known 2045), (849, .known 2043), (835, .known 2039),
  (1000, .known 2031), (1000, .known 1983)]

def elevenSixShapeProof14 : ShapeUnsat 11 elevenSixShape14 [] :=
  .leaf elevenSixShapeRows14 (lpPass_from_binaryGeneric elevenSixShape14 _
    [] elevenSixShapeRows14 elevenSixShapeMask14 elevenSixShapeMaskOK14
    (by decide +kernel) (by decide +kernel))

#print axioms elevenSixShapeProof14
end UnionClosedBoundary.FiniteMask
