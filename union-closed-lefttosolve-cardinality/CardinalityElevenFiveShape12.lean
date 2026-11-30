import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape12 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,1), (2,0), (2,1)]
def elevenFiveShapeMask12 : ℕ := 32317006063786732787483141254572948039305654142073537373806925716436535595593057978553486436879942482341802529342915335569898071137265277998377605219365543668781769250405493910411860500811759107198475069392761300891064248251021101618635415841981380432249097067285171102139699792800066064794959857245901761328567823510158340019506406763768105199395453034969329662084538946619269461521005825116946551325905914264349086873495917192484651176931397629890203992963814310227785869694186882604179172965955078238260222801490861310943925055887604494706011897861240329826619033879258948494299179559668699290062603847712358066305
private theorem elevenFiveShapeMaskOK12 : binaryLPSlots 11 elevenFiveShape12 elevenFiveShapeMask12 := by
  decide +kernel

private def elevenFiveShapeRows12 : ShapeLPCombo 11 := [
  (92, .score 0), (92, .score 1), (92, .score 2), (92, .score 3), (218, .score 5),
  (152, .score 6), (262, .score 10), (454, .union 37 11), (315, .union 49 14), (312, .union 50 13),
  (92, .union 193 35), (493, .union 193 38), (92, .union 193 41), (564, .union 193 42), (521, .union 193 44),
  (92, .union 194 42), (200, .union 194 52), (730, .union 194 53), (200, .union 194 56), (112, .union 196 42),
  (18, .union 196 43), (33, .union 196 45), (200, .union 196 56), (92, .union 197 37), (1381, .union 198 57),
  (197, .union 199 59), (283, .union 199 61), (835, .union 200 35), (92, .union 200 44), (87, .union 201 53),
  (96, .union 201 55), (623, .union 201 60), (324, .union 202 38), (517, .union 202 45), (50, .union 203 46),
  (1089, .union 203 54), (440, .union 205 46), (210, .union 206 38), (214, .union 206 39), (699, .union 206 60),
  (229, .union 207 58), (570, .union 224 7), (846, .union 224 13), (337, .union 225 39), (365, .union 225 59),
  (145, .union 225 206), (846, .union 226 205), (754, .union 228 14), (92, .union 228 194), (846, .union 232 7),
  (484, .union 240 11), (993, .union 240 14), (200, .union 240 37), (310, .union 241 58), (59, .union 241 60),
  (200, .union 241 194), (200, .union 241 201), (532, .union 242 43), (112, .union 242 55), (279, .union 242 61),
  (850, .union 244 51), (923, .union 248 197), (784, .union 1027 13), (92, .union 1027 44), (258, .union 1029 35),
  (222, .union 1029 52), (397, .union 1029 200), (877, .union 1030 52), (154, .union 1031 11), (440, .union 1033 37),
  (437, .union 1033 44), (877, .union 1034 49), (154, .union 1035 49), (877, .union 1036 50), (154, .union 1037 58),
  (154, .union 1038 241), (646, .union 1072 7), (104, .union 1216 52), (1003, .union 1216 56), (158, .union 1217 38),
  (292, .union 1217 54), (116, .union 1218 11), (334, .union 1218 196), (74, .union 1220 15), (60, .union 1220 46),
  (242, .union 1220 194), (73, .union 1220 244), (450, .union 1224 194), (1093, .union 1792 41), (219, .union 1792 42),
  (429, .union 1792 52), (429, .union 1792 56), (353, .union 1793 55), (62, .union 1793 196), (593, .union 1793 198),
  (807, .union 1793 199), (120, .union 1794 13), (264, .union 1794 53), (463, .union 1794 196), (968, .union 1794 200),
  (958, .union 1795 197), (134, .union 1795 202), (1176, .union 1796 15), (639, .union 1796 202), (42, .union 1797 44),
  (214, .union 1797 50), (102, .union 1797 193), (375, .union 1797 195), (359, .union 1797 202), (87, .union 1798 194),
  (1005, .union 1798 204), (198, .union 1800 42), (1598, .union 1800 195), (19, .union 1800 206), (968, .union 1801 201),
  (124, .union 1801 203), (1070, .union 1802 196), (22, .union 1802 203), (531, .union 1804 51), (561, .union 1804 62),
  (688, .union 1824 58), (429, .union 1840 50), (301, .union 1840 53), (486, .union 1984 49), (968, .union 1984 204),
  (427, .union 1985 11), (427, .union 1986 15), (427, .union 1988 193), (427, .union 1992 11), (11000, .known 2047),
  (8062, .known 2046), (8062, .known 2045), (8062, .known 2043), (8062, .known 2039), (10000, .known 2031)]

def elevenFiveShapeProof12 : ShapeUnsat 11 elevenFiveShape12 [] :=
  .leaf elevenFiveShapeRows12 (lpPass_from_binaryGeneric elevenFiveShape12 _
    [] elevenFiveShapeRows12 elevenFiveShapeMask12 elevenFiveShapeMaskOK12
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof12
end UnionClosedBoundary.FiniteMask
