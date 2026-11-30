import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape13 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,1), (2,0), (3,0)]
def elevenFiveShapeMask13 : ℕ := 32317006063786732787483141254572948039305654142073537373806925716436535595593057978553486436879942482341802529342915335569898071137265277998377605219365543668781769250405493910411860500811759107198475069392761300891064248251021101597819551457499079420699982596073203860853551168500854822309480207644597209701145874832330029104112375180601662077098645281679320705604256684765323117617117788968137805139184391465876701804592427432189624416181887917273406226826013240856865454345697112600795495479699324842367446459532549075059253467100838613259242209820384171317594320135808906716373724605478636628319373561677714876545
private theorem elevenFiveShapeMaskOK13 : binaryLPSlots 11 elevenFiveShape13 elevenFiveShapeMask13 := by
  decide +kernel

private def elevenFiveShapeRows13 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (10, .score 3), (24, .score 5),
  (15, .score 6), (20, .score 8), (64, .union 38 11), (48, .union 42 13), (83, .union 49 14),
  (59, .union 50 13), (23, .union 193 14), (42, .union 193 42), (90, .union 193 44), (70, .union 193 50),
  (70, .union 194 52), (70, .union 194 56), (55, .union 194 60), (41, .union 195 53), (40, .union 196 41),
  (70, .union 196 56), (78, .union 198 49), (101, .union 198 51), (1, .union 198 60), (19, .union 199 50),
  (73, .union 200 37), (49, .union 200 41), (101, .union 201 58), (33, .union 202 57), (25, .union 206 38),
  (5, .union 206 45), (58, .union 224 7), (51, .union 225 196), (33, .union 228 200), (108, .union 240 11),
  (43, .union 240 205), (41, .union 241 14), (17, .union 241 15), (2, .union 241 198), (14, .union 244 11),
  (90, .union 1792 35), (17, .union 1792 37), (9, .union 1792 52), (25, .union 1792 199), (70, .union 1792 224),
  (47, .union 1792 244), (27, .union 1793 197), (35, .union 1793 200), (115, .union 1793 202), (30, .union 1793 204),
  (18, .union 1793 206), (35, .union 1794 196), (104, .union 1794 204), (26, .union 1794 228), (61, .union 1794 242),
  (9, .union 1795 43), (5, .union 1795 195), (20, .union 1795 205), (71, .union 1796 195), (35, .union 1796 200),
  (59, .union 1796 226), (61, .union 1796 248), (11, .union 1797 53), (73, .union 1797 54), (59, .union 1797 232),
  (13, .union 1798 50), (82, .union 1798 201), (49, .union 1798 204), (7, .union 1798 225), (9, .union 1799 39),
  (28, .union 1799 54), (68, .union 1800 57), (122, .union 1800 197), (35, .union 1800 202), (49, .union 1801 53),
  (75, .union 1802 52), (44, .union 1802 60), (28, .union 1802 196), (37, .union 1803 205), (34, .union 1804 197),
  (117, .union 1804 1795), (9, .union 1805 46), (28, .union 1805 195), (37, .union 1806 195), (52, .union 1824 206),
  (9, .union 1840 1797), (103, .union 1840 1801), (112, .union 1984 15), (100, .union 1984 203), (67, .union 1985 7),
  (30, .union 1985 194), (4, .union 1985 1802), (46, .union 1986 13), (38, .union 1986 14), (4, .union 1986 15),
  (21, .union 1986 56), (33, .union 1988 13), (4, .union 1988 45), (7, .union 1988 52), (56, .union 1988 199),
  (8, .union 1988 1985), (60, .union 1992 7), (49, .union 1992 1824), (1100, .known 2047), (786, .known 2046),
  (786, .known 2045), (786, .known 2043), (786, .known 2039), (1000, .known 2031)]

def elevenFiveShapeProof13 : ShapeUnsat 11 elevenFiveShape13 [] :=
  .leaf elevenFiveShapeRows13 (lpPass_from_binaryGeneric elevenFiveShape13 _
    [] elevenFiveShapeRows13 elevenFiveShapeMask13 elevenFiveShapeMaskOK13
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof13
end UnionClosedBoundary.FiniteMask
