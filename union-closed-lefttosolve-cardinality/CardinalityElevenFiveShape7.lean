import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape7 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (3,0), (3,0)]
def elevenFiveShapeMask7 : ℕ := 32317006063786617976165522238657656293206046019226822739721872561675574403183185122703922950598547393162675049679615230941218436298691734812357569302260711018057605631786931170021881930494024452682071839275570187169314701528903406457486407317097088998633021371200848158127026118899058575482085387862825938790191158842517496240185953390507137004984576746179331817476926658367712467150880066865925419419065919802309195089645753119572063749581725223684191551120834542108582672939329627815729362320739779942351506039607772671882640178928462717952166400662818755473477080944303549115675617847224189649492304740141486368897
private theorem elevenFiveShapeMaskOK7 : binaryLPSlots 11 elevenFiveShape7 elevenFiveShapeMask7 := by
  decide +kernel

private def elevenFiveShapeRows7 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (10, .score 2), (10, .score 3), (10, .score 4),
  (26, .score 5), (26, .score 8), (23, .union 224 13), (11, .union 224 14), (23, .union 224 21),
  (11, .union 224 22), (108, .union 224 23), (11, .union 224 26), (34, .union 224 28), (122, .union 225 15),
  (53, .union 225 27), (11, .union 225 30), (89, .union 226 29), (15, .union 228 19), (70, .union 228 27),
  (41, .union 230 11), (71, .union 230 26), (85, .union 233 26), (25, .union 234 19), (54, .union 234 21),
  (32, .union 234 30), (76, .union 236 25), (17, .union 236 26), (27, .union 240 7), (13, .union 240 23),
  (23, .union 241 25), (47, .union 241 29), (49, .union 242 13), (56, .union 242 14), (92, .union 244 11),
  (66, .union 248 21), (11, .union 1792 14), (23, .union 1792 25), (34, .union 1792 28), (51, .union 1792 30),
  (102, .union 1792 229), (70, .union 1793 22), (115, .union 1793 227), (94, .union 1794 226), (6, .union 1794 227),
  (93, .union 1794 228), (87, .union 1795 28), (17, .union 1795 233), (17, .union 1795 240), (1, .union 1796 23),
  (176, .union 1796 232), (70, .union 1797 14), (23, .union 1797 21), (9, .union 1797 226), (9, .union 1798 11),
  (11, .union 1798 22), (30, .union 1798 27), (62, .union 1798 31), (162, .union 1800 19), (15, .union 1800 21),
  (9, .union 1801 21), (66, .union 1801 22), (27, .union 1801 248), (83, .union 1802 7), (28, .union 1802 28),
  (23, .union 1804 13), (69, .union 1804 25), (1, .union 1804 232), (26, .union 1808 14), (31, .union 1808 15),
  (120, .union 1808 240), (95, .union 1809 13), (7, .union 1809 242), (91, .union 1810 7), (20, .union 1810 14),
  (60, .union 1812 11), (32, .union 1812 241), (31, .union 1816 23), (11, .union 1816 26), (50, .union 1816 30),
  (36, .union 2016 22), (1100, .known 2047), (802, .known 2046), (820, .known 2045), (783, .known 2043),
  (783, .known 2039), (783, .known 2031)]

def elevenFiveShapeProof7 : ShapeUnsat 11 elevenFiveShape7 [] :=
  .leaf elevenFiveShapeRows7 (lpPass_from_binaryGeneric elevenFiveShape7 _
    [] elevenFiveShapeRows7 elevenFiveShapeMask7 elevenFiveShapeMaskOK7
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof7
end UnionClosedBoundary.FiniteMask
