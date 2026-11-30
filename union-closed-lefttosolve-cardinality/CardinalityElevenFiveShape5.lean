import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape5 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (2,1), (3,0)]
def elevenFiveShapeMask5 : ℕ := 32317006063786617976165522239065554255726232243854446138403806333867655018961905591737509984733133890576171108779406702525180393201414996179891856441219835105150130826809004609126601902002995436624424174058542103508264898902273990006880547150436151185412951433459743480045044514156987082776568437119332987328397429432865089941491057286805674941715577994084384855497232785790249073175337053960357287103073073555870260233272506672859386512781879012071737884920571923078478061009618175846129893660006999919305508301030733889478259554366501112286933260642772535610751042197223959568517230610881265026872745411604422125697
private theorem elevenFiveShapeMaskOK5 : binaryLPSlots 11 elevenFiveShape5 elevenFiveShapeMask5 := by
  decide +kernel

private def elevenFiveShapeRows5 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (10, .score 3), (10, .score 4),
  (27, .score 7), (25, .score 8), (78, .union 131 13), (38, .union 133 11), (35, .union 137 22),
  (44, .union 137 23), (78, .union 138 19), (78, .union 140 21), (38, .union 145 11), (22, .union 146 13),
  (56, .union 146 14), (78, .union 148 11), (70, .union 152 7), (22, .union 224 11), (22, .union 224 13),
  (22, .union 224 21), (22, .union 224 22), (22, .union 224 25), (68, .union 225 28), (72, .union 226 25),
  (71, .union 226 29), (51, .union 227 29), (140, .union 228 26), (33, .union 228 29), (70, .union 229 14),
  (22, .union 230 7), (22, .union 230 14), (50, .union 230 21), (12, .union 233 7), (94, .union 234 7),
  (11, .union 236 19), (22, .union 236 28), (19, .union 240 14), (21, .union 241 11), (31, .union 241 14),
  (24, .union 241 26), (22, .union 242 19), (22, .union 242 26), (49, .union 242 27), (76, .union 244 13),
  (18, .union 244 30), (11, .union 248 19), (54, .union 248 23), (72, .union 1792 31), (40, .union 1792 133),
  (78, .union 1792 134), (9, .union 1792 152), (24, .union 1792 229), (50, .union 1793 28), (136, .union 1793 30),
  (18, .union 1794 28), (101, .union 1794 224), (23, .union 1794 226), (44, .union 1794 227), (69, .union 1795 15),
  (39, .union 1795 28), (40, .union 1796 145), (82, .union 1796 233), (22, .union 1796 240), (18, .union 1796 241),
  (74, .union 1797 232), (39, .union 1798 27), (2, .union 1798 1795), (76, .union 1800 19), (110, .union 1800 22),
  (12, .union 1801 26), (99, .union 1801 232), (104, .union 1802 225), (7, .union 1802 240), (85, .union 1804 15),
  (61, .union 1808 236), (124, .union 1808 240), (1, .union 1808 242), (42, .union 1809 27), (69, .union 1809 1798),
  (48, .union 1810 21), (37, .union 1810 1797), (26, .union 1810 1804), (104, .union 1812 25), (7, .union 1812 226),
  (57, .union 1816 23), (24, .union 1816 27), (30, .union 1816 248), (31, .union 1920 22), (24, .union 2016 1796),
  (1100, .known 2047), (799, .known 2046), (799, .known 2045), (799, .known 2043), (799, .known 2039),
  (799, .known 2031)]

def elevenFiveShapeProof5 : ShapeUnsat 11 elevenFiveShape5 [] :=
  .leaf elevenFiveShapeRows5 (lpPass_from_binaryGeneric elevenFiveShape5 _
    [] elevenFiveShapeRows5 elevenFiveShapeMask5 elevenFiveShapeMaskOK5
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof5
end UnionClosedBoundary.FiniteMask
