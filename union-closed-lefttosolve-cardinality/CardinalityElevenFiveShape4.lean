import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape4 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (2,1), (2,1)]
def elevenFiveShapeMask4 : ℕ := 32317006063786617976165522239065554255726232243854446138403806333867655018961905591737509984733133890576171108779406702525180393201414996179891856441219835105150130826809004609126601902002995436624424174058542103508264898902273990027696411534918378245284344149930875408542562959573132238121361649377169602279852528976414348819789651498419016112217101078834529434464611845213773341959394963958857834813338747052214962584439748033076313816718145640322401690358050263875527795577072298255682381884587673087296310146077398010726895882919180856371020484249582165105581229031766082480171566408165529651183674330455487342721
private theorem elevenFiveShapeMaskOK4 : binaryLPSlots 11 elevenFiveShape4 elevenFiveShapeMask4 := by
  decide +kernel

private def elevenFiveShapeRows4 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (9, .score 4),
  (29, .score 7), (29, .score 10), (81, .union 131 13), (81, .union 133 19), (2, .union 134 13),
  (79, .union 134 25), (55, .union 137 19), (25, .union 137 21), (81, .union 138 21), (15, .union 141 19),
  (1, .union 142 30), (36, .union 146 13), (23, .union 146 25), (11, .union 147 27), (63, .union 148 13),
  (8, .union 148 19), (77, .union 152 14), (11, .union 154 14), (11, .union 156 23), (7, .union 224 19),
  (7, .union 224 21), (7, .union 224 22), (7, .union 224 26), (72, .union 224 31), (139, .union 225 29),
  (26, .union 227 13), (21, .union 227 14), (51, .union 227 15), (1, .union 228 25), (7, .union 228 28),
  (33, .union 229 23), (39, .union 230 21), (59, .union 230 30), (7, .union 232 25), (5, .union 233 22),
  (74, .union 233 26), (80, .union 234 22), (12, .union 236 11), (21, .union 236 15), (67, .union 240 7),
  (92, .union 241 14), (66, .union 242 11), (89, .union 244 27), (47, .union 248 7), (12, .union 1027 21),
  (26, .union 1027 25), (43, .union 1027 30), (81, .union 1029 26), (81, .union 1030 25), (15, .union 1031 11),
  (81, .union 1033 28), (18, .union 1034 7), (17, .union 1034 23), (20, .union 1034 28), (18, .union 1034 146),
  (8, .union 1034 149), (15, .union 1035 14), (4, .union 1036 7), (8, .union 1036 21), (69, .union 1036 22),
  (15, .union 1037 11), (15, .union 1038 7), (77, .union 1041 7), (57, .union 1042 11), (20, .union 1042 233),
  (6, .union 1043 27), (5, .union 1043 135), (77, .union 1044 224), (11, .union 1045 135), (5, .union 1046 148),
  (5, .union 1046 229), (77, .union 1048 145), (11, .union 1049 153), (11, .union 1050 236), (11, .union 1052 236),
  (7, .union 1792 19), (7, .union 1792 21), (7, .union 1792 25), (7, .union 1792 26), (4, .union 1792 29),
  (70, .union 1792 31), (81, .union 1792 140), (14, .union 1792 142), (131, .union 1793 15), (2, .union 1793 22),
  (31, .union 1793 27), (138, .union 1794 23), (15, .union 1794 139), (11, .union 1794 150), (96, .union 1795 30),
  (3, .union 1795 149), (25, .union 1796 225), (139, .union 1796 226), (25, .union 1797 226), (73, .union 1797 228),
  (36, .union 1798 26), (63, .union 1798 27), (7, .union 1800 228), (157, .union 1800 232), (54, .union 1801 22),
  (44, .union 1801 236), (72, .union 1802 240), (27, .union 1802 242), (23, .union 1804 19), (76, .union 1804 228),
  (62, .union 1808 11), (11, .union 1808 14), (19, .union 1808 224), (20, .union 1808 240), (46, .union 1808 248),
  (19, .union 1809 26), (16, .union 1809 28), (57, .union 1809 29), (92, .union 1810 28), (19, .union 1812 13),
  (7, .union 1812 22), (7, .union 1812 28), (60, .union 1812 229), (27, .union 1816 19), (44, .union 1816 21),
  (18, .union 1816 234), (3, .union 1816 244), (1100, .known 2047), (827, .known 2046), (827, .known 2045),
  (827, .known 2043), (827, .known 2039), (816, .known 2031)]

def elevenFiveShapeProof4 : ShapeUnsat 11 elevenFiveShape4 [] :=
  .leaf elevenFiveShapeRows4 (lpPass_from_binaryGeneric elevenFiveShape4 _
    [] elevenFiveShapeRows4 elevenFiveShapeMask4 elevenFiveShapeMaskOK4
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof4
end UnionClosedBoundary.FiniteMask
