import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape15 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,1), (3,2)]
def elevenFiveShapeMask15 : ℕ := 32317006063786732787483141254572948039305654142073537373801777320341311890085781722316345739911753903510925324752044961768089616641640905643278504591722617216018250291404386720632609026131355932075435117083778315533747571311789679735847640669915669797363541576364517638326325060722145935612358899706186509684076791709771396615859762363816016315854716075829056490921304147063452247697531420466680951118320812788961758309302102872699257954275206202449267550784788572906016979359703348531448587353290452748686181146792258502124037983877673999740914469951679414543368322940305225330207811158537921605289835818625389357185
private theorem elevenFiveShapeMaskOK15 : binaryLPSlots 11 elevenFiveShape15 elevenFiveShapeMask15 := by
  decide +kernel

private def elevenFiveShapeRows15 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (28, .score 5),
  (19, .score 9), (19, .score 10), (33, .union 35 13), (40, .union 37 14), (96, .union 49 14),
  (148, .union 515 56), (39, .union 517 42), (108, .union 517 50), (74, .union 518 38), (25, .union 519 46),
  (67, .union 519 58), (39, .union 521 50), (44, .union 521 52), (2, .union 521 57), (25, .union 522 45),
  (11, .union 523 53), (19, .union 523 55), (49, .union 525 51), (51, .union 525 54), (25, .union 526 39),
  (52, .union 526 49), (6, .union 526 53), (14, .union 526 59), (19, .union 527 61), (12, .union 545 7),
  (12, .union 546 14), (12, .union 548 14), (12, .union 552 11), (71, .union 560 15), (2, .union 562 14),
  (2, .union 564 14), (2, .union 568 14), (46, .union 1027 37), (74, .union 1027 44), (27, .union 1027 521),
  (41, .union 1029 518), (1, .union 1029 521), (101, .union 1029 522), (4, .union 1029 526), (25, .union 1030 43),
  (100, .union 1030 60), (22, .union 1030 522), (98, .union 1031 57), (75, .union 1033 41), (51, .union 1033 51),
  (19, .union 1033 58), (55, .union 1034 35), (13, .union 1034 58), (8, .union 1034 519), (69, .union 1034 524),
  (50, .union 1035 42), (49, .union 1035 54), (103, .union 1036 52), (19, .union 1036 62), (24, .union 1036 521),
  (15, .union 1037 44), (5, .union 1037 59), (79, .union 1037 524), (15, .union 1038 38), (83, .union 1038 53),
  (3, .union 1039 37), (13, .union 1039 41), (11, .union 1057 7), (11, .union 1058 521), (11, .union 1060 14),
  (11, .union 1064 13), (70, .union 1072 13), (63, .union 1537 7), (7, .union 1537 11), (70, .union 1538 11),
  (70, .union 1540 11), (57, .union 1544 7), (13, .union 1544 14), (35, .union 1984 14), (105, .union 1984 15),
  (33, .union 1984 518), (65, .union 1985 11), (22, .union 1985 15), (87, .union 1986 13), (81, .union 1988 7),
  (6, .union 1988 13), (17, .union 1992 13), (70, .union 1992 523), (1100, .known 2047), (824, .known 2046),
  (824, .known 2045), (824, .known 2043), (824, .known 2039), (1000, .known 2031)]

def elevenFiveShapeProof15 : ShapeUnsat 11 elevenFiveShape15 [] :=
  .leaf elevenFiveShapeRows15 (lpPass_from_binaryGeneric elevenFiveShape15 _
    [] elevenFiveShapeRows15 elevenFiveShapeMask15 elevenFiveShapeMaskOK15
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof15
end UnionClosedBoundary.FiniteMask
