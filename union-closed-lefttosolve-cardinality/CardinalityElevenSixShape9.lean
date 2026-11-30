import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenSixShape9 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,1), (4,0)]
def elevenSixShapeMask9 : ℕ := 32317006071311007298962968279540718385743779248991419833121975088863624181652161385384831625905958344499645223762372062613655910830149816658412358103192051782573971171687917575606962565262388349516962537433396221807073486113898569618739322434046855521934985551128904680435095682090705759857348106986038757767149348151611201604409376336298494003816494226469991140700547448062934705521451453000641264194481247839104463122995492640081895562733523022588545549818467982992600762815561700862324024307811213747534614586698943473390816692867483328809618405467412744878335877814409221046470941545833824859027010862328580728961
private theorem elevenSixShapeMaskOK9 : binaryLPSlots 11 elevenSixShape9 elevenSixShapeMask9 := by
  decide +kernel

private def elevenSixShapeRows9 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (10, .score 3), (10, .score 4),
  (26, .score 6), (25, .score 7), (66, .union 67 13), (5, .union 67 26), (79, .union 69 22),
  (52, .union 70 11), (27, .union 70 25), (79, .union 74 19), (71, .union 76 26), (39, .union 81 7),
  (40, .union 81 15), (74, .union 84 11), (34, .union 88 11), (46, .union 88 14), (125, .union 97 14),
  (11, .union 97 19), (11, .union 97 21), (72, .union 98 21), (76, .union 98 25), (41, .union 99 28),
  (2, .union 99 29), (11, .union 100 22), (93, .union 100 25), (43, .union 100 29), (12, .union 104 21),
  (71, .union 104 22), (11, .union 104 26), (11, .union 104 28), (11, .union 105 13), (24, .union 108 11),
  (77, .union 112 7), (25, .union 112 14), (45, .union 112 30), (71, .union 116 15), (8, .union 116 26),
  (38, .union 1920 15), (150, .union 1920 23), (88, .union 1920 101), (59, .union 1921 30), (65, .union 1921 31),
  (76, .union 1921 105), (141, .union 1922 28), (77, .union 1922 82), (7, .union 1923 19), (2, .union 1923 22),
  (88, .union 1923 114), (40, .union 1924 27), (3, .union 1924 28), (79, .union 1924 73), (9, .union 1924 76),
  (88, .union 1924 106), (13, .union 1925 1923), (35, .union 1926 21), (46, .union 1926 30), (8, .union 1926 67),
  (9, .union 1926 116), (79, .union 1928 7), (98, .union 1928 19), (5, .union 1928 84), (13, .union 1928 1923),
  (13, .union 1928 1925), (32, .union 1929 22), (88, .union 1929 26), (2, .union 1929 82), (53, .union 1930 21),
  (69, .union 1930 1925), (110, .union 1932 27), (13, .union 1932 1926), (49, .union 1936 13), (13, .union 1936 26),
  (58, .union 1936 29), (45, .union 1936 99), (42, .union 1936 104), (13, .union 1936 1926), (35, .union 1937 13),
  (88, .union 1937 113), (29, .union 1938 29), (88, .union 1938 102), (6, .union 1938 1921), (12, .union 1940 11),
  (13, .union 1940 21), (88, .union 1940 120), (10, .union 1940 1928), (18, .union 1944 29), (64, .union 1944 108),
  (13, .union 1944 1921), (28, .union 1944 1925), (35, .union 1984 13), (1100, .known 2047), (796, .known 2046),
  (796, .known 2045), (796, .known 2043), (796, .known 2039), (796, .known 2031), (1000, .known 2015)]

def elevenSixShapeProof9 : ShapeUnsat 11 elevenSixShape9 [] :=
  .leaf elevenSixShapeRows9 (lpPass_from_binaryGeneric elevenSixShape9 _
    [] elevenSixShapeRows9 elevenSixShapeMask9 elevenSixShapeMaskOK9
    (by decide +kernel) (by decide +kernel))

#print axioms elevenSixShapeProof9
end UnionClosedBoundary.FiniteMask
