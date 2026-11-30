import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenSixShape8 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,1), (3,1)]
def elevenSixShapeMask8 : ℕ := 32317006071311007298962968279540718385743779248991419833121975088863624181652161385384831625905958344499645223762372062613655910830149816658412358103192051782573971171687917575606962565262388349516962537433396221807073486113898569618739322434046855521934985551128904680496268009583552829322748183669642621724661194392599931967534048077364028373736032981799045332135313896184427637966363879747364668711846194137445016848019343189257969242237157301857720551351675257980738983578587721773373954572308344691415545888530147216028301601317960858111959578503277692398505761770934173237436117418973537944068610102374712273025
private theorem elevenSixShapeMaskOK8 : binaryLPSlots 11 elevenSixShape8 elevenSixShapeMask8 := by
  decide +kernel

private def elevenSixShapeRows8 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (28, .score 6), (28, .score 10), (79, .union 73 7), (8, .union 74 13), (48, .union 74 21),
  (9, .union 75 26), (79, .union 76 19), (9, .union 77 28), (9, .union 78 15), (8, .union 81 13),
  (18, .union 81 30), (79, .union 82 14), (79, .union 84 11), (9, .union 85 11), (8, .union 86 14),
  (2, .union 86 15), (79, .union 88 13), (9, .union 89 19), (9, .union 90 14), (69, .union 97 22),
  (71, .union 97 28), (71, .union 98 28), (87, .union 99 30), (15, .union 100 25), (52, .union 100 26),
  (26, .union 100 31), (54, .union 102 23), (1, .union 102 29), (58, .union 104 19), (39, .union 105 14),
  (12, .union 105 27), (87, .union 106 29), (60, .union 108 7), (23, .union 108 11), (31, .union 112 13),
  (5, .union 113 13), (64, .union 1027 13), (17, .union 1027 30), (69, .union 1029 98), (27, .union 1030 11),
  (43, .union 1030 21), (82, .union 1033 104), (39, .union 1034 21), (43, .union 1034 22), (13, .union 1035 29),
  (82, .union 1036 25), (13, .union 1037 22), (13, .union 1038 25), (34, .union 1041 11), (48, .union 1041 22),
  (45, .union 1042 11), (37, .union 1042 14), (13, .union 1043 14), (25, .union 1044 15), (10, .union 1044 25),
  (47, .union 1044 100), (13, .union 1045 27), (78, .union 1048 7), (4, .union 1048 14), (4, .union 1049 108),
  (9, .union 1049 1046), (13, .union 1050 25), (8, .union 1052 22), (5, .union 1120 1030), (12, .union 1920 14),
  (162, .union 1920 27), (64, .union 1920 30), (9, .union 1920 71), (17, .union 1921 14), (96, .union 1921 31),
  (83, .union 1921 113), (8, .union 1922 22), (87, .union 1922 116), (87, .union 1922 120), (12, .union 1922 1031),
  (24, .union 1923 15), (66, .union 1923 28), (52, .union 1924 15), (73, .union 1924 25), (63, .union 1924 26),
  (28, .union 1925 19), (81, .union 1925 26), (24, .union 1926 23), (53, .union 1926 81), (28, .union 1926 102),
  (4, .union 1926 1046), (12, .union 1928 13), (75, .union 1928 15), (12, .union 1928 25), (84, .union 1928 29),
  (12, .union 1928 1923), (109, .union 1929 112), (87, .union 1930 21), (9, .union 1930 83), (30, .union 1932 19),
  (28, .union 1932 22), (9, .union 1932 92), (5, .union 1932 102), (37, .union 1932 105), (12, .union 1936 19),
  (7, .union 1936 26), (2, .union 1936 29), (87, .union 1936 101), (87, .union 1936 114), (79, .union 1937 70),
  (23, .union 1937 74), (7, .union 1937 1030), (109, .union 1938 23), (79, .union 1940 67), (12, .union 1940 1029),
  (5, .union 1940 1052), (13, .union 1940 1930), (10, .union 1944 13), (5, .union 1944 26), (79, .union 1944 69),
  (6, .union 1944 1923), (8, .union 1944 1924), (1100, .known 2047), (817, .known 2046), (817, .known 2045),
  (817, .known 2043), (817, .known 2039), (817, .known 2031), (1000, .known 2015)]

def elevenSixShapeProof8 : ShapeUnsat 11 elevenSixShape8 [] :=
  .leaf elevenSixShapeRows8 (lpPass_from_binaryGeneric elevenSixShape8 _
    [] elevenSixShapeRows8 elevenSixShapeMask8 elevenSixShapeMaskOK8
    (by decide +kernel) (by decide +kernel))

#print axioms elevenSixShapeProof8
end UnionClosedBoundary.FiniteMask
