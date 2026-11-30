import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape2 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (2,0), (3,1)]
def elevenFiveShapeMask2 : ℕ := 32317006063786617976165522239065554255726232243854446138403806333866456314585269591569750356766496351578358529484162017220013280021151143640710320105374423471949624246542646562227732139773483260479350392473073325394941781477982388685702526352163864038773572940457970510431035645934603347155973601673494713395326829921309323542906140370271471207409090558792886134124953430747277098247357097840373627811893850813966913692573442192567031256783099811027008541148226133604179168386988535995074530325411321060807294166423509266038666943134985800167013035911103620668598079376660336897694372072599058501341037385401187756161
private theorem elevenFiveShapeMaskOK2 : binaryLPSlots 11 elevenFiveShape2 elevenFiveShapeMask2 := by
  decide +kernel

private def elevenFiveShapeRows2 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (26, .score 5), (28, .score 10), (121, .union 97 14), (6, .union 97 22), (121, .union 98 25),
  (31, .union 98 28), (104, .union 100 19), (11, .union 100 23), (89, .union 104 22), (100, .union 106 21),
  (100, .union 108 19), (121, .union 112 13), (1, .union 114 7), (7, .union 115 13), (1, .union 115 28),
  (8, .union 116 107), (8, .union 117 26), (8, .union 118 29), (38, .union 120 7), (8, .union 120 103),
  (8, .union 122 23), (70, .union 1027 21), (6, .union 1027 124), (77, .union 1029 26), (77, .union 1030 25),
  (77, .union 1033 7), (68, .union 1034 22), (8, .union 1034 110), (37, .union 1036 7), (37, .union 1036 29),
  (2, .union 1036 98), (77, .union 1041 13), (37, .union 1042 11), (39, .union 1042 28), (48, .union 1044 15),
  (28, .union 1044 97), (77, .union 1048 11), (27, .union 1120 22), (33, .union 1920 11), (37, .union 1920 15),
  (145, .union 1920 23), (33, .union 1920 26), (4, .union 1920 120), (25, .union 1921 27), (78, .union 1921 29),
  (91, .union 1921 30), (33, .union 1922 7), (33, .union 1922 14), (80, .union 1922 27), (48, .union 1922 30),
  (99, .union 1923 114), (24, .union 1924 30), (69, .union 1924 31), (100, .union 1924 99), (1, .union 1924 105),
  (99, .union 1925 28), (8, .union 1926 11), (92, .union 1926 116), (21, .union 1928 102), (65, .union 1928 104),
  (8, .union 1928 109), (100, .union 1928 113), (78, .union 1929 15), (4, .union 1929 26), (17, .union 1929 31),
  (59, .union 1930 27), (40, .union 1930 29), (18, .union 1932 7), (81, .union 1932 26), (50, .union 1936 14),
  (33, .union 1936 21), (100, .union 1936 101), (1, .union 1936 115), (8, .union 1936 121), (2, .union 1936 124),
  (26, .union 1937 28), (40, .union 1937 100), (34, .union 1937 112), (14, .union 1938 22), (7, .union 1938 25),
  (79, .union 1938 102), (49, .union 1940 11), (50, .union 1940 120), (99, .union 1944 105), (7, .union 2016 28),
  (1100, .known 2047), (804, .known 2046), (804, .known 2045), (804, .known 2043), (804, .known 2039),
  (804, .known 2031)]

def elevenFiveShapeProof2 : ShapeUnsat 11 elevenFiveShape2 [] :=
  .leaf elevenFiveShapeRows2 (lpPass_from_binaryGeneric elevenFiveShape2 _
    [] elevenFiveShapeRows2 elevenFiveShapeMask2 elevenFiveShapeMaskOK2
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof2
end UnionClosedBoundary.FiniteMask
