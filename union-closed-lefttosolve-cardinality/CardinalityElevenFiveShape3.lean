import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape3 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (2,0), (4,0)]
def elevenFiveShapeMask3 : ℕ := 32317006063786617976165522239065554255726232243854446138403806333866456314585269591569750356766496351578358529484162017220013280021151143640710320105374423471949624246542646562227732139773483260479350392473073325394941781477982388685702526352163864038773572940457970510369863318455999070067906096116435375609072881375444482502784606059705565515215721519099713583365996664711477368303826976290453529811317818478428217190326311252513174550701432385803105729460040882256813576675619044450224886307803412298483442970623047581586548490125170965766392902073119601908344373187345720366467908257327748204359473519469372434561
private theorem elevenFiveShapeMaskOK3 : binaryLPSlots 11 elevenFiveShape3 elevenFiveShapeMask3 := by
  decide +kernel

private def elevenFiveShapeRows3 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (10, .score 3), (10, .score 4),
  (25, .score 5), (26, .score 7), (124, .union 97 14), (123, .union 98 21), (19, .union 98 25),
  (14, .union 98 31), (14, .union 99 13), (84, .union 99 28), (138, .union 100 26), (31, .union 102 25),
  (65, .union 102 27), (118, .union 104 19), (38, .union 104 21), (18, .union 106 31), (99, .union 112 13),
  (15, .union 114 7), (5, .union 114 13), (98, .union 120 7), (30, .union 1920 11), (13, .union 1920 15),
  (70, .union 1920 23), (57, .union 1920 112), (98, .union 1920 116), (38, .union 1921 14), (30, .union 1921 19),
  (141, .union 1921 30), (3, .union 1922 7), (30, .union 1922 22), (77, .union 1922 28), (98, .union 1922 101),
  (7, .union 1923 23), (44, .union 1923 29), (58, .union 1923 105), (99, .union 1924 29), (30, .union 1924 105),
  (80, .union 1924 106), (29, .union 1925 11), (30, .union 1925 21), (27, .union 1925 25), (23, .union 1925 31),
  (30, .union 1926 14), (79, .union 1926 27), (30, .union 1928 13), (131, .union 1928 15), (19, .union 1928 100),
  (29, .union 1928 108), (55, .union 1929 22), (30, .union 1929 25), (24, .union 1929 26), (107, .union 1930 22),
  (3, .union 1930 102), (40, .union 1932 25), (69, .union 1932 108), (76, .union 1936 7), (133, .union 1936 11),
  (11, .union 1937 105), (98, .union 1937 113), (30, .union 1938 26), (79, .union 1938 114), (43, .union 1940 13),
  (30, .union 1940 28), (2, .union 1940 30), (33, .union 1940 97), (43, .union 1944 19), (66, .union 1944 23),
  (44, .union 2016 25), (1100, .known 2047), (792, .known 2046), (792, .known 2045), (792, .known 2043),
  (792, .known 2039), (792, .known 2031)]

def elevenFiveShapeProof3 : ShapeUnsat 11 elevenFiveShape3 [] :=
  .leaf elevenFiveShapeRows3 (lpPass_from_binaryGeneric elevenFiveShape3 _
    [] elevenFiveShapeRows3 elevenFiveShapeMask3 elevenFiveShapeMaskOK3
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof3
end UnionClosedBoundary.FiniteMask
