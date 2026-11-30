import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape21 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,2), (4,0)]
def elevenFiveShapeMask21 : ℕ := 32317006063786732787483167986165934247577883959405734009266572547987483628593845926620879228959208146772903626835295226830490845257809052328775247748455546039477182251843127288926288989488304076901680329874029656213497152770550776560018362152413259549124065548476409444070697517231706959577287535316049162491611898977500964595711087592554894683081122596068651084888186273444196753143751504376747170307265022705877040197826681564820862194700242957403085946427333004589388683141810410463804483376301960213481088279804943900681344760935148814562937766845056439482855734010557878444811726407400802949390555534435031246977
private theorem elevenFiveShapeMaskOK21 : binaryLPSlots 11 elevenFiveShape21 elevenFiveShapeMask21 := by
  decide +kernel

private def elevenFiveShapeRows21 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (19, .score 5),
  (19, .score 6), (27, .score 7), (18, .union 67 38), (3, .union 67 41), (110, .union 69 41),
  (31, .union 70 41), (110, .union 70 42), (3, .union 73 38), (34, .union 73 42), (110, .union 76 35),
  (10, .union 97 14), (73, .union 98 7), (73, .union 100 11), (73, .union 104 11), (83, .union 112 7),
  (53, .union 112 13), (21, .union 113 7), (52, .union 113 11), (80, .union 114 13), (80, .union 116 14),
  (80, .union 120 13), (33, .union 1920 35), (89, .union 1920 43), (49, .union 1920 44), (89, .union 1920 71),
  (36, .union 1921 44), (84, .union 1921 45), (89, .union 1921 46), (60, .union 1922 37), (58, .union 1922 44),
  (3, .union 1922 70), (89, .union 1922 78), (123, .union 1923 67), (24, .union 1924 37), (89, .union 1924 39),
  (89, .union 1924 75), (123, .union 1925 14), (59, .union 1926 37), (63, .union 1926 97), (36, .union 1928 7),
  (6, .union 1928 45), (34, .union 1928 69), (5, .union 1928 73), (33, .union 1928 76), (89, .union 1928 77),
  (7, .union 1928 113), (123, .union 1929 74), (102, .union 1930 73), (20, .union 1930 74), (123, .union 1932 38),
  (14, .union 1952 11), (79, .union 1952 15), (7, .union 1952 1924), (100, .union 1984 15), (1100, .known 2047),
  (813, .known 2046), (813, .known 2045), (813, .known 2043), (813, .known 2039), (1000, .known 2031)]

def elevenFiveShapeProof21 : ShapeUnsat 11 elevenFiveShape21 [] :=
  .leaf elevenFiveShapeRows21 (lpPass_from_binaryGeneric elevenFiveShape21 _
    [] elevenFiveShapeRows21 elevenFiveShapeMask21 elevenFiveShapeMaskOK21
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof21
end UnionClosedBoundary.FiniteMask
