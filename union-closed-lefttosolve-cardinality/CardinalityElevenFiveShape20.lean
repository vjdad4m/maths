import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape20 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,2), (3,1)]
def elevenFiveShapeMask20 : ℕ := 32317006063786732787483167986165934247577883959405734009266572547987483628593845926620879228959208146772903626835295226830490845257809052328775247748455546039477182251843127288926288989488304076901680329874029656213497152770550776560018362152413259549124065548476409444131869844710311453986487422336717470735554653589993269571751447281857483852508725783744143763046093323685984838991777943362153716194112239201617564236461792292939743157372196503318096265652551481740045300165120646123404318874140480428152564158403338955309969978379965296816463532683708620541247582704078102145298671887270462033351080306150893217921
private theorem elevenFiveShapeMaskOK20 : binaryLPSlots 11 elevenFiveShape20 elevenFiveShapeMask20 := by
  decide +kernel

private def elevenFiveShapeRows20 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (19, .score 5),
  (18, .score 6), (29, .score 10), (83, .union 67 37), (30, .union 69 41), (37, .union 70 42),
  (56, .union 70 44), (63, .union 73 37), (18, .union 73 38), (13, .union 75 35), (10, .union 97 7),
  (67, .union 97 11), (75, .union 98 13), (58, .union 100 11), (77, .union 104 7), (9, .union 105 11),
  (4, .union 106 11), (71, .union 112 7), (65, .union 112 43), (85, .union 113 13), (37, .union 114 13),
  (48, .union 114 69), (69, .union 116 14), (16, .union 116 41), (18, .union 120 13), (50, .union 120 14),
  (18, .union 120 15), (24, .union 1027 35), (39, .union 1027 38), (18, .union 1027 74), (82, .union 1029 74),
  (82, .union 1030 11), (15, .union 1031 71), (9, .union 1033 38), (73, .union 1033 73), (54, .union 1034 74),
  (28, .union 1034 76), (15, .union 1035 47), (4, .union 1036 11), (33, .union 1036 44), (46, .union 1036 76),
  (15, .union 1037 71), (15, .union 1038 100), (5, .union 1057 14), (5, .union 1058 14), (5, .union 1060 14),
  (5, .union 1064 7), (13, .union 1089 7), (13, .union 1090 76), (13, .union 1092 14), (13, .union 1096 7),
  (108, .union 1920 15), (32, .union 1920 43), (97, .union 1920 45), (5, .union 1920 106), (74, .union 1921 39),
  (57, .union 1921 44), (62, .union 1921 46), (35, .union 1922 46), (49, .union 1922 67), (108, .union 1922 77),
  (18, .union 1923 14), (68, .union 1923 76), (9, .union 1923 99), (4, .union 1923 100), (9, .union 1923 101),
  (8, .union 1924 13), (8, .union 1924 14), (78, .union 1924 71), (96, .union 1924 75), (2, .union 1924 98),
  (109, .union 1925 42), (100, .union 1926 41), (9, .union 1926 102), (23, .union 1928 39), (23, .union 1928 67),
  (108, .union 1928 78), (29, .union 1928 79), (9, .union 1928 108), (79, .union 1929 38), (30, .union 1929 70),
  (77, .union 1930 69), (32, .union 1930 70), (109, .union 1932 35), (71, .union 1952 15), (34, .union 1984 7),
  (51, .union 1984 14), (1100, .known 2047), (823, .known 2046), (823, .known 2045), (823, .known 2043),
  (823, .known 2039), (1000, .known 2031)]

def elevenFiveShapeProof20 : ShapeUnsat 11 elevenFiveShape20 [] :=
  .leaf elevenFiveShapeRows20 (lpPass_from_binaryGeneric elevenFiveShape20 _
    [] elevenFiveShapeRows20 elevenFiveShapeMask20 elevenFiveShapeMaskOK20
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof20
end UnionClosedBoundary.FiniteMask
