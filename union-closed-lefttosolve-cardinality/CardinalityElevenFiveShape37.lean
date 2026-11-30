import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape37 : OmissionShape := [(1,0), (1,0), (1,1), (1,1), (1,1), (2,1)]
def elevenFiveShapeMask37 : ℕ := 32198655847027614518548906199609893261190045874176309313900910107764830792895945304279641146079169789251923833383368247332248993918801702013927969591998459385493147825705827390302836128371678133418625726067517351455573357843592997356657066602793131812263336534107749952652532166294773913817771092303687687350851997355059196500609740440191854873197389934043127832070764611551399986543585492099556884081013493130559462017563626940247967130324061421572553630793782087102872500192979807568731018145458766616760102470039789731053325642490142813842416559409746723524013104005460399601884755726813228285897961573092138477569
private theorem elevenFiveShapeMaskOK37 : binaryLPSlots 11 elevenFiveShape37 elevenFiveShapeMask37 := by
  decide +kernel

private def elevenFiveShapeRows37 : ShapeLPCombo 11 := [
  (8, .score 0), (2, .score 1), (22, .score 3), (22, .score 5), (22, .score 7),
  (23, .score 10), (6, .union 49 15), (3, .union 62 61), (30, .union 131 41), (77, .union 131 42),
  (30, .union 137 35), (77, .union 138 35), (67, .union 140 35), (22, .union 140 49), (85, .union 142 51),
  (30, .union 161 11), (81, .union 176 11), (24, .union 177 15), (36, .union 178 13), (89, .union 193 44),
  (9, .union 193 50), (9, .union 194 13), (24, .union 195 60), (89, .union 200 49), (16, .union 204 61),
  (9, .union 204 163), (89, .union 224 14), (9, .union 240 15), (2, .union 241 141), (75, .union 242 204),
  (11, .union 1027 14), (8, .union 1027 176), (49, .union 1027 178), (11, .union 1027 193), (2, .union 1027 241),
  (23, .union 1033 49), (70, .union 1034 50), (82, .union 1036 50), (76, .union 1038 51), (12, .union 1057 11),
  (11, .union 1057 50), (13, .union 1058 11), (56, .union 1058 194), (82, .union 1072 13), (67, .union 1074 131),
  (9, .union 1074 141), (23, .union 1153 11), (46, .union 1154 49), (15, .union 1154 1037), (72, .union 1216 14),
  (9, .union 1216 162), (60, .union 1218 14), (15, .union 1218 1073), (60, .union 1792 46), (21, .union 1792 51),
  (89, .union 1792 56), (67, .union 1792 162), (24, .union 1793 57), (89, .union 1793 62), (85, .union 1793 226),
  (17, .union 1793 242), (15, .union 1794 11), (9, .union 1794 43), (24, .union 1794 45), (85, .union 1794 58),
  (76, .union 1794 60), (3, .union 1794 139), (14, .union 1794 141), (24, .union 1794 201), (24, .union 1794 225),
  (9, .union 1795 46), (12, .union 1795 50), (29, .union 1795 194), (92, .union 1795 206), (91, .union 1795 240),
  (72, .union 1800 193), (19, .union 1800 194), (8, .union 1801 1027), (9, .union 1802 1154), (32, .union 1804 194),
  (19, .union 1804 205), (33, .union 1804 1027), (15, .union 1804 1217), (87, .union 1806 195), (91, .union 1824 195),
  (8, .union 1825 195), (59, .union 1826 13), (22, .union 1826 1027), (85, .union 1840 202), (15, .union 1840 241),
  (87, .union 1842 194), (75, .union 1920 15), (16, .union 1920 46), (8, .union 1921 15), (48, .union 1922 50),
  (6, .union 1922 139), (5, .union 1922 193), (22, .union 1922 1027), (28, .union 1984 51), (72, .union 1984 1802),
  (87, .union 1986 15), (1100, .known 2047), (824, .known 2046), (964, .known 2045), (1000, .known 2043),
  (1000, .known 2031), (1000, .known 1983)]

def elevenFiveShapeProof37 : ShapeUnsat 11 elevenFiveShape37 [] :=
  .leaf elevenFiveShapeRows37 (lpPass_from_binaryGeneric elevenFiveShape37 _
    [] elevenFiveShapeRows37 elevenFiveShapeMask37 elevenFiveShapeMaskOK37
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof37
end UnionClosedBoundary.FiniteMask
