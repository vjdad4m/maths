import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape39 : OmissionShape := [(1,0), (1,0), (1,1), (1,1), (1,2), (2,0)]
def elevenFiveShapeMask39 : ℕ := 32198655847027614518548906199609893261190045874176309313900910107764830792895945304279641146079184863620497023471346479842379260384196948794024354967602904241427750966741495770692529691109658280794203439295668009578834112278449323707675197175154730086240718070708287468882523376743239605667636893363398669969615265003612808006490877476734817020414389090794754082587296328693365364793703933661167433459521170336915050146379273527661847150892731456655899422427103901041370423090987539481563209898806072592781439590815792933422199272222677416348784244080092107064164849781094025235252054498907928064527379488177647577089
private theorem elevenFiveShapeMaskOK39 : binaryLPSlots 11 elevenFiveShape39 elevenFiveShapeMask39 := by
  decide +kernel

private def elevenFiveShapeRows39 : ShapeLPCombo 11 := [
  (1019, .score 0), (1019, .score 1), (2218, .score 3), (2218, .score 5), (1199, .score 7),
  (1199, .score 8), (1129, .score 9), (6046, .union 35 11), (1758, .union 50 13), (4164, .union 56 35),
  (1818, .union 131 42), (709, .union 140 44), (7003, .union 140 49), (8951, .union 161 14), (1978, .union 176 140),
  (440, .union 178 15), (11768, .union 259 176), (326, .union 265 131), (1978, .union 265 141), (709, .union 266 138),
  (7742, .union 266 162), (909, .union 448 163), (3247, .union 448 177), (1978, .union 448 265), (3247, .union 448 269),
  (3247, .union 448 270), (1978, .union 448 289), (1978, .union 448 290), (2267, .union 448 306), (321, .union 449 138),
  (6, .union 450 46), (1313, .union 451 15), (509, .union 456 386), (360, .union 480 50), (8102, .union 480 141),
  (620, .union 496 386), (1818, .union 1537 41), (4787, .union 1537 56), (6711, .union 1537 138), (2338, .union 1537 176),
  (2338, .union 1537 268), (1209, .union 1537 289), (5764, .union 1537 290), (1209, .union 1538 138), (1209, .union 1538 162),
  (6833, .union 1538 269), (5764, .union 1538 289), (1209, .union 1538 290), (559, .union 1538 296), (488, .union 1538 305),
  (7692, .union 1538 392), (3235, .union 1539 268), (11409, .union 1539 304), (6855, .union 1539 306), (7964, .union 1544 131),
  (5574, .union 1544 259), (3035, .union 1544 386), (3507, .union 1545 386), (5993, .union 1545 450), (769, .union 1547 385),
  (909, .union 1548 58), (9785, .union 1548 450), (7864, .union 1549 385), (4366, .union 1550 448), (15584, .union 1568 13),
  (989, .union 1568 14), (3097, .union 1569 386), (7612, .union 1569 1550), (4288, .union 1570 142), (6421, .union 1570 496),
  (769, .union 1571 387), (9984, .union 1584 449), (9896, .union 1584 451), (9640, .union 1585 178), (3033, .union 1586 387),
  (8945, .union 1586 449), (2338, .union 1664 14), (2338, .union 1664 50), (2278, .union 1664 51), (909, .union 1664 139),
  (3460, .union 1664 265), (4675, .union 1664 268), (4675, .union 1664 304), (1209, .union 1664 1545), (8462, .union 1665 432),
  (3467, .union 1665 450), (7952, .union 1665 456), (6833, .union 1666 177), (909, .union 1666 267), (909, .union 1666 291),
  (3566, .union 1666 305), (958, .union 1667 306), (503, .union 1667 1548), (7071, .union 1672 385), (2020, .union 1672 386),
  (909, .union 1676 45), (559, .union 1696 168), (8462, .union 1696 396), (9946, .union 1712 15), (2338, .union 1792 14),
  (8242, .union 1792 44), (2338, .union 1792 50), (7391, .union 1792 137), (1209, .union 1792 265), (2190, .union 1792 496),
  (5846, .union 1793 60), (4803, .union 1793 142), (9231, .union 1793 460), (4234, .union 1794 60), (1560, .union 1794 137),
  (6394, .union 1794 140), (7692, .union 1794 416), (903, .union 1795 46), (909, .union 1795 57), (8683, .union 1795 1548),
  (1429, .union 1795 1667), (54, .union 1795 1712), (2, .union 1800 1538), (9089, .union 1800 1667), (7235, .union 1804 131),
  (380, .union 1804 385), (2386, .union 1804 386), (989, .union 1824 142), (6278, .union 1824 387), (1825, .union 1824 1664),
  (2338, .union 1840 1585), (7662, .union 1840 1666), (1289, .union 1920 50), (6833, .union 1920 270), (6026, .union 1920 305),
  (4114, .union 1920 1549), (909, .union 1921 386), (9091, .union 1921 1676), (4164, .union 1922 11), (5836, .union 1922 268),
  (1079, .union 1984 14), (9421, .union 1984 51), (10709, .union 1984 1546), (1648, .union 1985 14), (9261, .union 1985 50),
  (10340, .union 1986 49), (500, .union 1986 266), (70, .union 1986 1696), (110000, .known 2047), (78601, .known 2046),
  (78601, .known 2045), (100000, .known 2043), (100000, .known 2031), (100000, .known 1983)]

def elevenFiveShapeProof39 : ShapeUnsat 11 elevenFiveShape39 [] :=
  .leaf elevenFiveShapeRows39 (lpPass_from_binaryGeneric elevenFiveShape39 _
    [] elevenFiveShapeRows39 elevenFiveShapeMask39 elevenFiveShapeMaskOK39
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof39
end UnionClosedBoundary.FiniteMask
