import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape38 : OmissionShape := [(1,0), (1,0), (1,1), (1,1), (1,1), (3,0)]
def elevenFiveShapeMask38 : ℕ := 32198655847027614518548906199609893261190045874176309313900910107764830792895945304279641146079169789251923833383368247332248993918801702013927969591998459385493147825705827390302836128371678133418625726067517351455573357843592997335917433353616785667107613884566762413071950346588349712238840675999792208150878953610545224788746840888524719933395306558815084996890579483398684932456473229484313147317591756357376896343963281276598107231999061178676707137995526924040432950952289710826635871582604565337052005230143733541009278241106391240467178982754695477152889956963453418854473429031491709569274684678343476963329
private theorem elevenFiveShapeMaskOK38 : binaryLPSlots 11 elevenFiveShape38 elevenFiveShapeMask38 := by
  decide +kernel

private def elevenFiveShapeRows38 : ShapeLPCombo 11 := [
  (8, .score 0), (1, .score 1), (23, .score 3), (23, .score 5), (23, .score 7),
  (21, .score 8), (3, .union 35 11), (15, .union 35 13), (15, .union 49 11), (27, .union 49 14),
  (3, .union 131 11), (15, .union 131 13), (3, .union 131 35), (68, .union 131 46), (15, .union 131 49),
  (35, .union 131 56), (20, .union 131 62), (18, .union 137 50), (64, .union 138 50), (73, .union 140 50),
  (9, .union 141 50), (20, .union 142 35), (18, .union 161 13), (59, .union 162 13), (73, .union 176 13),
  (27, .union 193 14), (27, .union 193 51), (6, .union 193 58), (15, .union 195 11), (15, .union 195 35),
  (68, .union 226 11), (18, .union 1792 41), (64, .union 1792 42), (22, .union 1792 62), (4, .union 1792 162),
  (73, .union 1792 200), (73, .union 1792 224), (38, .union 1793 56), (48, .union 1793 142), (68, .union 1793 202),
  (9, .union 1793 225), (80, .union 1793 240), (73, .union 1794 44), (9, .union 1794 45), (9, .union 1794 57),
  (61, .union 1794 58), (68, .union 1794 178), (9, .union 1794 201), (71, .union 1794 242), (80, .union 1795 60),
  (30, .union 1795 62), (9, .union 1795 177), (80, .union 1795 204), (71, .union 1795 206), (93, .union 1800 193),
  (11, .union 1800 195), (29, .union 1801 193), (100, .union 1802 195), (7, .union 1803 194), (115, .union 1804 51),
  (25, .union 1805 194), (109, .union 1806 194), (38, .union 1824 11), (65, .union 1824 194), (29, .union 1825 11),
  (100, .union 1826 15), (7, .union 1827 195), (82, .union 1840 15), (12, .union 1840 131), (21, .union 1840 194),
  (25, .union 1841 15), (51, .union 1842 14), (59, .union 1842 195), (103, .union 1920 14), (19, .union 1921 14),
  (10, .union 1921 49), (42, .union 1922 50), (58, .union 1922 51), (7, .union 1923 51), (26, .union 1984 35),
  (89, .union 1984 49), (25, .union 1985 49), (89, .union 1986 35), (20, .union 1986 50), (1100, .known 2047),
  (835, .known 2046), (971, .known 2045), (1000, .known 2043), (1000, .known 2031), (1000, .known 1983)]

def elevenFiveShapeProof38 : ShapeUnsat 11 elevenFiveShape38 [] :=
  .leaf elevenFiveShapeRows38 (lpPass_from_binaryGeneric elevenFiveShape38 _
    [] elevenFiveShapeRows38 elevenFiveShapeMask38 elevenFiveShapeMaskOK38
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof38
end UnionClosedBoundary.FiniteMask
