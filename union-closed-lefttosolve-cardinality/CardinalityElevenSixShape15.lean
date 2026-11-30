import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenSixShape15 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,1), (1,1), (3,0)]
def elevenSixShapeMask15 : ℕ := 32317006063786732789235049663702187837845005840633194438877343501223189922849158059820296845214769770099162698840325263633033736372902512313083229760496501046455217746498681338900319560040400129773943440659081853551435791504401057973954345582805361033676353103990853430441385496035952192228691686984399760489591120681018168413056500767738226829543784598084793556493209685956548235677080528283244691162544999661240445698776838019172324947531334318777517455984943057921583175444648230324275700193981012165766186733401785398729505314815948387227453474765739613986004285688287975619422237634905501419503551865149596952705
private theorem elevenSixShapeMaskOK15 : binaryLPSlots 11 elevenSixShape15 elevenSixShapeMask15 := by
  decide +kernel

private def elevenSixShapeRows15 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (25, .score 5),
  (22, .score 7), (20, .score 8), (44, .union 58 7), (72, .union 131 35), (112, .union 133 41),
  (66, .union 134 42), (28, .union 135 45), (38, .union 135 58), (76, .union 137 44), (28, .union 138 49),
  (38, .union 138 51), (66, .union 140 49), (24, .union 141 35), (11, .union 161 7), (11, .union 162 14),
  (11, .union 164 7), (11, .union 168 14), (67, .union 176 11), (9, .union 193 14), (52, .union 193 50),
  (126, .union 193 52), (75, .union 194 49), (11, .union 194 50), (63, .union 194 56), (90, .union 195 57),
  (105, .union 196 56), (38, .union 196 62), (34, .union 197 58), (29, .union 199 51), (59, .union 199 59),
  (36, .union 200 44), (4, .union 203 35), (1, .union 204 7), (3, .union 204 43), (29, .union 206 45),
  (59, .union 206 55), (67, .union 224 13), (72, .union 240 7), (11, .union 1792 35), (59, .union 1792 61),
  (58, .union 1792 131), (65, .union 1792 138), (65, .union 1792 140), (82, .union 1793 38), (129, .union 1793 60),
  (15, .union 1793 135), (15, .union 1793 194), (3, .union 1793 204), (66, .union 1794 54), (19, .union 1794 133),
  (81, .union 1794 139), (57, .union 1794 141), (22, .union 1794 142), (112, .union 1795 37), (88, .union 1795 204),
  (54, .union 1796 43), (40, .union 1796 57), (82, .union 1796 197), (69, .union 1796 200), (46, .union 1797 54),
  (153, .union 1797 202), (65, .union 1798 134), (51, .union 1798 142), (84, .union 1798 201), (64, .union 1799 195),
  (58, .union 1799 204), (7, .union 1800 197), (153, .union 1800 198), (84, .union 1800 203), (29, .union 1801 197),
  (82, .union 1801 200), (88, .union 1801 205), (129, .union 1802 53), (21, .union 1802 62), (6, .union 1802 142),
  (44, .union 1802 196), (57, .union 1803 46), (42, .union 1803 52), (23, .union 1803 194), (30, .union 1804 38),
  (46, .union 1804 42), (54, .union 1804 137), (69, .union 1804 201), (105, .union 1805 50), (17, .union 1805 54),
  (57, .union 1806 39), (62, .union 1806 51), (3, .union 1806 142), (13, .union 1807 58), (79, .union 1824 13),
  (12, .union 1824 15), (12, .union 1825 14), (12, .union 1826 11), (12, .union 1828 15), (12, .union 1832 14),
  (100, .union 1840 15), (5, .union 1841 13), (5, .union 1842 14), (5, .union 1844 7), (5, .union 1848 7),
  (22, .union 1920 11), (7, .union 1920 14), (86, .union 1920 15), (41, .union 1921 14), (41, .union 1922 14),
  (41, .union 1924 7), (41, .union 1928 14), (130, .union 1984 11), (40, .union 1985 7), (40, .union 1986 13),
  (40, .union 1988 13), (40, .union 1992 14), (1100, .known 2047), (831, .known 2046), (831, .known 2045),
  (831, .known 2043), (831, .known 2039), (1000, .known 2031), (1000, .known 1983)]

def elevenSixShapeProof15 : ShapeUnsat 11 elevenSixShape15 [] :=
  .leaf elevenSixShapeRows15 (lpPass_from_binaryGeneric elevenSixShape15 _
    [] elevenSixShapeRows15 elevenSixShapeMask15 elevenSixShapeMaskOK15
    (by decide +kernel) (by decide +kernel))

#print axioms elevenSixShapeProof15
end UnionClosedBoundary.FiniteMask
