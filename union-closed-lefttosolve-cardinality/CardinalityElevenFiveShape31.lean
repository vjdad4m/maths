import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

def elevenFiveShape31 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (1,2), (3,0)]
def elevenFiveShapeMask31 : ℕ := 32316514879175786352523496892932805130819629389122835092656776488075521626471961273647657347276354465507015641469982672930098261751603220536639744638451392040404537149469913417825972995829788771680739830130211276332203361198542080541073250392869393773064525764150561110444178694714297872710053558493408874339862345519707067839395186419738058363251534303807922332350692667192413712258361569829912839346241769610963102251887604657605903368379114289596211953949313436478821087866036984723575306224802603995490189936844483830330120088435320261098923937027076207846757697959949375253699343575622033041659916649096957919361
private theorem elevenFiveShapeMaskOK31 : binaryLPSlots 11 elevenFiveShape31 elevenFiveShapeMask31 := by
  decide +kernel

private def elevenFiveShapeRows31 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (24, .score 4), (16, .score 6),
  (16, .score 7), (22, .score 8), (41, .union 67 21), (106, .union 67 28), (41, .union 69 19),
  (11, .union 131 22), (34, .union 131 28), (70, .union 131 82), (70, .union 131 84), (71, .union 133 26),
  (9, .union 133 83), (8, .union 133 85), (16, .union 133 88), (76, .union 133 89), (1, .union 133 90),
  (62, .union 134 81), (33, .union 135 92), (50, .union 145 69), (70, .union 146 7), (70, .union 148 69),
  (9, .union 149 71), (9, .union 150 71), (24, .union 152 69), (85, .union 152 70), (28, .union 153 67),
  (64, .union 193 19), (63, .union 193 25), (19, .union 194 30), (75, .union 197 90), (8, .union 199 19),
  (11, .union 208 7), (2, .union 225 25), (9, .union 225 86), (10, .union 227 29), (43, .union 227 92),
  (32, .union 228 23), (82, .union 228 27), (76, .union 229 154), (53, .union 230 23), (88, .union 1792 21),
  (8, .union 1792 81), (106, .union 1792 88), (20, .union 1792 145), (24, .union 1792 227), (132, .union 1793 30),
  (12, .union 1793 135), (47, .union 1793 153), (42, .union 1793 196), (9, .union 1794 147), (76, .union 1794 156),
  (82, .union 1794 195), (31, .union 1794 226), (36, .union 1794 230), (108, .union 1795 194), (85, .union 1795 196),
  (92, .union 1796 22), (56, .union 1796 25), (84, .union 1796 224), (59, .union 1797 25), (110, .union 1797 26),
  (12, .union 1797 152), (7, .union 1797 197), (40, .union 1798 28), (94, .union 1798 224), (58, .union 1798 225),
  (4, .union 1799 67), (118, .union 1799 226), (63, .union 1808 7), (22, .union 1808 71), (6, .union 1809 19),
  (5, .union 1809 1797), (11, .union 1810 134), (11, .union 1812 19), (92, .union 1816 71), (4, .union 1817 27),
  (4, .union 1818 133), (4, .union 1820 22), (65, .union 1856 27), (92, .union 1856 31), (100, .union 1857 135),
  (21, .union 1858 22), (79, .union 1858 225), (13, .union 1859 227), (100, .union 1860 7), (13, .union 1861 134),
  (13, .union 1862 135), (141, .union 1920 29), (17, .union 1920 198), (8, .union 1921 67), (92, .union 1921 134),
  (100, .union 1922 70), (13, .union 1923 71), (52, .union 1924 198), (35, .union 1924 228), (13, .union 1924 229),
  (13, .union 1925 71), (13, .union 1926 198), (8, .union 1984 134), (1100, .known 2047), (844, .known 2046),
  (845, .known 2045), (844, .known 2043), (1000, .known 2039), (1000, .known 2015)]

def elevenFiveShapeProof31 : ShapeUnsat 11 elevenFiveShape31 [] :=
  .leaf elevenFiveShapeRows31 (lpPass_from_binaryGeneric elevenFiveShape31 _
    [] elevenFiveShapeRows31 elevenFiveShapeMask31 elevenFiveShapeMaskOK31
    (by decide +kernel) (by decide +kernel))

#print axioms elevenFiveShapeProof31
end UnionClosedBoundary.FiniteMask
