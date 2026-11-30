import CardinalityElevenSixTree11Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree11Combo2 : ShapeLPCombo 11 := [
  (16, .score 0), (15, .score 1), (8, .score 2), (8, .score 3), (8, .score 4),
  (23, .score 6), (9, .score 7), (14, .score 8), (165, .union 67 13), (73, .union 73 21),
  (70, .union 76 19), (5, .union 78 23), (10, .union 78 28), (9, .union 81 11), (58, .union 81 14),
  (7, .union 81 28), (9, .union 82 7), (67, .union 82 30), (130, .union 84 67), (12, .union 85 67),
  (15, .union 86 67), (130, .union 88 67), (12, .union 89 67), (15, .union 90 67), (85, .union 92 67),
  (3, .union 131 21), (3, .union 131 25), (117, .union 131 67), (67, .union 133 67), (69, .union 134 25),
  (110, .union 134 67), (177, .union 137 67), (22, .union 138 21), (8, .union 139 22), (198, .union 140 67),
  (12, .union 141 22), (119, .union 142 67), (169, .union 145 67), (53, .union 146 74), (8, .union 147 67),
  (231, .union 148 67), (3, .union 148 76), (73, .union 149 67), (6, .union 150 70), (233, .union 152 67),
  (84, .union 154 67), (218, .union 156 67), (12, .union 193 77), (68, .union 194 14), (47, .union 195 28),
  (15, .union 196 14), (70, .union 196 22), (37, .union 196 27), (2, .union 197 25), (5, .union 198 74),
  (5, .union 200 13), (12, .union 200 21), (92, .union 200 25), (14, .union 200 154), (2, .union 201 30),
  (5, .union 202 31), (75, .union 204 21), (32, .union 208 14), (84, .union 208 29), (7, .union 208 150),
  (2, .union 209 28), (5, .union 210 22), (12, .union 212 30), (13, .union 212 67), (50, .union 212 154),
  (16, .union 216 7), (4, .union 216 31), (94, .union 224 67), (8, .union 224 145), (5, .union 224 146),
  (53, .union 224 147), (70, .union 225 29), (29, .union 226 11), (44, .union 226 30), (143, .union 228 67),
  (143, .union 232 67), (143, .union 240 67), (175, .union 1792 28), (67, .union 1792 139), (5, .union 1792 153),
  (54, .union 1792 193), (46, .union 1793 26), (23, .union 1793 30), (121, .union 1793 146), (57, .union 1794 76),
  (110, .union 1794 133), (67, .union 1794 149), (36, .union 1795 140), (67, .union 1795 141), (92, .union 1796 11),
  (152, .union 1796 67), (4, .union 1796 147), (57, .union 1796 153), (104, .union 1797 26), (1, .union 1797 152),
  (83, .union 1797 153), (192, .union 1798 67), (14, .union 1799 13), (60, .union 1800 19), (16, .union 1800 67),
  (17, .union 1800 74), (75, .union 1800 135), (135, .union 1800 150), (188, .union 1801 67), (125, .union 1802 67),
  (66, .union 1802 141), (14, .union 1803 67), (277, .union 1804 67), (115, .union 1805 67), (119, .union 1806 67),
  (105, .union 1808 7), (85, .union 1808 15), (36, .union 1808 69), (70, .union 1808 70), (8, .union 1808 224),
  (138, .union 1809 67), (192, .union 1810 67), (14, .union 1811 67), (277, .union 1812 67), (115, .union 1813 67),
  (119, .union 1814 67), (277, .union 1816 67), (115, .union 1817 67), (119, .union 1818 67), (395, .union 1820 67),
  (161, .union 1856 67), (14, .union 1857 67), (17, .union 1858 67), (18, .union 1860 25), (47, .union 1860 27),
  (37, .union 1860 69), (14, .union 1864 14), (40, .union 1864 23), (9, .union 1864 30), (32, .union 1864 138),
  (8, .union 1864 224), (14, .union 1868 67), (9, .union 1872 147), (2, .union 1872 195), (41, .union 1872 1793),
  (50, .union 1872 1809), (14, .union 1876 67), (14, .union 1880 67), (290, .union 1920 67), (5, .union 1920 149),
  (37, .union 1921 26), (55, .union 1921 138), (29, .union 1921 142), (56, .union 1921 216), (39, .union 1922 23),
  (70, .union 1922 67), (71, .union 1922 138), (265, .union 1924 67), (101, .union 1925 67), (105, .union 1926 67),
  (265, .union 1928 67), (101, .union 1929 67), (176, .union 1930 67), (206, .union 1932 67), (265, .union 1936 67),
  (101, .union 1937 67), (105, .union 1938 67), (206, .union 1940 67), (206, .union 1944 67), (91, .union 1984 22),
  (98, .union 2016 67), (1100, .known 2047), (671, .known 2046), (678, .known 2045), (841, .known 2043),
  (841, .known 2039), (841, .known 2031), (1000, .known 2015), (8635, .fixed 67 true)]

def sixTree11Node2 : ShapeUnsat 11 sixTree11Shape sixTree11Fix2 :=
  .leaf sixTree11Combo2 (lpPass_from_elevenFast sixTree11Shape (shapeKnown 11 sixTree11Shape) sixTree11Fix2
    sixTree11Combo2 sixTree11Slots sixTree11Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree11Node2

end UnionClosedBoundary.FiniteMask
