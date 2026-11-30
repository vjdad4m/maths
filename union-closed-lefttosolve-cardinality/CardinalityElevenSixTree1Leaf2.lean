import CardinalityElevenSixTree1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree1Combo2 : ShapeLPCombo 11 := [
  (157, .score 0), (157, .score 1), (157, .score 2), (76, .score 3), (76, .score 4),
  (76, .score 5), (152, .score 6), (148, .score 8), (790, .union 26 7), (74, .union 28 7),
  (63, .union 45 7), (800, .union 46 7), (1380, .union 50 7), (379, .union 57 7), (190, .union 58 7),
  (1531, .union 60 7), (1044, .union 193 26), (322, .union 193 42), (468, .union 193 44), (250, .union 194 44),
  (605, .union 194 49), (273, .union 194 52), (706, .union 194 57), (199, .union 195 41), (743, .union 196 25),
  (1091, .union 196 58), (63, .union 197 56), (550, .union 198 28), (250, .union 198 58), (2040, .union 200 7),
  (362, .union 200 22), (259, .union 201 50), (524, .union 202 35), (30, .union 203 7), (301, .union 204 21),
  (1229, .union 204 49), (30, .union 205 37), (30, .union 206 7), (2040, .union 208 7), (362, .union 208 37),
  (1336, .union 209 42), (195, .union 209 50), (245, .union 210 35), (1053, .union 210 44), (30, .union 211 7),
  (434, .union 212 37), (331, .union 212 41), (737, .union 212 45), (30, .union 214 7), (2130, .union 216 7),
  (132, .union 216 22), (588, .union 217 7), (319, .union 217 38), (16, .union 217 39), (923, .union 218 7),
  (445, .union 224 13), (248, .union 225 52), (1531, .union 226 7), (30, .union 227 29), (539, .union 228 7),
  (30, .union 229 7), (30, .union 230 42), (872, .union 232 7), (101, .union 232 13), (923, .union 233 7),
  (923, .union 234 7), (923, .union 236 7), (1858, .union 240 7), (860, .union 241 7), (63, .union 241 44),
  (772, .union 242 22), (121, .union 242 27), (30, .union 242 62), (923, .union 244 7), (1816, .union 248 7),
  (1114, .union 1792 56), (1851, .union 1792 224), (1056, .union 1793 7), (1288, .union 1794 232), (403, .union 1794 240),
  (312, .union 1795 56), (601, .union 1795 195), (59, .union 1796 41), (1271, .union 1796 201), (923, .union 1796 220),
  (914, .union 1797 56), (774, .union 1798 28), (2436, .union 1800 7), (404, .union 1800 38), (145, .union 1800 197),
  (800, .union 1801 54), (1007, .union 1801 202), (679, .union 1802 27), (382, .union 1802 51), (517, .union 1802 55),
  (29, .union 1802 212), (200, .union 1802 225), (418, .union 1804 51), (106, .union 1804 224), (1083, .union 1804 225),
  (1258, .union 1808 7), (304, .union 1808 14), (800, .union 1808 43), (592, .union 1808 197), (30, .union 1808 213),
  (1178, .union 1809 7), (629, .union 1809 52), (1245, .union 1810 41), (1091, .union 1812 25), (127, .union 1812 29),
  (589, .union 1812 53), (1568, .union 1816 7), (991, .union 1816 228), (140, .union 1816 1798), (516, .union 1817 7),
  (539, .union 1817 1794), (1056, .union 1818 7), (980, .union 1820 7), (75, .union 1820 42), (719, .union 1824 13),
  (814, .union 1824 14), (1218, .union 1824 19), (233, .union 1824 210), (1807, .union 1825 7), (629, .union 1826 7),
  (1178, .union 1826 11), (800, .union 1828 30), (445, .union 1828 57), (562, .union 1828 1810), (2449, .union 1832 7),
  (40, .union 1832 11), (211, .union 1832 53), (30, .union 1833 61), (1056, .union 1834 7), (616, .union 1836 7),
  (439, .union 1836 37), (2157, .union 1840 7), (543, .union 1840 38), (643, .union 1841 29), (200, .union 1841 1804),
  (1056, .union 1842 7), (908, .union 1844 7), (147, .union 1844 14), (3225, .union 1848 7), (2700, .union 1984 7),
  (1056, .union 1985 7), (365, .union 1986 7), (69, .union 1986 15), (497, .union 1986 35), (53, .union 1986 39),
  (71, .union 1986 42), (48, .union 1988 19), (69, .union 1988 23), (231, .union 1988 28), (685, .union 1988 52),
  (23, .union 1988 1794), (2111, .union 1992 7), (2111, .union 2000 7), (48, .union 2008 11), (965, .union 2008 21),
  (206, .union 2008 28), (3962, .union 2016 7), (192, .union 2024 1793), (1026, .union 2024 1833), (1006, .union 2032 1793),
  (212, .union 2032 1841), (11000, .known 2047), (6697, .known 2046), (6697, .known 2045), (6697, .known 2043),
  (8403, .known 2039), (8403, .known 2031), (8403, .known 2015), (59803, .fixed 7 true)]

def sixTree1Node2 : ShapeUnsat 11 sixTree1Shape sixTree1Fix2 :=
  .leaf sixTree1Combo2 (lpPass_from_elevenFast sixTree1Shape (shapeKnown 11 sixTree1Shape) sixTree1Fix2
    sixTree1Combo2 sixTree1Slots sixTree1Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree1Node2

end UnionClosedBoundary.FiniteMask
