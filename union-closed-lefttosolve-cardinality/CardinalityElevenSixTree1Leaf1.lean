import CardinalityElevenSixTree1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree1Combo1 : ShapeLPCombo 11 := [
  (923, .score 0), (923, .score 1), (923, .score 2), (923, .score 3), (923, .score 4),
  (923, .score 5), (1996, .score 6), (2465, .score 8), (653, .union 55 31), (1347, .union 59 15),
  (4252, .union 193 60), (3952, .union 194 23), (4406, .union 194 45), (3952, .union 194 54), (332, .union 196 15),
  (16158, .union 196 27), (3075, .union 196 57), (13467, .union 197 43), (11012, .union 198 57), (4406, .union 198 58),
  (1701, .union 199 57), (178, .union 200 23), (705, .union 200 29), (292, .union 200 43), (3952, .union 200 46),
  (3620, .union 200 199), (12262, .union 201 51), (994, .union 201 55), (5932, .union 203 59), (3952, .union 204 30),
  (8220, .union 204 53), (2752, .union 208 39), (8624, .union 208 47), (3334, .union 208 62), (2839, .union 209 15),
  (4988, .union 210 46), (981, .union 211 57), (3246, .union 213 204), (12914, .union 216 39), (3628, .union 217 53),
  (3952, .union 217 211), (3952, .union 220 60), (3256, .union 224 51), (3952, .union 224 213), (9539, .union 225 23),
  (607, .union 226 47), (2500, .union 226 216), (1103, .union 228 39), (2845, .union 229 62), (2848, .union 229 227),
  (696, .union 230 15), (880, .union 232 43), (3952, .union 232 205), (2819, .union 232 209), (1452, .union 234 218),
  (2780, .union 234 227), (696, .union 241 211), (6884, .union 241 230), (6447, .union 248 54), (1133, .union 248 233),
  (611, .union 1792 27), (7279, .union 1792 61), (3052, .union 1792 62), (2041, .union 1792 195), (9760, .union 1792 209),
  (764, .union 1793 43), (7701, .union 1793 60), (2258, .union 1793 199), (4855, .union 1793 208), (3927, .union 1793 225),
  (8578, .union 1794 31), (3348, .union 1794 234), (7579, .union 1794 236), (12574, .union 1795 195), (7584, .union 1796 55),
  (4342, .union 1796 224), (7579, .union 1796 244), (865, .union 1797 60), (8866, .union 1797 200), (2844, .union 1797 212),
  (12574, .union 1798 212), (1952, .union 1799 23), (2179, .union 1800 54), (382, .union 1800 213), (4633, .union 1800 224),
  (12311, .union 1800 226), (10125, .union 1801 210), (2449, .union 1801 232), (7256, .union 1802 194), (5319, .union 1802 232),
  (1647, .union 1803 203), (305, .union 1803 210), (6128, .union 1804 218), (6447, .union 1804 233), (1952, .union 1805 197),
  (1952, .union 1806 200), (14315, .union 1808 228), (5190, .union 1808 240), (12574, .union 1809 202), (4192, .union 1810 54),
  (7579, .union 1810 214), (803, .union 1810 240), (1952, .union 1811 227), (3489, .union 1812 29), (7829, .union 1812 46),
  (1251, .union 1812 51), (4, .union 1812 216), (1952, .union 1813 59), (1952, .union 1814 211), (6054, .union 1816 193),
  (892, .union 1816 202), (5628, .union 1816 206), (1952, .union 1817 224), (1952, .union 1818 202), (1952, .union 1820 201),
  (5465, .union 1824 30), (10412, .union 1824 45), (3628, .union 1824 220), (9258, .union 1825 193), (1430, .union 1825 224),
  (1886, .union 1825 229), (12364, .union 1826 58), (211, .union 1826 201), (1952, .union 1827 15), (7653, .union 1828 15),
  (4921, .union 1828 53), (1952, .union 1829 61), (1149, .union 1830 23), (803, .union 1830 195), (1367, .union 1832 43),
  (3628, .union 1832 205), (7579, .union 1832 242), (1952, .union 1833 45), (1952, .union 1834 206), (1952, .union 1836 30),
  (12574, .union 1840 29), (1952, .union 1841 225), (1952, .union 1842 15), (1952, .union 1844 30), (1952, .union 1848 30),
  (1498, .union 1984 30), (9425, .union 1984 240), (110000, .known 2047), (80615, .known 2046), (80615, .known 2045),
  (80615, .known 2043), (80615, .known 2039), (80615, .known 2031), (80615, .known 2015), (20615, .fixed 7 false),
  (20615, .fixed 11 false), (20615, .fixed 13 false), (20615, .fixed 14 false), (20615, .fixed 19 false), (20615, .fixed 21 false),
  (20615, .fixed 22 false), (20615, .fixed 25 false), (20615, .fixed 26 false), (20615, .fixed 28 false), (20615, .fixed 35 false),
  (20615, .fixed 37 false), (20615, .fixed 38 false), (20615, .fixed 41 false), (20615, .fixed 42 false), (20615, .fixed 44 false),
  (20615, .fixed 49 false), (20615, .fixed 50 false), (20615, .fixed 52 false), (20615, .fixed 56 false)]

def sixTree1Node1 : ShapeUnsat 11 sixTree1Shape sixTree1Fix1 :=
  .leaf sixTree1Combo1 (lpPass_from_elevenFast sixTree1Shape (shapeKnown 11 sixTree1Shape) sixTree1Fix1
    sixTree1Combo1 sixTree1Slots sixTree1Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree1Node1

end UnionClosedBoundary.FiniteMask
