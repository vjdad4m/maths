import CardinalityElevenSixTree11Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree11Combo1 : ShapeLPCombo 11 := [
  (96, .score 0), (96, .score 1), (96, .score 2), (96, .score 3), (96, .score 4),
  (161, .score 6), (161, .score 7), (198, .score 8), (365, .union 77 22), (592, .union 77 26),
  (228, .union 85 26), (157, .union 86 29), (957, .union 135 25), (109, .union 147 28), (276, .union 156 27),
  (372, .union 193 11), (707, .union 193 13), (336, .union 194 11), (441, .union 194 13), (38, .union 194 15),
  (378, .union 195 19), (1079, .union 196 11), (378, .union 197 14), (83, .union 200 19), (378, .union 201 23),
  (242, .union 202 15), (378, .union 204 22), (681, .union 208 7), (378, .union 210 29), (927, .union 224 7),
  (826, .union 224 21), (1244, .union 225 28), (480, .union 228 13), (101, .union 228 21), (294, .union 228 30),
  (351, .union 229 25), (351, .union 230 27), (110, .union 233 28), (351, .union 234 15), (351, .union 236 13),
  (351, .union 241 27), (351, .union 242 28), (957, .union 1792 142), (264, .union 1792 194), (996, .union 1792 200),
  (398, .union 1792 208), (741, .union 1793 15), (729, .union 1793 85), (190, .union 1793 226), (355, .union 1793 228),
  (46, .union 1793 248), (62, .union 1794 30), (957, .union 1794 75), (957, .union 1794 92), (378, .union 1794 198),
  (547, .union 1795 240), (378, .union 1796 212), (378, .union 1796 216), (353, .union 1796 226), (1244, .union 1796 232),
  (741, .union 1797 19), (697, .union 1797 240), (681, .union 1798 156), (137, .union 1798 202), (378, .union 1798 209),
  (351, .union 1798 244), (741, .union 1800 19), (957, .union 1800 78), (351, .union 1800 227), (305, .union 1800 248),
  (471, .union 1801 21), (1236, .union 1801 22), (462, .union 1802 21), (957, .union 1802 71), (289, .union 1802 86),
  (676, .union 1803 141), (176, .union 1804 139), (957, .union 1804 153), (281, .union 1804 154), (676, .union 1805 150),
  (676, .union 1806 90), (280, .union 1808 89), (60, .union 1808 141), (957, .union 1808 149), (702, .union 1808 226),
  (242, .union 1808 233), (844, .union 1809 14), (848, .union 1809 147), (15, .union 1809 228), (281, .union 1810 90),
  (514, .union 1812 14), (781, .union 1812 139), (676, .union 1813 154), (165, .union 1814 28), (511, .union 1814 86),
  (957, .union 1816 83), (469, .union 1816 89), (281, .union 1816 150), (222, .union 1817 141), (207, .union 1818 89),
  (269, .union 1820 1797), (1157, .union 1856 23), (618, .union 1856 1799), (164, .union 1857 15), (160, .union 1857 1795),
  (676, .union 1857 1811), (529, .union 1858 25), (160, .union 1858 1798), (58, .union 1858 1799), (253, .union 1858 1812),
  (372, .union 1860 7), (160, .union 1860 1804), (468, .union 1860 1818), (120, .union 1864 21), (880, .union 1864 1810),
  (37, .union 1872 19), (557, .union 1872 27), (406, .union 1872 1820), (1159, .union 1920 26), (616, .union 1920 30),
  (1000, .union 1921 29), (193, .union 1922 11), (242, .union 1922 14), (565, .union 1922 30), (1000, .union 1924 1795),
  (546, .union 1928 1810), (454, .union 1928 1817), (707, .union 1936 31), (133, .union 1936 1804), (160, .union 1936 1812),
  (293, .union 1984 1793), (142, .union 2016 25), (113, .union 2016 1808), (11000, .known 2047), (7979, .known 2046),
  (7979, .known 2045), (7979, .known 2043), (7979, .known 2039), (7979, .known 2031), (10000, .known 2015),
  (1529, .fixed 67 false), (1529, .fixed 69 false), (1529, .fixed 70 false), (1529, .fixed 73 false), (1529, .fixed 74 false),
  (1529, .fixed 76 false), (1529, .fixed 81 false), (1529, .fixed 82 false), (1529, .fixed 84 false), (1529, .fixed 88 false),
  (1529, .fixed 131 false), (1529, .fixed 133 false), (1529, .fixed 134 false), (1529, .fixed 137 false), (1529, .fixed 138 false),
  (1529, .fixed 140 false), (1529, .fixed 145 false), (1529, .fixed 146 false), (1529, .fixed 148 false), (1529, .fixed 152 false)]

def sixTree11Node1 : ShapeUnsat 11 sixTree11Shape sixTree11Fix1 :=
  .leaf sixTree11Combo1 (lpPass_from_elevenFast sixTree11Shape (shapeKnown 11 sixTree11Shape) sixTree11Fix1
    sixTree11Combo1 sixTree11Slots sixTree11Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree11Node1

end UnionClosedBoundary.FiniteMask
