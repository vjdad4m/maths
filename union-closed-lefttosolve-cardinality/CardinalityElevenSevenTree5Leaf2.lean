import CardinalityElevenSevenTree5Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree5Combo2 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (9, .score 5), (25, .score 7), (20, .score 8), (9, .union 62 47), (30, .union 139 29),
  (17, .union 142 23), (13, .union 142 43), (30, .union 147 39), (30, .union 149 31), (30, .union 153 23),
  (30, .union 154 29), (30, .union 163 46), (30, .union 169 53), (30, .union 172 43), (26, .union 178 60),
  (73, .union 196 60), (75, .union 197 27), (32, .union 200 62), (112, .union 201 53), (25, .union 206 39),
  (97, .union 208 27), (88, .union 209 39), (24, .union 209 58), (25, .union 211 62), (25, .union 213 43),
  (25, .union 214 15), (105, .union 216 23), (25, .union 217 15), (25, .union 218 43), (25, .union 220 15),
  (70, .union 224 31), (11, .union 224 45), (33, .union 225 62), (25, .union 227 53), (25, .union 229 39),
  (6, .union 230 53), (25, .union 233 15), (1, .union 234 27), (12, .union 234 57), (4, .union 236 15),
  (25, .union 241 58), (25, .union 248 15), (30, .union 1792 184), (112, .union 1792 195), (9, .union 1792 196),
  (25, .union 1792 199), (34, .union 1792 204), (21, .union 1792 236), (25, .union 1792 242), (4, .union 1793 39),
  (30, .union 1793 165), (30, .union 1793 180), (112, .union 1793 198), (130, .union 1794 45), (71, .union 1794 224),
  (34, .union 1795 29), (120, .union 1795 54), (17, .union 1795 60), (4, .union 1796 178), (112, .union 1796 232),
  (47, .union 1796 240), (85, .union 1797 30), (37, .union 1797 197), (36, .union 1798 57), (5, .union 1798 210),
  (7, .union 1798 216), (79, .union 1799 57), (156, .union 1800 51), (78, .union 1800 204), (45, .union 1801 30),
  (77, .union 1801 200), (43, .union 1802 30), (25, .union 1802 203), (20, .union 1802 230), (1, .union 1804 51),
  (84, .union 1804 58), (64, .union 1804 208), (25, .union 1804 244), (45, .union 1805 193), (13, .union 1806 205),
  (53, .union 1806 1801), (31, .union 1808 45), (117, .union 1808 193), (85, .union 1808 226), (57, .union 1809 60),
  (65, .union 1809 240), (155, .union 1810 194), (53, .union 1811 1797), (33, .union 1812 57), (30, .union 1812 170),
  (112, .union 1812 228), (30, .union 1814 166), (49, .union 1814 210), (112, .union 1816 212), (49, .union 1816 225),
  (42, .union 1817 15), (5, .union 1817 225), (19, .union 1817 1796), (14, .union 1817 1806), (2, .union 1818 23),
  (11, .union 1818 210), (53, .union 1818 1809), (35, .union 1820 59), (10, .union 1820 1794), (34, .union 1820 1805),
  (57, .union 1824 47), (53, .union 1824 54), (100, .union 1824 61), (15, .union 1824 210), (9, .union 1824 224),
  (13, .union 1825 57), (75, .union 1825 196), (34, .union 1825 1802), (53, .union 1825 1813), (34, .union 1826 47),
  (65, .union 1826 59), (13, .union 1826 234), (13, .union 1826 1818), (53, .union 1827 200), (26, .union 1827 1813),
  (112, .union 1828 202), (23, .union 1828 225), (30, .union 1829 135), (49, .union 1829 1826), (19, .union 1830 23),
  (30, .union 1830 156), (30, .union 1830 210), (100, .union 1832 55), (40, .union 1832 58), (30, .union 1832 150),
  (5, .union 1832 196), (26, .union 1833 226), (53, .union 1833 1796), (30, .union 1834 141), (30, .union 1834 177),
  (19, .union 1834 1793), (13, .union 1836 205), (53, .union 1836 1802), (13, .union 1836 1816), (138, .union 1840 46),
  (7, .union 1840 194), (4, .union 1840 1795), (26, .union 1840 1811), (23, .union 1841 1794), (56, .union 1841 1798),
  (79, .union 1842 29), (79, .union 1844 43), (40, .union 1848 1793), (39, .union 1848 1828), (71, .union 1920 1798),
  (20, .union 1920 1810), (5, .union 1984 46), (16, .union 1984 51), (79, .union 1984 1803), (1100, .known 2047),
  (809, .known 2046), (809, .known 2045), (809, .known 2043), (809, .known 2039), (809, .known 2031),
  (809, .known 2015), (1000, .known 1983), (209, .fixed 7 false), (209, .fixed 11 false), (209, .fixed 13 false),
  (209, .fixed 14 false), (209, .fixed 19 false), (209, .fixed 21 false), (209, .fixed 22 false), (209, .fixed 25 false),
  (209, .fixed 26 false), (209, .fixed 28 false), (209, .fixed 35 false), (209, .fixed 37 false), (209, .fixed 38 false),
  (209, .fixed 41 false), (209, .fixed 42 false), (209, .fixed 44 false), (209, .fixed 49 false), (209, .fixed 50 false),
  (209, .fixed 52 false), (209, .fixed 56 false), (98, .fixed 131 false), (98, .fixed 133 false), (98, .fixed 134 false),
  (98, .fixed 137 false), (98, .fixed 138 false), (98, .fixed 140 false), (98, .fixed 145 false), (98, .fixed 146 false),
  (98, .fixed 148 false), (98, .fixed 152 false), (98, .fixed 161 false), (98, .fixed 162 false), (98, .fixed 164 false),
  (98, .fixed 168 false), (98, .fixed 176 false)]

def sevenTree5Node2 : ShapeUnsat 11 sevenTree5Shape sevenTree5Fix2 :=
  .leaf sevenTree5Combo2 (lpPass_from_elevenFast sevenTree5Shape (shapeKnown 11 sevenTree5Shape) sevenTree5Fix2
    sevenTree5Combo2 sevenTree5Slots sevenTree5Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree5Node2

end UnionClosedBoundary.FiniteMask
