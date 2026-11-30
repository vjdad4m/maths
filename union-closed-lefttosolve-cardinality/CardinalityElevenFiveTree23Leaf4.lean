import CardinalityElevenFiveTree23Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree23Combo4 : ShapeLPCombo 11 := [
  (16, .score 0), (16, .score 1), (7, .score 2), (8, .score 3), (23, .score 5),
  (8, .score 6), (8, .score 7), (14, .score 8), (158, .union 35 13), (11, .union 69 35),
  (147, .union 70 35), (56, .union 73 44), (103, .union 74 35), (69, .union 75 35), (155, .union 76 35),
  (149, .union 77 35), (23, .union 97 76), (29, .union 98 44), (20, .union 102 78), (4, .union 105 35),
  (6, .union 108 14), (27, .union 131 76), (73, .union 131 108), (73, .union 133 35), (91, .union 134 73),
  (44, .union 134 98), (30, .union 134 100), (85, .union 135 35), (106, .union 137 100), (108, .union 138 35),
  (69, .union 139 35), (236, .union 140 35), (68, .union 141 35), (24, .union 141 44), (6, .union 142 46),
  (28, .union 161 13), (27, .union 161 44), (57, .union 164 142), (16, .union 166 14), (39, .union 168 70),
  (85, .union 168 71), (4, .union 169 78), (17, .union 172 101), (95, .union 193 35), (79, .union 193 164),
  (19, .union 194 11), (13, .union 194 35), (28, .union 194 104), (4, .union 194 106), (69, .union 195 35),
  (163, .union 196 35), (73, .union 196 42), (142, .union 197 35), (17, .union 198 41), (117, .union 200 35),
  (86, .union 200 37), (3, .union 200 101), (19, .union 200 161), (54, .union 201 35), (87, .union 202 35),
  (20, .union 202 165), (214, .union 204 35), (44, .union 224 142), (79, .union 224 201), (4, .union 225 142),
  (4, .union 226 166), (68, .union 228 15), (17, .union 228 74), (69, .union 232 35), (144, .union 240 35),
  (92, .union 244 35), (73, .union 248 35), (158, .union 1792 35), (51, .union 1792 97), (24, .union 1792 162),
  (67, .union 1792 172), (91, .union 1793 14), (4, .union 1793 170), (33, .union 1793 198), (138, .union 1794 35),
  (100, .union 1795 198), (192, .union 1796 35), (71, .union 1796 38), (20, .union 1796 45), (28, .union 1796 67),
  (125, .union 1797 78), (66, .union 1797 138), (130, .union 1798 35), (68, .union 1798 137), (17, .union 1799 15),
  (6, .union 1799 108), (295, .union 1800 35), (53, .union 1801 67), (53, .union 1802 35), (126, .union 1802 69),
  (277, .union 1804 35), (100, .union 1805 35), (7, .union 1805 134), (116, .union 1806 35), (54, .union 1824 74),
  (113, .union 1824 133), (21, .union 1825 73), (21, .union 1826 162), (109, .union 1827 194), (14, .union 1828 46),
  (43, .union 1828 67), (49, .union 1828 69), (9, .union 1828 1805), (5, .union 1832 73), (23, .union 1832 131),
  (7, .union 1832 197), (64, .union 1832 1801), (23, .union 1836 35), (185, .union 1856 35), (57, .union 1856 41),
  (28, .union 1856 162), (26, .union 1856 202), (80, .union 1857 7), (96, .union 1857 104), (4, .union 1857 1828),
  (164, .union 1858 35), (15, .union 1858 38), (277, .union 1860 35), (79, .union 1861 35), (116, .union 1862 35),
  (258, .union 1864 35), (93, .union 1865 35), (93, .union 1866 35), (209, .union 1868 35), (31, .union 1888 76),
  (8, .union 1888 1797), (62, .union 1888 1801), (295, .union 1920 35), (38, .union 1921 11), (74, .union 1921 14),
  (53, .union 1921 35), (14, .union 1921 134), (56, .union 1922 7), (66, .union 1922 11), (57, .union 1922 141),
  (277, .union 1924 35), (100, .union 1925 35), (116, .union 1926 35), (258, .union 1928 35), (93, .union 1929 35),
  (93, .union 1930 35), (209, .union 1932 35), (37, .union 1952 142), (63, .union 1952 1793), (23, .union 1956 35),
  (258, .union 1984 35), (93, .union 1985 1794), (40, .union 1986 1793), (36, .union 1986 1861), (16, .union 1986 1925),
  (209, .union 1988 35), (186, .union 1992 35), (1100, .known 2047), (673, .known 2046), (673, .known 2045),
  (860, .known 2043), (824, .known 2039), (1000, .known 2031), (7866, .fixed 35 true)]

def fiveTree23Node4 : ShapeUnsat 11 fiveTree23Shape fiveTree23Fix4 :=
  .leaf fiveTree23Combo4 (lpPass_from_binaryGeneric fiveTree23Shape (shapeKnown 11 fiveTree23Shape) fiveTree23Fix4
    fiveTree23Combo4 fiveTree23Slots fiveTree23Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree23Node4

end UnionClosedBoundary.FiniteMask
