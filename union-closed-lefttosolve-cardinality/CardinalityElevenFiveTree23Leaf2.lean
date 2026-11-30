import CardinalityElevenFiveTree23Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree23Combo2 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (15, .score 5),
  (15, .score 6), (15, .score 7), (22, .score 8), (8, .union 77 39), (13, .union 99 14),
  (67, .union 108 11), (66, .union 135 105), (59, .union 139 79), (57, .union 142 99), (85, .union 142 101),
  (54, .union 165 14), (31, .union 165 106), (24, .union 198 11), (92, .union 224 7), (28, .union 225 14),
  (28, .union 226 14), (28, .union 228 11), (39, .union 240 202), (8, .union 241 7), (15, .union 241 99),
  (23, .union 242 202), (23, .union 248 11), (85, .union 1792 102), (2, .union 1792 105), (134, .union 1792 141),
  (23, .union 1792 244), (17, .union 1793 108), (52, .union 1793 135), (47, .union 1793 170), (85, .union 1793 195),
  (22, .union 1793 202), (34, .union 1794 45), (69, .union 1794 47), (83, .union 1794 139), (37, .union 1794 170),
  (54, .union 1795 106), (85, .union 1795 172), (36, .union 1796 46), (60, .union 1796 198), (42, .union 1796 201),
  (85, .union 1796 204), (39, .union 1797 39), (121, .union 1797 78), (3, .union 1798 79), (17, .union 1798 105),
  (85, .union 1798 163), (64, .union 1798 240), (92, .union 1800 75), (3, .union 1800 135), (69, .union 1800 143),
  (28, .union 1800 232), (93, .union 1801 43), (34, .union 1801 77), (20, .union 1801 135), (100, .union 1802 77),
  (82, .union 1803 169), (39, .union 1804 11), (48, .union 1804 43), (32, .union 1805 45), (50, .union 1805 75),
  (82, .union 1806 166), (72, .union 1824 15), (95, .union 1824 39), (18, .union 1825 1802), (55, .union 1825 1804),
  (78, .union 1826 13), (22, .union 1826 1801), (46, .union 1828 13), (97, .union 1832 14), (3, .union 1832 166),
  (124, .union 1856 7), (42, .union 1856 11), (26, .union 1857 15), (20, .union 1857 197), (54, .union 1857 1828),
  (75, .union 1858 45), (9, .union 1858 1797), (100, .union 1860 13), (28, .union 1864 46), (3, .union 1864 169),
  (43, .union 1864 201), (27, .union 1864 1825), (31, .union 1888 1800), (20, .union 1920 78), (65, .union 1920 197),
  (82, .union 1920 1799), (49, .union 1921 71), (51, .union 1921 1802), (92, .union 1922 71), (8, .union 1922 141),
  (100, .union 1924 15), (77, .union 1928 46), (7, .union 1928 79), (16, .union 1928 1858), (4, .union 1952 14),
  (27, .union 1952 1804), (31, .union 1984 1795), (1100, .known 2047), (824, .known 2046), (824, .known 2045),
  (824, .known 2043), (824, .known 2039), (1000, .known 2031), (180, .fixed 35 false), (180, .fixed 37 false),
  (180, .fixed 38 false), (180, .fixed 41 false), (180, .fixed 42 false), (180, .fixed 44 false), (180, .fixed 67 false),
  (180, .fixed 69 false), (180, .fixed 70 false), (180, .fixed 73 false), (180, .fixed 74 false), (180, .fixed 76 false),
  (180, .fixed 131 false), (180, .fixed 133 false), (180, .fixed 134 false), (180, .fixed 137 false), (180, .fixed 138 false),
  (180, .fixed 140 false), (136, .fixed 97 false), (136, .fixed 98 false), (136, .fixed 100 false), (136, .fixed 104 false),
  (136, .fixed 161 false), (136, .fixed 162 false), (136, .fixed 164 false), (136, .fixed 168 false), (136, .fixed 193 false),
  (136, .fixed 194 false), (136, .fixed 196 false), (136, .fixed 200 false)]

def fiveTree23Node2 : ShapeUnsat 11 fiveTree23Shape fiveTree23Fix2 :=
  .leaf fiveTree23Combo2 (lpPass_from_binaryGeneric fiveTree23Shape (shapeKnown 11 fiveTree23Shape) fiveTree23Fix2
    fiveTree23Combo2 fiveTree23Slots fiveTree23Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree23Node2

end UnionClosedBoundary.FiniteMask
