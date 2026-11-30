import CardinalityElevenFiveTree23Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree23Combo3 : ShapeLPCombo 11 := [
  (17, .score 0), (5, .score 1), (6, .score 2), (5, .score 3), (21, .score 5),
  (21, .score 6), (9, .score 7), (17, .score 8), (20, .union 78 46), (137, .union 97 7),
  (147, .union 97 11), (162, .union 97 13), (259, .union 97 14), (48, .union 97 71), (7, .union 108 98),
  (176, .union 135 97), (18, .union 141 46), (158, .union 141 97), (286, .union 142 97), (154, .union 143 97),
  (49, .union 161 13), (14, .union 161 14), (89, .union 162 78), (10, .union 163 15), (149, .union 164 97),
  (13, .union 165 14), (14, .union 165 97), (4, .union 166 11), (28, .union 166 39), (85, .union 166 97),
  (136, .union 168 97), (13, .union 169 43), (2, .union 169 97), (1, .union 169 106), (20, .union 169 166),
  (149, .union 170 97), (61, .union 172 97), (64, .union 172 100), (21, .union 174 173), (73, .union 193 7),
  (156, .union 194 97), (3, .union 194 168), (39, .union 195 97), (55, .union 196 11), (19, .union 196 97),
  (64, .union 196 98), (12, .union 196 172), (27, .union 197 97), (55, .union 198 97), (12, .union 198 162),
  (17, .union 200 46), (28, .union 200 77), (56, .union 200 97), (58, .union 200 162), (13, .union 201 11),
  (149, .union 202 97), (96, .union 204 97), (9, .union 204 106), (46, .union 206 199), (43, .union 224 78),
  (41, .union 240 97), (39, .union 1792 77), (229, .union 1792 97), (10, .union 1792 161), (39, .union 1793 39),
  (11, .union 1793 78), (23, .union 1793 103), (3, .union 1793 169), (20, .union 1794 47), (235, .union 1794 97),
  (2, .union 1794 98), (19, .union 1794 168), (176, .union 1795 97), (291, .union 1796 97), (121, .union 1797 46),
  (40, .union 1797 97), (295, .union 1798 97), (122, .union 1799 97), (303, .union 1800 97), (65, .union 1801 43),
  (78, .union 1801 75), (32, .union 1801 204), (310, .union 1802 97), (139, .union 1803 97), (295, .union 1804 97),
  (122, .union 1805 97), (281, .union 1806 97), (84, .union 1824 15), (71, .union 1824 198), (20, .union 1826 79),
  (27, .union 1826 102), (29, .union 1826 106), (28, .union 1826 139), (23, .union 1826 163), (13, .union 1828 78),
  (100, .union 1828 97), (66, .union 1830 97), (128, .union 1832 139), (17, .union 1834 97), (65, .union 1834 1807),
  (66, .union 1836 97), (67, .union 1856 15), (8, .union 1856 45), (18, .union 1856 71), (61, .union 1856 97),
  (54, .union 1858 15), (73, .union 1858 104), (15, .union 1860 45), (33, .union 1860 139), (65, .union 1860 1793),
  (66, .union 1862 97), (108, .union 1864 97), (20, .union 1864 108), (83, .union 1866 97), (66, .union 1868 97),
  (264, .union 1920 97), (43, .union 1921 45), (53, .union 1921 97), (6, .union 1921 163), (26, .union 1921 201),
  (262, .union 1922 97), (83, .union 1923 97), (247, .union 1924 97), (66, .union 1925 97), (224, .union 1926 97),
  (262, .union 1928 97), (83, .union 1929 97), (241, .union 1930 97), (224, .union 1932 97), (80, .union 1952 97),
  (26, .union 1954 1793), (9, .union 1956 97), (26, .union 1960 1794), (80, .union 1984 97), (26, .union 1986 1793),
  (9, .union 1988 14), (26, .union 1992 97), (1100, .known 2047), (649, .known 2046), (905, .known 2045),
  (877, .known 2043), (905, .known 2039), (1000, .known 2031), (104, .fixed 35 false), (95, .fixed 37 false),
  (180, .fixed 38 false), (104, .fixed 41 false), (189, .fixed 42 false), (180, .fixed 44 false), (104, .fixed 67 false),
  (95, .fixed 69 false), (180, .fixed 70 false), (104, .fixed 73 false), (189, .fixed 74 false), (180, .fixed 76 false),
  (189, .fixed 131 false), (180, .fixed 133 false), (265, .fixed 134 false), (189, .fixed 137 false), (274, .fixed 138 false),
  (265, .fixed 140 false), (8444, .fixed 97 true)]

def fiveTree23Node3 : ShapeUnsat 11 fiveTree23Shape fiveTree23Fix3 :=
  .leaf fiveTree23Combo3 (lpPass_from_binaryGeneric fiveTree23Shape (shapeKnown 11 fiveTree23Shape) fiveTree23Fix3
    fiveTree23Combo3 fiveTree23Slots fiveTree23Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree23Node3

end UnionClosedBoundary.FiniteMask
