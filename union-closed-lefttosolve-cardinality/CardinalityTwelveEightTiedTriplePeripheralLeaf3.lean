import CardinalityTwelveEightTiedTriplePeripheralSlotProof

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveEightTiedTriplePeripheralRows3 : ShapeLPCombo 12 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (9, .score 5), (9, .score 6), (9, .score 7), (28, .score 11), (5, .union 59 31),
  (99, .union 79 55), (2, .union 79 62), (5, .union 87 31), (5, .union 87 55), (39, .union 93 47),
  (5, .union 93 61), (5, .union 94 62), (5, .union 103 47), (9, .union 103 59), (5, .union 107 59),
  (101, .union 143 115), (6, .union 143 118), (58, .union 158 61), (7, .union 167 110), (85, .union 174 59),
  (1, .union 174 107), (56, .union 199 179), (22, .union 203 94), (31, .union 206 91), (90, .union 220 87),
  (30, .union 229 110), (26, .union 229 217), (78, .union 234 103), (27, .union 234 109), (26, .union 241 203),
  (16, .union 241 206), (17, .union 241 220), (101, .union 244 233), (3, .union 2059 213), (3, .union 2061 188),
  (3, .union 2070 205), (3, .union 2073 248), (3, .union 2076 248), (3, .union 2085 158), (3, .union 2086 157),
  (3, .union 2089 248), (3, .union 2090 227), (3, .union 2092 2055), (3, .union 2097 151), (3, .union 2098 2074),
  (3, .union 2104 158), (3, .union 2115 248), (3, .union 2117 248), (3, .union 2118 248), (3, .union 2121 158),
  (3, .union 2122 155), (3, .union 2130 205), (3, .union 2132 173), (3, .union 2136 236), (3, .union 2145 248),
  (3, .union 2146 158), (3, .union 2148 158), (3, .union 2152 155), (3, .union 2160 211), (3, .union 2179 2100),
  (3, .union 2179 2124), (6, .union 2181 158), (6, .union 2182 181), (6, .union 2185 248), (6, .union 2186 248),
  (6, .union 2188 211), (6, .union 2193 248), (6, .union 2194 158), (6, .union 2196 244), (6, .union 2200 213),
  (6, .union 2209 158), (6, .union 2210 248), (6, .union 2216 158), (6, .union 2224 158), (4, .union 2241 157),
  (3, .union 2241 179), (6, .union 2242 174), (6, .union 2248 155), (6, .union 2256 199), (104, .union 3840 151),
  (4, .union 3840 173), (101, .union 3840 181), (39, .union 3840 203), (57, .union 3841 185), (29, .union 3841 186),
  (104, .union 3841 188), (2, .union 3841 234), (107, .union 3842 171), (78, .union 3842 186), (3, .union 3842 2062),
  (3, .union 3842 2083), (93, .union 3843 242), (3, .union 3843 2067), (3, .union 3843 2069), (20, .union 3844 203),
  (107, .union 3844 214), (58, .union 3844 248), (6, .union 3844 2244), (94, .union 3845 213), (6, .union 3845 233),
  (4, .union 3846 213), (96, .union 3846 218), (15, .union 3848 174), (61, .union 3848 206), (81, .union 3848 217),
  (11, .union 3848 218), (24, .union 3848 227), (79, .union 3849 227), (21, .union 3849 236), (83, .union 3850 236),
  (14, .union 3850 242), (3, .union 3850 2129), (100, .union 3852 167), (6, .union 3856 2272), (51, .union 3857 229),
  (49, .union 3857 241), (55, .union 3858 182), (45, .union 3858 199), (100, .union 3864 157), (94, .union 3872 155),
  (98, .union 3872 211), (100, .union 3873 173), (100, .union 3876 205), (100, .union 3880 3860), (48, .union 3888 179),
  (52, .union 3888 182), (50, .union 3904 185), (107, .union 3904 230), (6, .union 3904 2212), (28, .union 3904 3874),
  (9, .union 3905 31), (4, .union 3905 87), (60, .union 3905 93), (28, .union 3905 3856), (72, .union 3906 91),
  (28, .union 3906 3856), (77, .union 3908 109), (23, .union 3908 3856), (85, .union 3912 31), (15, .union 3912 3856),
  (3, .union 3920 79), (97, .union 3920 118), (60, .union 3936 47), (40, .union 3936 61), (77, .union 3968 94),
  (2, .union 3968 115), (14, .union 3968 122), (87, .union 3968 124), (16, .union 3968 3874), (11, .union 3969 103),
  (21, .union 3969 121), (23, .union 3969 3856), (50, .union 3969 3874), (98, .union 3970 107), (7, .union 3970 3874),
  (66, .union 3972 110), (16, .union 3972 124), (23, .union 3972 3856), (82, .union 3976 121), (23, .union 3976 3856),
  (97, .union 3984 62), (7, .union 3984 122), (103, .union 4000 117), (1, .union 4000 3856), (82, .union 4032 122),
  (23, .union 4032 3856), (210, .fixed 7 false), (210, .fixed 11 false), (210, .fixed 13 false), (210, .fixed 14 false),
  (175, .fixed 15 false), (210, .fixed 19 false), (210, .fixed 21 false), (210, .fixed 22 false), (175, .fixed 23 false),
  (210, .fixed 25 false), (210, .fixed 26 false), (175, .fixed 27 false), (210, .fixed 28 false), (175, .fixed 29 false),
  (175, .fixed 30 false), (210, .fixed 35 false), (210, .fixed 37 false), (210, .fixed 38 false), (175, .fixed 39 false),
  (210, .fixed 41 false), (210, .fixed 42 false), (175, .fixed 43 false), (210, .fixed 44 false), (175, .fixed 45 false),
  (175, .fixed 46 false), (210, .fixed 49 false), (210, .fixed 50 false), (175, .fixed 51 false), (210, .fixed 52 false),
  (175, .fixed 53 false), (175, .fixed 54 false), (210, .fixed 56 false), (175, .fixed 57 false), (175, .fixed 58 false),
  (175, .fixed 60 false), (210, .fixed 67 false), (210, .fixed 69 false), (210, .fixed 70 false), (175, .fixed 71 false),
  (210, .fixed 73 false), (210, .fixed 74 false), (175, .fixed 75 false), (210, .fixed 76 false), (175, .fixed 77 false),
  (175, .fixed 78 false), (210, .fixed 81 false), (210, .fixed 82 false), (175, .fixed 83 false), (210, .fixed 84 false),
  (175, .fixed 85 false), (175, .fixed 86 false), (210, .fixed 88 false), (175, .fixed 89 false), (175, .fixed 90 false),
  (175, .fixed 92 false), (210, .fixed 97 false), (210, .fixed 98 false), (175, .fixed 99 false), (210, .fixed 100 false),
  (175, .fixed 101 false), (175, .fixed 102 false), (210, .fixed 104 false), (175, .fixed 105 false), (175, .fixed 106 false),
  (175, .fixed 108 false), (210, .fixed 112 false), (175, .fixed 113 false), (175, .fixed 114 false), (175, .fixed 116 false),
  (175, .fixed 120 false), (213, .fixed 131 false), (213, .fixed 133 false), (213, .fixed 134 false), (178, .fixed 135 false),
  (213, .fixed 137 false), (213, .fixed 138 false), (178, .fixed 139 false), (213, .fixed 140 false), (178, .fixed 141 false),
  (178, .fixed 142 false), (213, .fixed 145 false), (213, .fixed 146 false), (178, .fixed 147 false), (213, .fixed 148 false),
  (178, .fixed 149 false), (178, .fixed 150 false), (213, .fixed 152 false), (178, .fixed 153 false), (178, .fixed 154 false),
  (178, .fixed 156 false), (213, .fixed 161 false), (213, .fixed 162 false), (178, .fixed 163 false), (213, .fixed 164 false),
  (178, .fixed 165 false), (178, .fixed 166 false), (213, .fixed 168 false), (178, .fixed 169 false), (178, .fixed 170 false),
  (178, .fixed 172 false), (213, .fixed 176 false), (178, .fixed 177 false), (178, .fixed 178 false), (178, .fixed 180 false),
  (178, .fixed 184 false), (213, .fixed 193 false), (213, .fixed 194 false), (178, .fixed 195 false), (213, .fixed 196 false),
  (178, .fixed 197 false), (178, .fixed 198 false), (213, .fixed 200 false), (178, .fixed 201 false), (178, .fixed 202 false),
  (178, .fixed 204 false), (213, .fixed 208 false), (178, .fixed 209 false), (178, .fixed 210 false), (178, .fixed 212 false),
  (178, .fixed 216 false), (213, .fixed 224 false), (178, .fixed 225 false), (178, .fixed 226 false), (178, .fixed 228 false),
  (178, .fixed 232 false), (178, .fixed 240 false), (77, .fixed 2051 false), (77, .fixed 2053 false), (77, .fixed 2054 false),
  (77, .fixed 2057 false), (77, .fixed 2058 false), (77, .fixed 2060 false), (77, .fixed 2065 false), (77, .fixed 2066 false),
  (77, .fixed 2068 false), (77, .fixed 2072 false), (77, .fixed 2081 false), (77, .fixed 2082 false), (77, .fixed 2084 false),
  (77, .fixed 2088 false), (77, .fixed 2096 false), (77, .fixed 2113 false), (77, .fixed 2114 false), (77, .fixed 2116 false),
  (77, .fixed 2120 false), (77, .fixed 2128 false), (77, .fixed 2144 false), (79, .fixed 2177 false), (79, .fixed 2178 false),
  (79, .fixed 2180 false), (79, .fixed 2184 false), (79, .fixed 2192 false), (79, .fixed 2208 false), (79, .fixed 2240 false),
  (900, .known 3967), (892, .known 4031), (892, .known 4063), (892, .known 4079), (892, .known 4087),
  (892, .known 4091), (892, .known 4093), (892, .known 4094), (1200, .known 4095)]

def cardinalityTwelveEightTiedTriplePeripheralNode3 : ShapeUnsat 12 cardinalityTwelveEightTiedTriplePeripheralShape cardinalityTwelveEightTiedTriplePeripheralFix3 :=
  .leaf cardinalityTwelveEightTiedTriplePeripheralRows3 (lpPass_from_twelveFast cardinalityTwelveEightTiedTriplePeripheralShape (shapeKnown 12 cardinalityTwelveEightTiedTriplePeripheralShape) cardinalityTwelveEightTiedTriplePeripheralFix3
    cardinalityTwelveEightTiedTriplePeripheralRows3 cardinalityTwelveEightTiedTriplePeripheralSlots cardinalityTwelveEightTiedTriplePeripheralSlots_ok (by decide +kernel) (by decide +kernel))

#print axioms cardinalityTwelveEightTiedTriplePeripheralNode3
end UnionClosedBoundary.FiniteMask
