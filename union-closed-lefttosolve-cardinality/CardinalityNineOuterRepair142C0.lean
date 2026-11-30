import CardinalityNineOuterRepair142Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP142_0 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (11, .score 5), (11, .score 6), (9, .score 7), (11, .score 8), (80, .union 145 100),
  (43, .union 145 104), (66, .union 146 97), (111, .union 146 104), (91, .union 147 99), (127, .union 148 98),
  (34, .union 149 98), (50, .union 149 101), (27, .union 149 112), (52, .union 150 113), (30, .union 150 116),
  (95, .union 152 97), (82, .union 152 100), (75, .union 153 114), (161, .union 159 35), (161, .union 159 37),
  (161, .union 159 38), (91, .union 159 39), (161, .union 159 41), (161, .union 159 42), (91, .union 159 43),
  (161, .union 159 44), (91, .union 159 45), (91, .union 159 46), (161, .union 159 49), (161, .union 159 50),
  (91, .union 159 51), (161, .union 159 52), (91, .union 159 53), (91, .union 159 54), (161, .union 159 56),
  (91, .union 159 57), (91, .union 159 58), (91, .union 159 60), (161, .union 159 67), (161, .union 159 69),
  (161, .union 159 70), (91, .union 159 71), (161, .union 159 73), (161, .union 159 74), (91, .union 159 75),
  (161, .union 159 76), (91, .union 159 77), (91, .union 159 78), (161, .union 159 81), (161, .union 159 82),
  (91, .union 159 83), (161, .union 159 84), (91, .union 159 85), (91, .union 159 86), (161, .union 159 88),
  (91, .union 159 89), (91, .union 159 90), (91, .union 159 92), (177, .union 161 159), (177, .union 162 159),
  (111, .union 163 159), (177, .union 164 159), (111, .union 165 159), (111, .union 166 159), (177, .union 168 159),
  (111, .union 169 159), (111, .union 170 159), (111, .union 172 159), (177, .union 176 159), (111, .union 177 159),
  (111, .union 178 159), (111, .union 180 159), (111, .union 184 159), (177, .union 193 159), (177, .union 194 159),
  (111, .union 195 159), (177, .union 196 159), (111, .union 197 159), (111, .union 198 159), (177, .union 200 159),
  (111, .union 201 159), (111, .union 202 159), (111, .union 204 159), (177, .union 208 159), (111, .union 209 159),
  (111, .union 210 159), (111, .union 212 159), (111, .union 216 159), (116, .union 224 13), (41, .union 226 27),
  (61, .union 226 142), (91, .union 228 106), (41, .union 232 101), (5, .union 232 102), (30, .union 232 150),
  (36, .union 232 156), (9, .union 240 29), (18, .union 240 137), (45, .union 240 154), (39, .union 240 156),
  (161, .union 259 159), (161, .union 261 159), (161, .union 262 159), (91, .union 263 159), (161, .union 265 159),
  (161, .union 266 159), (91, .union 267 159), (161, .union 268 159), (91, .union 269 159), (91, .union 270 159),
  (161, .union 273 159), (161, .union 274 159), (91, .union 275 159), (161, .union 276 159), (91, .union 277 159),
  (91, .union 278 159), (161, .union 280 159), (91, .union 281 159), (91, .union 282 159), (91, .union 284 159),
  (25, .union 289 11), (25, .union 289 25), (136, .union 290 25), (136, .union 292 11), (82, .union 293 29),
  (50, .union 294 15), (25, .union 296 13), (50, .union 296 142), (30, .union 298 27), (61, .union 298 224),
  (14, .union 300 131), (77, .union 300 138), (141, .union 304 7), (20, .union 304 13), (80, .union 305 120),
  (11, .union 305 131), (39, .union 306 113), (7, .union 306 139), (20, .union 306 147), (25, .union 306 294),
  (20, .union 308 7), (16, .union 312 15), (20, .union 312 27), (18, .union 321 112), (143, .union 321 134),
  (25, .union 322 112), (52, .union 322 137), (25, .union 322 289), (25, .union 322 292), (25, .union 322 296),
  (9, .union 322 312), (75, .union 323 139), (16, .union 323 294), (7, .union 324 104), (100, .union 324 138),
  (55, .union 324 145), (86, .union 325 105), (5, .union 325 153), (91, .union 326 291), (16, .union 328 116),
  (82, .union 328 133), (34, .union 328 134), (30, .union 328 139), (91, .union 329 112), (50, .union 330 148),
  (41, .union 330 289), (91, .union 332 131), (70, .union 336 14), (91, .union 336 23), (91, .union 337 28),
  (45, .union 338 289), (45, .union 338 312), (91, .union 340 30), (5, .union 344 105), (16, .union 344 114),
  (45, .union 344 116), (25, .union 344 290), (82, .union 352 19), (80, .union 352 140), (80, .union 353 102),
  (11, .union 353 120), (68, .union 354 14), (20, .union 354 19), (91, .union 356 297), (50, .union 360 131),
  (32, .union 360 133), (9, .union 360 293), (91, .union 368 26), (177, .union 385 159), (177, .union 386 159),
  (111, .union 387 159), (177, .union 388 159), (111, .union 389 159), (111, .union 390 159), (177, .union 392 159),
  (111, .union 393 159), (111, .union 394 159), (111, .union 396 159), (177, .union 400 159), (111, .union 401 159),
  (111, .union 402 159), (111, .union 404 159), (111, .union 408 159), (157, .union 416 21), (20, .union 416 26),
  (75, .union 417 108), (36, .union 417 141), (5, .union 418 21), (107, .union 418 137), (109, .union 420 135),
  (2, .union 420 354), (111, .union 424 225), (11, .union 432 22), (59, .union 432 140), (32, .union 432 153),
  (9, .union 432 226), (23, .union 448 14), (25, .union 448 15), (59, .union 448 19), (70, .union 448 308),
  (2, .union 449 135), (75, .union 449 141), (14, .union 449 156), (20, .union 449 228), (41, .union 450 26),
  (70, .union 450 28), (39, .union 452 22), (11, .union 452 131), (61, .union 452 296), (111, .union 456 22),
  (7, .union 464 102), (39, .union 464 140), (66, .union 464 154), (9, .union 480 26), (16, .union 480 108),
  (64, .union 480 133), (23, .union 480 156), (900, .known 511), (607, .known 510), (607, .known 509),
  (607, .known 507), (607, .known 503), (607, .known 495), (607, .known 479), (607, .known 447),
  (645, .known 383), (607, .known 255), (393, .fixed 127 true), (4164, .fixed 191 false), (4164, .fixed 223 false),
  (4164, .fixed 415 false), (13725, .fixed 159 true)]

def nineOuterRepairCase142_0 : NineOuterCase nineOuterRepairShape142 where
  d := 127
  a := (some 159)
  proof := .leaf nineOuterRepairLP142_0 (lpPass_from_nineFast nineOuterRepairShape142 (shapeKnown 9 nineOuterRepairShape142)
    (outerFixed nineOuterRepairShape142 127 (some 159)) nineOuterRepairLP142_0 nineOuterRepairMask142 nineOuterRepairMask142OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP142_1 : ShapeLPCombo 9 := [
  (110, .score 0), (110, .score 1), (110, .score 2), (110, .score 3), (117, .score 4),
  (117, .score 5), (117, .score 6), (104, .score 7), (104, .score 8), (519, .union 49 14),
  (351, .union 50 13), (909, .union 51 15), (214, .union 54 49), (214, .union 56 53), (214, .union 56 54),
  (214, .union 57 50), (334, .union 81 54), (286, .union 82 49), (140, .union 82 52), (286, .union 82 56),
  (808, .union 82 60), (721, .union 83 52), (172, .union 83 56), (179, .union 84 14), (286, .union 84 49),
  (146, .union 84 50), (286, .union 84 56), (695, .union 84 57), (808, .union 85 50), (101, .union 85 60),
  (909, .union 86 58), (36, .union 88 14), (286, .union 88 49), (695, .union 88 53), (146, .union 88 54),
  (1084, .union 141 81), (214, .union 176 97), (143, .union 176 134), (143, .union 176 137), (279, .union 176 139),
  (162, .union 177 138), (805, .union 177 139), (968, .union 178 135), (94, .union 180 131), (873, .union 180 137),
  (701, .union 184 7), (1519, .union 208 11), (117, .union 208 15), (792, .union 209 134), (175, .union 209 138),
  (78, .union 210 133), (143, .union 210 138), (747, .union 210 140), (529, .union 212 102), (244, .union 212 108),
  (195, .union 212 137), (948, .union 216 14), (1331, .union 224 13), (218, .union 226 142), (412, .union 228 106),
  (364, .union 232 133), (604, .union 232 134), (909, .union 240 138), (857, .union 259 176), (19, .union 259 216),
  (101, .union 259 224), (750, .union 259 226), (909, .union 261 89), (818, .union 261 114), (1354, .union 262 97),
  (88, .union 262 99), (143, .union 262 102), (205, .union 268 224), (968, .union 268 225), (555, .union 268 228),
  (675, .union 269 105), (409, .union 269 120), (821, .union 270 99), (263, .union 270 104), (172, .union 304 81),
  (16, .union 304 83), (867, .union 304 142), (968, .union 305 263), (968, .union 306 265), (727, .union 308 7),
  (162, .union 308 11), (1026, .union 336 131), (494, .union 336 133), (117, .union 336 267), (968, .union 337 267),
  (214, .union 338 137), (143, .union 338 262), (610, .union 338 265), (968, .union 340 266), (523, .union 344 108),
  (42, .union 344 113), (117, .union 344 263), (143, .union 344 265), (143, .union 344 266), (143, .union 352 108),
  (435, .union 352 131), (679, .union 352 133), (188, .union 352 134), (185, .union 352 140), (6, .union 352 265),
  (442, .union 353 120), (117, .union 353 135), (338, .union 353 138), (253, .union 354 7), (302, .union 360 137),
  (666, .union 360 140), (497, .union 368 106), (130, .union 368 140), (68, .union 368 266), (214, .union 368 354),
  (1308, .union 385 104), (393, .union 385 112), (357, .union 386 88), (909, .union 386 90), (448, .union 386 100),
  (19, .union 386 104), (39, .union 386 116), (237, .union 387 102), (581, .union 387 304), (325, .union 387 354),
  (909, .union 388 92), (23, .union 388 97), (808, .union 388 113), (32, .union 388 114), (909, .union 389 101),
  (234, .union 389 105), (562, .union 390 116), (581, .union 390 356), (763, .union 392 98), (1010, .union 392 112),
  (1143, .union 393 100), (828, .union 394 98), (315, .union 394 356), (175, .union 396 116), (968, .union 396 312),
  (71, .union 397 356), (1636, .union 399 19), (1636, .union 399 21), (1636, .union 399 22), (968, .union 399 23),
  (1636, .union 399 25), (1636, .union 399 26), (968, .union 399 27), (1636, .union 399 28), (968, .union 399 29),
  (968, .union 399 30), (1636, .union 399 35), (1636, .union 399 37), (1636, .union 399 38), (968, .union 399 39),
  (1636, .union 399 41), (1636, .union 399 42), (968, .union 399 43), (1636, .union 399 44), (968, .union 399 45),
  (968, .union 399 46), (1636, .union 399 67), (1636, .union 399 69), (1636, .union 399 70), (968, .union 399 71),
  (1636, .union 399 73), (1636, .union 399 74), (968, .union 399 75), (1636, .union 399 76), (968, .union 399 77),
  (968, .union 399 78), (1682, .union 399 145), (1682, .union 399 146), (1026, .union 399 147), (1682, .union 399 148),
  (1026, .union 399 149), (1026, .union 399 150), (1682, .union 399 152), (1026, .union 399 153), (1026, .union 399 154),
  (1026, .union 399 156), (1682, .union 399 161), (1682, .union 399 162), (1026, .union 399 163), (1682, .union 399 164),
  (1026, .union 399 165), (1026, .union 399 166), (1682, .union 399 168), (1026, .union 399 169), (1026, .union 399 170),
  (1026, .union 399 172), (1682, .union 399 193), (1682, .union 399 194), (1026, .union 399 195), (1682, .union 399 196),
  (1026, .union 399 197), (1026, .union 399 198), (1682, .union 399 200), (1026, .union 399 201), (1026, .union 399 202),
  (1026, .union 399 204), (1682, .union 399 273), (1682, .union 399 274), (1026, .union 399 275), (1682, .union 399 276),
  (1026, .union 399 277), (1026, .union 399 278), (1682, .union 399 280), (1026, .union 399 281), (1026, .union 399 282),
  (1026, .union 399 284), (1682, .union 399 289), (1682, .union 399 290), (1026, .union 399 291), (1682, .union 399 292),
  (1026, .union 399 293), (1026, .union 399 294), (1682, .union 399 296), (1026, .union 399 297), (1026, .union 399 298),
  (1026, .union 399 300), (1682, .union 399 321), (1682, .union 399 322), (1026, .union 399 323), (1682, .union 399 324),
  (1026, .union 399 325), (1026, .union 399 326), (1682, .union 399 328), (1026, .union 399 329), (1026, .union 399 330),
  (1026, .union 399 332), (1727, .union 400 399), (1084, .union 401 399), (1084, .union 402 399), (1084, .union 404 399),
  (1084, .union 408 399), (1727, .union 416 399), (1084, .union 417 399), (1084, .union 418 399), (1084, .union 420 399),
  (1084, .union 424 399), (71, .union 432 50), (143, .union 432 112), (75, .union 432 116), (172, .union 432 131),
  (114, .union 432 133), (205, .union 432 266), (175, .union 432 354), (71, .union 432 385), (1727, .union 448 399),
  (1084, .union 449 399), (1084, .union 450 399), (1084, .union 452 399), (1084, .union 456 399), (195, .union 464 52),
  (71, .union 464 82), (71, .union 464 88), (266, .union 464 184), (344, .union 464 266), (78, .union 464 308),
  (536, .union 480 52), (419, .union 480 56), (71, .union 480 353), (9000, .known 511), (6123, .known 510),
  (6123, .known 509), (6123, .known 507), (6123, .known 503), (6013, .known 495), (6013, .known 479),
  (6013, .known 447), (6234, .known 383), (6234, .known 255), (3883, .fixed 127 true), (42026, .fixed 415 false),
  (42026, .fixed 431 false), (42026, .fixed 463 false), (138000, .fixed 399 true)]

def nineOuterRepairCase142_1 : NineOuterCase nineOuterRepairShape142 where
  d := 127
  a := (some 399)
  proof := .leaf nineOuterRepairLP142_1 (lpPass_from_nineFast nineOuterRepairShape142 (shapeKnown 9 nineOuterRepairShape142)
    (outerFixed nineOuterRepairShape142 127 (some 399)) nineOuterRepairLP142_1 nineOuterRepairMask142 nineOuterRepairMask142OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
