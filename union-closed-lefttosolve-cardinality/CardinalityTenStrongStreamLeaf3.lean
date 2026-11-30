import CardinalityTenStrongStreamBase
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strongStreamFixed3 : List (ℕ×Bool) := [(15,false), (23,false), (39,false), (71,false), (135,false), (263,false), (519,false), (27,false), (43,false), (75,false), (139,false), (267,false), (523,false), (51,false), (83,false), (147,false), (275,false), (531,false), (99,false), (163,false), (291,false), (547,false), (195,false), (323,false), (579,false), (387,false), (643,false), (771,false), (29,false), (45,false), (77,false), (141,false), (269,false), (525,false), (53,false), (85,false), (149,false), (277,false), (533,false), (101,false), (165,false), (293,false), (549,false), (197,false), (325,false), (581,false), (389,false), (645,false), (773,false), (57,false), (89,false), (153,false), (281,false), (537,false), (105,false), (169,false), (297,false), (553,false), (201,false), (329,false), (585,false), (393,false), (649,false), (777,false), (113,false), (177,false), (305,false), (561,false), (209,false), (337,false), (593,false), (401,false), (657,false), (785,false), (225,false), (353,false), (609,false), (417,false), (673,false), (801,false), (449,false), (705,false), (833,false), (897,false), (30,false), (46,false), (78,false), (142,false), (270,false), (526,false), (54,false), (86,false), (150,false), (278,false), (534,false), (102,false), (166,false), (294,false), (550,false), (198,false), (326,false), (582,false), (390,false), (646,false), (774,false), (58,false), (90,false), (154,false), (282,false), (538,false), (106,false), (170,false), (298,false), (554,false), (202,false), (330,false), (586,false), (394,false), (650,false), (778,false), (114,false), (178,false), (306,false), (562,false), (210,false), (338,false), (594,false), (402,false), (658,false), (786,false), (226,false), (354,false), (610,false), (418,false), (674,false), (802,false), (450,false), (706,false), (834,false), (898,false), (60,false), (92,false), (156,false), (284,false), (540,false), (108,false), (172,false), (300,false), (556,false), (204,false), (332,false), (588,false), (396,false), (652,false), (780,false), (116,false), (180,false), (308,false), (564,false), (212,false), (340,false), (596,false), (404,false), (660,false), (788,false), (228,false), (356,false), (612,false), (420,false), (676,false), (804,false), (452,false), (708,false), (836,false), (900,false), (120,false), (184,false), (312,false), (568,false), (216,false), (344,false), (600,false), (408,false), (664,false), (792,false), (232,false), (360,false), (616,false), (424,false), (680,false), (808,false), (456,false), (712,false), (840,false), (904,false), (240,false), (368,false), (624,false), (432,false), (688,false), (816,false), (464,false), (720,false), (848,false), (912,false), (480,false), (736,false), (864,false), (928,false), (960,false), (31,false), (47,false), (79,false), (143,false), (271,false), (527,false), (55,false), (87,false), (151,false), (279,false), (535,false), (103,false), (167,false), (295,false), (551,false), (199,false), (327,false), (583,false), (391,false), (647,false), (775,false), (59,false), (91,false), (155,false), (283,false), (539,false), (107,false), (171,false), (299,false), (555,false), (203,false), (331,false), (587,false), (395,false), (651,false), (779,false), (115,false), (179,false), (307,false), (563,false), (211,false), (339,false), (595,false), (403,false), (659,false), (787,false), (227,false), (355,false), (611,false), (419,false), (675,false), (803,false), (451,false), (707,false), (835,false), (899,false), (61,false), (93,false), (157,false), (285,false), (541,false), (109,false), (173,false), (301,false), (557,false), (205,false), (333,false), (589,false), (397,false), (653,false), (781,false), (117,false), (181,false), (309,false), (565,false), (213,false), (341,false), (597,false), (405,false), (661,false), (789,false), (229,false), (357,false), (613,false), (421,false), (677,false), (805,false), (453,false), (709,false), (837,false), (901,false), (121,false), (185,false), (313,false), (569,false), (217,false), (345,false), (601,false), (409,false), (665,false), (793,false), (233,false), (361,false), (617,false), (425,false), (681,false), (809,false), (457,false), (713,false), (841,false), (905,false), (241,false), (369,false), (625,false), (433,false), (689,false), (817,false), (465,false), (721,false), (849,false), (913,false), (481,false), (737,false), (865,false), (929,false), (961,false), (62,false), (94,false), (158,false), (286,false), (542,false), (110,false), (174,false), (302,false), (558,false), (206,false), (334,false), (590,false), (398,false), (654,false), (782,false), (118,false), (182,false), (310,false), (566,false), (214,false), (342,false), (598,false), (406,false), (662,false), (790,false), (230,false), (358,false), (614,false), (422,false), (678,false), (806,false), (454,false), (710,false), (838,false), (902,false), (122,false), (186,false), (314,false), (570,false), (218,false), (346,false), (602,false), (410,false), (666,false), (794,false), (234,false), (362,false), (618,false), (426,false), (682,false), (810,false), (458,false), (714,false), (842,false), (906,false), (242,false), (370,false), (626,false), (434,false), (690,false), (818,false), (466,false), (722,false), (850,false), (914,false), (482,false), (738,false), (866,false), (930,false), (962,false), (124,false), (188,false), (316,false), (572,false), (220,false), (348,false), (604,false), (412,false), (668,false), (796,false), (236,false), (364,false), (620,false), (428,false), (684,false), (812,false), (460,false), (716,false), (844,false), (908,false), (244,false), (372,false), (628,false), (436,false), (692,false), (820,false), (468,false), (724,false), (852,false), (916,false), (484,false), (740,false), (868,false), (932,false), (964,false), (248,false), (376,false), (632,false), (440,false), (696,false), (824,false), (472,false), (728,false), (856,false), (920,false), (488,false), (744,false), (872,false), (936,false), (968,false), (496,false), (752,false), (880,false), (944,false), (976,false), (992,false)]
private def strongStreamCombo3 : StrongLPCombo 10 := [
  (71, .base (.unit 0)),
  (40, .clique 15 [14, 13, 11, 7]),
  (23, .clique 23 [22, 21, 19, 7]),
  (22, .clique 29 [28, 25, 21, 13]),
  (6, .clique 43 [42, 41, 35, 11]),
  (35, .clique 45 [44, 41, 37, 13]),
  (6, .clique 46 [44, 42, 38, 14]),
  (2, .clique 54 [52, 50, 38, 22]),
  (13, .clique 57 [56, 49, 41, 25]),
  (87, .clique 58 [56, 50, 42, 26]),
  (27, .clique 71 [70, 69, 67, 7]),
  (28, .clique 77 [76, 73, 69, 13]),
  (16, .clique 83 [82, 81, 67, 19]),
  (28, .clique 86 [84, 82, 70, 22]),
  (34, .clique 89 [88, 81, 73, 25]),
  (18, .clique 92 [88, 84, 76, 28]),
  (94, .clique 99 [98, 97, 67, 35]),
  (46, .clique 101 [100, 97, 69, 37]),
  (46, .clique 108 [104, 100, 76, 44]),
  (11, .clique 113 [112, 97, 81, 49]),
  (47, .clique 116 [112, 100, 84, 52]),
  (27, .clique 135 [134, 133, 131, 7]),
  (24, .clique 141 [140, 137, 133, 13]),
  (64, .clique 142 [140, 138, 134, 14]),
  (44, .clique 147 [146, 145, 131, 19]),
  (55, .clique 149 [148, 145, 133, 21]),
  (13, .clique 156 [152, 148, 140, 28]),
  (55, .clique 166 [164, 162, 134, 38]),
  (83, .clique 169 [168, 161, 137, 41]),
  (27, .clique 180 [176, 164, 148, 52]),
  (2, .clique 195 [194, 193, 131, 67]),
  (2, .clique 197 [196, 193, 133, 69]),
  (5, .clique 198 [196, 194, 134, 70]),
  (37, .clique 201 [200, 193, 137, 73]),
  (87, .clique 202 [200, 194, 138, 74]),
  (13, .clique 204 [200, 196, 140, 76]),
  (5, .clique 212 [208, 196, 148, 84]),
  (13, .clique 216 [208, 200, 152, 88]),
  (57, .clique 226 [224, 194, 162, 98]),
  (12, .clique 228 [224, 196, 164, 100]),
  (42, .clique 240 [224, 208, 176, 112]),
  (35, .clique 263 [262, 261, 259, 7]),
  (2, .clique 269 [268, 265, 261, 13]),
  (41, .clique 270 [268, 266, 262, 14]),
  (6, .clique 275 [274, 273, 259, 19]),
  (36, .clique 278 [276, 274, 262, 22]),
  (31, .clique 281 [280, 273, 265, 25]),
  (29, .clique 291 [290, 289, 259, 35]),
  (24, .clique 293 [292, 289, 261, 37]),
  (39, .clique 294 [292, 290, 262, 38]),
  (13, .clique 297 [296, 289, 265, 41]),
  (33, .clique 298 [296, 290, 266, 42]),
  (64, .clique 300 [296, 292, 268, 44]),
  (5, .clique 305 [304, 289, 273, 49]),
  (11, .clique 306 [304, 290, 274, 50]),
  (24, .clique 308 [304, 292, 276, 52]),
  (1, .clique 323 [322, 321, 259, 67]),
  (37, .clique 325 [324, 321, 261, 69]),
  (52, .clique 329 [328, 321, 265, 73]),
  (64, .clique 330 [328, 322, 266, 74]),
  (40, .clique 337 [336, 321, 273, 81]),
  (47, .clique 338 [336, 322, 274, 82]),
  (35, .clique 360 [352, 328, 296, 104]),
  (77, .clique 387 [386, 385, 259, 131]),
  (6, .clique 393 [392, 385, 265, 137]),
  (11, .clique 396 [392, 388, 268, 140]),
  (69, .clique 408 [400, 392, 280, 152]),
  (68, .clique 417 [416, 385, 289, 161]),
  (9, .clique 418 [416, 386, 290, 162]),
  (6, .clique 424 [416, 392, 296, 168]),
  (31, .clique 432 [416, 400, 304, 176]),
  (114, .clique 452 [448, 388, 324, 196]),
  (37, .clique 480 [448, 416, 352, 224]),
  (105, .clique 523 [522, 521, 515, 11]),
  (11, .clique 531 [530, 529, 515, 19]),
  (11, .clique 534 [532, 530, 518, 22]),
  (13, .clique 538 [536, 530, 522, 26]),
  (47, .clique 540 [536, 532, 524, 28]),
  (22, .clique 547 [546, 545, 515, 35]),
  (46, .clique 549 [548, 545, 517, 37]),
  (48, .clique 550 [548, 546, 518, 38]),
  (19, .clique 554 [552, 546, 522, 42]),
  (71, .clique 561 [560, 545, 529, 49]),
  (11, .clique 579 [578, 577, 515, 67]),
  (11, .clique 581 [580, 577, 517, 69]),
  (92, .clique 582 [580, 578, 518, 70]),
  (46, .clique 588 [584, 580, 524, 76]),
  (9, .clique 594 [592, 578, 530, 82]),
  (2, .clique 596 [592, 580, 532, 84]),
  (35, .clique 600 [592, 584, 536, 88]),
  (70, .clique 616 [608, 584, 552, 104]),
  (42, .clique 645 [644, 641, 517, 133]),
  (26, .clique 652 [648, 644, 524, 140]),
  (55, .clique 658 [656, 642, 530, 146]),
  (5, .clique 664 [656, 648, 536, 152]),
  (30, .clique 674 [672, 642, 546, 162]),
  (57, .clique 676 [672, 644, 548, 164]),
  (62, .clique 680 [672, 648, 552, 168]),
  (109, .clique 705 [704, 641, 577, 193]),
  (40, .clique 720 [704, 656, 592, 208]),
  (2, .clique 736 [704, 672, 608, 224]),
  (2, .clique 771 [770, 769, 515, 259]),
  (52, .clique 773 [772, 769, 517, 261]),
  (46, .clique 777 [776, 769, 521, 265]),
  (13, .clique 778 [776, 770, 522, 266]),
  (33, .clique 780 [776, 772, 524, 268]),
  (18, .clique 785 [784, 769, 529, 273]),
  (40, .clique 788 [784, 772, 532, 276]),
  (12, .clique 801 [800, 769, 545, 289]),
  (31, .clique 802 [800, 770, 546, 290]),
  (29, .clique 816 [800, 784, 560, 304]),
  (20, .clique 833 [832, 769, 577, 321]),
  (39, .clique 834 [832, 770, 578, 322]),
  (13, .clique 848 [832, 784, 592, 336]),
  (79, .clique 864 [832, 800, 608, 352]),
  (65, .clique 898 [896, 770, 642, 386]),
  (27, .clique 900 [896, 772, 644, 388]),
  (59, .clique 904 [896, 776, 648, 392]),
  (6, .base (.score 0)),
  (6, .base (.score 1)),
  (6, .base (.score 2)),
  (6, .base (.score 3)),
  (14, .base (.score 4)),
  (6, .base (.score 5)),
  (6, .base (.score 6)),
  (6, .base (.score 7)),
  (6, .base (.score 8)),
  (6, .base (.score 9)),
  (714, .base (.known 1023)),
  (521, .base (.known 1022)),
  (521, .base (.known 1021)),
  (521, .base (.known 1019)),
  (521, .base (.known 1015)),
  (382, .base (.known 1007)),
  (521, .base (.known 991)),
  (521, .base (.known 959)),
  (521, .base (.known 895)),
  (521, .base (.known 767)),
  (521, .base (.known 511)),
  (244, .base (.fixed 15 false)),
  (121, .base (.fixed 23 false)),
  (52, .base (.fixed 27 false)),
  (118, .base (.fixed 29 false)),
  (52, .base (.fixed 30 false)),
  (124, .base (.fixed 39 false)),
  (142, .base (.fixed 43 false)),
  (229, .base (.fixed 45 false)),
  (142, .base (.fixed 46 false)),
  (78, .base (.fixed 47 false)),
  (52, .base (.fixed 51 false)),
  (52, .base (.fixed 53 false)),
  (58, .base (.fixed 54 false)),
  (91, .base (.fixed 57 false)),
  (313, .base (.fixed 58 false)),
  (52, .base (.fixed 60 false)),
  (205, .base (.fixed 71 false)),
  (124, .base (.fixed 75 false)),
  (208, .base (.fixed 77 false)),
  (124, .base (.fixed 78 false)),
  (78, .base (.fixed 79 false)),
  (100, .base (.fixed 83 false)),
  (52, .base (.fixed 85 false)),
  (136, .base (.fixed 86 false)),
  (154, .base (.fixed 89 false)),
  (52, .base (.fixed 90 false)),
  (106, .base (.fixed 92 false)),
  (406, .base (.fixed 99 false)),
  (262, .base (.fixed 101 false)),
  (124, .base (.fixed 102 false)),
  (78, .base (.fixed 103 false)),
  (124, .base (.fixed 105 false)),
  (124, .base (.fixed 106 false)),
  (78, .base (.fixed 107 false)),
  (262, .base (.fixed 108 false)),
  (78, .base (.fixed 109 false)),
  (78, .base (.fixed 110 false)),
  (85, .base (.fixed 113 false)),
  (52, .base (.fixed 114 false)),
  (193, .base (.fixed 116 false)),
  (52, .base (.fixed 120 false)),
  (205, .base (.fixed 135 false)),
  (124, .base (.fixed 139 false)),
  (196, .base (.fixed 141 false)),
  (316, .base (.fixed 142 false)),
  (78, .base (.fixed 143 false)),
  (184, .base (.fixed 147 false)),
  (217, .base (.fixed 149 false)),
  (52, .base (.fixed 150 false)),
  (52, .base (.fixed 153 false)),
  (52, .base (.fixed 154 false)),
  (91, .base (.fixed 156 false)),
  (124, .base (.fixed 163 false)),
  (124, .base (.fixed 165 false)),
  (289, .base (.fixed 166 false)),
  (78, .base (.fixed 167 false)),
  (373, .base (.fixed 169 false)),
  (124, .base (.fixed 170 false)),
  (78, .base (.fixed 171 false)),
  (124, .base (.fixed 172 false)),
  (78, .base (.fixed 173 false)),
  (78, .base (.fixed 174 false)),
  (52, .base (.fixed 177 false)),
  (52, .base (.fixed 178 false)),
  (133, .base (.fixed 180 false)),
  (52, .base (.fixed 184 false)),
  (130, .base (.fixed 195 false)),
  (130, .base (.fixed 197 false)),
  (139, .base (.fixed 198 false)),
  (78, .base (.fixed 199 false)),
  (235, .base (.fixed 201 false)),
  (385, .base (.fixed 202 false)),
  (78, .base (.fixed 203 false)),
  (163, .base (.fixed 204 false)),
  (78, .base (.fixed 205 false)),
  (78, .base (.fixed 206 false)),
  (52, .base (.fixed 209 false)),
  (52, .base (.fixed 210 false)),
  (67, .base (.fixed 212 false)),
  (91, .base (.fixed 216 false)),
  (124, .base (.fixed 225 false)),
  (295, .base (.fixed 226 false)),
  (78, .base (.fixed 227 false)),
  (160, .base (.fixed 228 false)),
  (78, .base (.fixed 229 false)),
  (78, .base (.fixed 230 false)),
  (124, .base (.fixed 232 false)),
  (78, .base (.fixed 233 false)),
  (78, .base (.fixed 234 false)),
  (78, .base (.fixed 236 false)),
  (178, .base (.fixed 240 false)),
  (229, .base (.fixed 263 false)),
  (124, .base (.fixed 267 false)),
  (130, .base (.fixed 269 false)),
  (247, .base (.fixed 270 false)),
  (78, .base (.fixed 271 false)),
  (70, .base (.fixed 275 false)),
  (52, .base (.fixed 277 false)),
  (160, .base (.fixed 278 false)),
  (145, .base (.fixed 281 false)),
  (52, .base (.fixed 282 false)),
  (52, .base (.fixed 284 false)),
  (211, .base (.fixed 291 false)),
  (196, .base (.fixed 293 false)),
  (241, .base (.fixed 294 false)),
  (78, .base (.fixed 295 false)),
  (163, .base (.fixed 297 false)),
  (223, .base (.fixed 298 false)),
  (78, .base (.fixed 299 false)),
  (316, .base (.fixed 300 false)),
  (78, .base (.fixed 301 false)),
  (78, .base (.fixed 302 false)),
  (67, .base (.fixed 305 false)),
  (85, .base (.fixed 306 false)),
  (124, .base (.fixed 308 false)),
  (52, .base (.fixed 312 false)),
  (127, .base (.fixed 323 false)),
  (235, .base (.fixed 325 false)),
  (124, .base (.fixed 326 false)),
  (78, .base (.fixed 327 false)),
  (280, .base (.fixed 329 false)),
  (316, .base (.fixed 330 false)),
  (78, .base (.fixed 331 false)),
  (124, .base (.fixed 332 false)),
  (78, .base (.fixed 333 false)),
  (78, .base (.fixed 334 false)),
  (172, .base (.fixed 337 false)),
  (193, .base (.fixed 338 false)),
  (52, .base (.fixed 340 false)),
  (52, .base (.fixed 344 false)),
  (124, .base (.fixed 353 false)),
  (124, .base (.fixed 354 false)),
  (78, .base (.fixed 355 false)),
  (124, .base (.fixed 356 false)),
  (78, .base (.fixed 357 false)),
  (78, .base (.fixed 358 false)),
  (229, .base (.fixed 360 false)),
  (78, .base (.fixed 361 false)),
  (78, .base (.fixed 362 false)),
  (78, .base (.fixed 364 false)),
  (52, .base (.fixed 368 false)),
  (355, .base (.fixed 387 false)),
  (124, .base (.fixed 389 false)),
  (124, .base (.fixed 390 false)),
  (78, .base (.fixed 391 false)),
  (142, .base (.fixed 393 false)),
  (124, .base (.fixed 394 false)),
  (78, .base (.fixed 395 false)),
  (157, .base (.fixed 396 false)),
  (78, .base (.fixed 397 false)),
  (78, .base (.fixed 398 false)),
  (52, .base (.fixed 401 false)),
  (52, .base (.fixed 402 false)),
  (52, .base (.fixed 404 false)),
  (259, .base (.fixed 408 false)),
  (328, .base (.fixed 417 false)),
  (151, .base (.fixed 418 false)),
  (78, .base (.fixed 419 false)),
  (124, .base (.fixed 420 false)),
  (78, .base (.fixed 421 false)),
  (78, .base (.fixed 422 false)),
  (142, .base (.fixed 424 false)),
  (78, .base (.fixed 425 false)),
  (78, .base (.fixed 426 false)),
  (78, .base (.fixed 428 false)),
  (145, .base (.fixed 432 false)),
  (124, .base (.fixed 449 false)),
  (124, .base (.fixed 450 false)),
  (78, .base (.fixed 451 false)),
  (466, .base (.fixed 452 false)),
  (78, .base (.fixed 453 false)),
  (78, .base (.fixed 454 false)),
  (124, .base (.fixed 456 false)),
  (78, .base (.fixed 457 false)),
  (78, .base (.fixed 458 false)),
  (78, .base (.fixed 460 false)),
  (52, .base (.fixed 464 false)),
  (235, .base (.fixed 480 false)),
  (78, .base (.fixed 481 false)),
  (78, .base (.fixed 482 false)),
  (78, .base (.fixed 484 false)),
  (78, .base (.fixed 488 false)),
  (124, .base (.fixed 519 false)),
  (439, .base (.fixed 523 false)),
  (124, .base (.fixed 525 false)),
  (124, .base (.fixed 526 false)),
  (78, .base (.fixed 527 false)),
  (85, .base (.fixed 531 false)),
  (52, .base (.fixed 533 false)),
  (85, .base (.fixed 534 false)),
  (52, .base (.fixed 537 false)),
  (91, .base (.fixed 538 false)),
  (193, .base (.fixed 540 false)),
  (190, .base (.fixed 547 false)),
  (262, .base (.fixed 549 false)),
  (268, .base (.fixed 550 false)),
  (78, .base (.fixed 551 false)),
  (124, .base (.fixed 553 false)),
  (181, .base (.fixed 554 false)),
  (78, .base (.fixed 555 false)),
  (124, .base (.fixed 556 false)),
  (78, .base (.fixed 557 false)),
  (78, .base (.fixed 558 false)),
  (265, .base (.fixed 561 false)),
  (52, .base (.fixed 562 false)),
  (52, .base (.fixed 564 false)),
  (52, .base (.fixed 568 false)),
  (157, .base (.fixed 579 false)),
  (157, .base (.fixed 581 false)),
  (400, .base (.fixed 582 false)),
  (78, .base (.fixed 583 false)),
  (124, .base (.fixed 585 false)),
  (124, .base (.fixed 586 false)),
  (78, .base (.fixed 587 false)),
  (262, .base (.fixed 588 false)),
  (78, .base (.fixed 589 false)),
  (78, .base (.fixed 590 false)),
  (52, .base (.fixed 593 false)),
  (79, .base (.fixed 594 false)),
  (58, .base (.fixed 596 false)),
  (157, .base (.fixed 600 false)),
  (124, .base (.fixed 609 false)),
  (124, .base (.fixed 610 false)),
  (78, .base (.fixed 611 false)),
  (124, .base (.fixed 612 false)),
  (78, .base (.fixed 613 false)),
  (78, .base (.fixed 614 false)),
  (334, .base (.fixed 616 false)),
  (78, .base (.fixed 617 false)),
  (78, .base (.fixed 618 false)),
  (78, .base (.fixed 620 false)),
  (52, .base (.fixed 624 false)),
  (124, .base (.fixed 643 false)),
  (250, .base (.fixed 645 false)),
  (124, .base (.fixed 646 false)),
  (78, .base (.fixed 647 false)),
  (124, .base (.fixed 649 false)),
  (124, .base (.fixed 650 false)),
  (78, .base (.fixed 651 false)),
  (202, .base (.fixed 652 false)),
  (78, .base (.fixed 653 false)),
  (78, .base (.fixed 654 false)),
  (52, .base (.fixed 657 false)),
  (217, .base (.fixed 658 false)),
  (52, .base (.fixed 660 false)),
  (67, .base (.fixed 664 false)),
  (124, .base (.fixed 673 false)),
  (214, .base (.fixed 674 false)),
  (78, .base (.fixed 675 false)),
  (295, .base (.fixed 676 false)),
  (78, .base (.fixed 677 false)),
  (78, .base (.fixed 678 false)),
  (310, .base (.fixed 680 false)),
  (78, .base (.fixed 681 false)),
  (78, .base (.fixed 682 false)),
  (78, .base (.fixed 684 false)),
  (52, .base (.fixed 688 false)),
  (451, .base (.fixed 705 false)),
  (124, .base (.fixed 706 false)),
  (78, .base (.fixed 707 false)),
  (124, .base (.fixed 708 false)),
  (78, .base (.fixed 709 false)),
  (78, .base (.fixed 710 false)),
  (124, .base (.fixed 712 false)),
  (78, .base (.fixed 713 false)),
  (78, .base (.fixed 714 false)),
  (78, .base (.fixed 716 false)),
  (172, .base (.fixed 720 false)),
  (130, .base (.fixed 736 false)),
  (78, .base (.fixed 737 false)),
  (78, .base (.fixed 738 false)),
  (78, .base (.fixed 740 false)),
  (78, .base (.fixed 744 false)),
  (130, .base (.fixed 771 false)),
  (280, .base (.fixed 773 false)),
  (124, .base (.fixed 774 false)),
  (78, .base (.fixed 775 false)),
  (262, .base (.fixed 777 false)),
  (163, .base (.fixed 778 false)),
  (78, .base (.fixed 779 false)),
  (223, .base (.fixed 780 false)),
  (78, .base (.fixed 781 false)),
  (78, .base (.fixed 782 false)),
  (106, .base (.fixed 785 false)),
  (52, .base (.fixed 786 false)),
  (172, .base (.fixed 788 false)),
  (52, .base (.fixed 792 false)),
  (160, .base (.fixed 801 false)),
  (217, .base (.fixed 802 false)),
  (78, .base (.fixed 803 false)),
  (124, .base (.fixed 804 false)),
  (78, .base (.fixed 805 false)),
  (78, .base (.fixed 806 false)),
  (124, .base (.fixed 808 false)),
  (78, .base (.fixed 809 false)),
  (78, .base (.fixed 810 false)),
  (78, .base (.fixed 812 false)),
  (139, .base (.fixed 816 false)),
  (184, .base (.fixed 833 false)),
  (241, .base (.fixed 834 false)),
  (78, .base (.fixed 835 false)),
  (124, .base (.fixed 836 false)),
  (78, .base (.fixed 837 false)),
  (78, .base (.fixed 838 false)),
  (124, .base (.fixed 840 false)),
  (78, .base (.fixed 841 false)),
  (78, .base (.fixed 842 false)),
  (78, .base (.fixed 844 false)),
  (91, .base (.fixed 848 false)),
  (361, .base (.fixed 864 false)),
  (78, .base (.fixed 865 false)),
  (78, .base (.fixed 866 false)),
  (78, .base (.fixed 868 false)),
  (78, .base (.fixed 872 false)),
  (124, .base (.fixed 897 false)),
  (319, .base (.fixed 898 false)),
  (78, .base (.fixed 899 false)),
  (205, .base (.fixed 900 false)),
  (78, .base (.fixed 901 false)),
  (78, .base (.fixed 902 false)),
  (301, .base (.fixed 904 false)),
  (78, .base (.fixed 905 false)),
  (78, .base (.fixed 906 false)),
  (78, .base (.fixed 908 false)),
  (52, .base (.fixed 912 false)),
  (124, .base (.fixed 928 false)),
  (78, .base (.fixed 929 false)),
  (78, .base (.fixed 930 false)),
  (78, .base (.fixed 932 false)),
  (78, .base (.fixed 936 false)),
  (124, .base (.fixed 960 false)),
  (78, .base (.fixed 961 false)),
  (78, .base (.fixed 962 false)),
  (78, .base (.fixed 964 false)),
  (78, .base (.fixed 968 false)),
  (78, .base (.fixed 992 false))
]
private def strongStreamChunks3 : List ℤ := [0, 0, 0, 0, 0, 0, -8, 0, 0, 0, -8, 0, -8, 0, -32, 0, 0, 0, -8, 0, -8, 0, -32, 0, -8, 0, -32, 0, -32, 0, -48, -23, 0, 0, -8, 0, -8, 0, -32, 0, -8, 0, -32, 0, -32, 0, -48, -23, -8, 0, -32, 0, -32, 0, -48, -23, -32, 0, -48, -23, -48, -23, -68, -126]
private theorem strongStreamChunks3_0 : strongCachedChunk strongStreamMask strongStreamCombo3 0 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_1 : strongCachedChunk strongStreamMask strongStreamCombo3 1 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_2 : strongCachedChunk strongStreamMask strongStreamCombo3 2 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_3 : strongCachedChunk strongStreamMask strongStreamCombo3 3 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_4 : strongCachedChunk strongStreamMask strongStreamCombo3 4 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_5 : strongCachedChunk strongStreamMask strongStreamCombo3 5 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_6 : strongCachedChunk strongStreamMask strongStreamCombo3 6 = (-8:ℤ) := by decide +kernel
private theorem strongStreamChunks3_7 : strongCachedChunk strongStreamMask strongStreamCombo3 7 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_8 : strongCachedChunk strongStreamMask strongStreamCombo3 8 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_9 : strongCachedChunk strongStreamMask strongStreamCombo3 9 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_10 : strongCachedChunk strongStreamMask strongStreamCombo3 10 = (-8:ℤ) := by decide +kernel
private theorem strongStreamChunks3_11 : strongCachedChunk strongStreamMask strongStreamCombo3 11 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_12 : strongCachedChunk strongStreamMask strongStreamCombo3 12 = (-8:ℤ) := by decide +kernel
private theorem strongStreamChunks3_13 : strongCachedChunk strongStreamMask strongStreamCombo3 13 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_14 : strongCachedChunk strongStreamMask strongStreamCombo3 14 = (-32:ℤ) := by decide +kernel
private theorem strongStreamChunks3_15 : strongCachedChunk strongStreamMask strongStreamCombo3 15 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_16 : strongCachedChunk strongStreamMask strongStreamCombo3 16 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_17 : strongCachedChunk strongStreamMask strongStreamCombo3 17 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_18 : strongCachedChunk strongStreamMask strongStreamCombo3 18 = (-8:ℤ) := by decide +kernel
private theorem strongStreamChunks3_19 : strongCachedChunk strongStreamMask strongStreamCombo3 19 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_20 : strongCachedChunk strongStreamMask strongStreamCombo3 20 = (-8:ℤ) := by decide +kernel
private theorem strongStreamChunks3_21 : strongCachedChunk strongStreamMask strongStreamCombo3 21 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_22 : strongCachedChunk strongStreamMask strongStreamCombo3 22 = (-32:ℤ) := by decide +kernel
private theorem strongStreamChunks3_23 : strongCachedChunk strongStreamMask strongStreamCombo3 23 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_24 : strongCachedChunk strongStreamMask strongStreamCombo3 24 = (-8:ℤ) := by decide +kernel
private theorem strongStreamChunks3_25 : strongCachedChunk strongStreamMask strongStreamCombo3 25 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_26 : strongCachedChunk strongStreamMask strongStreamCombo3 26 = (-32:ℤ) := by decide +kernel
private theorem strongStreamChunks3_27 : strongCachedChunk strongStreamMask strongStreamCombo3 27 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_28 : strongCachedChunk strongStreamMask strongStreamCombo3 28 = (-32:ℤ) := by decide +kernel
private theorem strongStreamChunks3_29 : strongCachedChunk strongStreamMask strongStreamCombo3 29 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_30 : strongCachedChunk strongStreamMask strongStreamCombo3 30 = (-48:ℤ) := by decide +kernel
private theorem strongStreamChunks3_31 : strongCachedChunk strongStreamMask strongStreamCombo3 31 = (-23:ℤ) := by decide +kernel
private theorem strongStreamChunks3_32 : strongCachedChunk strongStreamMask strongStreamCombo3 32 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_33 : strongCachedChunk strongStreamMask strongStreamCombo3 33 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_34 : strongCachedChunk strongStreamMask strongStreamCombo3 34 = (-8:ℤ) := by decide +kernel
private theorem strongStreamChunks3_35 : strongCachedChunk strongStreamMask strongStreamCombo3 35 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_36 : strongCachedChunk strongStreamMask strongStreamCombo3 36 = (-8:ℤ) := by decide +kernel
private theorem strongStreamChunks3_37 : strongCachedChunk strongStreamMask strongStreamCombo3 37 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_38 : strongCachedChunk strongStreamMask strongStreamCombo3 38 = (-32:ℤ) := by decide +kernel
private theorem strongStreamChunks3_39 : strongCachedChunk strongStreamMask strongStreamCombo3 39 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_40 : strongCachedChunk strongStreamMask strongStreamCombo3 40 = (-8:ℤ) := by decide +kernel
private theorem strongStreamChunks3_41 : strongCachedChunk strongStreamMask strongStreamCombo3 41 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_42 : strongCachedChunk strongStreamMask strongStreamCombo3 42 = (-32:ℤ) := by decide +kernel
private theorem strongStreamChunks3_43 : strongCachedChunk strongStreamMask strongStreamCombo3 43 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_44 : strongCachedChunk strongStreamMask strongStreamCombo3 44 = (-32:ℤ) := by decide +kernel
private theorem strongStreamChunks3_45 : strongCachedChunk strongStreamMask strongStreamCombo3 45 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_46 : strongCachedChunk strongStreamMask strongStreamCombo3 46 = (-48:ℤ) := by decide +kernel
private theorem strongStreamChunks3_47 : strongCachedChunk strongStreamMask strongStreamCombo3 47 = (-23:ℤ) := by decide +kernel
private theorem strongStreamChunks3_48 : strongCachedChunk strongStreamMask strongStreamCombo3 48 = (-8:ℤ) := by decide +kernel
private theorem strongStreamChunks3_49 : strongCachedChunk strongStreamMask strongStreamCombo3 49 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_50 : strongCachedChunk strongStreamMask strongStreamCombo3 50 = (-32:ℤ) := by decide +kernel
private theorem strongStreamChunks3_51 : strongCachedChunk strongStreamMask strongStreamCombo3 51 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_52 : strongCachedChunk strongStreamMask strongStreamCombo3 52 = (-32:ℤ) := by decide +kernel
private theorem strongStreamChunks3_53 : strongCachedChunk strongStreamMask strongStreamCombo3 53 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_54 : strongCachedChunk strongStreamMask strongStreamCombo3 54 = (-48:ℤ) := by decide +kernel
private theorem strongStreamChunks3_55 : strongCachedChunk strongStreamMask strongStreamCombo3 55 = (-23:ℤ) := by decide +kernel
private theorem strongStreamChunks3_56 : strongCachedChunk strongStreamMask strongStreamCombo3 56 = (-32:ℤ) := by decide +kernel
private theorem strongStreamChunks3_57 : strongCachedChunk strongStreamMask strongStreamCombo3 57 = (0:ℤ) := by decide +kernel
private theorem strongStreamChunks3_58 : strongCachedChunk strongStreamMask strongStreamCombo3 58 = (-48:ℤ) := by decide +kernel
private theorem strongStreamChunks3_59 : strongCachedChunk strongStreamMask strongStreamCombo3 59 = (-23:ℤ) := by decide +kernel
private theorem strongStreamChunks3_60 : strongCachedChunk strongStreamMask strongStreamCombo3 60 = (-48:ℤ) := by decide +kernel
private theorem strongStreamChunks3_61 : strongCachedChunk strongStreamMask strongStreamCombo3 61 = (-23:ℤ) := by decide +kernel
private theorem strongStreamChunks3_62 : strongCachedChunk strongStreamMask strongStreamCombo3 62 = (-68:ℤ) := by decide +kernel
private theorem strongStreamChunks3_63 : strongCachedChunk strongStreamMask strongStreamCombo3 63 = (-126:ℤ) := by decide +kernel
private theorem strongStreamChunks3_all : ∀ j : Fin 64, strongCachedChunk strongStreamMask strongStreamCombo3 j.val = strongStreamChunks3[j.val]! := by
  intro j
  fin_cases j
  · exact strongStreamChunks3_0
  · exact strongStreamChunks3_1
  · exact strongStreamChunks3_2
  · exact strongStreamChunks3_3
  · exact strongStreamChunks3_4
  · exact strongStreamChunks3_5
  · exact strongStreamChunks3_6
  · exact strongStreamChunks3_7
  · exact strongStreamChunks3_8
  · exact strongStreamChunks3_9
  · exact strongStreamChunks3_10
  · exact strongStreamChunks3_11
  · exact strongStreamChunks3_12
  · exact strongStreamChunks3_13
  · exact strongStreamChunks3_14
  · exact strongStreamChunks3_15
  · exact strongStreamChunks3_16
  · exact strongStreamChunks3_17
  · exact strongStreamChunks3_18
  · exact strongStreamChunks3_19
  · exact strongStreamChunks3_20
  · exact strongStreamChunks3_21
  · exact strongStreamChunks3_22
  · exact strongStreamChunks3_23
  · exact strongStreamChunks3_24
  · exact strongStreamChunks3_25
  · exact strongStreamChunks3_26
  · exact strongStreamChunks3_27
  · exact strongStreamChunks3_28
  · exact strongStreamChunks3_29
  · exact strongStreamChunks3_30
  · exact strongStreamChunks3_31
  · exact strongStreamChunks3_32
  · exact strongStreamChunks3_33
  · exact strongStreamChunks3_34
  · exact strongStreamChunks3_35
  · exact strongStreamChunks3_36
  · exact strongStreamChunks3_37
  · exact strongStreamChunks3_38
  · exact strongStreamChunks3_39
  · exact strongStreamChunks3_40
  · exact strongStreamChunks3_41
  · exact strongStreamChunks3_42
  · exact strongStreamChunks3_43
  · exact strongStreamChunks3_44
  · exact strongStreamChunks3_45
  · exact strongStreamChunks3_46
  · exact strongStreamChunks3_47
  · exact strongStreamChunks3_48
  · exact strongStreamChunks3_49
  · exact strongStreamChunks3_50
  · exact strongStreamChunks3_51
  · exact strongStreamChunks3_52
  · exact strongStreamChunks3_53
  · exact strongStreamChunks3_54
  · exact strongStreamChunks3_55
  · exact strongStreamChunks3_56
  · exact strongStreamChunks3_57
  · exact strongStreamChunks3_58
  · exact strongStreamChunks3_59
  · exact strongStreamChunks3_60
  · exact strongStreamChunks3_61
  · exact strongStreamChunks3_62
  · exact strongStreamChunks3_63
def strongStreamLeaf3 : StrongShapeUnsat 10 strongStreamShape strongStreamFixed3 := .leaf strongStreamCombo3
  (strongPass_from_cached_chunks strongStreamShape (shapeKnown 10 strongStreamShape) strongStreamFixed3 strongStreamCombo3
    strongStreamMask strongStreamMask_checked (fun j => strongStreamChunks3[j]!) (by decide +kernel) strongStreamChunks3_all (by decide +kernel))

#print axioms strongStreamLeaf3
end UnionClosedBoundary.FiniteMask
