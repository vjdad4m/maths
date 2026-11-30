import CardinalityFiniteStrongProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

def tenStrongOrbitShape501 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)]
def lpAssumes501_1 : List (ℕ×Bool) := [(31,false), (47,false), (79,false), (143,false), (271,false), (527,false), (55,false), (87,false), (151,false), (279,false), (535,false), (103,false), (167,false), (295,false), (551,false), (199,false), (327,false), (583,false), (391,false), (647,false), (775,false), (59,false), (91,false), (155,false), (283,false), (539,false), (107,false), (171,false), (299,false), (555,false), (203,false), (331,false), (587,false), (395,false), (651,false), (779,false), (115,false), (179,false), (307,false), (563,false), (211,false), (339,false), (595,false), (403,false), (659,false), (787,false), (227,false), (355,false), (611,false), (419,false), (675,false), (803,false), (451,false), (707,false), (835,false), (899,false), (61,false), (93,false), (157,false), (285,false), (541,false), (109,false), (173,false), (301,false), (557,false), (205,false), (333,false), (589,false), (397,false), (653,false), (781,false), (117,false), (181,false), (309,false), (565,false), (213,false), (341,false), (597,false), (405,false), (661,false), (789,false), (229,false), (357,false), (613,false), (421,false), (677,false), (805,false), (453,false), (709,false), (837,false), (901,false), (121,false), (185,false), (313,false), (569,false), (217,false), (345,false), (601,false), (409,false), (665,false), (793,false), (233,false), (361,false), (617,false), (425,false), (681,false), (809,false), (457,false), (713,false), (841,false), (905,false), (241,false), (369,false), (625,false), (433,false), (689,false), (817,false), (465,false), (721,false), (849,false), (913,false), (481,false), (737,false), (865,false), (929,false), (961,false), (62,false), (94,false), (158,false), (286,false), (542,false), (110,false), (174,false), (302,false), (558,false), (206,false), (334,false), (590,false), (398,false), (654,false), (782,false), (118,false), (182,false), (310,false), (566,false), (214,false), (342,false), (598,false), (406,false), (662,false), (790,false), (230,false), (358,false), (614,false), (422,false), (678,false), (806,false), (454,false), (710,false), (838,false), (902,false), (122,false), (186,false), (314,false), (570,false), (218,false), (346,false), (602,false), (410,false), (666,false), (794,false), (234,false), (362,false), (618,false), (426,false), (682,false), (810,false), (458,false), (714,false), (842,false), (906,false), (242,false), (370,false), (626,false), (434,false), (690,false), (818,false), (466,false), (722,false), (850,false), (914,false), (482,false), (738,false), (866,false), (930,false), (962,false), (124,false), (188,false), (316,false), (572,false), (220,false), (348,false), (604,false), (412,false), (668,false), (796,false), (236,false), (364,false), (620,false), (428,false), (684,false), (812,false), (460,false), (716,false), (844,false), (908,false), (244,false), (372,false), (628,false), (436,false), (692,false), (820,false), (468,false), (724,false), (852,false), (916,false), (484,false), (740,false), (868,false), (932,false), (964,false), (248,false), (376,false), (632,false), (440,false), (696,false), (824,false), (472,false), (728,false), (856,false), (920,false), (488,false), (744,false), (872,false), (936,false), (968,false), (496,false), (752,false), (880,false), (944,false), (976,false), (992,false)]
def lpWiress501_1_0 : List (ℕ×MaskRewire 10) := [
  (15,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (23,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9]),
  (39,[0, 1, 2, 4, 5, 3, 6, 7, 8, 9]),
  (71,[0, 1, 2, 4, 5, 6, 3, 7, 8, 9]),
  (135,[0, 1, 2, 4, 5, 6, 7, 3, 8, 9]),
  (263,[0, 1, 2, 4, 5, 6, 7, 8, 3, 9]),
  (519,[0, 1, 2, 4, 5, 6, 7, 8, 9, 3]),
  (27,[0, 1, 4, 2, 3, 5, 6, 7, 8, 9])
]
def lpWiress501_1_1 : List (ℕ×MaskRewire 10) := [
  (43,[0, 1, 4, 2, 5, 3, 6, 7, 8, 9]),
  (75,[0, 1, 4, 2, 5, 6, 3, 7, 8, 9]),
  (139,[0, 1, 4, 2, 5, 6, 7, 3, 8, 9]),
  (267,[0, 1, 4, 2, 5, 6, 7, 8, 3, 9]),
  (523,[0, 1, 4, 2, 5, 6, 7, 8, 9, 3]),
  (51,[0, 1, 4, 5, 2, 3, 6, 7, 8, 9]),
  (83,[0, 1, 4, 5, 2, 6, 3, 7, 8, 9]),
  (147,[0, 1, 4, 5, 2, 6, 7, 3, 8, 9])
]
def lpWiress501_1_2 : List (ℕ×MaskRewire 10) := [
  (275,[0, 1, 4, 5, 2, 6, 7, 8, 3, 9]),
  (531,[0, 1, 4, 5, 2, 6, 7, 8, 9, 3]),
  (99,[0, 1, 4, 5, 6, 2, 3, 7, 8, 9]),
  (163,[0, 1, 4, 5, 6, 2, 7, 3, 8, 9]),
  (291,[0, 1, 4, 5, 6, 2, 7, 8, 3, 9]),
  (547,[0, 1, 4, 5, 6, 2, 7, 8, 9, 3]),
  (195,[0, 1, 4, 5, 6, 7, 2, 3, 8, 9]),
  (323,[0, 1, 4, 5, 6, 7, 2, 8, 3, 9])
]
def lpWiress501_1_3 : List (ℕ×MaskRewire 10) := [
  (579,[0, 1, 4, 5, 6, 7, 2, 8, 9, 3]),
  (387,[0, 1, 4, 5, 6, 7, 8, 2, 3, 9]),
  (643,[0, 1, 4, 5, 6, 7, 8, 2, 9, 3]),
  (771,[0, 1, 4, 5, 6, 7, 8, 9, 2, 3]),
  (29,[0, 4, 1, 2, 3, 5, 6, 7, 8, 9]),
  (45,[0, 4, 1, 2, 5, 3, 6, 7, 8, 9]),
  (77,[0, 4, 1, 2, 5, 6, 3, 7, 8, 9]),
  (141,[0, 4, 1, 2, 5, 6, 7, 3, 8, 9])
]
def lpWiress501_1_4 : List (ℕ×MaskRewire 10) := [
  (269,[0, 4, 1, 2, 5, 6, 7, 8, 3, 9]),
  (525,[0, 4, 1, 2, 5, 6, 7, 8, 9, 3]),
  (53,[0, 4, 1, 5, 2, 3, 6, 7, 8, 9]),
  (85,[0, 4, 1, 5, 2, 6, 3, 7, 8, 9]),
  (149,[0, 4, 1, 5, 2, 6, 7, 3, 8, 9]),
  (277,[0, 4, 1, 5, 2, 6, 7, 8, 3, 9]),
  (533,[0, 4, 1, 5, 2, 6, 7, 8, 9, 3]),
  (101,[0, 4, 1, 5, 6, 2, 3, 7, 8, 9])
]
def lpWiress501_1_5 : List (ℕ×MaskRewire 10) := [
  (165,[0, 4, 1, 5, 6, 2, 7, 3, 8, 9]),
  (293,[0, 4, 1, 5, 6, 2, 7, 8, 3, 9]),
  (549,[0, 4, 1, 5, 6, 2, 7, 8, 9, 3]),
  (197,[0, 4, 1, 5, 6, 7, 2, 3, 8, 9]),
  (325,[0, 4, 1, 5, 6, 7, 2, 8, 3, 9]),
  (581,[0, 4, 1, 5, 6, 7, 2, 8, 9, 3]),
  (389,[0, 4, 1, 5, 6, 7, 8, 2, 3, 9]),
  (645,[0, 4, 1, 5, 6, 7, 8, 2, 9, 3])
]
def lpWiress501_1_6 : List (ℕ×MaskRewire 10) := [
  (773,[0, 4, 1, 5, 6, 7, 8, 9, 2, 3]),
  (57,[0, 4, 5, 1, 2, 3, 6, 7, 8, 9]),
  (89,[0, 4, 5, 1, 2, 6, 3, 7, 8, 9]),
  (153,[0, 4, 5, 1, 2, 6, 7, 3, 8, 9]),
  (281,[0, 4, 5, 1, 2, 6, 7, 8, 3, 9]),
  (537,[0, 4, 5, 1, 2, 6, 7, 8, 9, 3]),
  (105,[0, 4, 5, 1, 6, 2, 3, 7, 8, 9]),
  (169,[0, 4, 5, 1, 6, 2, 7, 3, 8, 9])
]
def lpWiress501_1_7 : List (ℕ×MaskRewire 10) := [
  (297,[0, 4, 5, 1, 6, 2, 7, 8, 3, 9]),
  (553,[0, 4, 5, 1, 6, 2, 7, 8, 9, 3]),
  (201,[0, 4, 5, 1, 6, 7, 2, 3, 8, 9]),
  (329,[0, 4, 5, 1, 6, 7, 2, 8, 3, 9]),
  (585,[0, 4, 5, 1, 6, 7, 2, 8, 9, 3]),
  (393,[0, 4, 5, 1, 6, 7, 8, 2, 3, 9]),
  (649,[0, 4, 5, 1, 6, 7, 8, 2, 9, 3]),
  (777,[0, 4, 5, 1, 6, 7, 8, 9, 2, 3])
]
def lpWiress501_1_8 : List (ℕ×MaskRewire 10) := [
  (113,[0, 4, 5, 6, 1, 2, 3, 7, 8, 9]),
  (177,[0, 4, 5, 6, 1, 2, 7, 3, 8, 9]),
  (305,[0, 4, 5, 6, 1, 2, 7, 8, 3, 9]),
  (561,[0, 4, 5, 6, 1, 2, 7, 8, 9, 3]),
  (209,[0, 4, 5, 6, 1, 7, 2, 3, 8, 9]),
  (337,[0, 4, 5, 6, 1, 7, 2, 8, 3, 9]),
  (593,[0, 4, 5, 6, 1, 7, 2, 8, 9, 3]),
  (401,[0, 4, 5, 6, 1, 7, 8, 2, 3, 9])
]
def lpWiress501_1_9 : List (ℕ×MaskRewire 10) := [
  (657,[0, 4, 5, 6, 1, 7, 8, 2, 9, 3]),
  (785,[0, 4, 5, 6, 1, 7, 8, 9, 2, 3]),
  (225,[0, 4, 5, 6, 7, 1, 2, 3, 8, 9]),
  (353,[0, 4, 5, 6, 7, 1, 2, 8, 3, 9]),
  (609,[0, 4, 5, 6, 7, 1, 2, 8, 9, 3]),
  (417,[0, 4, 5, 6, 7, 1, 8, 2, 3, 9]),
  (673,[0, 4, 5, 6, 7, 1, 8, 2, 9, 3]),
  (801,[0, 4, 5, 6, 7, 1, 8, 9, 2, 3])
]
def lpWiress501_1_10 : List (ℕ×MaskRewire 10) := [
  (449,[0, 4, 5, 6, 7, 8, 1, 2, 3, 9]),
  (705,[0, 4, 5, 6, 7, 8, 1, 2, 9, 3]),
  (833,[0, 4, 5, 6, 7, 8, 1, 9, 2, 3]),
  (897,[0, 4, 5, 6, 7, 8, 9, 1, 2, 3]),
  (30,[4, 0, 1, 2, 3, 5, 6, 7, 8, 9]),
  (46,[4, 0, 1, 2, 5, 3, 6, 7, 8, 9]),
  (78,[4, 0, 1, 2, 5, 6, 3, 7, 8, 9]),
  (142,[4, 0, 1, 2, 5, 6, 7, 3, 8, 9])
]
def lpWiress501_1_11 : List (ℕ×MaskRewire 10) := [
  (270,[4, 0, 1, 2, 5, 6, 7, 8, 3, 9]),
  (526,[4, 0, 1, 2, 5, 6, 7, 8, 9, 3]),
  (54,[4, 0, 1, 5, 2, 3, 6, 7, 8, 9]),
  (86,[4, 0, 1, 5, 2, 6, 3, 7, 8, 9]),
  (150,[4, 0, 1, 5, 2, 6, 7, 3, 8, 9]),
  (278,[4, 0, 1, 5, 2, 6, 7, 8, 3, 9]),
  (534,[4, 0, 1, 5, 2, 6, 7, 8, 9, 3]),
  (102,[4, 0, 1, 5, 6, 2, 3, 7, 8, 9])
]
def lpWiress501_1_12 : List (ℕ×MaskRewire 10) := [
  (166,[4, 0, 1, 5, 6, 2, 7, 3, 8, 9]),
  (294,[4, 0, 1, 5, 6, 2, 7, 8, 3, 9]),
  (550,[4, 0, 1, 5, 6, 2, 7, 8, 9, 3]),
  (198,[4, 0, 1, 5, 6, 7, 2, 3, 8, 9]),
  (326,[4, 0, 1, 5, 6, 7, 2, 8, 3, 9]),
  (582,[4, 0, 1, 5, 6, 7, 2, 8, 9, 3]),
  (390,[4, 0, 1, 5, 6, 7, 8, 2, 3, 9]),
  (646,[4, 0, 1, 5, 6, 7, 8, 2, 9, 3])
]
def lpWiress501_1_13 : List (ℕ×MaskRewire 10) := [
  (774,[4, 0, 1, 5, 6, 7, 8, 9, 2, 3]),
  (58,[4, 0, 5, 1, 2, 3, 6, 7, 8, 9]),
  (90,[4, 0, 5, 1, 2, 6, 3, 7, 8, 9]),
  (154,[4, 0, 5, 1, 2, 6, 7, 3, 8, 9]),
  (282,[4, 0, 5, 1, 2, 6, 7, 8, 3, 9]),
  (538,[4, 0, 5, 1, 2, 6, 7, 8, 9, 3]),
  (106,[4, 0, 5, 1, 6, 2, 3, 7, 8, 9]),
  (170,[4, 0, 5, 1, 6, 2, 7, 3, 8, 9])
]
def lpWiress501_1_14 : List (ℕ×MaskRewire 10) := [
  (298,[4, 0, 5, 1, 6, 2, 7, 8, 3, 9]),
  (554,[4, 0, 5, 1, 6, 2, 7, 8, 9, 3]),
  (202,[4, 0, 5, 1, 6, 7, 2, 3, 8, 9]),
  (330,[4, 0, 5, 1, 6, 7, 2, 8, 3, 9]),
  (586,[4, 0, 5, 1, 6, 7, 2, 8, 9, 3]),
  (394,[4, 0, 5, 1, 6, 7, 8, 2, 3, 9]),
  (650,[4, 0, 5, 1, 6, 7, 8, 2, 9, 3]),
  (778,[4, 0, 5, 1, 6, 7, 8, 9, 2, 3])
]
def lpWiress501_1_15 : List (ℕ×MaskRewire 10) := [
  (114,[4, 0, 5, 6, 1, 2, 3, 7, 8, 9]),
  (178,[4, 0, 5, 6, 1, 2, 7, 3, 8, 9]),
  (306,[4, 0, 5, 6, 1, 2, 7, 8, 3, 9]),
  (562,[4, 0, 5, 6, 1, 2, 7, 8, 9, 3]),
  (210,[4, 0, 5, 6, 1, 7, 2, 3, 8, 9]),
  (338,[4, 0, 5, 6, 1, 7, 2, 8, 3, 9]),
  (594,[4, 0, 5, 6, 1, 7, 2, 8, 9, 3]),
  (402,[4, 0, 5, 6, 1, 7, 8, 2, 3, 9])
]
def lpWiress501_1_16 : List (ℕ×MaskRewire 10) := [
  (658,[4, 0, 5, 6, 1, 7, 8, 2, 9, 3]),
  (786,[4, 0, 5, 6, 1, 7, 8, 9, 2, 3]),
  (226,[4, 0, 5, 6, 7, 1, 2, 3, 8, 9]),
  (354,[4, 0, 5, 6, 7, 1, 2, 8, 3, 9]),
  (610,[4, 0, 5, 6, 7, 1, 2, 8, 9, 3]),
  (418,[4, 0, 5, 6, 7, 1, 8, 2, 3, 9]),
  (674,[4, 0, 5, 6, 7, 1, 8, 2, 9, 3]),
  (802,[4, 0, 5, 6, 7, 1, 8, 9, 2, 3])
]
def lpWiress501_1_17 : List (ℕ×MaskRewire 10) := [
  (450,[4, 0, 5, 6, 7, 8, 1, 2, 3, 9]),
  (706,[4, 0, 5, 6, 7, 8, 1, 2, 9, 3]),
  (834,[4, 0, 5, 6, 7, 8, 1, 9, 2, 3]),
  (898,[4, 0, 5, 6, 7, 8, 9, 1, 2, 3]),
  (60,[4, 5, 0, 1, 2, 3, 6, 7, 8, 9]),
  (92,[4, 5, 0, 1, 2, 6, 3, 7, 8, 9]),
  (156,[4, 5, 0, 1, 2, 6, 7, 3, 8, 9]),
  (284,[4, 5, 0, 1, 2, 6, 7, 8, 3, 9])
]
def lpWiress501_1_18 : List (ℕ×MaskRewire 10) := [
  (540,[4, 5, 0, 1, 2, 6, 7, 8, 9, 3]),
  (108,[4, 5, 0, 1, 6, 2, 3, 7, 8, 9]),
  (172,[4, 5, 0, 1, 6, 2, 7, 3, 8, 9]),
  (300,[4, 5, 0, 1, 6, 2, 7, 8, 3, 9]),
  (556,[4, 5, 0, 1, 6, 2, 7, 8, 9, 3]),
  (204,[4, 5, 0, 1, 6, 7, 2, 3, 8, 9]),
  (332,[4, 5, 0, 1, 6, 7, 2, 8, 3, 9]),
  (588,[4, 5, 0, 1, 6, 7, 2, 8, 9, 3])
]
def lpWiress501_1_19 : List (ℕ×MaskRewire 10) := [
  (396,[4, 5, 0, 1, 6, 7, 8, 2, 3, 9]),
  (652,[4, 5, 0, 1, 6, 7, 8, 2, 9, 3]),
  (780,[4, 5, 0, 1, 6, 7, 8, 9, 2, 3]),
  (116,[4, 5, 0, 6, 1, 2, 3, 7, 8, 9]),
  (180,[4, 5, 0, 6, 1, 2, 7, 3, 8, 9]),
  (308,[4, 5, 0, 6, 1, 2, 7, 8, 3, 9]),
  (564,[4, 5, 0, 6, 1, 2, 7, 8, 9, 3]),
  (212,[4, 5, 0, 6, 1, 7, 2, 3, 8, 9])
]
def lpWiress501_1_20 : List (ℕ×MaskRewire 10) := [
  (340,[4, 5, 0, 6, 1, 7, 2, 8, 3, 9]),
  (596,[4, 5, 0, 6, 1, 7, 2, 8, 9, 3]),
  (404,[4, 5, 0, 6, 1, 7, 8, 2, 3, 9]),
  (660,[4, 5, 0, 6, 1, 7, 8, 2, 9, 3]),
  (788,[4, 5, 0, 6, 1, 7, 8, 9, 2, 3]),
  (228,[4, 5, 0, 6, 7, 1, 2, 3, 8, 9]),
  (356,[4, 5, 0, 6, 7, 1, 2, 8, 3, 9]),
  (612,[4, 5, 0, 6, 7, 1, 2, 8, 9, 3])
]
def lpWiress501_1_21 : List (ℕ×MaskRewire 10) := [
  (420,[4, 5, 0, 6, 7, 1, 8, 2, 3, 9]),
  (676,[4, 5, 0, 6, 7, 1, 8, 2, 9, 3]),
  (804,[4, 5, 0, 6, 7, 1, 8, 9, 2, 3]),
  (452,[4, 5, 0, 6, 7, 8, 1, 2, 3, 9]),
  (708,[4, 5, 0, 6, 7, 8, 1, 2, 9, 3]),
  (836,[4, 5, 0, 6, 7, 8, 1, 9, 2, 3]),
  (900,[4, 5, 0, 6, 7, 8, 9, 1, 2, 3]),
  (120,[4, 5, 6, 0, 1, 2, 3, 7, 8, 9])
]
def lpWiress501_1_22 : List (ℕ×MaskRewire 10) := [
  (184,[4, 5, 6, 0, 1, 2, 7, 3, 8, 9]),
  (312,[4, 5, 6, 0, 1, 2, 7, 8, 3, 9]),
  (568,[4, 5, 6, 0, 1, 2, 7, 8, 9, 3]),
  (216,[4, 5, 6, 0, 1, 7, 2, 3, 8, 9]),
  (344,[4, 5, 6, 0, 1, 7, 2, 8, 3, 9]),
  (600,[4, 5, 6, 0, 1, 7, 2, 8, 9, 3]),
  (408,[4, 5, 6, 0, 1, 7, 8, 2, 3, 9]),
  (664,[4, 5, 6, 0, 1, 7, 8, 2, 9, 3])
]
def lpWiress501_1_23 : List (ℕ×MaskRewire 10) := [
  (792,[4, 5, 6, 0, 1, 7, 8, 9, 2, 3]),
  (232,[4, 5, 6, 0, 7, 1, 2, 3, 8, 9]),
  (360,[4, 5, 6, 0, 7, 1, 2, 8, 3, 9]),
  (616,[4, 5, 6, 0, 7, 1, 2, 8, 9, 3]),
  (424,[4, 5, 6, 0, 7, 1, 8, 2, 3, 9]),
  (680,[4, 5, 6, 0, 7, 1, 8, 2, 9, 3]),
  (808,[4, 5, 6, 0, 7, 1, 8, 9, 2, 3]),
  (456,[4, 5, 6, 0, 7, 8, 1, 2, 3, 9])
]
def lpWiress501_1_24 : List (ℕ×MaskRewire 10) := [
  (712,[4, 5, 6, 0, 7, 8, 1, 2, 9, 3]),
  (840,[4, 5, 6, 0, 7, 8, 1, 9, 2, 3]),
  (904,[4, 5, 6, 0, 7, 8, 9, 1, 2, 3]),
  (240,[4, 5, 6, 7, 0, 1, 2, 3, 8, 9]),
  (368,[4, 5, 6, 7, 0, 1, 2, 8, 3, 9]),
  (624,[4, 5, 6, 7, 0, 1, 2, 8, 9, 3]),
  (432,[4, 5, 6, 7, 0, 1, 8, 2, 3, 9]),
  (688,[4, 5, 6, 7, 0, 1, 8, 2, 9, 3])
]
def lpWiress501_1_25 : List (ℕ×MaskRewire 10) := [
  (816,[4, 5, 6, 7, 0, 1, 8, 9, 2, 3]),
  (464,[4, 5, 6, 7, 0, 8, 1, 2, 3, 9]),
  (720,[4, 5, 6, 7, 0, 8, 1, 2, 9, 3]),
  (848,[4, 5, 6, 7, 0, 8, 1, 9, 2, 3]),
  (912,[4, 5, 6, 7, 0, 8, 9, 1, 2, 3]),
  (480,[4, 5, 6, 7, 8, 0, 1, 2, 3, 9]),
  (736,[4, 5, 6, 7, 8, 0, 1, 2, 9, 3]),
  (864,[4, 5, 6, 7, 8, 0, 1, 9, 2, 3])
]
def lpWiress501_1_26 : List (ℕ×MaskRewire 10) := [
  (928,[4, 5, 6, 7, 8, 0, 9, 1, 2, 3]),
  (960,[4, 5, 6, 7, 8, 9, 0, 1, 2, 3])
]
def lpWiress501_1Suffix25 : List (ℕ×MaskRewire 10) := lpWiress501_1_25 ++ lpWiress501_1_26
def lpWiress501_1Suffix24 : List (ℕ×MaskRewire 10) := lpWiress501_1_24 ++ lpWiress501_1Suffix25
def lpWiress501_1Suffix23 : List (ℕ×MaskRewire 10) := lpWiress501_1_23 ++ lpWiress501_1Suffix24
def lpWiress501_1Suffix22 : List (ℕ×MaskRewire 10) := lpWiress501_1_22 ++ lpWiress501_1Suffix23
def lpWiress501_1Suffix21 : List (ℕ×MaskRewire 10) := lpWiress501_1_21 ++ lpWiress501_1Suffix22
def lpWiress501_1Suffix20 : List (ℕ×MaskRewire 10) := lpWiress501_1_20 ++ lpWiress501_1Suffix21
def lpWiress501_1Suffix19 : List (ℕ×MaskRewire 10) := lpWiress501_1_19 ++ lpWiress501_1Suffix20
def lpWiress501_1Suffix18 : List (ℕ×MaskRewire 10) := lpWiress501_1_18 ++ lpWiress501_1Suffix19
def lpWiress501_1Suffix17 : List (ℕ×MaskRewire 10) := lpWiress501_1_17 ++ lpWiress501_1Suffix18
def lpWiress501_1Suffix16 : List (ℕ×MaskRewire 10) := lpWiress501_1_16 ++ lpWiress501_1Suffix17
def lpWiress501_1Suffix15 : List (ℕ×MaskRewire 10) := lpWiress501_1_15 ++ lpWiress501_1Suffix16
def lpWiress501_1Suffix14 : List (ℕ×MaskRewire 10) := lpWiress501_1_14 ++ lpWiress501_1Suffix15
def lpWiress501_1Suffix13 : List (ℕ×MaskRewire 10) := lpWiress501_1_13 ++ lpWiress501_1Suffix14
def lpWiress501_1Suffix12 : List (ℕ×MaskRewire 10) := lpWiress501_1_12 ++ lpWiress501_1Suffix13
def lpWiress501_1Suffix11 : List (ℕ×MaskRewire 10) := lpWiress501_1_11 ++ lpWiress501_1Suffix12
def lpWiress501_1Suffix10 : List (ℕ×MaskRewire 10) := lpWiress501_1_10 ++ lpWiress501_1Suffix11
def lpWiress501_1Suffix9 : List (ℕ×MaskRewire 10) := lpWiress501_1_9 ++ lpWiress501_1Suffix10
def lpWiress501_1Suffix8 : List (ℕ×MaskRewire 10) := lpWiress501_1_8 ++ lpWiress501_1Suffix9
def lpWiress501_1Suffix7 : List (ℕ×MaskRewire 10) := lpWiress501_1_7 ++ lpWiress501_1Suffix8
def lpWiress501_1Suffix6 : List (ℕ×MaskRewire 10) := lpWiress501_1_6 ++ lpWiress501_1Suffix7
def lpWiress501_1Suffix5 : List (ℕ×MaskRewire 10) := lpWiress501_1_5 ++ lpWiress501_1Suffix6
def lpWiress501_1Suffix4 : List (ℕ×MaskRewire 10) := lpWiress501_1_4 ++ lpWiress501_1Suffix5
def lpWiress501_1Suffix3 : List (ℕ×MaskRewire 10) := lpWiress501_1_3 ++ lpWiress501_1Suffix4
def lpWiress501_1Suffix2 : List (ℕ×MaskRewire 10) := lpWiress501_1_2 ++ lpWiress501_1Suffix3
def lpWiress501_1Suffix1 : List (ℕ×MaskRewire 10) := lpWiress501_1_1 ++ lpWiress501_1Suffix2
def lpWiress501_1Suffix0 : List (ℕ×MaskRewire 10) := lpWiress501_1_0 ++ lpWiress501_1Suffix1
def lpWiress501_1 : List (ℕ×MaskRewire 10) := lpWiress501_1Suffix0
def lpAssumes501_2 : List (ℕ×Bool) := [(15,false), (23,false), (39,false), (71,false), (135,false), (263,false), (519,false), (27,false), (43,false), (75,false), (139,false), (267,false), (523,false), (51,false), (83,false), (147,false), (275,false), (531,false), (99,false), (163,false), (291,false), (547,false), (195,false), (323,false), (579,false), (387,false), (643,false), (771,false), (29,false), (45,false), (77,false), (141,false), (269,false), (525,false), (53,false), (85,false), (149,false), (277,false), (533,false), (101,false), (165,false), (293,false), (549,false), (197,false), (325,false), (581,false), (389,false), (645,false), (773,false), (57,false), (89,false), (153,false), (281,false), (537,false), (105,false), (169,false), (297,false), (553,false), (201,false), (329,false), (585,false), (393,false), (649,false), (777,false), (113,false), (177,false), (305,false), (561,false), (209,false), (337,false), (593,false), (401,false), (657,false), (785,false), (225,false), (353,false), (609,false), (417,false), (673,false), (801,false), (449,false), (705,false), (833,false), (897,false), (30,false), (46,false), (78,false), (142,false), (270,false), (526,false), (54,false), (86,false), (150,false), (278,false), (534,false), (102,false), (166,false), (294,false), (550,false), (198,false), (326,false), (582,false), (390,false), (646,false), (774,false), (58,false), (90,false), (154,false), (282,false), (538,false), (106,false), (170,false), (298,false), (554,false), (202,false), (330,false), (586,false), (394,false), (650,false), (778,false), (114,false), (178,false), (306,false), (562,false), (210,false), (338,false), (594,false), (402,false), (658,false), (786,false), (226,false), (354,false), (610,false), (418,false), (674,false), (802,false), (450,false), (706,false), (834,false), (898,false), (60,false), (92,false), (156,false), (284,false), (540,false), (108,false), (172,false), (300,false), (556,false), (204,false), (332,false), (588,false), (396,false), (652,false), (780,false), (116,false), (180,false), (308,false), (564,false), (212,false), (340,false), (596,false), (404,false), (660,false), (788,false), (228,false), (356,false), (612,false), (420,false), (676,false), (804,false), (452,false), (708,false), (836,false), (900,false), (120,false), (184,false), (312,false), (568,false), (216,false), (344,false), (600,false), (408,false), (664,false), (792,false), (232,false), (360,false), (616,false), (424,false), (680,false), (808,false), (456,false), (712,false), (840,false), (904,false), (240,false), (368,false), (624,false), (432,false), (688,false), (816,false), (464,false), (720,false), (848,false), (912,false), (480,false), (736,false), (864,false), (928,false), (960,false), (31,false), (47,false), (79,false), (143,false), (271,false), (527,false), (55,false), (87,false), (151,false), (279,false), (535,false), (103,false), (167,false), (295,false), (551,false), (199,false), (327,false), (583,false), (391,false), (647,false), (775,false), (59,false), (91,false), (155,false), (283,false), (539,false), (107,false), (171,false), (299,false), (555,false), (203,false), (331,false), (587,false), (395,false), (651,false), (779,false), (115,false), (179,false), (307,false), (563,false), (211,false), (339,false), (595,false), (403,false), (659,false), (787,false), (227,false), (355,false), (611,false), (419,false), (675,false), (803,false), (451,false), (707,false), (835,false), (899,false), (61,false), (93,false), (157,false), (285,false), (541,false), (109,false), (173,false), (301,false), (557,false), (205,false), (333,false), (589,false), (397,false), (653,false), (781,false), (117,false), (181,false), (309,false), (565,false), (213,false), (341,false), (597,false), (405,false), (661,false), (789,false), (229,false), (357,false), (613,false), (421,false), (677,false), (805,false), (453,false), (709,false), (837,false), (901,false), (121,false), (185,false), (313,false), (569,false), (217,false), (345,false), (601,false), (409,false), (665,false), (793,false), (233,false), (361,false), (617,false), (425,false), (681,false), (809,false), (457,false), (713,false), (841,false), (905,false), (241,false), (369,false), (625,false), (433,false), (689,false), (817,false), (465,false), (721,false), (849,false), (913,false), (481,false), (737,false), (865,false), (929,false), (961,false), (62,false), (94,false), (158,false), (286,false), (542,false), (110,false), (174,false), (302,false), (558,false), (206,false), (334,false), (590,false), (398,false), (654,false), (782,false), (118,false), (182,false), (310,false), (566,false), (214,false), (342,false), (598,false), (406,false), (662,false), (790,false), (230,false), (358,false), (614,false), (422,false), (678,false), (806,false), (454,false), (710,false), (838,false), (902,false), (122,false), (186,false), (314,false), (570,false), (218,false), (346,false), (602,false), (410,false), (666,false), (794,false), (234,false), (362,false), (618,false), (426,false), (682,false), (810,false), (458,false), (714,false), (842,false), (906,false), (242,false), (370,false), (626,false), (434,false), (690,false), (818,false), (466,false), (722,false), (850,false), (914,false), (482,false), (738,false), (866,false), (930,false), (962,false), (124,false), (188,false), (316,false), (572,false), (220,false), (348,false), (604,false), (412,false), (668,false), (796,false), (236,false), (364,false), (620,false), (428,false), (684,false), (812,false), (460,false), (716,false), (844,false), (908,false), (244,false), (372,false), (628,false), (436,false), (692,false), (820,false), (468,false), (724,false), (852,false), (916,false), (484,false), (740,false), (868,false), (932,false), (964,false), (248,false), (376,false), (632,false), (440,false), (696,false), (824,false), (472,false), (728,false), (856,false), (920,false), (488,false), (744,false), (872,false), (936,false), (968,false), (496,false), (752,false), (880,false), (944,false), (976,false), (992,false)]
def lpAssumes501_3 : List (ℕ×Bool) := [(15,true), (31,false), (47,false), (79,false), (143,false), (271,false), (527,false), (55,false), (87,false), (151,false), (279,false), (535,false), (103,false), (167,false), (295,false), (551,false), (199,false), (327,false), (583,false), (391,false), (647,false), (775,false), (59,false), (91,false), (155,false), (283,false), (539,false), (107,false), (171,false), (299,false), (555,false), (203,false), (331,false), (587,false), (395,false), (651,false), (779,false), (115,false), (179,false), (307,false), (563,false), (211,false), (339,false), (595,false), (403,false), (659,false), (787,false), (227,false), (355,false), (611,false), (419,false), (675,false), (803,false), (451,false), (707,false), (835,false), (899,false), (61,false), (93,false), (157,false), (285,false), (541,false), (109,false), (173,false), (301,false), (557,false), (205,false), (333,false), (589,false), (397,false), (653,false), (781,false), (117,false), (181,false), (309,false), (565,false), (213,false), (341,false), (597,false), (405,false), (661,false), (789,false), (229,false), (357,false), (613,false), (421,false), (677,false), (805,false), (453,false), (709,false), (837,false), (901,false), (121,false), (185,false), (313,false), (569,false), (217,false), (345,false), (601,false), (409,false), (665,false), (793,false), (233,false), (361,false), (617,false), (425,false), (681,false), (809,false), (457,false), (713,false), (841,false), (905,false), (241,false), (369,false), (625,false), (433,false), (689,false), (817,false), (465,false), (721,false), (849,false), (913,false), (481,false), (737,false), (865,false), (929,false), (961,false), (62,false), (94,false), (158,false), (286,false), (542,false), (110,false), (174,false), (302,false), (558,false), (206,false), (334,false), (590,false), (398,false), (654,false), (782,false), (118,false), (182,false), (310,false), (566,false), (214,false), (342,false), (598,false), (406,false), (662,false), (790,false), (230,false), (358,false), (614,false), (422,false), (678,false), (806,false), (454,false), (710,false), (838,false), (902,false), (122,false), (186,false), (314,false), (570,false), (218,false), (346,false), (602,false), (410,false), (666,false), (794,false), (234,false), (362,false), (618,false), (426,false), (682,false), (810,false), (458,false), (714,false), (842,false), (906,false), (242,false), (370,false), (626,false), (434,false), (690,false), (818,false), (466,false), (722,false), (850,false), (914,false), (482,false), (738,false), (866,false), (930,false), (962,false), (124,false), (188,false), (316,false), (572,false), (220,false), (348,false), (604,false), (412,false), (668,false), (796,false), (236,false), (364,false), (620,false), (428,false), (684,false), (812,false), (460,false), (716,false), (844,false), (908,false), (244,false), (372,false), (628,false), (436,false), (692,false), (820,false), (468,false), (724,false), (852,false), (916,false), (484,false), (740,false), (868,false), (932,false), (964,false), (248,false), (376,false), (632,false), (440,false), (696,false), (824,false), (472,false), (728,false), (856,false), (920,false), (488,false), (744,false), (872,false), (936,false), (968,false), (496,false), (752,false), (880,false), (944,false), (976,false), (992,false)]
def lpWiress501_3_0 : List (ℕ×MaskRewire 10) := [
  (49,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (81,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9]),
  (145,[0, 1, 2, 3, 4, 6, 7, 5, 8, 9]),
  (273,[0, 1, 2, 3, 4, 6, 7, 8, 5, 9]),
  (529,[0, 1, 2, 3, 4, 6, 7, 8, 9, 5]),
  (97,[0, 1, 2, 3, 6, 4, 5, 7, 8, 9]),
  (161,[0, 1, 2, 3, 6, 4, 7, 5, 8, 9]),
  (289,[0, 1, 2, 3, 6, 4, 7, 8, 5, 9])
]
def lpWiress501_3_1 : List (ℕ×MaskRewire 10) := [
  (545,[0, 1, 2, 3, 6, 4, 7, 8, 9, 5]),
  (193,[0, 1, 2, 3, 6, 7, 4, 5, 8, 9]),
  (321,[0, 1, 2, 3, 6, 7, 4, 8, 5, 9]),
  (577,[0, 1, 2, 3, 6, 7, 4, 8, 9, 5]),
  (385,[0, 1, 2, 3, 6, 7, 8, 4, 5, 9]),
  (641,[0, 1, 2, 3, 6, 7, 8, 4, 9, 5]),
  (769,[0, 1, 2, 3, 6, 7, 8, 9, 4, 5]),
  (50,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9])
]
def lpWiress501_3_2 : List (ℕ×MaskRewire 10) := [
  (82,[1, 0, 2, 3, 4, 6, 5, 7, 8, 9]),
  (146,[1, 0, 2, 3, 4, 6, 7, 5, 8, 9]),
  (274,[1, 0, 2, 3, 4, 6, 7, 8, 5, 9]),
  (530,[1, 0, 2, 3, 4, 6, 7, 8, 9, 5]),
  (98,[1, 0, 2, 3, 6, 4, 5, 7, 8, 9]),
  (162,[1, 0, 2, 3, 6, 4, 7, 5, 8, 9]),
  (290,[1, 0, 2, 3, 6, 4, 7, 8, 5, 9]),
  (546,[1, 0, 2, 3, 6, 4, 7, 8, 9, 5])
]
def lpWiress501_3_3 : List (ℕ×MaskRewire 10) := [
  (194,[1, 0, 2, 3, 6, 7, 4, 5, 8, 9]),
  (322,[1, 0, 2, 3, 6, 7, 4, 8, 5, 9]),
  (578,[1, 0, 2, 3, 6, 7, 4, 8, 9, 5]),
  (386,[1, 0, 2, 3, 6, 7, 8, 4, 5, 9]),
  (642,[1, 0, 2, 3, 6, 7, 8, 4, 9, 5]),
  (770,[1, 0, 2, 3, 6, 7, 8, 9, 4, 5]),
  (52,[1, 2, 0, 3, 4, 5, 6, 7, 8, 9]),
  (84,[1, 2, 0, 3, 4, 6, 5, 7, 8, 9])
]
def lpWiress501_3_4 : List (ℕ×MaskRewire 10) := [
  (148,[1, 2, 0, 3, 4, 6, 7, 5, 8, 9]),
  (276,[1, 2, 0, 3, 4, 6, 7, 8, 5, 9]),
  (532,[1, 2, 0, 3, 4, 6, 7, 8, 9, 5]),
  (100,[1, 2, 0, 3, 6, 4, 5, 7, 8, 9]),
  (164,[1, 2, 0, 3, 6, 4, 7, 5, 8, 9]),
  (292,[1, 2, 0, 3, 6, 4, 7, 8, 5, 9]),
  (548,[1, 2, 0, 3, 6, 4, 7, 8, 9, 5]),
  (196,[1, 2, 0, 3, 6, 7, 4, 5, 8, 9])
]
def lpWiress501_3_5 : List (ℕ×MaskRewire 10) := [
  (324,[1, 2, 0, 3, 6, 7, 4, 8, 5, 9]),
  (580,[1, 2, 0, 3, 6, 7, 4, 8, 9, 5]),
  (388,[1, 2, 0, 3, 6, 7, 8, 4, 5, 9]),
  (644,[1, 2, 0, 3, 6, 7, 8, 4, 9, 5]),
  (772,[1, 2, 0, 3, 6, 7, 8, 9, 4, 5]),
  (56,[1, 2, 3, 0, 4, 5, 6, 7, 8, 9]),
  (88,[1, 2, 3, 0, 4, 6, 5, 7, 8, 9]),
  (152,[1, 2, 3, 0, 4, 6, 7, 5, 8, 9])
]
def lpWiress501_3_6 : List (ℕ×MaskRewire 10) := [
  (280,[1, 2, 3, 0, 4, 6, 7, 8, 5, 9]),
  (536,[1, 2, 3, 0, 4, 6, 7, 8, 9, 5]),
  (104,[1, 2, 3, 0, 6, 4, 5, 7, 8, 9]),
  (168,[1, 2, 3, 0, 6, 4, 7, 5, 8, 9]),
  (296,[1, 2, 3, 0, 6, 4, 7, 8, 5, 9]),
  (552,[1, 2, 3, 0, 6, 4, 7, 8, 9, 5]),
  (200,[1, 2, 3, 0, 6, 7, 4, 5, 8, 9]),
  (328,[1, 2, 3, 0, 6, 7, 4, 8, 5, 9])
]
def lpWiress501_3_7 : List (ℕ×MaskRewire 10) := [
  (584,[1, 2, 3, 0, 6, 7, 4, 8, 9, 5]),
  (392,[1, 2, 3, 0, 6, 7, 8, 4, 5, 9]),
  (648,[1, 2, 3, 0, 6, 7, 8, 4, 9, 5]),
  (776,[1, 2, 3, 0, 6, 7, 8, 9, 4, 5])
]
def lpWiress501_3Suffix6 : List (ℕ×MaskRewire 10) := lpWiress501_3_6 ++ lpWiress501_3_7
def lpWiress501_3Suffix5 : List (ℕ×MaskRewire 10) := lpWiress501_3_5 ++ lpWiress501_3Suffix6
def lpWiress501_3Suffix4 : List (ℕ×MaskRewire 10) := lpWiress501_3_4 ++ lpWiress501_3Suffix5
def lpWiress501_3Suffix3 : List (ℕ×MaskRewire 10) := lpWiress501_3_3 ++ lpWiress501_3Suffix4
def lpWiress501_3Suffix2 : List (ℕ×MaskRewire 10) := lpWiress501_3_2 ++ lpWiress501_3Suffix3
def lpWiress501_3Suffix1 : List (ℕ×MaskRewire 10) := lpWiress501_3_1 ++ lpWiress501_3Suffix2
def lpWiress501_3Suffix0 : List (ℕ×MaskRewire 10) := lpWiress501_3_0 ++ lpWiress501_3Suffix1
def lpWiress501_3 : List (ℕ×MaskRewire 10) := lpWiress501_3Suffix0
def lpAssumes501_4 : List (ℕ×Bool) := [(49,false), (81,false), (145,false), (273,false), (529,false), (97,false), (161,false), (289,false), (545,false), (193,false), (321,false), (577,false), (385,false), (641,false), (769,false), (50,false), (82,false), (146,false), (274,false), (530,false), (98,false), (162,false), (290,false), (546,false), (194,false), (322,false), (578,false), (386,false), (642,false), (770,false), (52,false), (84,false), (148,false), (276,false), (532,false), (100,false), (164,false), (292,false), (548,false), (196,false), (324,false), (580,false), (388,false), (644,false), (772,false), (56,false), (88,false), (152,false), (280,false), (536,false), (104,false), (168,false), (296,false), (552,false), (200,false), (328,false), (584,false), (392,false), (648,false), (776,false), (15,true), (31,false), (47,false), (79,false), (143,false), (271,false), (527,false), (55,false), (87,false), (151,false), (279,false), (535,false), (103,false), (167,false), (295,false), (551,false), (199,false), (327,false), (583,false), (391,false), (647,false), (775,false), (59,false), (91,false), (155,false), (283,false), (539,false), (107,false), (171,false), (299,false), (555,false), (203,false), (331,false), (587,false), (395,false), (651,false), (779,false), (115,false), (179,false), (307,false), (563,false), (211,false), (339,false), (595,false), (403,false), (659,false), (787,false), (227,false), (355,false), (611,false), (419,false), (675,false), (803,false), (451,false), (707,false), (835,false), (899,false), (61,false), (93,false), (157,false), (285,false), (541,false), (109,false), (173,false), (301,false), (557,false), (205,false), (333,false), (589,false), (397,false), (653,false), (781,false), (117,false), (181,false), (309,false), (565,false), (213,false), (341,false), (597,false), (405,false), (661,false), (789,false), (229,false), (357,false), (613,false), (421,false), (677,false), (805,false), (453,false), (709,false), (837,false), (901,false), (121,false), (185,false), (313,false), (569,false), (217,false), (345,false), (601,false), (409,false), (665,false), (793,false), (233,false), (361,false), (617,false), (425,false), (681,false), (809,false), (457,false), (713,false), (841,false), (905,false), (241,false), (369,false), (625,false), (433,false), (689,false), (817,false), (465,false), (721,false), (849,false), (913,false), (481,false), (737,false), (865,false), (929,false), (961,false), (62,false), (94,false), (158,false), (286,false), (542,false), (110,false), (174,false), (302,false), (558,false), (206,false), (334,false), (590,false), (398,false), (654,false), (782,false), (118,false), (182,false), (310,false), (566,false), (214,false), (342,false), (598,false), (406,false), (662,false), (790,false), (230,false), (358,false), (614,false), (422,false), (678,false), (806,false), (454,false), (710,false), (838,false), (902,false), (122,false), (186,false), (314,false), (570,false), (218,false), (346,false), (602,false), (410,false), (666,false), (794,false), (234,false), (362,false), (618,false), (426,false), (682,false), (810,false), (458,false), (714,false), (842,false), (906,false), (242,false), (370,false), (626,false), (434,false), (690,false), (818,false), (466,false), (722,false), (850,false), (914,false), (482,false), (738,false), (866,false), (930,false), (962,false), (124,false), (188,false), (316,false), (572,false), (220,false), (348,false), (604,false), (412,false), (668,false), (796,false), (236,false), (364,false), (620,false), (428,false), (684,false), (812,false), (460,false), (716,false), (844,false), (908,false), (244,false), (372,false), (628,false), (436,false), (692,false), (820,false), (468,false), (724,false), (852,false), (916,false), (484,false), (740,false), (868,false), (932,false), (964,false), (248,false), (376,false), (632,false), (440,false), (696,false), (824,false), (472,false), (728,false), (856,false), (920,false), (488,false), (744,false), (872,false), (936,false), (968,false), (496,false), (752,false), (880,false), (944,false), (976,false), (992,false)]
def lpAssumes501_5 : List (ℕ×Bool) := [(49,true), (15,true), (31,false), (47,false), (79,false), (143,false), (271,false), (527,false), (55,false), (87,false), (151,false), (279,false), (535,false), (103,false), (167,false), (295,false), (551,false), (199,false), (327,false), (583,false), (391,false), (647,false), (775,false), (59,false), (91,false), (155,false), (283,false), (539,false), (107,false), (171,false), (299,false), (555,false), (203,false), (331,false), (587,false), (395,false), (651,false), (779,false), (115,false), (179,false), (307,false), (563,false), (211,false), (339,false), (595,false), (403,false), (659,false), (787,false), (227,false), (355,false), (611,false), (419,false), (675,false), (803,false), (451,false), (707,false), (835,false), (899,false), (61,false), (93,false), (157,false), (285,false), (541,false), (109,false), (173,false), (301,false), (557,false), (205,false), (333,false), (589,false), (397,false), (653,false), (781,false), (117,false), (181,false), (309,false), (565,false), (213,false), (341,false), (597,false), (405,false), (661,false), (789,false), (229,false), (357,false), (613,false), (421,false), (677,false), (805,false), (453,false), (709,false), (837,false), (901,false), (121,false), (185,false), (313,false), (569,false), (217,false), (345,false), (601,false), (409,false), (665,false), (793,false), (233,false), (361,false), (617,false), (425,false), (681,false), (809,false), (457,false), (713,false), (841,false), (905,false), (241,false), (369,false), (625,false), (433,false), (689,false), (817,false), (465,false), (721,false), (849,false), (913,false), (481,false), (737,false), (865,false), (929,false), (961,false), (62,false), (94,false), (158,false), (286,false), (542,false), (110,false), (174,false), (302,false), (558,false), (206,false), (334,false), (590,false), (398,false), (654,false), (782,false), (118,false), (182,false), (310,false), (566,false), (214,false), (342,false), (598,false), (406,false), (662,false), (790,false), (230,false), (358,false), (614,false), (422,false), (678,false), (806,false), (454,false), (710,false), (838,false), (902,false), (122,false), (186,false), (314,false), (570,false), (218,false), (346,false), (602,false), (410,false), (666,false), (794,false), (234,false), (362,false), (618,false), (426,false), (682,false), (810,false), (458,false), (714,false), (842,false), (906,false), (242,false), (370,false), (626,false), (434,false), (690,false), (818,false), (466,false), (722,false), (850,false), (914,false), (482,false), (738,false), (866,false), (930,false), (962,false), (124,false), (188,false), (316,false), (572,false), (220,false), (348,false), (604,false), (412,false), (668,false), (796,false), (236,false), (364,false), (620,false), (428,false), (684,false), (812,false), (460,false), (716,false), (844,false), (908,false), (244,false), (372,false), (628,false), (436,false), (692,false), (820,false), (468,false), (724,false), (852,false), (916,false), (484,false), (740,false), (868,false), (932,false), (964,false), (248,false), (376,false), (632,false), (440,false), (696,false), (824,false), (472,false), (728,false), (856,false), (920,false), (488,false), (744,false), (872,false), (936,false), (968,false), (496,false), (752,false), (880,false), (944,false), (976,false), (992,false)]

end UnionClosedBoundary.FiniteMask
