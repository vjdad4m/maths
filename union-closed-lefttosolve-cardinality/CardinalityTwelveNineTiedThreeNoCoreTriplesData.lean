import CardinalityOrbitSortedCheck
import CardinalityFiniteOmissionProofTree
import CardinalityTwelveLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveNineTiedThreeNoCoreTriplesShape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (3, 0)]
def cardinalityTwelveNineTiedThreeNoCoreTriplesSlots : ℕ := 1044388881413152506691752710716624382579964249047383780384233483283953907971557456848826811934997558340890106714439262837987573438185793607263236087851365200051875641980331233831654138225785083950552277465749725235095346794307599601916087333516532942974033504539897429691338256245201060803893914535756384924757041798244241656545641414576100988009517891277903053850630109607319540033880632242425456060133987088207847373509950857727512811482781670828018113209720113850772787118931384198035255314569428297858654674819878295931951612735918579381952979004467723451612834609145530712975587703809887737448837244342164765292223584369719168580203918155231780794286212784646640264911492068739663672961613655107153149467577538951776559864084508291340117804798207370283883021174281032915911211373695854428745300120988576720486238694816539630120202528981240127461555464065330616397193337364233870706821634199768000982946063153142934354462820278311417815365827129985730537103193741314694122117896892808662403470717392679243415560907620674710301825702085449876490116011410553594614582192939905276301716368665580871035267490965281463014990633577033791113226974104212454263914046931084084578753625609047765970899477904341699751550197528094871579584641
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix0 : List (ℕ×Bool) := [(7,false), (11,false), (13,false), (14,false), (19,false), (21,false), (22,false), (25,false), (26,false), (28,false), (35,false), (37,false), (38,false), (41,false), (42,false), (44,false), (49,false), (50,false), (52,false), (56,false), (67,false), (69,false), (70,false), (73,false), (74,false), (76,false), (81,false), (82,false), (84,false), (88,false), (97,false), (98,false), (100,false), (104,false), (112,false), (131,false), (133,false), (134,false), (137,false), (138,false), (140,false), (145,false), (146,false), (148,false), (152,false), (161,false), (162,false), (164,false), (168,false), (176,false), (193,false), (194,false), (196,false), (200,false), (208,false), (224,false), (259,false), (261,false), (262,false), (265,false), (266,false), (268,false), (273,false), (274,false), (276,false), (280,false), (289,false), (290,false), (292,false), (296,false), (304,false), (321,false), (322,false), (324,false), (328,false), (336,false), (352,false), (385,false), (386,false), (388,false), (392,false), (400,false), (416,false), (448,false)]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires0_0 : List (ℕ×MaskRewire 12) := [
  (3584,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires0 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeNoCoreTriplesWires0_0
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix1 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeNoCoreTriplesWires0.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeNoCoreTriplesFix0
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_0 : List (ℕ×MaskRewire 12) := [
  (15,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (23,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (27,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (29,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (30,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (39,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (43,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_1 : List (ℕ×MaskRewire 12) := [
  (45,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (46,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (51,[0, 1, 7, 8, 3, 2, 4, 5, 6, 9, 10, 11]),
  (53,[0, 7, 1, 8, 3, 2, 4, 5, 6, 9, 10, 11]),
  (54,[7, 1, 0, 8, 3, 2, 4, 5, 6, 9, 10, 11]),
  (57,[0, 8, 7, 1, 3, 2, 4, 5, 6, 9, 10, 11]),
  (58,[8, 1, 7, 0, 3, 2, 4, 5, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_2 : List (ℕ×MaskRewire 12) := [
  (60,[8, 6, 1, 2, 0, 3, 7, 5, 4, 9, 10, 11]),
  (71,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (75,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11]),
  (77,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (78,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (83,[0, 1, 7, 8, 2, 5, 3, 4, 6, 9, 10, 11]),
  (85,[0, 6, 1, 8, 3, 4, 2, 5, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_3 : List (ℕ×MaskRewire 12) := [
  (86,[8, 3, 1, 7, 0, 6, 2, 5, 4, 9, 10, 11]),
  (89,[0, 6, 7, 1, 3, 4, 2, 5, 8, 9, 10, 11]),
  (90,[6, 0, 7, 1, 3, 4, 2, 5, 8, 9, 10, 11]),
  (92,[7, 6, 0, 1, 3, 4, 2, 5, 8, 9, 10, 11]),
  (99,[0, 1, 7, 8, 4, 2, 3, 5, 6, 9, 10, 11]),
  (101,[0, 7, 1, 8, 4, 2, 3, 5, 6, 9, 10, 11]),
  (102,[7, 1, 0, 8, 4, 2, 3, 5, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_4 : List (ℕ×MaskRewire 12) := [
  (105,[0, 8, 7, 1, 4, 2, 3, 5, 6, 9, 10, 11]),
  (106,[8, 1, 7, 0, 4, 2, 3, 5, 6, 9, 10, 11]),
  (108,[8, 6, 1, 0, 4, 3, 2, 5, 7, 9, 10, 11]),
  (113,[0, 4, 7, 8, 1, 2, 3, 5, 6, 9, 10, 11]),
  (114,[4, 1, 7, 8, 0, 2, 3, 5, 6, 9, 10, 11]),
  (116,[8, 6, 1, 7, 0, 3, 2, 5, 4, 9, 10, 11]),
  (120,[4, 6, 7, 1, 3, 0, 2, 5, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_5 : List (ℕ×MaskRewire 12) := [
  (135,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10, 11]),
  (139,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10, 11]),
  (141,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10, 11]),
  (142,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11]),
  (147,[0, 1, 7, 8, 3, 5, 6, 2, 4, 9, 10, 11]),
  (149,[0, 6, 1, 7, 3, 4, 5, 2, 8, 9, 10, 11]),
  (150,[8, 2, 1, 7, 0, 5, 6, 3, 4, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_6 : List (ℕ×MaskRewire 12) := [
  (153,[0, 6, 7, 1, 3, 4, 5, 2, 8, 9, 10, 11]),
  (154,[6, 0, 7, 1, 3, 4, 5, 2, 8, 9, 10, 11]),
  (156,[7, 6, 0, 1, 3, 4, 5, 2, 8, 9, 10, 11]),
  (163,[0, 1, 7, 8, 4, 3, 6, 2, 5, 9, 10, 11]),
  (165,[0, 6, 1, 7, 4, 3, 5, 2, 8, 9, 10, 11]),
  (166,[6, 0, 1, 7, 4, 3, 5, 2, 8, 9, 10, 11]),
  (169,[0, 6, 7, 1, 4, 3, 5, 2, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_7 : List (ℕ×MaskRewire 12) := [
  (170,[6, 0, 7, 1, 4, 3, 5, 2, 8, 9, 10, 11]),
  (172,[7, 6, 0, 1, 4, 3, 5, 2, 8, 9, 10, 11]),
  (177,[0, 5, 7, 8, 3, 2, 4, 1, 6, 9, 10, 11]),
  (178,[5, 1, 7, 8, 3, 2, 4, 0, 6, 9, 10, 11]),
  (180,[4, 6, 1, 7, 0, 3, 5, 2, 8, 9, 10, 11]),
  (184,[4, 6, 7, 1, 3, 0, 5, 2, 8, 9, 10, 11]),
  (195,[0, 1, 7, 8, 4, 5, 3, 2, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_8 : List (ℕ×MaskRewire 12) := [
  (197,[0, 7, 1, 8, 4, 5, 3, 2, 6, 9, 10, 11]),
  (198,[7, 1, 0, 8, 4, 5, 3, 2, 6, 9, 10, 11]),
  (201,[0, 8, 7, 1, 4, 5, 3, 2, 6, 9, 10, 11]),
  (202,[8, 1, 7, 0, 4, 5, 3, 2, 6, 9, 10, 11]),
  (204,[8, 6, 1, 0, 7, 5, 2, 3, 4, 9, 10, 11]),
  (209,[0, 4, 7, 8, 1, 5, 3, 2, 6, 9, 10, 11]),
  (210,[4, 1, 7, 8, 0, 5, 3, 2, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_9 : List (ℕ×MaskRewire 12) := [
  (212,[8, 6, 1, 7, 0, 5, 2, 3, 4, 9, 10, 11]),
  (216,[5, 6, 7, 1, 3, 4, 2, 0, 8, 9, 10, 11]),
  (225,[0, 5, 7, 8, 4, 1, 3, 2, 6, 9, 10, 11]),
  (226,[5, 1, 7, 8, 4, 0, 3, 2, 6, 9, 10, 11]),
  (228,[5, 6, 1, 7, 4, 3, 0, 2, 8, 9, 10, 11]),
  (232,[5, 6, 7, 1, 4, 3, 0, 2, 8, 9, 10, 11]),
  (240,[8, 6, 5, 7, 0, 3, 2, 1, 4, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_10 : List (ℕ×MaskRewire 12) := [
  (263,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10, 11]),
  (267,[0, 1, 8, 3, 4, 5, 6, 7, 2, 9, 10, 11]),
  (269,[0, 8, 2, 3, 4, 5, 6, 7, 1, 9, 10, 11]),
  (270,[8, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11]),
  (275,[0, 1, 4, 8, 2, 5, 6, 7, 3, 9, 10, 11]),
  (277,[0, 4, 2, 8, 1, 5, 6, 7, 3, 9, 10, 11]),
  (278,[4, 1, 2, 8, 0, 5, 6, 7, 3, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_11 : List (ℕ×MaskRewire 12) := [
  (281,[0, 6, 7, 2, 3, 8, 4, 5, 1, 9, 10, 11]),
  (282,[8, 3, 4, 0, 2, 5, 7, 6, 1, 9, 10, 11]),
  (284,[8, 4, 3, 0, 2, 5, 7, 6, 1, 9, 10, 11]),
  (291,[0, 1, 5, 8, 4, 2, 6, 7, 3, 9, 10, 11]),
  (293,[0, 5, 2, 8, 4, 1, 6, 7, 3, 9, 10, 11]),
  (294,[5, 1, 2, 8, 4, 0, 6, 7, 3, 9, 10, 11]),
  (297,[0, 6, 7, 3, 8, 2, 4, 5, 1, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_12 : List (ℕ×MaskRewire 12) := [
  (298,[8, 3, 4, 0, 7, 2, 5, 6, 1, 9, 10, 11]),
  (300,[8, 6, 1, 2, 4, 3, 5, 7, 0, 9, 10, 11]),
  (305,[0, 6, 7, 8, 3, 2, 4, 5, 1, 9, 10, 11]),
  (306,[6, 1, 7, 8, 3, 2, 4, 5, 0, 9, 10, 11]),
  (308,[7, 6, 0, 8, 3, 2, 4, 5, 1, 9, 10, 11]),
  (312,[8, 6, 7, 0, 3, 2, 4, 5, 1, 9, 10, 11]),
  (323,[0, 1, 6, 8, 4, 5, 2, 7, 3, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_13 : List (ℕ×MaskRewire 12) := [
  (325,[0, 6, 2, 8, 4, 5, 1, 7, 3, 9, 10, 11]),
  (326,[6, 1, 2, 8, 4, 5, 0, 7, 3, 9, 10, 11]),
  (329,[0, 6, 7, 3, 8, 4, 2, 5, 1, 9, 10, 11]),
  (330,[8, 3, 4, 0, 7, 5, 2, 6, 1, 9, 10, 11]),
  (332,[8, 6, 1, 3, 4, 7, 2, 5, 0, 9, 10, 11]),
  (337,[0, 6, 7, 8, 3, 4, 2, 5, 1, 9, 10, 11]),
  (338,[6, 0, 7, 8, 3, 4, 2, 5, 1, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_14 : List (ℕ×MaskRewire 12) := [
  (340,[7, 6, 0, 8, 3, 4, 2, 5, 1, 9, 10, 11]),
  (344,[8, 6, 7, 0, 3, 4, 2, 5, 1, 9, 10, 11]),
  (353,[0, 6, 7, 8, 4, 2, 3, 5, 1, 9, 10, 11]),
  (354,[6, 1, 7, 8, 4, 2, 3, 5, 0, 9, 10, 11]),
  (356,[8, 6, 1, 7, 4, 3, 2, 5, 0, 9, 10, 11]),
  (360,[8, 6, 7, 1, 4, 3, 2, 5, 0, 9, 10, 11]),
  (368,[4, 6, 7, 8, 3, 2, 0, 5, 1, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_15 : List (ℕ×MaskRewire 12) := [
  (387,[0, 1, 7, 8, 4, 5, 6, 2, 3, 9, 10, 11]),
  (389,[0, 7, 2, 8, 4, 5, 6, 1, 3, 9, 10, 11]),
  (390,[7, 1, 2, 8, 4, 5, 6, 0, 3, 9, 10, 11]),
  (393,[0, 8, 7, 1, 4, 5, 6, 2, 3, 9, 10, 11]),
  (394,[8, 1, 7, 0, 4, 5, 6, 2, 3, 9, 10, 11]),
  (396,[8, 6, 1, 3, 4, 7, 5, 2, 0, 9, 10, 11]),
  (401,[0, 4, 7, 8, 1, 5, 6, 2, 3, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_16 : List (ℕ×MaskRewire 12) := [
  (402,[4, 1, 7, 8, 0, 5, 6, 2, 3, 9, 10, 11]),
  (404,[8, 6, 1, 7, 3, 4, 5, 2, 0, 9, 10, 11]),
  (408,[8, 6, 7, 1, 3, 4, 5, 2, 0, 9, 10, 11]),
  (417,[0, 5, 7, 8, 4, 1, 6, 2, 3, 9, 10, 11]),
  (418,[5, 1, 7, 8, 4, 0, 6, 2, 3, 9, 10, 11]),
  (420,[8, 6, 1, 7, 4, 3, 5, 2, 0, 9, 10, 11]),
  (424,[8, 6, 7, 1, 4, 3, 5, 2, 0, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_17 : List (ℕ×MaskRewire 12) := [
  (432,[5, 6, 7, 8, 3, 2, 4, 0, 1, 9, 10, 11]),
  (449,[0, 6, 7, 8, 4, 5, 1, 2, 3, 9, 10, 11]),
  (450,[6, 1, 7, 8, 4, 5, 0, 2, 3, 9, 10, 11]),
  (452,[8, 6, 1, 7, 4, 5, 3, 2, 0, 9, 10, 11]),
  (456,[8, 6, 4, 0, 7, 5, 2, 3, 1, 9, 10, 11]),
  (464,[5, 6, 7, 8, 3, 4, 2, 0, 1, 9, 10, 11]),
  (480,[8, 6, 5, 7, 4, 3, 1, 2, 0, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires1 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_3 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_4 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_5 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_6 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_7 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_8 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_9 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_10 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_11 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_12 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_13 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_14 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_15 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_16 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires1_17
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix2 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeNoCoreTriplesWires1.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeNoCoreTriplesFix1
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_0 : List (ℕ×MaskRewire 12) := [
  (31,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (47,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (55,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (59,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11]),
  (61,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (62,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (79,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_1 : List (ℕ×MaskRewire 12) := [
  (87,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (91,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11]),
  (93,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (94,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (103,[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]),
  (107,[0, 1, 7, 2, 8, 3, 4, 5, 6, 9, 10, 11]),
  (109,[0, 7, 2, 1, 8, 3, 4, 5, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_2 : List (ℕ×MaskRewire 12) := [
  (110,[7, 1, 2, 0, 8, 3, 4, 5, 6, 9, 10, 11]),
  (115,[0, 1, 8, 7, 2, 3, 4, 5, 6, 9, 10, 11]),
  (117,[0, 8, 2, 7, 1, 3, 4, 5, 6, 9, 10, 11]),
  (118,[8, 1, 2, 7, 0, 3, 4, 5, 6, 9, 10, 11]),
  (121,[0, 5, 6, 4, 1, 2, 3, 8, 7, 9, 10, 11]),
  (122,[5, 0, 6, 4, 1, 2, 3, 8, 7, 9, 10, 11]),
  (124,[6, 5, 0, 4, 1, 2, 3, 8, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_3 : List (ℕ×MaskRewire 12) := [
  (143,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10, 11]),
  (151,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10, 11]),
  (155,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10, 11]),
  (157,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10, 11]),
  (158,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11]),
  (167,[0, 1, 2, 7, 8, 4, 6, 3, 5, 9, 10, 11]),
  (171,[0, 1, 6, 4, 7, 3, 8, 2, 5, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_4 : List (ℕ×MaskRewire 12) := [
  (173,[0, 6, 1, 4, 7, 3, 8, 2, 5, 9, 10, 11]),
  (174,[6, 1, 0, 4, 7, 3, 8, 2, 5, 9, 10, 11]),
  (179,[0, 1, 6, 7, 4, 3, 8, 2, 5, 9, 10, 11]),
  (181,[0, 6, 1, 7, 4, 3, 8, 2, 5, 9, 10, 11]),
  (182,[6, 1, 0, 7, 4, 3, 8, 2, 5, 9, 10, 11]),
  (185,[0, 7, 6, 1, 4, 3, 8, 2, 5, 9, 10, 11]),
  (186,[7, 1, 6, 0, 4, 3, 8, 2, 5, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_5 : List (ℕ×MaskRewire 12) := [
  (188,[7, 5, 0, 3, 1, 2, 8, 4, 6, 9, 10, 11]),
  (199,[0, 1, 2, 7, 8, 5, 4, 3, 6, 9, 10, 11]),
  (203,[0, 1, 7, 2, 8, 5, 4, 3, 6, 9, 10, 11]),
  (205,[0, 7, 2, 1, 8, 5, 4, 3, 6, 9, 10, 11]),
  (206,[7, 1, 2, 0, 8, 5, 4, 3, 6, 9, 10, 11]),
  (211,[0, 1, 8, 7, 2, 5, 4, 3, 6, 9, 10, 11]),
  (213,[0, 8, 2, 7, 1, 5, 4, 3, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_6 : List (ℕ×MaskRewire 12) := [
  (214,[8, 1, 2, 7, 0, 5, 4, 3, 6, 9, 10, 11]),
  (217,[0, 5, 6, 4, 1, 8, 3, 2, 7, 9, 10, 11]),
  (218,[5, 0, 6, 4, 1, 8, 3, 2, 7, 9, 10, 11]),
  (220,[6, 5, 0, 4, 1, 8, 3, 2, 7, 9, 10, 11]),
  (227,[0, 1, 5, 7, 8, 2, 4, 3, 6, 9, 10, 11]),
  (229,[0, 5, 2, 7, 8, 1, 4, 3, 6, 9, 10, 11]),
  (230,[5, 1, 2, 7, 8, 0, 4, 3, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_7 : List (ℕ×MaskRewire 12) := [
  (233,[0, 8, 6, 4, 7, 3, 1, 2, 5, 9, 10, 11]),
  (234,[8, 1, 6, 4, 7, 3, 0, 2, 5, 9, 10, 11]),
  (236,[7, 5, 0, 1, 8, 2, 3, 4, 6, 9, 10, 11]),
  (241,[0, 8, 6, 7, 4, 3, 1, 2, 5, 9, 10, 11]),
  (242,[8, 1, 6, 7, 4, 3, 0, 2, 5, 9, 10, 11]),
  (244,[7, 5, 0, 8, 1, 2, 3, 4, 6, 9, 10, 11]),
  (248,[8, 5, 6, 4, 1, 0, 3, 2, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_8 : List (ℕ×MaskRewire 12) := [
  (271,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10, 11]),
  (279,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10, 11]),
  (283,[0, 1, 8, 3, 4, 5, 6, 7, 2, 9, 10, 11]),
  (285,[0, 8, 2, 3, 4, 5, 6, 7, 1, 9, 10, 11]),
  (286,[8, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11]),
  (295,[0, 1, 2, 5, 8, 3, 6, 7, 4, 9, 10, 11]),
  (299,[0, 1, 5, 3, 8, 2, 6, 7, 4, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_9 : List (ℕ×MaskRewire 12) := [
  (301,[0, 5, 2, 3, 8, 1, 6, 7, 4, 9, 10, 11]),
  (302,[5, 1, 2, 3, 8, 0, 6, 7, 4, 9, 10, 11]),
  (307,[0, 1, 6, 7, 4, 3, 8, 5, 2, 9, 10, 11]),
  (309,[0, 6, 1, 7, 4, 3, 8, 5, 2, 9, 10, 11]),
  (310,[6, 1, 0, 7, 4, 3, 8, 5, 2, 9, 10, 11]),
  (313,[0, 7, 6, 1, 4, 3, 8, 5, 2, 9, 10, 11]),
  (314,[7, 1, 6, 0, 4, 3, 8, 5, 2, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_10 : List (ℕ×MaskRewire 12) := [
  (316,[7, 5, 3, 4, 1, 2, 6, 8, 0, 9, 10, 11]),
  (327,[0, 1, 2, 6, 8, 5, 3, 7, 4, 9, 10, 11]),
  (331,[0, 1, 6, 3, 8, 5, 2, 7, 4, 9, 10, 11]),
  (333,[0, 6, 2, 3, 8, 5, 1, 7, 4, 9, 10, 11]),
  (334,[6, 1, 2, 3, 8, 5, 0, 7, 4, 9, 10, 11]),
  (339,[0, 1, 6, 7, 3, 8, 4, 5, 2, 9, 10, 11]),
  (341,[4, 5, 2, 8, 1, 6, 3, 7, 0, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_11 : List (ℕ×MaskRewire 12) := [
  (342,[7, 4, 2, 8, 1, 6, 3, 5, 0, 9, 10, 11]),
  (345,[0, 5, 6, 4, 2, 8, 3, 7, 1, 9, 10, 11]),
  (346,[7, 2, 6, 4, 1, 5, 3, 8, 0, 9, 10, 11]),
  (348,[7, 5, 2, 4, 1, 6, 3, 8, 0, 9, 10, 11]),
  (355,[0, 1, 6, 7, 8, 3, 4, 5, 2, 9, 10, 11]),
  (357,[0, 6, 2, 7, 8, 3, 4, 5, 1, 9, 10, 11]),
  (358,[6, 1, 2, 7, 8, 3, 4, 5, 0, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_12 : List (ℕ×MaskRewire 12) := [
  (361,[0, 7, 6, 1, 8, 3, 4, 5, 2, 9, 10, 11]),
  (362,[7, 1, 6, 0, 8, 3, 4, 5, 2, 9, 10, 11]),
  (364,[7, 5, 1, 4, 6, 2, 3, 8, 0, 9, 10, 11]),
  (369,[0, 8, 6, 7, 1, 3, 4, 5, 2, 9, 10, 11]),
  (370,[8, 1, 6, 7, 0, 3, 4, 5, 2, 9, 10, 11]),
  (372,[7, 5, 4, 6, 1, 2, 3, 8, 0, 9, 10, 11]),
  (376,[7, 5, 6, 4, 1, 2, 3, 8, 0, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_13 : List (ℕ×MaskRewire 12) := [
  (391,[0, 1, 2, 7, 8, 5, 6, 3, 4, 9, 10, 11]),
  (395,[0, 1, 7, 3, 8, 5, 6, 2, 4, 9, 10, 11]),
  (397,[0, 7, 2, 3, 8, 5, 6, 1, 4, 9, 10, 11]),
  (398,[7, 1, 2, 3, 8, 5, 6, 0, 4, 9, 10, 11]),
  (403,[0, 1, 8, 7, 2, 5, 6, 3, 4, 9, 10, 11]),
  (405,[0, 8, 2, 7, 1, 5, 6, 3, 4, 9, 10, 11]),
  (406,[8, 1, 2, 7, 0, 5, 6, 3, 4, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_14 : List (ℕ×MaskRewire 12) := [
  (409,[0, 5, 6, 4, 3, 7, 8, 2, 1, 9, 10, 11]),
  (410,[7, 0, 5, 3, 1, 6, 8, 4, 2, 9, 10, 11]),
  (412,[7, 5, 0, 3, 1, 6, 8, 4, 2, 9, 10, 11]),
  (419,[0, 1, 5, 7, 8, 2, 6, 3, 4, 9, 10, 11]),
  (421,[0, 5, 2, 7, 8, 1, 6, 3, 4, 9, 10, 11]),
  (422,[5, 1, 2, 7, 8, 0, 6, 3, 4, 9, 10, 11]),
  (425,[0, 5, 6, 4, 7, 3, 8, 2, 1, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_15 : List (ℕ×MaskRewire 12) := [
  (426,[5, 1, 6, 4, 7, 3, 8, 2, 0, 9, 10, 11]),
  (428,[6, 5, 0, 4, 7, 3, 8, 2, 1, 9, 10, 11]),
  (433,[0, 5, 6, 7, 4, 3, 8, 1, 2, 9, 10, 11]),
  (434,[5, 1, 6, 7, 4, 3, 8, 0, 2, 9, 10, 11]),
  (436,[7, 5, 3, 8, 1, 2, 6, 4, 0, 9, 10, 11]),
  (440,[7, 5, 6, 4, 0, 3, 8, 2, 1, 9, 10, 11]),
  (451,[0, 1, 6, 7, 8, 5, 2, 3, 4, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_16 : List (ℕ×MaskRewire 12) := [
  (453,[0, 6, 2, 7, 8, 5, 1, 3, 4, 9, 10, 11]),
  (454,[6, 1, 2, 7, 8, 5, 0, 3, 4, 9, 10, 11]),
  (457,[0, 5, 6, 4, 7, 8, 3, 2, 1, 9, 10, 11]),
  (458,[5, 0, 6, 4, 7, 8, 3, 2, 1, 9, 10, 11]),
  (460,[6, 5, 0, 4, 7, 8, 3, 2, 1, 9, 10, 11]),
  (465,[0, 5, 6, 7, 4, 8, 3, 2, 1, 9, 10, 11]),
  (466,[7, 2, 6, 8, 1, 5, 3, 4, 0, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_17 : List (ℕ×MaskRewire 12) := [
  (468,[7, 5, 2, 8, 1, 6, 3, 4, 0, 9, 10, 11]),
  (472,[7, 5, 6, 4, 0, 8, 3, 2, 1, 9, 10, 11]),
  (481,[0, 5, 6, 7, 8, 3, 4, 1, 2, 9, 10, 11]),
  (482,[5, 1, 6, 7, 8, 3, 4, 0, 2, 9, 10, 11]),
  (484,[7, 5, 1, 8, 6, 2, 3, 4, 0, 9, 10, 11]),
  (488,[8, 5, 6, 4, 7, 3, 0, 2, 1, 9, 10, 11]),
  (496,[7, 5, 6, 8, 1, 2, 3, 4, 0, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires2 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_3 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_4 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_5 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_6 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_7 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_8 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_9 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_10 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_11 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_12 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_13 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_14 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_15 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_16 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires2_17
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix3 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeNoCoreTriplesWires2.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeNoCoreTriplesFix2
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix4 : List (ℕ×Bool) := (31,true) :: cardinalityTwelveNineTiedThreeNoCoreTriplesFix2
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_0 : List (ℕ×MaskRewire 12) := [
  (103,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (107,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (109,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (110,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (115,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (117,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (118,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_1 : List (ℕ×MaskRewire 12) := [
  (121,[0, 3, 4, 2, 1, 5, 6, 8, 7, 9, 10, 11]),
  (122,[3, 0, 4, 2, 1, 5, 6, 8, 7, 9, 10, 11]),
  (124,[4, 3, 0, 2, 1, 5, 6, 8, 7, 9, 10, 11]),
  (167,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]),
  (171,[0, 1, 4, 2, 3, 6, 7, 5, 8, 9, 10, 11]),
  (173,[0, 3, 1, 2, 4, 5, 8, 6, 7, 9, 10, 11]),
  (174,[3, 0, 1, 2, 4, 5, 8, 6, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_2 : List (ℕ×MaskRewire 12) := [
  (179,[0, 1, 4, 3, 2, 6, 8, 5, 7, 9, 10, 11]),
  (181,[0, 3, 2, 4, 1, 5, 8, 6, 7, 9, 10, 11]),
  (182,[3, 0, 1, 4, 2, 5, 8, 6, 7, 9, 10, 11]),
  (185,[0, 3, 4, 2, 1, 5, 8, 6, 7, 9, 10, 11]),
  (186,[3, 0, 4, 2, 1, 5, 8, 6, 7, 9, 10, 11]),
  (188,[4, 3, 0, 2, 1, 5, 8, 6, 7, 9, 10, 11]),
  (199,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_3 : List (ℕ×MaskRewire 12) := [
  (203,[0, 1, 4, 2, 3, 7, 6, 5, 8, 9, 10, 11]),
  (205,[0, 4, 1, 2, 3, 7, 6, 5, 8, 9, 10, 11]),
  (206,[4, 1, 0, 2, 3, 7, 6, 5, 8, 9, 10, 11]),
  (211,[0, 1, 4, 3, 2, 7, 6, 5, 8, 9, 10, 11]),
  (213,[0, 4, 1, 3, 2, 7, 6, 5, 8, 9, 10, 11]),
  (214,[4, 1, 0, 3, 2, 7, 6, 5, 8, 9, 10, 11]),
  (217,[0, 3, 4, 1, 2, 7, 6, 5, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_4 : List (ℕ×MaskRewire 12) := [
  (218,[3, 1, 4, 0, 2, 7, 6, 5, 8, 9, 10, 11]),
  (220,[4, 3, 0, 2, 1, 8, 5, 6, 7, 9, 10, 11]),
  (295,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (299,[0, 1, 3, 2, 4, 5, 8, 7, 6, 9, 10, 11]),
  (301,[0, 3, 2, 1, 4, 5, 8, 7, 6, 9, 10, 11]),
  (302,[3, 1, 2, 0, 4, 5, 8, 7, 6, 9, 10, 11]),
  (307,[0, 1, 4, 3, 2, 5, 8, 7, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_5 : List (ℕ×MaskRewire 12) := [
  (309,[0, 4, 2, 3, 1, 5, 8, 7, 6, 9, 10, 11]),
  (310,[4, 1, 2, 3, 0, 5, 8, 7, 6, 9, 10, 11]),
  (313,[0, 3, 4, 2, 1, 6, 7, 8, 5, 9, 10, 11]),
  (314,[4, 0, 3, 2, 1, 5, 8, 7, 6, 9, 10, 11]),
  (316,[4, 3, 0, 2, 1, 5, 8, 7, 6, 9, 10, 11]),
  (327,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10, 11]),
  (331,[0, 1, 4, 2, 3, 7, 6, 8, 5, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_6 : List (ℕ×MaskRewire 12) := [
  (333,[0, 4, 1, 2, 3, 7, 6, 8, 5, 9, 10, 11]),
  (334,[4, 1, 0, 2, 3, 7, 6, 8, 5, 9, 10, 11]),
  (339,[0, 1, 4, 3, 2, 7, 5, 8, 6, 9, 10, 11]),
  (341,[0, 3, 2, 4, 1, 7, 6, 8, 5, 9, 10, 11]),
  (342,[3, 0, 2, 4, 1, 7, 6, 8, 5, 9, 10, 11]),
  (345,[0, 3, 4, 2, 1, 7, 6, 8, 5, 9, 10, 11]),
  (346,[3, 1, 4, 2, 0, 7, 6, 8, 5, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_7 : List (ℕ×MaskRewire 12) := [
  (348,[4, 3, 0, 2, 1, 7, 6, 8, 5, 9, 10, 11]),
  (391,[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]),
  (395,[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10, 11]),
  (397,[0, 3, 2, 1, 4, 7, 8, 5, 6, 9, 10, 11]),
  (398,[3, 1, 2, 0, 4, 7, 8, 5, 6, 9, 10, 11]),
  (403,[0, 1, 4, 3, 2, 7, 8, 5, 6, 9, 10, 11]),
  (405,[0, 4, 2, 3, 1, 7, 8, 5, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_8 : List (ℕ×MaskRewire 12) := [
  (406,[4, 1, 2, 3, 0, 7, 8, 5, 6, 9, 10, 11]),
  (409,[0, 3, 4, 1, 2, 7, 8, 5, 6, 9, 10, 11]),
  (410,[3, 1, 4, 0, 2, 7, 8, 5, 6, 9, 10, 11]),
  (412,[4, 3, 0, 2, 1, 7, 8, 6, 5, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires4 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_3 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_4 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_5 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_6 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_7 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires4_8
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix5 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeNoCoreTriplesWires4.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeNoCoreTriplesFix4
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix6 : List (ℕ×Bool) := (103,true) :: cardinalityTwelveNineTiedThreeNoCoreTriplesFix4
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix7 : List (ℕ×Bool) := (15,true) :: cardinalityTwelveNineTiedThreeNoCoreTriplesFix1
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_0 : List (ℕ×MaskRewire 12) := [
  (51,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (53,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (54,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (57,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (58,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (60,[2, 3, 1, 0, 5, 4, 7, 8, 6, 9, 10, 11]),
  (83,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_1 : List (ℕ×MaskRewire 12) := [
  (85,[0, 3, 1, 2, 5, 7, 4, 8, 6, 9, 10, 11]),
  (86,[3, 0, 1, 2, 5, 7, 4, 8, 6, 9, 10, 11]),
  (89,[0, 3, 2, 1, 4, 8, 5, 7, 6, 9, 10, 11]),
  (90,[2, 1, 3, 0, 5, 7, 4, 8, 6, 9, 10, 11]),
  (92,[2, 3, 1, 0, 5, 7, 4, 8, 6, 9, 10, 11]),
  (99,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (101,[0, 3, 1, 2, 7, 5, 4, 6, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_2 : List (ℕ×MaskRewire 12) := [
  (102,[2, 0, 1, 3, 7, 5, 4, 8, 6, 9, 10, 11]),
  (105,[0, 3, 2, 1, 7, 4, 5, 8, 6, 9, 10, 11]),
  (106,[2, 1, 3, 0, 7, 5, 4, 8, 6, 9, 10, 11]),
  (108,[2, 3, 1, 0, 7, 5, 4, 8, 6, 9, 10, 11]),
  (147,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 11]),
  (149,[0, 3, 1, 2, 5, 7, 8, 4, 6, 9, 10, 11]),
  (150,[3, 0, 1, 2, 5, 7, 8, 4, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_3 : List (ℕ×MaskRewire 12) := [
  (153,[0, 3, 2, 1, 5, 8, 7, 4, 6, 9, 10, 11]),
  (154,[2, 1, 3, 0, 5, 7, 8, 4, 6, 9, 10, 11]),
  (156,[2, 3, 1, 0, 5, 7, 8, 4, 6, 9, 10, 11]),
  (163,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10, 11]),
  (165,[0, 3, 1, 2, 7, 5, 8, 4, 6, 9, 10, 11]),
  (166,[3, 0, 1, 2, 7, 5, 8, 4, 6, 9, 10, 11]),
  (169,[0, 3, 2, 1, 7, 5, 8, 4, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_4 : List (ℕ×MaskRewire 12) := [
  (170,[2, 1, 3, 0, 7, 5, 8, 4, 6, 9, 10, 11]),
  (172,[2, 3, 1, 0, 7, 5, 8, 4, 6, 9, 10, 11]),
  (195,[0, 1, 2, 3, 7, 8, 5, 4, 6, 9, 10, 11]),
  (197,[0, 2, 1, 3, 7, 8, 5, 4, 6, 9, 10, 11]),
  (198,[2, 1, 0, 3, 7, 8, 5, 4, 6, 9, 10, 11]),
  (201,[0, 3, 2, 1, 7, 8, 5, 4, 6, 9, 10, 11]),
  (202,[3, 1, 2, 0, 7, 8, 5, 4, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_5 : List (ℕ×MaskRewire 12) := [
  (204,[2, 3, 0, 1, 7, 8, 5, 4, 6, 9, 10, 11]),
  (275,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10, 11]),
  (277,[0, 2, 1, 3, 4, 8, 6, 7, 5, 9, 10, 11]),
  (278,[2, 1, 0, 3, 4, 8, 6, 7, 5, 9, 10, 11]),
  (281,[0, 3, 2, 1, 4, 8, 6, 7, 5, 9, 10, 11]),
  (282,[3, 1, 2, 0, 4, 8, 6, 7, 5, 9, 10, 11]),
  (284,[2, 3, 1, 0, 5, 7, 6, 8, 4, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_6 : List (ℕ×MaskRewire 12) := [
  (291,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10, 11]),
  (293,[0, 3, 1, 2, 7, 5, 8, 6, 4, 9, 10, 11]),
  (294,[3, 0, 1, 2, 7, 5, 8, 6, 4, 9, 10, 11]),
  (297,[0, 3, 2, 1, 7, 5, 8, 6, 4, 9, 10, 11]),
  (298,[3, 0, 2, 1, 7, 5, 8, 6, 4, 9, 10, 11]),
  (300,[2, 3, 0, 1, 7, 5, 8, 6, 4, 9, 10, 11]),
  (323,[0, 1, 2, 3, 6, 8, 4, 7, 5, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_7 : List (ℕ×MaskRewire 12) := [
  (325,[0, 3, 1, 2, 7, 8, 5, 6, 4, 9, 10, 11]),
  (326,[2, 0, 1, 3, 7, 6, 4, 8, 5, 9, 10, 11]),
  (329,[0, 3, 2, 1, 7, 8, 5, 6, 4, 9, 10, 11]),
  (330,[3, 0, 2, 1, 7, 8, 5, 6, 4, 9, 10, 11]),
  (332,[2, 3, 0, 1, 7, 8, 5, 6, 4, 9, 10, 11]),
  (387,[0, 1, 2, 3, 7, 8, 6, 4, 5, 9, 10, 11]),
  (389,[0, 2, 1, 3, 7, 8, 6, 4, 5, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_8 : List (ℕ×MaskRewire 12) := [
  (390,[2, 1, 0, 3, 7, 8, 6, 4, 5, 9, 10, 11]),
  (393,[0, 3, 2, 1, 7, 8, 6, 4, 5, 9, 10, 11]),
  (394,[3, 1, 2, 0, 7, 8, 6, 4, 5, 9, 10, 11]),
  (396,[2, 3, 1, 0, 8, 7, 6, 5, 4, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires7 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_3 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_4 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_5 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_6 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_7 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires7_8
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix8 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeNoCoreTriplesWires7.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeNoCoreTriplesFix7
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_0 : List (ℕ×MaskRewire 12) := [
  (115,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (117,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (118,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (121,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (122,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (124,[2, 3, 1, 0, 5, 4, 6, 7, 8, 9, 10, 11]),
  (179,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_1 : List (ℕ×MaskRewire 12) := [
  (181,[0, 3, 1, 2, 4, 6, 8, 5, 7, 9, 10, 11]),
  (182,[3, 0, 1, 2, 4, 6, 8, 5, 7, 9, 10, 11]),
  (185,[0, 3, 2, 1, 4, 6, 8, 5, 7, 9, 10, 11]),
  (186,[3, 0, 2, 1, 4, 6, 8, 5, 7, 9, 10, 11]),
  (188,[2, 3, 0, 1, 4, 6, 8, 5, 7, 9, 10, 11]),
  (211,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 11]),
  (213,[0, 3, 1, 2, 4, 8, 6, 5, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_2 : List (ℕ×MaskRewire 12) := [
  (214,[3, 0, 1, 2, 4, 8, 6, 5, 7, 9, 10, 11]),
  (217,[0, 3, 2, 1, 6, 7, 4, 5, 8, 9, 10, 11]),
  (218,[2, 1, 3, 0, 4, 8, 6, 5, 7, 9, 10, 11]),
  (220,[2, 3, 1, 0, 4, 8, 6, 5, 7, 9, 10, 11]),
  (227,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10, 11]),
  (229,[0, 3, 1, 2, 8, 6, 4, 5, 7, 9, 10, 11]),
  (230,[2, 0, 1, 3, 8, 4, 5, 6, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_3 : List (ℕ×MaskRewire 12) := [
  (233,[0, 3, 2, 1, 8, 6, 4, 5, 7, 9, 10, 11]),
  (234,[3, 0, 2, 1, 8, 6, 4, 5, 7, 9, 10, 11]),
  (236,[2, 3, 0, 1, 8, 6, 4, 5, 7, 9, 10, 11]),
  (307,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (309,[0, 2, 1, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (310,[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (313,[0, 3, 2, 1, 4, 5, 8, 7, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_4 : List (ℕ×MaskRewire 12) := [
  (314,[3, 1, 2, 0, 4, 5, 8, 7, 6, 9, 10, 11]),
  (316,[2, 3, 1, 0, 6, 4, 8, 7, 5, 9, 10, 11]),
  (339,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10, 11]),
  (341,[0, 3, 1, 2, 4, 8, 6, 7, 5, 9, 10, 11]),
  (342,[3, 0, 1, 2, 4, 8, 6, 7, 5, 9, 10, 11]),
  (345,[0, 3, 2, 1, 5, 7, 4, 8, 6, 9, 10, 11]),
  (346,[2, 1, 3, 0, 4, 8, 6, 7, 5, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_5 : List (ℕ×MaskRewire 12) := [
  (348,[2, 3, 1, 0, 4, 8, 6, 7, 5, 9, 10, 11]),
  (355,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10, 11]),
  (357,[0, 3, 1, 2, 8, 4, 6, 7, 5, 9, 10, 11]),
  (358,[3, 0, 1, 2, 8, 4, 6, 7, 5, 9, 10, 11]),
  (361,[0, 3, 2, 1, 8, 5, 4, 7, 6, 9, 10, 11]),
  (362,[2, 1, 3, 0, 8, 4, 6, 7, 5, 9, 10, 11]),
  (364,[2, 3, 1, 0, 8, 4, 6, 7, 5, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_6 : List (ℕ×MaskRewire 12) := [
  (403,[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]),
  (405,[0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10, 11]),
  (406,[2, 1, 0, 3, 4, 7, 8, 5, 6, 9, 10, 11]),
  (409,[0, 3, 2, 1, 4, 7, 8, 5, 6, 9, 10, 11]),
  (410,[3, 1, 2, 0, 4, 7, 8, 5, 6, 9, 10, 11]),
  (412,[2, 3, 1, 0, 4, 8, 7, 6, 5, 9, 10, 11]),
  (419,[0, 1, 2, 3, 7, 5, 8, 4, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_7 : List (ℕ×MaskRewire 12) := [
  (421,[0, 3, 1, 2, 7, 6, 8, 5, 4, 9, 10, 11]),
  (422,[2, 0, 1, 3, 8, 4, 7, 6, 5, 9, 10, 11]),
  (425,[0, 3, 2, 1, 8, 4, 7, 5, 6, 9, 10, 11]),
  (426,[2, 1, 3, 0, 8, 4, 7, 6, 5, 9, 10, 11]),
  (428,[2, 3, 1, 0, 8, 4, 7, 6, 5, 9, 10, 11]),
  (451,[0, 1, 2, 3, 8, 7, 4, 5, 6, 9, 10, 11]),
  (453,[0, 2, 1, 3, 8, 7, 4, 5, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_8 : List (ℕ×MaskRewire 12) := [
  (454,[2, 1, 0, 3, 8, 7, 4, 5, 6, 9, 10, 11]),
  (457,[0, 3, 2, 1, 8, 7, 4, 5, 6, 9, 10, 11]),
  (458,[3, 1, 2, 0, 8, 7, 4, 5, 6, 9, 10, 11]),
  (460,[2, 3, 0, 1, 8, 7, 4, 5, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires8 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_3 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_4 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_5 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_6 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_7 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires8_8
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix9 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeNoCoreTriplesWires8.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeNoCoreTriplesFix8
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_0 : List (ℕ×MaskRewire 12) := [
  (113,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (114,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (116,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (120,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (177,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]),
  (178,[3, 0, 2, 1, 4, 6, 8, 5, 7, 9, 10, 11]),
  (180,[3, 1, 0, 2, 4, 6, 8, 5, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_1 : List (ℕ×MaskRewire 12) := [
  (184,[3, 1, 2, 0, 4, 6, 8, 5, 7, 9, 10, 11]),
  (209,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 11]),
  (210,[3, 0, 1, 2, 4, 8, 6, 5, 7, 9, 10, 11]),
  (212,[3, 1, 0, 2, 4, 8, 6, 5, 7, 9, 10, 11]),
  (216,[3, 1, 2, 0, 6, 7, 4, 5, 8, 9, 10, 11]),
  (225,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10, 11]),
  (226,[3, 0, 2, 1, 8, 6, 4, 5, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_2 : List (ℕ×MaskRewire 12) := [
  (228,[3, 1, 0, 2, 8, 6, 4, 5, 7, 9, 10, 11]),
  (232,[3, 1, 2, 0, 8, 6, 4, 5, 7, 9, 10, 11]),
  (305,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (306,[1, 0, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (308,[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (312,[3, 1, 2, 0, 4, 5, 8, 7, 6, 9, 10, 11]),
  (337,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_3 : List (ℕ×MaskRewire 12) := [
  (338,[3, 0, 1, 2, 4, 8, 6, 7, 5, 9, 10, 11]),
  (340,[3, 1, 0, 2, 4, 8, 6, 7, 5, 9, 10, 11]),
  (344,[3, 1, 2, 0, 5, 7, 4, 8, 6, 9, 10, 11]),
  (353,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10, 11]),
  (354,[3, 0, 1, 2, 8, 4, 6, 7, 5, 9, 10, 11]),
  (356,[3, 1, 0, 2, 8, 4, 6, 7, 5, 9, 10, 11]),
  (360,[3, 1, 2, 0, 8, 5, 4, 7, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_4 : List (ℕ×MaskRewire 12) := [
  (401,[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]),
  (402,[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]),
  (404,[2, 1, 0, 3, 4, 7, 8, 5, 6, 9, 10, 11]),
  (408,[3, 1, 2, 0, 4, 7, 8, 5, 6, 9, 10, 11]),
  (417,[0, 1, 2, 3, 7, 5, 8, 4, 6, 9, 10, 11]),
  (418,[3, 0, 1, 2, 8, 4, 7, 6, 5, 9, 10, 11]),
  (420,[3, 1, 0, 2, 7, 6, 8, 5, 4, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_5 : List (ℕ×MaskRewire 12) := [
  (424,[3, 1, 2, 0, 8, 4, 7, 5, 6, 9, 10, 11]),
  (449,[0, 1, 2, 3, 8, 7, 4, 5, 6, 9, 10, 11]),
  (450,[1, 0, 2, 3, 8, 7, 4, 5, 6, 9, 10, 11]),
  (452,[2, 1, 0, 3, 8, 7, 4, 5, 6, 9, 10, 11]),
  (456,[3, 1, 2, 0, 8, 7, 4, 5, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires9 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_3 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_4 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires9_5
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix10 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeNoCoreTriplesWires9.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeNoCoreTriplesFix9
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix11 : List (ℕ×Bool) := (113,true) :: cardinalityTwelveNineTiedThreeNoCoreTriplesFix9
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix12 : List (ℕ×Bool) := (115,true) :: cardinalityTwelveNineTiedThreeNoCoreTriplesFix8
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires12_0 : List (ℕ×MaskRewire 12) := [
  (181,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (182,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (185,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (186,[1, 0, 3, 2, 5, 4, 6, 7, 8, 9, 10, 11]),
  (213,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (214,[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (217,[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires12_1 : List (ℕ×MaskRewire 12) := [
  (218,[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11]),
  (229,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (230,[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]),
  (233,[0, 1, 3, 2, 6, 4, 5, 7, 8, 9, 10, 11]),
  (234,[1, 0, 3, 2, 6, 4, 5, 7, 8, 9, 10, 11]),
  (309,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]),
  (310,[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires12_2 : List (ℕ×MaskRewire 12) := [
  (313,[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11]),
  (314,[1, 0, 3, 2, 5, 4, 6, 8, 7, 9, 10, 11]),
  (341,[0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]),
  (342,[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]),
  (345,[0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11]),
  (346,[1, 0, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11]),
  (357,[0, 1, 2, 3, 6, 5, 4, 8, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires12_3 : List (ℕ×MaskRewire 12) := [
  (358,[1, 0, 2, 3, 6, 4, 5, 8, 7, 9, 10, 11]),
  (361,[0, 1, 3, 2, 6, 4, 5, 8, 7, 9, 10, 11]),
  (362,[1, 0, 3, 2, 6, 4, 5, 8, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires12 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeNoCoreTriplesWires12_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires12_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires12_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires12_3
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix13 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeNoCoreTriplesWires12.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeNoCoreTriplesFix12
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires13_0 : List (ℕ×MaskRewire 12) := [
  (177,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (178,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (209,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (210,[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (225,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (226,[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10, 11]),
  (305,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires13_1 : List (ℕ×MaskRewire 12) := [
  (306,[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]),
  (337,[0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]),
  (338,[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11]),
  (353,[0, 1, 2, 3, 6, 5, 4, 8, 7, 9, 10, 11]),
  (354,[1, 0, 2, 3, 6, 4, 5, 8, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires13 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeNoCoreTriplesWires13_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires13_1
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix14 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeNoCoreTriplesWires13.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeNoCoreTriplesFix13
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix15 : List (ℕ×Bool) := (177,true) :: cardinalityTwelveNineTiedThreeNoCoreTriplesFix13
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix16 : List (ℕ×Bool) := (181,true) :: cardinalityTwelveNineTiedThreeNoCoreTriplesFix12
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix17 : List (ℕ×Bool) := (51,true) :: cardinalityTwelveNineTiedThreeNoCoreTriplesFix7
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires17_0 : List (ℕ×MaskRewire 12) := [
  (85,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (86,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (89,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (90,[1, 0, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11]),
  (101,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (102,[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]),
  (105,[0, 1, 3, 2, 5, 4, 6, 8, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires17_1 : List (ℕ×MaskRewire 12) := [
  (106,[1, 0, 3, 2, 5, 4, 6, 8, 7, 9, 10, 11]),
  (149,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]),
  (150,[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]),
  (153,[0, 1, 3, 2, 4, 5, 8, 6, 7, 9, 10, 11]),
  (154,[1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]),
  (165,[0, 1, 2, 3, 5, 4, 8, 6, 7, 9, 10, 11]),
  (166,[1, 0, 2, 3, 5, 4, 8, 6, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires17_2 : List (ℕ×MaskRewire 12) := [
  (169,[0, 1, 3, 2, 5, 4, 8, 6, 7, 9, 10, 11]),
  (170,[1, 0, 3, 2, 5, 4, 8, 6, 7, 9, 10, 11]),
  (277,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (278,[1, 0, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (281,[0, 1, 3, 2, 4, 5, 8, 7, 6, 9, 10, 11]),
  (282,[1, 0, 3, 2, 4, 5, 7, 8, 6, 9, 10, 11]),
  (293,[0, 1, 2, 3, 5, 4, 8, 7, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires17_3 : List (ℕ×MaskRewire 12) := [
  (294,[1, 0, 2, 3, 5, 4, 8, 7, 6, 9, 10, 11]),
  (297,[0, 1, 3, 2, 5, 4, 8, 7, 6, 9, 10, 11]),
  (298,[1, 0, 3, 2, 5, 4, 7, 8, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires17 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeNoCoreTriplesWires17_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires17_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires17_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires17_3
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix18 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeNoCoreTriplesWires17.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeNoCoreTriplesFix17
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires18_0 : List (ℕ×MaskRewire 12) := [
  (213,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (214,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (217,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (218,[1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11]),
  (229,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (230,[1, 0, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]),
  (233,[0, 1, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires18_1 : List (ℕ×MaskRewire 12) := [
  (234,[1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11]),
  (341,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]),
  (342,[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]),
  (345,[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11]),
  (346,[1, 0, 3, 2, 4, 5, 7, 8, 6, 9, 10, 11]),
  (357,[0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]),
  (358,[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires18_2 : List (ℕ×MaskRewire 12) := [
  (361,[0, 1, 3, 2, 5, 4, 6, 8, 7, 9, 10, 11]),
  (362,[1, 0, 3, 2, 5, 4, 7, 8, 6, 9, 10, 11]),
  (405,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (406,[1, 0, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (409,[0, 1, 3, 2, 4, 5, 8, 6, 7, 9, 10, 11]),
  (410,[1, 0, 3, 2, 4, 5, 8, 7, 6, 9, 10, 11]),
  (421,[0, 1, 2, 3, 5, 4, 8, 6, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires18_3 : List (ℕ×MaskRewire 12) := [
  (422,[1, 0, 2, 3, 5, 4, 8, 6, 7, 9, 10, 11]),
  (425,[0, 1, 3, 2, 5, 4, 8, 6, 7, 9, 10, 11]),
  (426,[1, 0, 3, 2, 5, 4, 8, 6, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires18 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeNoCoreTriplesWires18_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires18_1 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires18_2 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires18_3
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix19 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeNoCoreTriplesWires18.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeNoCoreTriplesFix18
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires19_0 : List (ℕ×MaskRewire 12) := [
  (209,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (210,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (225,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (226,[1, 0, 2, 3, 5, 4, 7, 6, 8, 9, 10, 11]),
  (337,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]),
  (338,[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]),
  (353,[0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires19_1 : List (ℕ×MaskRewire 12) := [
  (354,[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11]),
  (401,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (402,[1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10, 11]),
  (417,[0, 1, 2, 3, 5, 4, 8, 6, 7, 9, 10, 11]),
  (418,[1, 0, 2, 3, 5, 4, 8, 6, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeNoCoreTriplesWires19 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeNoCoreTriplesWires19_0 ++ cardinalityTwelveNineTiedThreeNoCoreTriplesWires19_1
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix20 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeNoCoreTriplesWires19.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeNoCoreTriplesFix19
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix21 : List (ℕ×Bool) := (209,true) :: cardinalityTwelveNineTiedThreeNoCoreTriplesFix19
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix22 : List (ℕ×Bool) := (213,true) :: cardinalityTwelveNineTiedThreeNoCoreTriplesFix18
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix23 : List (ℕ×Bool) := (85,true) :: cardinalityTwelveNineTiedThreeNoCoreTriplesFix17
def cardinalityTwelveNineTiedThreeNoCoreTriplesFix24 : List (ℕ×Bool) := (3584,true) :: cardinalityTwelveNineTiedThreeNoCoreTriplesFix0

end UnionClosedBoundary.FiniteMask
