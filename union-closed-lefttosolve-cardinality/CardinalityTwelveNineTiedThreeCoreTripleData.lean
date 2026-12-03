import CardinalityOrbitSortedCheck
import CardinalityFiniteOmissionProofTree
import CardinalityTwelveLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveNineTiedThreeCoreTripleShape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (3, 0)]
def cardinalityTwelveNineTiedThreeCoreTripleSlots : ℕ := 1044388881413152506691752710716624382579964249047383780384233483283953907971557456848826811934997558340890106714439262837987573438185793607263236087851365200051875641980331233831654138225785083950552277465749725235095346794307599601916087333516532942974033504539897429691338256245201060803893914535756384924757041798244241656545641414576100988009517891277903053850630109607319540033880632242425456060133987088207847373509950857727512811482781670828018113209720113850772787118931384198035255314569428297858654674819878295931951612735918579381952979004467723451612834609145530712975587703809887737448837244342164765292223584369719168580203918155231780794286212784646640264911492068739663672961613655107153149467577538951776559864084508291340117804798207370283883021174281032915911211373695854428745300120988576720486238694816539630120202528981240127461555464065330616397193337364233870706821634199768000982946063153142934354462820278311417815365827129985730537103193741314694122117896892808662403470717392679243415560907620674710301825702085449876490116011410553594614582192939905276301716368665580871035267490965281463014990633577033791113226974104212454263914046931084084578753625609047765970899477904341699751550197528094871579584641
def cardinalityTwelveNineTiedThreeCoreTripleFix0 : List (ℕ×Bool) := [(7,true)]
def cardinalityTwelveNineTiedThreeCoreTripleWires0_0 : List (ℕ×MaskRewire 12) := [
  (25,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (26,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (28,[1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (41,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (42,[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (44,[1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (49,[0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires0_1 : List (ℕ×MaskRewire 12) := [
  (50,[1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10, 11]),
  (52,[1, 2, 0, 5, 3, 4, 6, 7, 8, 9, 10, 11]),
  (73,[0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]),
  (74,[1, 0, 2, 3, 5, 6, 4, 7, 8, 9, 10, 11]),
  (76,[1, 2, 0, 3, 5, 6, 4, 7, 8, 9, 10, 11]),
  (81,[0, 1, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11]),
  (82,[1, 0, 2, 5, 3, 6, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires0_2 : List (ℕ×MaskRewire 12) := [
  (84,[1, 2, 0, 5, 3, 6, 4, 7, 8, 9, 10, 11]),
  (97,[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]),
  (98,[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]),
  (100,[1, 2, 0, 5, 6, 3, 4, 7, 8, 9, 10, 11]),
  (137,[0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]),
  (138,[1, 0, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11]),
  (140,[1, 2, 0, 3, 5, 6, 7, 4, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires0_3 : List (ℕ×MaskRewire 12) := [
  (145,[0, 1, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]),
  (146,[1, 0, 2, 5, 3, 6, 7, 4, 8, 9, 10, 11]),
  (148,[1, 2, 0, 5, 3, 6, 7, 4, 8, 9, 10, 11]),
  (161,[0, 1, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]),
  (162,[1, 0, 2, 5, 6, 3, 7, 4, 8, 9, 10, 11]),
  (164,[1, 2, 0, 5, 6, 3, 7, 4, 8, 9, 10, 11]),
  (193,[0, 1, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires0_4 : List (ℕ×MaskRewire 12) := [
  (194,[1, 0, 2, 5, 6, 7, 3, 4, 8, 9, 10, 11]),
  (196,[1, 2, 0, 5, 6, 7, 3, 4, 8, 9, 10, 11]),
  (265,[0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]),
  (266,[1, 0, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11]),
  (268,[1, 2, 0, 3, 5, 6, 7, 8, 4, 9, 10, 11]),
  (273,[0, 1, 2, 5, 3, 6, 7, 8, 4, 9, 10, 11]),
  (274,[1, 0, 2, 5, 3, 6, 7, 8, 4, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires0_5 : List (ℕ×MaskRewire 12) := [
  (276,[1, 2, 0, 5, 3, 6, 7, 8, 4, 9, 10, 11]),
  (289,[0, 1, 2, 5, 6, 3, 7, 8, 4, 9, 10, 11]),
  (290,[1, 0, 2, 5, 6, 3, 7, 8, 4, 9, 10, 11]),
  (292,[1, 2, 0, 5, 6, 3, 7, 8, 4, 9, 10, 11]),
  (321,[0, 1, 2, 5, 6, 7, 3, 8, 4, 9, 10, 11]),
  (322,[1, 0, 2, 5, 6, 7, 3, 8, 4, 9, 10, 11]),
  (324,[1, 2, 0, 5, 6, 7, 3, 8, 4, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires0_6 : List (ℕ×MaskRewire 12) := [
  (385,[0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]),
  (386,[1, 0, 2, 5, 6, 7, 8, 3, 4, 9, 10, 11]),
  (388,[1, 2, 0, 5, 6, 7, 8, 3, 4, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires0 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires0_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires0_1 ++ cardinalityTwelveNineTiedThreeCoreTripleWires0_2 ++ cardinalityTwelveNineTiedThreeCoreTripleWires0_3 ++ cardinalityTwelveNineTiedThreeCoreTripleWires0_4 ++ cardinalityTwelveNineTiedThreeCoreTripleWires0_5 ++ cardinalityTwelveNineTiedThreeCoreTripleWires0_6
def cardinalityTwelveNineTiedThreeCoreTripleFix1 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires0.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix0
def cardinalityTwelveNineTiedThreeCoreTripleWires1_0 : List (ℕ×MaskRewire 12) := [
  (56,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (88,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (104,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (112,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (152,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 11]),
  (168,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10, 11]),
  (176,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires1_1 : List (ℕ×MaskRewire 12) := [
  (200,[0, 1, 2, 3, 7, 8, 5, 4, 6, 9, 10, 11]),
  (208,[0, 1, 2, 7, 3, 8, 5, 4, 6, 9, 10, 11]),
  (224,[0, 1, 2, 8, 7, 3, 5, 4, 6, 9, 10, 11]),
  (280,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10, 11]),
  (296,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10, 11]),
  (304,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10, 11]),
  (328,[0, 1, 2, 3, 6, 8, 4, 7, 5, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires1_2 : List (ℕ×MaskRewire 12) := [
  (336,[0, 1, 2, 6, 4, 8, 3, 7, 5, 9, 10, 11]),
  (352,[0, 1, 2, 8, 7, 3, 5, 6, 4, 9, 10, 11]),
  (392,[0, 1, 2, 3, 7, 8, 6, 4, 5, 9, 10, 11]),
  (400,[0, 1, 2, 7, 4, 8, 6, 3, 5, 9, 10, 11]),
  (416,[0, 1, 2, 8, 7, 3, 6, 4, 5, 9, 10, 11]),
  (448,[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires1 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires1_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires1_1 ++ cardinalityTwelveNineTiedThreeCoreTripleWires1_2
def cardinalityTwelveNineTiedThreeCoreTripleFix2 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires1.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix1
def cardinalityTwelveNineTiedThreeCoreTripleWires2_0 : List (ℕ×MaskRewire 12) := [
  (11,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (13,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (14,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (19,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (21,[0, 2, 1, 8, 3, 5, 6, 7, 4, 9, 10, 11]),
  (22,[2, 0, 1, 8, 3, 5, 6, 4, 7, 9, 10, 11]),
  (35,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires2_1 : List (ℕ×MaskRewire 12) := [
  (37,[0, 2, 1, 8, 4, 3, 6, 7, 5, 9, 10, 11]),
  (38,[2, 0, 1, 8, 4, 3, 6, 5, 7, 9, 10, 11]),
  (67,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (69,[0, 2, 1, 8, 4, 5, 3, 7, 6, 9, 10, 11]),
  (70,[2, 0, 1, 8, 4, 5, 3, 6, 7, 9, 10, 11]),
  (131,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10, 11]),
  (133,[0, 2, 1, 8, 4, 5, 6, 3, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires2_2 : List (ℕ×MaskRewire 12) := [
  (134,[2, 0, 1, 8, 4, 5, 6, 3, 7, 9, 10, 11]),
  (259,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10, 11]),
  (261,[0, 2, 1, 8, 4, 5, 6, 7, 3, 9, 10, 11]),
  (262,[2, 1, 0, 8, 4, 5, 6, 7, 3, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires2 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires2_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires2_1 ++ cardinalityTwelveNineTiedThreeCoreTripleWires2_2
def cardinalityTwelveNineTiedThreeCoreTripleFix3 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires2.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix2
def cardinalityTwelveNineTiedThreeCoreTripleWires3_0 : List (ℕ×MaskRewire 12) := [
  (3584,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires3 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires3_0
def cardinalityTwelveNineTiedThreeCoreTripleFix4 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires3.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix3
def cardinalityTwelveNineTiedThreeCoreTripleWires4_0 : List (ℕ×MaskRewire 12) := [
  (57,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (58,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (60,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (89,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (90,[2, 0, 1, 5, 4, 6, 3, 8, 7, 9, 10, 11]),
  (92,[2, 1, 0, 5, 4, 6, 3, 8, 7, 9, 10, 11]),
  (105,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires4_1 : List (ℕ×MaskRewire 12) := [
  (106,[2, 0, 1, 5, 6, 4, 3, 8, 7, 9, 10, 11]),
  (108,[2, 1, 0, 4, 7, 3, 5, 6, 8, 9, 10, 11]),
  (113,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (114,[2, 0, 1, 6, 4, 5, 3, 8, 7, 9, 10, 11]),
  (116,[2, 1, 0, 8, 4, 3, 5, 6, 7, 9, 10, 11]),
  (153,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 11]),
  (154,[2, 0, 1, 5, 4, 6, 8, 3, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires4_2 : List (ℕ×MaskRewire 12) := [
  (156,[2, 1, 0, 3, 4, 8, 6, 5, 7, 9, 10, 11]),
  (169,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10, 11]),
  (170,[2, 0, 1, 5, 6, 4, 8, 3, 7, 9, 10, 11]),
  (172,[2, 1, 0, 4, 7, 3, 6, 5, 8, 9, 10, 11]),
  (177,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10, 11]),
  (178,[2, 0, 1, 8, 4, 3, 6, 5, 7, 9, 10, 11]),
  (180,[2, 1, 0, 8, 4, 3, 6, 5, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires4_3 : List (ℕ×MaskRewire 12) := [
  (201,[0, 1, 2, 3, 7, 8, 5, 4, 6, 9, 10, 11]),
  (202,[1, 0, 2, 3, 7, 8, 5, 4, 6, 9, 10, 11]),
  (204,[2, 1, 0, 3, 7, 8, 5, 4, 6, 9, 10, 11]),
  (209,[0, 1, 2, 7, 3, 8, 5, 4, 6, 9, 10, 11]),
  (210,[2, 0, 1, 8, 4, 6, 3, 5, 7, 9, 10, 11]),
  (212,[2, 1, 0, 8, 4, 6, 3, 5, 7, 9, 10, 11]),
  (225,[0, 1, 2, 8, 7, 3, 5, 4, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires4_4 : List (ℕ×MaskRewire 12) := [
  (226,[1, 0, 2, 8, 7, 3, 5, 4, 6, 9, 10, 11]),
  (228,[2, 1, 0, 8, 7, 3, 5, 4, 6, 9, 10, 11]),
  (281,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10, 11]),
  (282,[1, 0, 2, 3, 4, 8, 6, 7, 5, 9, 10, 11]),
  (284,[2, 1, 0, 3, 4, 8, 6, 7, 5, 9, 10, 11]),
  (297,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10, 11]),
  (298,[2, 0, 1, 5, 6, 4, 8, 7, 3, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires4_5 : List (ℕ×MaskRewire 12) := [
  (300,[2, 1, 0, 5, 7, 3, 8, 6, 4, 9, 10, 11]),
  (305,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10, 11]),
  (306,[2, 0, 1, 6, 5, 4, 8, 7, 3, 9, 10, 11]),
  (308,[2, 1, 0, 8, 5, 3, 7, 6, 4, 9, 10, 11]),
  (329,[0, 1, 2, 3, 6, 8, 4, 7, 5, 9, 10, 11]),
  (330,[2, 0, 1, 5, 7, 6, 3, 8, 4, 9, 10, 11]),
  (332,[2, 1, 0, 3, 7, 8, 5, 6, 4, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires4_6 : List (ℕ×MaskRewire 12) := [
  (337,[0, 1, 2, 6, 4, 8, 3, 7, 5, 9, 10, 11]),
  (338,[2, 0, 1, 7, 4, 6, 3, 8, 5, 9, 10, 11]),
  (340,[2, 1, 0, 8, 3, 7, 5, 6, 4, 9, 10, 11]),
  (353,[0, 1, 2, 8, 7, 3, 5, 6, 4, 9, 10, 11]),
  (354,[1, 0, 2, 8, 7, 3, 5, 6, 4, 9, 10, 11]),
  (356,[2, 1, 0, 8, 7, 3, 5, 6, 4, 9, 10, 11]),
  (393,[0, 1, 2, 3, 7, 8, 6, 4, 5, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires4_7 : List (ℕ×MaskRewire 12) := [
  (394,[1, 0, 2, 3, 7, 8, 6, 4, 5, 9, 10, 11]),
  (396,[2, 1, 0, 3, 7, 8, 6, 4, 5, 9, 10, 11]),
  (401,[0, 1, 2, 7, 4, 8, 6, 3, 5, 9, 10, 11]),
  (402,[2, 0, 1, 7, 4, 6, 8, 3, 5, 9, 10, 11]),
  (404,[2, 1, 0, 8, 3, 7, 6, 5, 4, 9, 10, 11]),
  (417,[0, 1, 2, 8, 7, 3, 6, 4, 5, 9, 10, 11]),
  (418,[2, 0, 1, 8, 7, 3, 6, 5, 4, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires4_8 : List (ℕ×MaskRewire 12) := [
  (420,[2, 1, 0, 8, 7, 3, 6, 5, 4, 9, 10, 11]),
  (449,[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]),
  (450,[2, 0, 1, 7, 8, 6, 4, 3, 5, 9, 10, 11]),
  (452,[2, 1, 0, 8, 7, 6, 5, 3, 4, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires4 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires4_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires4_1 ++ cardinalityTwelveNineTiedThreeCoreTripleWires4_2 ++ cardinalityTwelveNineTiedThreeCoreTripleWires4_3 ++ cardinalityTwelveNineTiedThreeCoreTripleWires4_4 ++ cardinalityTwelveNineTiedThreeCoreTripleWires4_5 ++ cardinalityTwelveNineTiedThreeCoreTripleWires4_6 ++ cardinalityTwelveNineTiedThreeCoreTripleWires4_7 ++ cardinalityTwelveNineTiedThreeCoreTripleWires4_8
def cardinalityTwelveNineTiedThreeCoreTripleFix5 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires4.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix4
def cardinalityTwelveNineTiedThreeCoreTripleWires5_0 : List (ℕ×MaskRewire 12) := [
  (27,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (29,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (30,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (43,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (45,[0, 2, 1, 4, 8, 3, 7, 5, 6, 9, 10, 11]),
  (46,[2, 0, 1, 3, 7, 4, 6, 8, 5, 9, 10, 11]),
  (51,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires5_1 : List (ℕ×MaskRewire 12) := [
  (53,[0, 2, 1, 7, 4, 3, 8, 5, 6, 9, 10, 11]),
  (54,[2, 0, 1, 7, 3, 4, 8, 6, 5, 9, 10, 11]),
  (75,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (77,[0, 2, 1, 3, 8, 7, 4, 5, 6, 9, 10, 11]),
  (78,[2, 0, 1, 3, 7, 8, 4, 6, 5, 9, 10, 11]),
  (83,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (85,[0, 2, 1, 7, 3, 8, 4, 5, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires5_2 : List (ℕ×MaskRewire 12) := [
  (86,[2, 0, 1, 7, 3, 8, 4, 6, 5, 9, 10, 11]),
  (99,[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10, 11]),
  (101,[0, 2, 1, 7, 8, 3, 4, 5, 6, 9, 10, 11]),
  (102,[2, 1, 0, 7, 8, 3, 4, 5, 6, 9, 10, 11]),
  (139,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10, 11]),
  (141,[0, 2, 1, 3, 7, 8, 6, 4, 5, 9, 10, 11]),
  (142,[2, 0, 1, 3, 7, 8, 6, 4, 5, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires5_3 : List (ℕ×MaskRewire 12) := [
  (147,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10, 11]),
  (149,[0, 2, 1, 7, 3, 8, 6, 4, 5, 9, 10, 11]),
  (150,[2, 0, 1, 7, 3, 8, 6, 4, 5, 9, 10, 11]),
  (163,[0, 1, 2, 7, 8, 4, 6, 3, 5, 9, 10, 11]),
  (165,[0, 2, 1, 7, 8, 3, 5, 4, 6, 9, 10, 11]),
  (166,[2, 0, 1, 8, 7, 3, 6, 4, 5, 9, 10, 11]),
  (195,[0, 1, 2, 7, 8, 5, 4, 3, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires5_4 : List (ℕ×MaskRewire 12) := [
  (197,[0, 2, 1, 7, 8, 5, 4, 3, 6, 9, 10, 11]),
  (198,[2, 1, 0, 7, 8, 5, 4, 3, 6, 9, 10, 11]),
  (267,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10, 11]),
  (269,[0, 2, 1, 3, 8, 5, 6, 7, 4, 9, 10, 11]),
  (270,[2, 1, 0, 3, 8, 5, 6, 7, 4, 9, 10, 11]),
  (275,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10, 11]),
  (277,[0, 2, 1, 7, 3, 8, 6, 5, 4, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires5_5 : List (ℕ×MaskRewire 12) := [
  (278,[2, 0, 1, 7, 3, 8, 6, 5, 4, 9, 10, 11]),
  (291,[0, 1, 2, 5, 8, 3, 6, 7, 4, 9, 10, 11]),
  (293,[0, 2, 1, 7, 8, 3, 6, 5, 4, 9, 10, 11]),
  (294,[2, 0, 1, 7, 8, 3, 6, 5, 4, 9, 10, 11]),
  (323,[0, 1, 2, 6, 8, 5, 3, 7, 4, 9, 10, 11]),
  (325,[0, 2, 1, 7, 8, 6, 4, 5, 3, 9, 10, 11]),
  (326,[2, 0, 1, 5, 7, 8, 4, 6, 3, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires5_6 : List (ℕ×MaskRewire 12) := [
  (387,[0, 1, 2, 7, 8, 5, 6, 3, 4, 9, 10, 11]),
  (389,[0, 2, 1, 7, 8, 5, 6, 3, 4, 9, 10, 11]),
  (390,[2, 1, 0, 7, 8, 5, 6, 3, 4, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires5 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires5_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires5_1 ++ cardinalityTwelveNineTiedThreeCoreTripleWires5_2 ++ cardinalityTwelveNineTiedThreeCoreTripleWires5_3 ++ cardinalityTwelveNineTiedThreeCoreTripleWires5_4 ++ cardinalityTwelveNineTiedThreeCoreTripleWires5_5 ++ cardinalityTwelveNineTiedThreeCoreTripleWires5_6
def cardinalityTwelveNineTiedThreeCoreTripleFix6 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires5.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix5
def cardinalityTwelveNineTiedThreeCoreTripleFix7 : List (ℕ×Bool) := (27,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix5
def cardinalityTwelveNineTiedThreeCoreTripleFix8 : List (ℕ×Bool) := (57,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix4
def cardinalityTwelveNineTiedThreeCoreTripleFix9 : List (ℕ×Bool) := (3584,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix3
def cardinalityTwelveNineTiedThreeCoreTripleFix10 : List (ℕ×Bool) := (11,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix2
def cardinalityTwelveNineTiedThreeCoreTripleFix11 : List (ℕ×Bool) := (56,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix1
def cardinalityTwelveNineTiedThreeCoreTripleWires11_0 : List (ℕ×MaskRewire 12) := [
  (67,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (69,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (70,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (131,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]),
  (133,[0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11]),
  (134,[2, 0, 1, 3, 4, 5, 8, 6, 7, 9, 10, 11]),
  (259,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires11_1 : List (ℕ×MaskRewire 12) := [
  (261,[0, 2, 1, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (262,[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires11 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires11_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires11_1
def cardinalityTwelveNineTiedThreeCoreTripleFix12 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires11.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix11
def cardinalityTwelveNineTiedThreeCoreTripleWires12_0 : List (ℕ×MaskRewire 12) := [
  (11,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (13,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (14,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (19,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (21,[0, 2, 1, 5, 3, 4, 6, 7, 8, 9, 10, 11]),
  (22,[2, 0, 1, 5, 3, 4, 6, 7, 8, 9, 10, 11]),
  (35,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires12_1 : List (ℕ×MaskRewire 12) := [
  (37,[0, 2, 1, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (38,[2, 1, 0, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires12 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires12_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires12_1
def cardinalityTwelveNineTiedThreeCoreTripleFix13 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires12.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix12
def cardinalityTwelveNineTiedThreeCoreTripleWires13_0 : List (ℕ×MaskRewire 12) := [
  (88,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (104,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (112,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (152,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]),
  (168,[0, 1, 2, 3, 5, 4, 8, 6, 7, 9, 10, 11]),
  (176,[0, 1, 2, 5, 3, 4, 8, 6, 7, 9, 10, 11]),
  (280,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires13_1 : List (ℕ×MaskRewire 12) := [
  (296,[0, 1, 2, 3, 5, 4, 8, 7, 6, 9, 10, 11]),
  (304,[0, 1, 2, 5, 4, 3, 8, 7, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires13 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires13_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires13_1
def cardinalityTwelveNineTiedThreeCoreTripleFix14 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires13.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix13
def cardinalityTwelveNineTiedThreeCoreTripleWires14_0 : List (ℕ×MaskRewire 12) := [
  (200,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (208,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (224,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (328,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]),
  (336,[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]),
  (352,[0, 1, 2, 5, 4, 3, 6, 8, 7, 9, 10, 11]),
  (392,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires14_1 : List (ℕ×MaskRewire 12) := [
  (400,[0, 1, 2, 5, 3, 4, 8, 6, 7, 9, 10, 11]),
  (416,[0, 1, 2, 5, 4, 3, 8, 6, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires14 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires14_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires14_1
def cardinalityTwelveNineTiedThreeCoreTripleFix15 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires14.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix14
def cardinalityTwelveNineTiedThreeCoreTripleWires15_0 : List (ℕ×MaskRewire 12) := [
  (448,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires15 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires15_0
def cardinalityTwelveNineTiedThreeCoreTripleFix16 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires15.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix15
def cardinalityTwelveNineTiedThreeCoreTripleWires16_0 : List (ℕ×MaskRewire 12) := [
  (3584,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires16 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires16_0
def cardinalityTwelveNineTiedThreeCoreTripleFix17 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires16.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix16
def cardinalityTwelveNineTiedThreeCoreTripleWires17_0 : List (ℕ×MaskRewire 12) := [
  (75,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (77,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (78,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (83,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (85,[0, 2, 1, 5, 3, 4, 6, 8, 7, 9, 10, 11]),
  (86,[2, 0, 1, 5, 3, 4, 6, 7, 8, 9, 10, 11]),
  (99,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires17_1 : List (ℕ×MaskRewire 12) := [
  (101,[0, 2, 1, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (102,[2, 0, 1, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (139,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]),
  (141,[0, 2, 1, 3, 5, 4, 8, 6, 7, 9, 10, 11]),
  (142,[2, 0, 1, 3, 5, 4, 8, 6, 7, 9, 10, 11]),
  (147,[0, 1, 2, 5, 3, 4, 8, 6, 7, 9, 10, 11]),
  (149,[0, 2, 1, 5, 3, 4, 8, 6, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires17_2 : List (ℕ×MaskRewire 12) := [
  (150,[2, 1, 0, 5, 3, 4, 8, 6, 7, 9, 10, 11]),
  (163,[0, 1, 2, 5, 4, 3, 8, 6, 7, 9, 10, 11]),
  (165,[0, 2, 1, 5, 4, 3, 8, 6, 7, 9, 10, 11]),
  (166,[2, 1, 0, 5, 4, 3, 8, 6, 7, 9, 10, 11]),
  (267,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (269,[0, 2, 1, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (270,[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires17_3 : List (ℕ×MaskRewire 12) := [
  (275,[0, 1, 2, 4, 3, 5, 8, 7, 6, 9, 10, 11]),
  (277,[0, 2, 1, 5, 3, 4, 8, 7, 6, 9, 10, 11]),
  (278,[2, 0, 1, 5, 3, 4, 8, 7, 6, 9, 10, 11]),
  (291,[0, 1, 2, 5, 4, 3, 8, 7, 6, 9, 10, 11]),
  (293,[0, 2, 1, 5, 4, 3, 8, 7, 6, 9, 10, 11]),
  (294,[2, 1, 0, 5, 4, 3, 8, 7, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires17 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires17_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires17_1 ++ cardinalityTwelveNineTiedThreeCoreTripleWires17_2 ++ cardinalityTwelveNineTiedThreeCoreTripleWires17_3
def cardinalityTwelveNineTiedThreeCoreTripleFix18 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires17.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix17
def cardinalityTwelveNineTiedThreeCoreTripleWires18_0 : List (ℕ×MaskRewire 12) := [
  (201,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (202,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (204,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (209,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (210,[2, 0, 1, 5, 3, 4, 7, 6, 8, 9, 10, 11]),
  (212,[2, 1, 0, 5, 3, 4, 7, 6, 8, 9, 10, 11]),
  (225,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires18_1 : List (ℕ×MaskRewire 12) := [
  (226,[2, 0, 1, 5, 4, 3, 7, 6, 8, 9, 10, 11]),
  (228,[2, 1, 0, 5, 4, 3, 7, 6, 8, 9, 10, 11]),
  (329,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]),
  (330,[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11]),
  (332,[2, 1, 0, 3, 4, 5, 6, 8, 7, 9, 10, 11]),
  (337,[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 11]),
  (338,[2, 0, 1, 5, 3, 4, 7, 8, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires18_2 : List (ℕ×MaskRewire 12) := [
  (340,[2, 1, 0, 5, 3, 4, 6, 8, 7, 9, 10, 11]),
  (353,[0, 1, 2, 5, 4, 3, 6, 8, 7, 9, 10, 11]),
  (354,[1, 0, 2, 5, 4, 3, 6, 8, 7, 9, 10, 11]),
  (356,[2, 1, 0, 5, 4, 3, 6, 8, 7, 9, 10, 11]),
  (393,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (394,[2, 0, 1, 3, 5, 4, 8, 6, 7, 9, 10, 11]),
  (396,[2, 1, 0, 3, 5, 4, 8, 6, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires18_3 : List (ℕ×MaskRewire 12) := [
  (401,[0, 1, 2, 5, 3, 4, 8, 6, 7, 9, 10, 11]),
  (402,[1, 0, 2, 5, 3, 4, 8, 6, 7, 9, 10, 11]),
  (404,[2, 1, 0, 5, 3, 4, 8, 6, 7, 9, 10, 11]),
  (417,[0, 1, 2, 5, 4, 3, 8, 6, 7, 9, 10, 11]),
  (418,[1, 0, 2, 5, 4, 3, 8, 6, 7, 9, 10, 11]),
  (420,[2, 1, 0, 5, 4, 3, 8, 6, 7, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires18 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires18_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires18_1 ++ cardinalityTwelveNineTiedThreeCoreTripleWires18_2 ++ cardinalityTwelveNineTiedThreeCoreTripleWires18_3
def cardinalityTwelveNineTiedThreeCoreTripleFix19 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires18.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix18
def cardinalityTwelveNineTiedThreeCoreTripleFix20 : List (ℕ×Bool) := (201,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix18
def cardinalityTwelveNineTiedThreeCoreTripleFix21 : List (ℕ×Bool) := (75,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix17
def cardinalityTwelveNineTiedThreeCoreTripleFix22 : List (ℕ×Bool) := (3584,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix16
def cardinalityTwelveNineTiedThreeCoreTripleFix23 : List (ℕ×Bool) := (448,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix15
def cardinalityTwelveNineTiedThreeCoreTripleFix24 : List (ℕ×Bool) := (200,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix14
def cardinalityTwelveNineTiedThreeCoreTripleFix25 : List (ℕ×Bool) := (88,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix13
def cardinalityTwelveNineTiedThreeCoreTripleFix26 : List (ℕ×Bool) := (11,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix12
def cardinalityTwelveNineTiedThreeCoreTripleFix27 : List (ℕ×Bool) := (67,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix11
def cardinalityTwelveNineTiedThreeCoreTripleFix28 : List (ℕ×Bool) := (25,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix0
def cardinalityTwelveNineTiedThreeCoreTripleWires28_0 : List (ℕ×MaskRewire 12) := [
  (42,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (44,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (50,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (52,[0, 2, 1, 4, 3, 5, 6, 8, 7, 9, 10, 11]),
  (74,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (76,[0, 2, 1, 3, 4, 8, 5, 6, 7, 9, 10, 11]),
  (82,[0, 1, 2, 4, 3, 8, 5, 7, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires28_1 : List (ℕ×MaskRewire 12) := [
  (84,[0, 2, 1, 4, 3, 8, 5, 6, 7, 9, 10, 11]),
  (138,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 11]),
  (140,[0, 2, 1, 3, 4, 8, 6, 5, 7, 9, 10, 11]),
  (146,[0, 1, 2, 4, 3, 8, 6, 5, 7, 9, 10, 11]),
  (148,[0, 2, 1, 4, 3, 8, 6, 5, 7, 9, 10, 11]),
  (266,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10, 11]),
  (268,[0, 2, 1, 3, 4, 8, 6, 7, 5, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires28_2 : List (ℕ×MaskRewire 12) := [
  (274,[0, 1, 2, 4, 3, 8, 6, 7, 5, 9, 10, 11]),
  (276,[0, 2, 1, 4, 3, 8, 6, 7, 5, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires28 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires28_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires28_1 ++ cardinalityTwelveNineTiedThreeCoreTripleWires28_2
def cardinalityTwelveNineTiedThreeCoreTripleFix29 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires28.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix28
def cardinalityTwelveNineTiedThreeCoreTripleWires29_0 : List (ℕ×MaskRewire 12) := [
  (104,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (112,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (168,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]),
  (176,[0, 1, 2, 4, 3, 6, 8, 5, 7, 9, 10, 11]),
  (200,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 11]),
  (208,[0, 1, 2, 4, 3, 7, 6, 5, 8, 9, 10, 11]),
  (296,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires29_1 : List (ℕ×MaskRewire 12) := [
  (304,[0, 1, 2, 4, 3, 5, 8, 7, 6, 9, 10, 11]),
  (328,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10, 11]),
  (336,[0, 1, 2, 4, 3, 7, 5, 8, 6, 9, 10, 11]),
  (392,[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]),
  (400,[0, 1, 2, 4, 3, 7, 8, 5, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires29 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires29_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires29_1
def cardinalityTwelveNineTiedThreeCoreTripleFix30 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires29.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix29
def cardinalityTwelveNineTiedThreeCoreTripleWires30_0 : List (ℕ×MaskRewire 12) := [
  (98,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (100,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (162,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11]),
  (164,[0, 2, 1, 3, 4, 6, 8, 5, 7, 9, 10, 11]),
  (194,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10, 11]),
  (196,[0, 2, 1, 3, 4, 7, 6, 5, 8, 9, 10, 11]),
  (290,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires30_1 : List (ℕ×MaskRewire 12) := [
  (292,[0, 2, 1, 3, 4, 5, 8, 7, 6, 9, 10, 11]),
  (322,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10, 11]),
  (324,[0, 2, 1, 3, 4, 7, 5, 8, 6, 9, 10, 11]),
  (386,[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10, 11]),
  (388,[0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10, 11])]
def cardinalityTwelveNineTiedThreeCoreTripleWires30 : List (ℕ×MaskRewire 12) := cardinalityTwelveNineTiedThreeCoreTripleWires30_0 ++ cardinalityTwelveNineTiedThreeCoreTripleWires30_1
def cardinalityTwelveNineTiedThreeCoreTripleFix31 : List (ℕ×Bool) := (cardinalityTwelveNineTiedThreeCoreTripleWires30.map (fun p => (p.1,false))) ++ cardinalityTwelveNineTiedThreeCoreTripleFix30
def cardinalityTwelveNineTiedThreeCoreTripleFix32 : List (ℕ×Bool) := (98,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix30
def cardinalityTwelveNineTiedThreeCoreTripleFix33 : List (ℕ×Bool) := (104,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix29
def cardinalityTwelveNineTiedThreeCoreTripleFix34 : List (ℕ×Bool) := (42,true) :: cardinalityTwelveNineTiedThreeCoreTripleFix28

end UnionClosedBoundary.FiniteMask
