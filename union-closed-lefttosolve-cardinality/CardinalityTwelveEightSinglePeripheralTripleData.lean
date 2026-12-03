import CardinalityOrbitSortedCheck
import CardinalityFiniteOmissionProofTree
import CardinalityTwelveLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveEightSinglePeripheralTripleShape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 1), (3, 0)]
def cardinalityTwelveEightSinglePeripheralTripleSlots : ℕ := 1044388881413152506691752710716624382579964249047383780384233483283953907971548437330409861406439184862803595481780337869127413575103977577441056255893892585464192488891920440224112807441482652818444610783831459863843638085435238477029201173116286721849073475404919091137629948007030732793462654818611215365817756678435622046048386279829129189825637998914709128102599128476594683594028444556099886688837001738575627184874635575872843539134871145225029010321792675868701378283997432496306465737787214444897714888659876186007104248169074518315239506327194794141712965387449813663680542750409541967546749116699508902588788424068149477982954630573090971891884186908486223996147595183955015848524800378301098599032936588752420958711124178679357698014368324632360224481350936253251186616961731624293058798955008567584393937827809901731412175473224181606618688580249948204856776309523070370948361957952082984803678110625570606929055362283291154135100296137673029766943344133128151712265403756336316352107112190781494321722879624177363951861147752078485327911055631304148802270285531325842221812156450304812898557754711694816594987316998945638311290619443877118272003896312701848613637507173747767185932508793882137375005554508066498684708993
def cardinalityTwelveEightSinglePeripheralTripleFix0 : List (ℕ×Bool) := []
def cardinalityTwelveEightSinglePeripheralTripleWires0_0 : List (ℕ×MaskRewire 12) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (13,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (14,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (21,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (22,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires0_1 : List (ℕ×MaskRewire 12) := [
  (25,[0, 5, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (26,[5, 0, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (28,[6, 5, 0, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (35,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11]),
  (37,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (38,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (41,[0, 5, 6, 2, 4, 1, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires0_2 : List (ℕ×MaskRewire 12) := [
  (42,[4, 2, 5, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (44,[4, 5, 2, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (49,[0, 5, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (50,[5, 0, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (52,[6, 5, 0, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (56,[3, 5, 6, 0, 2, 1, 4, 7, 8, 9, 10, 11]),
  (67,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires0_3 : List (ℕ×MaskRewire 12) := [
  (69,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (70,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (73,[0, 3, 6, 1, 4, 5, 2, 7, 8, 9, 10, 11]),
  (74,[3, 1, 6, 0, 4, 5, 2, 7, 8, 9, 10, 11]),
  (76,[4, 5, 2, 1, 6, 3, 0, 7, 8, 9, 10, 11]),
  (81,[0, 4, 6, 3, 1, 5, 2, 7, 8, 9, 10, 11]),
  (82,[4, 1, 6, 3, 0, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires0_4 : List (ℕ×MaskRewire 12) := [
  (84,[4, 5, 1, 6, 2, 3, 0, 7, 8, 9, 10, 11]),
  (88,[4, 5, 6, 1, 2, 3, 0, 7, 8, 9, 10, 11]),
  (97,[0, 5, 6, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (98,[5, 1, 6, 3, 4, 0, 2, 7, 8, 9, 10, 11]),
  (100,[6, 5, 0, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (104,[3, 5, 6, 0, 4, 1, 2, 7, 8, 9, 10, 11]),
  (112,[4, 5, 6, 3, 0, 1, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires0 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires0_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires0_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires0_2 ++ cardinalityTwelveEightSinglePeripheralTripleWires0_3 ++ cardinalityTwelveEightSinglePeripheralTripleWires0_4
def cardinalityTwelveEightSinglePeripheralTripleFix1 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires0.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix0
def cardinalityTwelveEightSinglePeripheralTripleWires1_0 : List (ℕ×MaskRewire 12) := [
  (259,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (261,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (262,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (265,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (266,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (268,[5, 6, 1, 0, 2, 3, 4, 7, 8, 9, 10, 11]),
  (273,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires1_1 : List (ℕ×MaskRewire 12) := [
  (274,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (276,[5, 6, 0, 3, 1, 2, 4, 7, 8, 9, 10, 11]),
  (280,[5, 6, 2, 0, 1, 3, 4, 7, 8, 9, 10, 11]),
  (289,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (290,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (292,[5, 6, 1, 3, 4, 0, 2, 7, 8, 9, 10, 11]),
  (296,[5, 6, 2, 1, 4, 0, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires1_2 : List (ℕ×MaskRewire 12) := [
  (304,[5, 6, 2, 3, 1, 0, 4, 7, 8, 9, 10, 11]),
  (321,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (322,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (324,[2, 6, 0, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (328,[3, 6, 2, 0, 4, 5, 1, 7, 8, 9, 10, 11]),
  (336,[4, 6, 2, 3, 0, 5, 1, 7, 8, 9, 10, 11]),
  (352,[5, 6, 2, 3, 4, 0, 1, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires1 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires1_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires1_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires1_2
def cardinalityTwelveEightSinglePeripheralTripleFix2 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires1.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix1
def cardinalityTwelveEightSinglePeripheralTripleWires2_0 : List (ℕ×MaskRewire 12) := [
  (385,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (386,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (388,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (392,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (400,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (416,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (448,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires2 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires2_0
def cardinalityTwelveEightSinglePeripheralTripleFix3 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires2.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix2
def cardinalityTwelveEightSinglePeripheralTripleWires3_0 : List (ℕ×MaskRewire 12) := [
  (3584,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires3 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires3_0
def cardinalityTwelveEightSinglePeripheralTripleFix4 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires3.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix3
def cardinalityTwelveEightSinglePeripheralTripleWires4_0 : List (ℕ×MaskRewire 12) := [
  (15,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (23,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (27,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (29,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (30,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (39,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (43,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires4_1 : List (ℕ×MaskRewire 12) := [
  (45,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (46,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (51,[0, 1, 5, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (53,[0, 5, 1, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (54,[5, 1, 0, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (57,[0, 6, 5, 1, 3, 2, 4, 7, 8, 9, 10, 11]),
  (58,[6, 1, 5, 0, 3, 2, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires4_2 : List (ℕ×MaskRewire 12) := [
  (60,[5, 6, 0, 1, 3, 2, 4, 7, 8, 9, 10, 11]),
  (71,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (75,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11]),
  (77,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (78,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (83,[0, 1, 4, 6, 2, 5, 3, 7, 8, 9, 10, 11]),
  (85,[0, 4, 2, 6, 1, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires4_3 : List (ℕ×MaskRewire 12) := [
  (86,[4, 1, 2, 6, 0, 5, 3, 7, 8, 9, 10, 11]),
  (89,[0, 6, 5, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (90,[6, 0, 5, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (92,[5, 6, 0, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (99,[0, 1, 5, 6, 4, 2, 3, 7, 8, 9, 10, 11]),
  (101,[0, 5, 2, 6, 4, 1, 3, 7, 8, 9, 10, 11]),
  (102,[5, 1, 2, 6, 4, 0, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires4_4 : List (ℕ×MaskRewire 12) := [
  (105,[0, 6, 5, 1, 4, 2, 3, 7, 8, 9, 10, 11]),
  (106,[6, 1, 5, 0, 4, 2, 3, 7, 8, 9, 10, 11]),
  (108,[5, 6, 0, 1, 4, 3, 2, 7, 8, 9, 10, 11]),
  (113,[0, 4, 5, 6, 1, 2, 3, 7, 8, 9, 10, 11]),
  (114,[4, 1, 5, 6, 0, 2, 3, 7, 8, 9, 10, 11]),
  (116,[5, 6, 0, 4, 3, 1, 2, 7, 8, 9, 10, 11]),
  (120,[4, 6, 5, 1, 3, 2, 0, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires4 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires4_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires4_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires4_2 ++ cardinalityTwelveEightSinglePeripheralTripleWires4_3 ++ cardinalityTwelveEightSinglePeripheralTripleWires4_4
def cardinalityTwelveEightSinglePeripheralTripleFix5 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires4.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix4
def cardinalityTwelveEightSinglePeripheralTripleWires5_0 : List (ℕ×MaskRewire 12) := [
  (263,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (267,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (269,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (270,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (275,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (277,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (278,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires5_1 : List (ℕ×MaskRewire 12) := [
  (281,[0, 5, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (282,[5, 0, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (284,[6, 5, 0, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (291,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11]),
  (293,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (294,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (297,[0, 5, 6, 2, 4, 1, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires5_2 : List (ℕ×MaskRewire 12) := [
  (298,[4, 2, 5, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (300,[4, 5, 2, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (305,[0, 5, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (306,[5, 0, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (308,[6, 5, 0, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (312,[3, 5, 6, 0, 2, 1, 4, 7, 8, 9, 10, 11]),
  (323,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires5_3 : List (ℕ×MaskRewire 12) := [
  (325,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (326,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (329,[0, 3, 6, 1, 4, 5, 2, 7, 8, 9, 10, 11]),
  (330,[3, 1, 6, 0, 4, 5, 2, 7, 8, 9, 10, 11]),
  (332,[4, 5, 2, 1, 6, 3, 0, 7, 8, 9, 10, 11]),
  (337,[0, 4, 6, 3, 1, 5, 2, 7, 8, 9, 10, 11]),
  (338,[4, 1, 6, 3, 0, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires5_4 : List (ℕ×MaskRewire 12) := [
  (340,[4, 5, 1, 6, 2, 3, 0, 7, 8, 9, 10, 11]),
  (344,[4, 5, 6, 1, 2, 3, 0, 7, 8, 9, 10, 11]),
  (353,[0, 5, 6, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (354,[5, 1, 6, 3, 4, 0, 2, 7, 8, 9, 10, 11]),
  (356,[6, 5, 0, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (360,[3, 5, 6, 0, 4, 1, 2, 7, 8, 9, 10, 11]),
  (368,[4, 5, 6, 3, 0, 1, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires5 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires5_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires5_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires5_2 ++ cardinalityTwelveEightSinglePeripheralTripleWires5_3 ++ cardinalityTwelveEightSinglePeripheralTripleWires5_4
def cardinalityTwelveEightSinglePeripheralTripleFix6 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires5.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix5
def cardinalityTwelveEightSinglePeripheralTripleWires6_0 : List (ℕ×MaskRewire 12) := [
  (271,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (279,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (283,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (285,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (286,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (295,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (299,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires6_1 : List (ℕ×MaskRewire 12) := [
  (301,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (302,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (307,[0, 1, 5, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (309,[0, 5, 1, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (310,[5, 1, 0, 6, 3, 2, 4, 7, 8, 9, 10, 11]),
  (313,[0, 6, 5, 1, 3, 2, 4, 7, 8, 9, 10, 11]),
  (314,[6, 1, 5, 0, 3, 2, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires6_2 : List (ℕ×MaskRewire 12) := [
  (316,[5, 6, 0, 1, 3, 2, 4, 7, 8, 9, 10, 11]),
  (327,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (331,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11]),
  (333,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (334,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (339,[0, 1, 4, 6, 2, 5, 3, 7, 8, 9, 10, 11]),
  (341,[0, 4, 2, 6, 1, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires6_3 : List (ℕ×MaskRewire 12) := [
  (342,[4, 1, 2, 6, 0, 5, 3, 7, 8, 9, 10, 11]),
  (345,[0, 6, 5, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (346,[6, 0, 5, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (348,[5, 6, 0, 1, 3, 4, 2, 7, 8, 9, 10, 11]),
  (355,[0, 1, 5, 6, 4, 2, 3, 7, 8, 9, 10, 11]),
  (357,[0, 5, 2, 6, 4, 1, 3, 7, 8, 9, 10, 11]),
  (358,[5, 1, 2, 6, 4, 0, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires6_4 : List (ℕ×MaskRewire 12) := [
  (361,[0, 6, 5, 1, 4, 2, 3, 7, 8, 9, 10, 11]),
  (362,[6, 1, 5, 0, 4, 2, 3, 7, 8, 9, 10, 11]),
  (364,[5, 6, 0, 1, 4, 3, 2, 7, 8, 9, 10, 11]),
  (369,[0, 4, 5, 6, 1, 2, 3, 7, 8, 9, 10, 11]),
  (370,[4, 1, 5, 6, 0, 2, 3, 7, 8, 9, 10, 11]),
  (372,[5, 6, 0, 4, 3, 1, 2, 7, 8, 9, 10, 11]),
  (376,[4, 6, 5, 1, 3, 2, 0, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires6 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires6_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires6_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires6_2 ++ cardinalityTwelveEightSinglePeripheralTripleWires6_3 ++ cardinalityTwelveEightSinglePeripheralTripleWires6_4
def cardinalityTwelveEightSinglePeripheralTripleFix7 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires6.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix6
def cardinalityTwelveEightSinglePeripheralTripleWires7_0 : List (ℕ×MaskRewire 12) := [
  (391,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (395,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (397,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (398,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (403,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (405,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (406,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires7_1 : List (ℕ×MaskRewire 12) := [
  (409,[0, 5, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (410,[5, 0, 6, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (412,[6, 5, 0, 1, 2, 3, 4, 7, 8, 9, 10, 11]),
  (419,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11]),
  (421,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (422,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (425,[0, 5, 6, 2, 4, 1, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires7_2 : List (ℕ×MaskRewire 12) := [
  (426,[4, 2, 5, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (428,[4, 5, 2, 1, 6, 0, 3, 7, 8, 9, 10, 11]),
  (433,[0, 5, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (434,[5, 0, 6, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (436,[6, 5, 0, 3, 2, 1, 4, 7, 8, 9, 10, 11]),
  (440,[3, 5, 6, 0, 2, 1, 4, 7, 8, 9, 10, 11]),
  (451,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires7_3 : List (ℕ×MaskRewire 12) := [
  (453,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (454,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (457,[0, 3, 6, 1, 4, 5, 2, 7, 8, 9, 10, 11]),
  (458,[3, 1, 6, 0, 4, 5, 2, 7, 8, 9, 10, 11]),
  (460,[4, 5, 2, 1, 6, 3, 0, 7, 8, 9, 10, 11]),
  (465,[0, 4, 6, 3, 1, 5, 2, 7, 8, 9, 10, 11]),
  (466,[4, 1, 6, 3, 0, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires7_4 : List (ℕ×MaskRewire 12) := [
  (468,[4, 5, 1, 6, 2, 3, 0, 7, 8, 9, 10, 11]),
  (472,[4, 5, 6, 1, 2, 3, 0, 7, 8, 9, 10, 11]),
  (481,[0, 5, 6, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (482,[5, 1, 6, 3, 4, 0, 2, 7, 8, 9, 10, 11]),
  (484,[6, 5, 0, 3, 4, 1, 2, 7, 8, 9, 10, 11]),
  (488,[3, 5, 6, 0, 4, 1, 2, 7, 8, 9, 10, 11]),
  (496,[4, 5, 6, 3, 0, 1, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires7 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires7_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires7_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires7_2 ++ cardinalityTwelveEightSinglePeripheralTripleWires7_3 ++ cardinalityTwelveEightSinglePeripheralTripleWires7_4
def cardinalityTwelveEightSinglePeripheralTripleFix8 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires7.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix7
def cardinalityTwelveEightSinglePeripheralTripleFix9 : List (ℕ×Bool) := (391,true) :: cardinalityTwelveEightSinglePeripheralTripleFix7
def cardinalityTwelveEightSinglePeripheralTripleFix10 : List (ℕ×Bool) := (271,true) :: cardinalityTwelveEightSinglePeripheralTripleFix6
def cardinalityTwelveEightSinglePeripheralTripleFix11 : List (ℕ×Bool) := (263,true) :: cardinalityTwelveEightSinglePeripheralTripleFix5
def cardinalityTwelveEightSinglePeripheralTripleFix12 : List (ℕ×Bool) := (15,true) :: cardinalityTwelveEightSinglePeripheralTripleFix4
def cardinalityTwelveEightSinglePeripheralTripleWires12_0 : List (ℕ×MaskRewire 12) := [
  (51,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (53,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (54,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (57,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (58,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (60,[2, 3, 0, 1, 5, 4, 6, 7, 8, 9, 10, 11]),
  (83,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires12_1 : List (ℕ×MaskRewire 12) := [
  (85,[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (86,[2, 1, 0, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (89,[0, 3, 2, 1, 4, 6, 5, 7, 8, 9, 10, 11]),
  (90,[3, 1, 2, 0, 4, 6, 5, 7, 8, 9, 10, 11]),
  (92,[2, 3, 0, 1, 4, 6, 5, 7, 8, 9, 10, 11]),
  (99,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (101,[0, 3, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires12_2 : List (ℕ×MaskRewire 12) := [
  (102,[3, 0, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11]),
  (105,[0, 3, 2, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (106,[3, 0, 2, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (108,[2, 3, 0, 1, 6, 4, 5, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires12 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires12_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires12_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires12_2
def cardinalityTwelveEightSinglePeripheralTripleFix13 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires12.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix12
def cardinalityTwelveEightSinglePeripheralTripleWires13_0 : List (ℕ×MaskRewire 12) := [
  (275,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (277,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (278,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (281,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (282,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (284,[2, 3, 0, 1, 4, 6, 5, 7, 8, 9, 10, 11]),
  (291,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires13_1 : List (ℕ×MaskRewire 12) := [
  (293,[0, 3, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11]),
  (294,[3, 0, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11]),
  (297,[0, 3, 2, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (298,[3, 0, 2, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (300,[2, 3, 0, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (323,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (325,[0, 2, 1, 3, 6, 5, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires13_2 : List (ℕ×MaskRewire 12) := [
  (326,[2, 1, 0, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (329,[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]),
  (330,[3, 1, 2, 0, 6, 5, 4, 7, 8, 9, 10, 11]),
  (332,[2, 3, 0, 1, 6, 5, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires13 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires13_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires13_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires13_2
def cardinalityTwelveEightSinglePeripheralTripleFix14 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires13.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix13
def cardinalityTwelveEightSinglePeripheralTripleWires14_0 : List (ℕ×MaskRewire 12) := [
  (307,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (309,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (310,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (313,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (314,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (316,[2, 3, 0, 1, 5, 4, 6, 7, 8, 9, 10, 11]),
  (339,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires14_1 : List (ℕ×MaskRewire 12) := [
  (341,[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (342,[2, 1, 0, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (345,[0, 3, 2, 1, 4, 6, 5, 7, 8, 9, 10, 11]),
  (346,[3, 1, 2, 0, 4, 6, 5, 7, 8, 9, 10, 11]),
  (348,[2, 3, 0, 1, 4, 6, 5, 7, 8, 9, 10, 11]),
  (355,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (357,[0, 3, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires14_2 : List (ℕ×MaskRewire 12) := [
  (358,[3, 0, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11]),
  (361,[0, 3, 2, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (362,[3, 0, 2, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (364,[2, 3, 0, 1, 6, 4, 5, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires14 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires14_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires14_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires14_2
def cardinalityTwelveEightSinglePeripheralTripleFix15 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires14.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix14
def cardinalityTwelveEightSinglePeripheralTripleWires15_0 : List (ℕ×MaskRewire 12) := [
  (403,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (405,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (406,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (409,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (410,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (412,[2, 3, 0, 1, 4, 6, 5, 7, 8, 9, 10, 11]),
  (419,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires15_1 : List (ℕ×MaskRewire 12) := [
  (421,[0, 3, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11]),
  (422,[3, 0, 1, 2, 6, 4, 5, 7, 8, 9, 10, 11]),
  (425,[0, 3, 2, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (426,[3, 0, 2, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (428,[2, 3, 0, 1, 6, 4, 5, 7, 8, 9, 10, 11]),
  (451,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (453,[0, 2, 1, 3, 6, 5, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires15_2 : List (ℕ×MaskRewire 12) := [
  (454,[2, 1, 0, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (457,[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10, 11]),
  (458,[3, 1, 2, 0, 6, 5, 4, 7, 8, 9, 10, 11]),
  (460,[2, 3, 0, 1, 6, 5, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires15 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires15_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires15_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires15_2
def cardinalityTwelveEightSinglePeripheralTripleFix16 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires15.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix15
def cardinalityTwelveEightSinglePeripheralTripleFix17 : List (ℕ×Bool) := (403,true) :: cardinalityTwelveEightSinglePeripheralTripleFix15
def cardinalityTwelveEightSinglePeripheralTripleFix18 : List (ℕ×Bool) := (307,true) :: cardinalityTwelveEightSinglePeripheralTripleFix14
def cardinalityTwelveEightSinglePeripheralTripleFix19 : List (ℕ×Bool) := (275,true) :: cardinalityTwelveEightSinglePeripheralTripleFix13
def cardinalityTwelveEightSinglePeripheralTripleFix20 : List (ℕ×Bool) := (51,true) :: cardinalityTwelveEightSinglePeripheralTripleFix12
def cardinalityTwelveEightSinglePeripheralTripleFix21 : List (ℕ×Bool) := (3584,true) :: cardinalityTwelveEightSinglePeripheralTripleFix3
def cardinalityTwelveEightSinglePeripheralTripleFix22 : List (ℕ×Bool) := (385,true) :: cardinalityTwelveEightSinglePeripheralTripleFix2
def cardinalityTwelveEightSinglePeripheralTripleFix23 : List (ℕ×Bool) := (259,true) :: cardinalityTwelveEightSinglePeripheralTripleFix1
def cardinalityTwelveEightSinglePeripheralTripleFix24 : List (ℕ×Bool) := (7,true) :: cardinalityTwelveEightSinglePeripheralTripleFix0
def cardinalityTwelveEightSinglePeripheralTripleWires24_0 : List (ℕ×MaskRewire 12) := [
  (25,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (26,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (28,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (41,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (42,[2, 0, 1, 4, 5, 3, 6, 7, 8, 9, 10, 11]),
  (44,[2, 1, 0, 4, 6, 3, 5, 7, 8, 9, 10, 11]),
  (49,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires24_1 : List (ℕ×MaskRewire 12) := [
  (50,[2, 0, 1, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (52,[2, 1, 0, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (73,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (74,[1, 0, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (76,[2, 1, 0, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (81,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (82,[2, 0, 1, 5, 4, 6, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires24_2 : List (ℕ×MaskRewire 12) := [
  (84,[2, 1, 0, 5, 3, 6, 4, 7, 8, 9, 10, 11]),
  (97,[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]),
  (98,[1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11]),
  (100,[2, 1, 0, 5, 6, 3, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires24 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires24_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires24_1 ++ cardinalityTwelveEightSinglePeripheralTripleWires24_2
def cardinalityTwelveEightSinglePeripheralTripleFix25 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires24.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix24
def cardinalityTwelveEightSinglePeripheralTripleWires25_0 : List (ℕ×MaskRewire 12) := [
  (265,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (266,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (268,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (273,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (274,[2, 0, 1, 6, 3, 4, 5, 7, 8, 9, 10, 11]),
  (276,[2, 1, 0, 6, 3, 5, 4, 7, 8, 9, 10, 11]),
  (289,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires25_1 : List (ℕ×MaskRewire 12) := [
  (290,[2, 0, 1, 6, 4, 3, 5, 7, 8, 9, 10, 11]),
  (292,[2, 1, 0, 6, 4, 3, 5, 7, 8, 9, 10, 11]),
  (321,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (322,[1, 0, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (324,[2, 1, 0, 6, 4, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires25 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires25_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires25_1
def cardinalityTwelveEightSinglePeripheralTripleFix26 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires25.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix25
def cardinalityTwelveEightSinglePeripheralTripleWires26_0 : List (ℕ×MaskRewire 12) := [
  (11,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (13,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (14,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (19,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (21,[0, 2, 1, 6, 3, 5, 4, 7, 8, 9, 10, 11]),
  (22,[2, 0, 1, 6, 3, 4, 5, 7, 8, 9, 10, 11]),
  (35,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires26_1 : List (ℕ×MaskRewire 12) := [
  (37,[0, 2, 1, 6, 4, 3, 5, 7, 8, 9, 10, 11]),
  (38,[2, 0, 1, 6, 4, 3, 5, 7, 8, 9, 10, 11]),
  (67,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (69,[0, 2, 1, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (70,[2, 1, 0, 6, 4, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires26 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires26_0 ++ cardinalityTwelveEightSinglePeripheralTripleWires26_1
def cardinalityTwelveEightSinglePeripheralTripleFix27 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires26.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix26
def cardinalityTwelveEightSinglePeripheralTripleWires27_0 : List (ℕ×MaskRewire 12) := [
  (280,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (296,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (304,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (328,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (336,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (352,[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires27 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires27_0
def cardinalityTwelveEightSinglePeripheralTripleFix28 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires27.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix27
def cardinalityTwelveEightSinglePeripheralTripleWires28_0 : List (ℕ×MaskRewire 12) := [
  (392,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (400,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (416,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (448,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires28 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires28_0
def cardinalityTwelveEightSinglePeripheralTripleFix29 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires28.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix28
def cardinalityTwelveEightSinglePeripheralTripleWires29_0 : List (ℕ×MaskRewire 12) := [
  (56,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (88,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]),
  (104,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (112,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires29 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires29_0
def cardinalityTwelveEightSinglePeripheralTripleFix30 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires29.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix29
def cardinalityTwelveEightSinglePeripheralTripleWires30_0 : List (ℕ×MaskRewire 12) := [
  (385,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (386,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (388,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightSinglePeripheralTripleWires30 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightSinglePeripheralTripleWires30_0
def cardinalityTwelveEightSinglePeripheralTripleFix31 : List (ℕ×Bool) := (cardinalityTwelveEightSinglePeripheralTripleWires30.map (fun p => (p.1,false))) ++ cardinalityTwelveEightSinglePeripheralTripleFix30
def cardinalityTwelveEightSinglePeripheralTripleFix32 : List (ℕ×Bool) := (385,true) :: cardinalityTwelveEightSinglePeripheralTripleFix30
def cardinalityTwelveEightSinglePeripheralTripleFix33 : List (ℕ×Bool) := (56,true) :: cardinalityTwelveEightSinglePeripheralTripleFix29
def cardinalityTwelveEightSinglePeripheralTripleFix34 : List (ℕ×Bool) := (392,true) :: cardinalityTwelveEightSinglePeripheralTripleFix28
def cardinalityTwelveEightSinglePeripheralTripleFix35 : List (ℕ×Bool) := (280,true) :: cardinalityTwelveEightSinglePeripheralTripleFix27
def cardinalityTwelveEightSinglePeripheralTripleFix36 : List (ℕ×Bool) := (11,true) :: cardinalityTwelveEightSinglePeripheralTripleFix26
def cardinalityTwelveEightSinglePeripheralTripleFix37 : List (ℕ×Bool) := (265,true) :: cardinalityTwelveEightSinglePeripheralTripleFix25
def cardinalityTwelveEightSinglePeripheralTripleFix38 : List (ℕ×Bool) := (25,true) :: cardinalityTwelveEightSinglePeripheralTripleFix24

end UnionClosedBoundary.FiniteMask
