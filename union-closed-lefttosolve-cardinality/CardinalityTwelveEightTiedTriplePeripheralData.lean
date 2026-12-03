import CardinalityOrbitSortedCheck
import CardinalityFiniteOmissionProofTree
import CardinalityTwelveLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveEightTiedTriplePeripheralShape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (3, 1)]
def cardinalityTwelveEightTiedTriplePeripheralSlots : ℕ := 1044388881413152506691752710716624382579964249047383780384233483283953907971548437330409861406439184862803595481780311363145047917784297492335081783587410311307003956440435960170539612098073331209240630029872907546833128287151561471978392254202156403413122705499743203277672408106070720473383176612752423943352835233242608349694804475546885407041729873541097217352880267464208919499610365662753608420323876617382065049114041461986025464834511175660616839004751587939730735175978111359675417430265691012203445718212460303167325793867851559775443699820130658002547399945319766650228832156788315384779367108754100405365027171930965085165367790292555067133325600477211412918599185073106206817710349128529260298763058440716498266546522619296892722336488557700216077868373651277585515013308671082858472976211567200950061254058448965191439499293683387388412794678628627521504627361198213722162634474387628245087733077334021969770392162118591700132328020863132420211820853414410327912029083711679370714258670658652740403715636090843108812844657641407167038481977837974487263406076983494963488210322903293264025255196516027301357033823702745047172534063785582578311633502296096721315634455660107160808346476386446692832954910843371660155349121
def cardinalityTwelveEightTiedTriplePeripheralFix0 : List (ℕ×Bool) := []
def cardinalityTwelveEightTiedTriplePeripheralWires0_0 : List (ℕ×MaskRewire 12) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]),
  (13,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (14,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (21,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (22,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires0_1 : List (ℕ×MaskRewire 12) := [
  (25,[0, 6, 7, 2, 1, 3, 4, 5, 8, 9, 10, 11]),
  (26,[6, 0, 7, 2, 1, 3, 4, 5, 8, 9, 10, 11]),
  (28,[7, 6, 0, 2, 1, 3, 4, 5, 8, 9, 10, 11]),
  (35,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11]),
  (37,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (38,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (41,[0, 6, 7, 1, 4, 2, 3, 5, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires0_2 : List (ℕ×MaskRewire 12) := [
  (42,[5, 0, 7, 2, 3, 1, 4, 6, 8, 9, 10, 11]),
  (44,[5, 6, 0, 2, 3, 1, 4, 7, 8, 9, 10, 11]),
  (49,[0, 6, 7, 3, 1, 2, 4, 5, 8, 9, 10, 11]),
  (50,[6, 0, 7, 3, 1, 2, 4, 5, 8, 9, 10, 11]),
  (52,[7, 6, 0, 3, 1, 2, 4, 5, 8, 9, 10, 11]),
  (56,[3, 6, 7, 0, 1, 2, 4, 5, 8, 9, 10, 11]),
  (67,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires0_3 : List (ℕ×MaskRewire 12) := [
  (69,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (70,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (73,[0, 6, 7, 2, 4, 5, 1, 3, 8, 9, 10, 11]),
  (74,[5, 0, 6, 2, 3, 4, 1, 7, 8, 9, 10, 11]),
  (76,[5, 6, 0, 2, 3, 4, 1, 7, 8, 9, 10, 11]),
  (81,[0, 6, 7, 3, 2, 5, 1, 4, 8, 9, 10, 11]),
  (82,[5, 0, 6, 3, 2, 4, 1, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires0_4 : List (ℕ×MaskRewire 12) := [
  (84,[5, 6, 0, 3, 2, 4, 1, 7, 8, 9, 10, 11]),
  (88,[4, 6, 7, 2, 1, 3, 0, 5, 8, 9, 10, 11]),
  (97,[0, 6, 7, 3, 4, 2, 1, 5, 8, 9, 10, 11]),
  (98,[6, 0, 7, 3, 4, 2, 1, 5, 8, 9, 10, 11]),
  (100,[7, 6, 0, 3, 4, 2, 1, 5, 8, 9, 10, 11]),
  (104,[3, 6, 7, 0, 4, 2, 1, 5, 8, 9, 10, 11]),
  (112,[4, 6, 7, 3, 0, 2, 1, 5, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires0_5 : List (ℕ×MaskRewire 12) := [
  (131,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10, 11]),
  (133,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10, 11]),
  (134,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11]),
  (137,[0, 3, 7, 1, 4, 5, 6, 2, 8, 9, 10, 11]),
  (138,[3, 1, 7, 0, 4, 5, 6, 2, 8, 9, 10, 11]),
  (140,[5, 6, 1, 2, 7, 3, 4, 0, 8, 9, 10, 11]),
  (145,[0, 4, 7, 3, 1, 5, 6, 2, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires0_6 : List (ℕ×MaskRewire 12) := [
  (146,[4, 1, 7, 3, 0, 5, 6, 2, 8, 9, 10, 11]),
  (148,[5, 6, 2, 7, 1, 3, 4, 0, 8, 9, 10, 11]),
  (152,[5, 6, 7, 2, 1, 3, 4, 0, 8, 9, 10, 11]),
  (161,[0, 5, 7, 3, 4, 1, 6, 2, 8, 9, 10, 11]),
  (162,[5, 1, 7, 3, 4, 0, 6, 2, 8, 9, 10, 11]),
  (164,[5, 6, 2, 7, 3, 1, 4, 0, 8, 9, 10, 11]),
  (168,[5, 6, 7, 2, 3, 1, 4, 0, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires0_7 : List (ℕ×MaskRewire 12) := [
  (176,[5, 6, 7, 3, 1, 2, 4, 0, 8, 9, 10, 11]),
  (193,[0, 6, 7, 3, 4, 5, 1, 2, 8, 9, 10, 11]),
  (194,[6, 1, 7, 3, 4, 5, 0, 2, 8, 9, 10, 11]),
  (196,[7, 6, 0, 3, 4, 5, 1, 2, 8, 9, 10, 11]),
  (200,[3, 6, 7, 0, 4, 5, 1, 2, 8, 9, 10, 11]),
  (208,[4, 6, 7, 3, 0, 5, 1, 2, 8, 9, 10, 11]),
  (224,[5, 6, 7, 3, 4, 0, 1, 2, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires0 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightTiedTriplePeripheralWires0_0 ++ cardinalityTwelveEightTiedTriplePeripheralWires0_1 ++ cardinalityTwelveEightTiedTriplePeripheralWires0_2 ++ cardinalityTwelveEightTiedTriplePeripheralWires0_3 ++ cardinalityTwelveEightTiedTriplePeripheralWires0_4 ++ cardinalityTwelveEightTiedTriplePeripheralWires0_5 ++ cardinalityTwelveEightTiedTriplePeripheralWires0_6 ++ cardinalityTwelveEightTiedTriplePeripheralWires0_7
def cardinalityTwelveEightTiedTriplePeripheralFix1 : List (ℕ×Bool) := (cardinalityTwelveEightTiedTriplePeripheralWires0.map (fun p => (p.1,false))) ++ cardinalityTwelveEightTiedTriplePeripheralFix0
def cardinalityTwelveEightTiedTriplePeripheralWires1_0 : List (ℕ×MaskRewire 12) := [
  (2051,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2053,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2054,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2057,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2058,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11]),
  (2060,[6, 7, 0, 1, 2, 3, 4, 5, 8, 9, 10, 11]),
  (2065,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires1_1 : List (ℕ×MaskRewire 12) := [
  (2066,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (2068,[6, 7, 1, 3, 0, 2, 4, 5, 8, 9, 10, 11]),
  (2072,[6, 7, 2, 1, 0, 3, 4, 5, 8, 9, 10, 11]),
  (2081,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (2082,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (2084,[6, 7, 0, 3, 4, 1, 2, 5, 8, 9, 10, 11]),
  (2088,[6, 7, 2, 0, 4, 1, 3, 5, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires1_2 : List (ℕ×MaskRewire 12) := [
  (2096,[6, 7, 2, 3, 0, 1, 4, 5, 8, 9, 10, 11]),
  (2113,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (2114,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (2116,[6, 7, 1, 3, 4, 5, 0, 2, 8, 9, 10, 11]),
  (2120,[6, 7, 2, 1, 4, 5, 0, 3, 8, 9, 10, 11]),
  (2128,[6, 7, 2, 3, 1, 5, 0, 4, 8, 9, 10, 11]),
  (2144,[6, 7, 2, 3, 4, 1, 0, 5, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires1_3 : List (ℕ×MaskRewire 12) := [
  (2177,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10, 11]),
  (2178,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11]),
  (2180,[2, 7, 0, 3, 4, 5, 6, 1, 8, 9, 10, 11]),
  (2184,[3, 7, 2, 0, 4, 5, 6, 1, 8, 9, 10, 11]),
  (2192,[4, 7, 2, 3, 0, 5, 6, 1, 8, 9, 10, 11]),
  (2208,[5, 7, 2, 3, 4, 0, 6, 1, 8, 9, 10, 11]),
  (2240,[6, 7, 2, 3, 4, 5, 0, 1, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires1 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightTiedTriplePeripheralWires1_0 ++ cardinalityTwelveEightTiedTriplePeripheralWires1_1 ++ cardinalityTwelveEightTiedTriplePeripheralWires1_2 ++ cardinalityTwelveEightTiedTriplePeripheralWires1_3
def cardinalityTwelveEightTiedTriplePeripheralFix2 : List (ℕ×Bool) := (cardinalityTwelveEightTiedTriplePeripheralWires1.map (fun p => (p.1,false))) ++ cardinalityTwelveEightTiedTriplePeripheralFix1
def cardinalityTwelveEightTiedTriplePeripheralWires2_0 : List (ℕ×MaskRewire 12) := [
  (15,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (23,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10, 11]),
  (27,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10, 11]),
  (29,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11]),
  (30,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11]),
  (39,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11]),
  (43,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires2_1 : List (ℕ×MaskRewire 12) := [
  (45,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10, 11]),
  (46,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10, 11]),
  (51,[0, 1, 6, 7, 2, 3, 4, 5, 8, 9, 10, 11]),
  (53,[0, 6, 1, 7, 2, 3, 4, 5, 8, 9, 10, 11]),
  (54,[6, 1, 0, 7, 2, 3, 4, 5, 8, 9, 10, 11]),
  (57,[0, 7, 6, 1, 2, 3, 4, 5, 8, 9, 10, 11]),
  (58,[7, 1, 6, 0, 2, 3, 4, 5, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires2_2 : List (ℕ×MaskRewire 12) := [
  (60,[4, 5, 3, 0, 1, 2, 7, 6, 8, 9, 10, 11]),
  (71,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (75,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10, 11]),
  (77,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10, 11]),
  (78,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11]),
  (83,[0, 1, 6, 7, 3, 5, 2, 4, 8, 9, 10, 11]),
  (85,[0, 5, 3, 6, 2, 7, 1, 4, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires2_3 : List (ℕ×MaskRewire 12) := [
  (86,[5, 0, 3, 6, 2, 7, 1, 4, 8, 9, 10, 11]),
  (89,[0, 5, 6, 3, 2, 7, 1, 4, 8, 9, 10, 11]),
  (90,[5, 0, 6, 3, 2, 7, 1, 4, 8, 9, 10, 11]),
  (92,[6, 5, 0, 3, 2, 7, 1, 4, 8, 9, 10, 11]),
  (99,[0, 1, 6, 7, 4, 3, 2, 5, 8, 9, 10, 11]),
  (101,[0, 6, 1, 7, 4, 3, 2, 5, 8, 9, 10, 11]),
  (102,[6, 1, 0, 7, 4, 3, 2, 5, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires2_4 : List (ℕ×MaskRewire 12) := [
  (105,[0, 7, 6, 1, 4, 3, 2, 5, 8, 9, 10, 11]),
  (106,[7, 1, 6, 0, 4, 3, 2, 5, 8, 9, 10, 11]),
  (108,[4, 5, 3, 0, 7, 2, 1, 6, 8, 9, 10, 11]),
  (113,[0, 4, 6, 7, 1, 3, 2, 5, 8, 9, 10, 11]),
  (114,[4, 1, 6, 7, 0, 3, 2, 5, 8, 9, 10, 11]),
  (116,[7, 5, 3, 6, 2, 0, 1, 4, 8, 9, 10, 11]),
  (120,[7, 5, 6, 3, 2, 0, 1, 4, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires2_5 : List (ℕ×MaskRewire 12) := [
  (135,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10, 11]),
  (139,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10, 11]),
  (141,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10, 11]),
  (142,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10, 11]),
  (147,[0, 1, 4, 7, 2, 5, 6, 3, 8, 9, 10, 11]),
  (149,[0, 4, 2, 7, 1, 5, 6, 3, 8, 9, 10, 11]),
  (150,[4, 1, 2, 7, 0, 5, 6, 3, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires2_6 : List (ℕ×MaskRewire 12) := [
  (153,[0, 5, 6, 3, 2, 7, 4, 1, 8, 9, 10, 11]),
  (154,[5, 0, 6, 3, 2, 7, 4, 1, 8, 9, 10, 11]),
  (156,[6, 5, 0, 3, 2, 7, 4, 1, 8, 9, 10, 11]),
  (163,[0, 1, 5, 7, 4, 2, 6, 3, 8, 9, 10, 11]),
  (165,[0, 5, 2, 7, 4, 1, 6, 3, 8, 9, 10, 11]),
  (166,[5, 1, 2, 7, 4, 0, 6, 3, 8, 9, 10, 11]),
  (169,[0, 5, 6, 2, 7, 3, 4, 1, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires2_7 : List (ℕ×MaskRewire 12) := [
  (170,[4, 3, 5, 1, 7, 2, 6, 0, 8, 9, 10, 11]),
  (172,[4, 5, 3, 1, 7, 2, 6, 0, 8, 9, 10, 11]),
  (177,[0, 5, 6, 7, 2, 3, 4, 1, 8, 9, 10, 11]),
  (178,[5, 1, 6, 7, 2, 3, 4, 0, 8, 9, 10, 11]),
  (180,[6, 5, 0, 7, 2, 3, 4, 1, 8, 9, 10, 11]),
  (184,[7, 5, 6, 0, 2, 3, 4, 1, 8, 9, 10, 11]),
  (195,[0, 1, 6, 7, 4, 5, 2, 3, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires2_8 : List (ℕ×MaskRewire 12) := [
  (197,[0, 6, 2, 7, 4, 5, 1, 3, 8, 9, 10, 11]),
  (198,[6, 1, 2, 7, 4, 5, 0, 3, 8, 9, 10, 11]),
  (201,[0, 7, 6, 1, 4, 5, 2, 3, 8, 9, 10, 11]),
  (202,[7, 1, 6, 0, 4, 5, 2, 3, 8, 9, 10, 11]),
  (204,[4, 5, 3, 2, 6, 7, 1, 0, 8, 9, 10, 11]),
  (209,[0, 4, 6, 7, 1, 5, 2, 3, 8, 9, 10, 11]),
  (210,[4, 1, 6, 7, 0, 5, 2, 3, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires2_9 : List (ℕ×MaskRewire 12) := [
  (212,[4, 5, 3, 6, 2, 7, 1, 0, 8, 9, 10, 11]),
  (216,[4, 5, 6, 3, 2, 7, 0, 1, 8, 9, 10, 11]),
  (225,[0, 5, 6, 7, 4, 1, 2, 3, 8, 9, 10, 11]),
  (226,[5, 1, 6, 7, 4, 0, 2, 3, 8, 9, 10, 11]),
  (228,[4, 5, 3, 6, 7, 2, 1, 0, 8, 9, 10, 11]),
  (232,[4, 5, 6, 3, 7, 2, 1, 0, 8, 9, 10, 11]),
  (240,[4, 5, 6, 7, 2, 3, 0, 1, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires2 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightTiedTriplePeripheralWires2_0 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_1 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_2 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_3 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_4 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_5 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_6 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_7 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_8 ++ cardinalityTwelveEightTiedTriplePeripheralWires2_9
def cardinalityTwelveEightTiedTriplePeripheralFix3 : List (ℕ×Bool) := (cardinalityTwelveEightTiedTriplePeripheralWires2.map (fun p => (p.1,false))) ++ cardinalityTwelveEightTiedTriplePeripheralFix2
def cardinalityTwelveEightTiedTriplePeripheralFix4 : List (ℕ×Bool) := (15,true) :: cardinalityTwelveEightTiedTriplePeripheralFix2
def cardinalityTwelveEightTiedTriplePeripheralFix5 : List (ℕ×Bool) := (2051,true) :: cardinalityTwelveEightTiedTriplePeripheralFix1
def cardinalityTwelveEightTiedTriplePeripheralFix6 : List (ℕ×Bool) := (7,true) :: cardinalityTwelveEightTiedTriplePeripheralFix0
def cardinalityTwelveEightTiedTriplePeripheralWires6_0 : List (ℕ×MaskRewire 12) := [
  (25,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (26,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (28,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11]),
  (41,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11]),
  (42,[2, 0, 1, 4, 6, 3, 7, 5, 8, 9, 10, 11]),
  (44,[2, 1, 0, 3, 7, 4, 6, 5, 8, 9, 10, 11]),
  (49,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires6_1 : List (ℕ×MaskRewire 12) := [
  (50,[2, 0, 1, 6, 4, 3, 5, 7, 8, 9, 10, 11]),
  (52,[2, 1, 0, 6, 3, 4, 7, 5, 8, 9, 10, 11]),
  (73,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10, 11]),
  (74,[2, 0, 1, 4, 6, 7, 3, 5, 8, 9, 10, 11]),
  (76,[2, 1, 0, 4, 7, 6, 3, 5, 8, 9, 10, 11]),
  (81,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11]),
  (82,[2, 0, 1, 6, 4, 7, 3, 5, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires6_2 : List (ℕ×MaskRewire 12) := [
  (84,[2, 1, 0, 6, 4, 7, 3, 5, 8, 9, 10, 11]),
  (97,[0, 1, 2, 6, 7, 4, 3, 5, 8, 9, 10, 11]),
  (98,[1, 0, 2, 6, 7, 4, 3, 5, 8, 9, 10, 11]),
  (100,[2, 1, 0, 6, 7, 4, 3, 5, 8, 9, 10, 11]),
  (137,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10, 11]),
  (138,[1, 0, 2, 3, 7, 5, 6, 4, 8, 9, 10, 11]),
  (140,[2, 1, 0, 3, 7, 5, 6, 4, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires6_3 : List (ℕ×MaskRewire 12) := [
  (145,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10, 11]),
  (146,[2, 0, 1, 6, 4, 7, 5, 3, 8, 9, 10, 11]),
  (148,[2, 1, 0, 6, 4, 7, 5, 3, 8, 9, 10, 11]),
  (161,[0, 1, 2, 5, 7, 3, 6, 4, 8, 9, 10, 11]),
  (162,[2, 0, 1, 6, 7, 4, 5, 3, 8, 9, 10, 11]),
  (164,[2, 1, 0, 6, 7, 4, 5, 3, 8, 9, 10, 11]),
  (193,[0, 1, 2, 6, 7, 5, 3, 4, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires6_4 : List (ℕ×MaskRewire 12) := [
  (194,[1, 0, 2, 6, 7, 5, 3, 4, 8, 9, 10, 11]),
  (196,[2, 1, 0, 6, 7, 5, 3, 4, 8, 9, 10, 11])]
def cardinalityTwelveEightTiedTriplePeripheralWires6 : List (ℕ×MaskRewire 12) := cardinalityTwelveEightTiedTriplePeripheralWires6_0 ++ cardinalityTwelveEightTiedTriplePeripheralWires6_1 ++ cardinalityTwelveEightTiedTriplePeripheralWires6_2 ++ cardinalityTwelveEightTiedTriplePeripheralWires6_3 ++ cardinalityTwelveEightTiedTriplePeripheralWires6_4
def cardinalityTwelveEightTiedTriplePeripheralFix7 : List (ℕ×Bool) := (cardinalityTwelveEightTiedTriplePeripheralWires6.map (fun p => (p.1,false))) ++ cardinalityTwelveEightTiedTriplePeripheralFix6
def cardinalityTwelveEightTiedTriplePeripheralFix8 : List (ℕ×Bool) := (25,true) :: cardinalityTwelveEightTiedTriplePeripheralFix6

end UnionClosedBoundary.FiniteMask
