import CardinalityOrbitSortedCheck
import CardinalityFiniteStrongProofTree
import CardinalityElevenStrongFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityElevenReplayTenShape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 1)]
def cardinalityElevenReplayTenSlots : ℕ := 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448280710318450446268407511633591722075539194702809692695116208601753153385228164337821560864123264960681501748541853077591091207097830333535654176465561556266374311809296366869197266735280402573241960088552863715581501552482643734913980272298431915724725009914132894078356300072365863546813946189427786157433021978623058652189003990873035224129355084851165464038549609250894154276694406541124948134949522880804553327338994234012898770449284138523918769640240224725121
theorem cardinalityElevenReplayTenSlots_ok : binaryLPSlots 11 cardinalityElevenReplayTenShape cardinalityElevenReplayTenSlots := by decide +kernel
def cardinalityElevenReplayTenFix0 : List (ℕ×Bool) := []
def cardinalityElevenReplayTenWires0_0 : List (ℕ×MaskRewire 11) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (14,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (21,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (22,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayTenWires0_1 : List (ℕ×MaskRewire 11) := [
  (25,[0, 7, 8, 1, 2, 3, 4, 5, 6, 9, 10]),
  (26,[7, 0, 8, 1, 2, 3, 4, 5, 6, 9, 10]),
  (28,[8, 7, 0, 1, 2, 3, 4, 5, 6, 9, 10]),
  (35,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10]),
  (37,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (38,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (41,[0, 7, 8, 2, 4, 1, 3, 5, 6, 9, 10])]
def cardinalityElevenReplayTenWires0_2 : List (ℕ×MaskRewire 11) := [
  (42,[6, 0, 7, 2, 4, 1, 5, 3, 8, 9, 10]),
  (44,[6, 7, 0, 1, 4, 2, 3, 5, 8, 9, 10]),
  (49,[0, 7, 8, 3, 2, 1, 4, 5, 6, 9, 10]),
  (50,[7, 0, 8, 3, 2, 1, 4, 5, 6, 9, 10]),
  (52,[8, 7, 0, 3, 2, 1, 4, 5, 6, 9, 10]),
  (56,[3, 7, 8, 0, 2, 1, 4, 5, 6, 9, 10]),
  (67,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10])]
def cardinalityElevenReplayTenWires0_3 : List (ℕ×MaskRewire 11) := [
  (69,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10]),
  (70,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10]),
  (73,[0, 7, 8, 1, 4, 5, 2, 3, 6, 9, 10]),
  (74,[6, 0, 8, 1, 4, 3, 2, 5, 7, 9, 10]),
  (76,[6, 7, 0, 1, 4, 3, 2, 5, 8, 9, 10]),
  (81,[0, 7, 8, 3, 1, 5, 2, 4, 6, 9, 10]),
  (82,[6, 0, 7, 3, 1, 4, 2, 5, 8, 9, 10])]
def cardinalityElevenReplayTenWires0_4 : List (ℕ×MaskRewire 11) := [
  (84,[6, 7, 0, 4, 1, 3, 2, 5, 8, 9, 10]),
  (88,[4, 7, 8, 1, 2, 3, 0, 5, 6, 9, 10]),
  (97,[0, 7, 8, 3, 4, 1, 2, 5, 6, 9, 10]),
  (98,[7, 0, 8, 3, 4, 1, 2, 5, 6, 9, 10]),
  (100,[8, 7, 0, 3, 4, 1, 2, 5, 6, 9, 10]),
  (104,[3, 7, 8, 0, 4, 1, 2, 5, 6, 9, 10]),
  (112,[4, 7, 8, 3, 0, 1, 2, 5, 6, 9, 10])]
def cardinalityElevenReplayTenWires0_5 : List (ℕ×MaskRewire 11) := [
  (131,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10]),
  (133,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10]),
  (134,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10]),
  (137,[0, 7, 8, 2, 4, 5, 6, 1, 3, 9, 10]),
  (138,[6, 0, 7, 1, 4, 3, 5, 2, 8, 9, 10]),
  (140,[6, 7, 0, 1, 4, 3, 5, 2, 8, 9, 10]),
  (145,[0, 7, 8, 3, 2, 5, 6, 1, 4, 9, 10])]
def cardinalityElevenReplayTenWires0_6 : List (ℕ×MaskRewire 11) := [
  (146,[6, 0, 7, 3, 1, 4, 5, 2, 8, 9, 10]),
  (148,[6, 7, 0, 4, 1, 3, 5, 2, 8, 9, 10]),
  (152,[5, 7, 8, 1, 2, 3, 4, 0, 6, 9, 10]),
  (161,[0, 7, 8, 3, 4, 2, 6, 1, 5, 9, 10]),
  (162,[6, 0, 7, 3, 4, 1, 5, 2, 8, 9, 10]),
  (164,[6, 7, 0, 3, 4, 1, 5, 2, 8, 9, 10]),
  (168,[6, 7, 3, 1, 4, 0, 5, 2, 8, 9, 10])]
def cardinalityElevenReplayTenWires0_7 : List (ℕ×MaskRewire 11) := [
  (176,[5, 7, 8, 3, 2, 1, 4, 0, 6, 9, 10]),
  (193,[0, 7, 8, 3, 4, 5, 2, 1, 6, 9, 10]),
  (194,[7, 0, 8, 3, 4, 5, 2, 1, 6, 9, 10]),
  (196,[8, 7, 0, 3, 4, 5, 2, 1, 6, 9, 10]),
  (200,[3, 7, 8, 0, 4, 5, 2, 1, 6, 9, 10]),
  (208,[4, 7, 8, 3, 0, 5, 2, 1, 6, 9, 10]),
  (224,[5, 7, 8, 3, 4, 0, 2, 1, 6, 9, 10])]
def cardinalityElevenReplayTenWires0_8 : List (ℕ×MaskRewire 11) := [
  (259,[0, 1, 8, 3, 4, 5, 6, 7, 2, 9, 10]),
  (261,[0, 8, 2, 3, 4, 5, 6, 7, 1, 9, 10]),
  (262,[8, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10]),
  (265,[0, 3, 8, 1, 4, 5, 6, 7, 2, 9, 10]),
  (266,[3, 1, 8, 0, 4, 5, 6, 7, 2, 9, 10]),
  (268,[6, 7, 2, 1, 8, 3, 4, 5, 0, 9, 10]),
  (273,[0, 4, 8, 3, 1, 5, 6, 7, 2, 9, 10])]
def cardinalityElevenReplayTenWires0_9 : List (ℕ×MaskRewire 11) := [
  (274,[4, 1, 8, 3, 0, 5, 6, 7, 2, 9, 10]),
  (276,[6, 7, 1, 8, 2, 3, 4, 5, 0, 9, 10]),
  (280,[6, 7, 8, 1, 2, 3, 4, 5, 0, 9, 10]),
  (289,[0, 5, 8, 3, 4, 1, 6, 7, 2, 9, 10]),
  (290,[5, 1, 8, 3, 4, 0, 6, 7, 2, 9, 10]),
  (292,[6, 7, 0, 3, 4, 1, 5, 8, 2, 9, 10]),
  (296,[6, 7, 8, 1, 3, 2, 4, 5, 0, 9, 10])]
def cardinalityElevenReplayTenWires0_10 : List (ℕ×MaskRewire 11) := [
  (304,[6, 7, 8, 3, 2, 1, 4, 5, 0, 9, 10]),
  (321,[0, 6, 8, 3, 4, 5, 1, 7, 2, 9, 10]),
  (322,[6, 1, 8, 3, 4, 5, 0, 7, 2, 9, 10]),
  (324,[6, 7, 1, 8, 4, 3, 2, 5, 0, 9, 10]),
  (328,[6, 7, 8, 1, 4, 3, 2, 5, 0, 9, 10]),
  (336,[6, 7, 8, 4, 2, 3, 1, 5, 0, 9, 10]),
  (352,[6, 7, 8, 3, 4, 1, 2, 5, 0, 9, 10])]
def cardinalityElevenReplayTenWires0_11 : List (ℕ×MaskRewire 11) := [
  (385,[0, 7, 8, 3, 4, 5, 6, 1, 2, 9, 10]),
  (386,[7, 1, 8, 3, 4, 5, 6, 0, 2, 9, 10]),
  (388,[8, 7, 0, 3, 4, 5, 6, 1, 2, 9, 10]),
  (392,[3, 7, 8, 0, 4, 5, 6, 1, 2, 9, 10]),
  (400,[4, 7, 8, 3, 0, 5, 6, 1, 2, 9, 10]),
  (416,[5, 7, 8, 3, 4, 0, 6, 1, 2, 9, 10]),
  (448,[6, 7, 8, 3, 4, 5, 0, 1, 2, 9, 10])]
def cardinalityElevenReplayTenWires0 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires0_0 ++ cardinalityElevenReplayTenWires0_1 ++ cardinalityElevenReplayTenWires0_2 ++ cardinalityElevenReplayTenWires0_3 ++ cardinalityElevenReplayTenWires0_4 ++ cardinalityElevenReplayTenWires0_5 ++ cardinalityElevenReplayTenWires0_6 ++ cardinalityElevenReplayTenWires0_7 ++ cardinalityElevenReplayTenWires0_8 ++ cardinalityElevenReplayTenWires0_9 ++ cardinalityElevenReplayTenWires0_10 ++ cardinalityElevenReplayTenWires0_11
def cardinalityElevenReplayTenFix1 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires0.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix0
def cardinalityElevenReplayTenWires1_0 : List (ℕ×MaskRewire 11) := [
  (1027,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1029,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1030,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1033,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (1034,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (1036,[7, 8, 1, 0, 2, 3, 4, 5, 6, 9, 10]),
  (1041,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayTenWires1_1 : List (ℕ×MaskRewire 11) := [
  (1042,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (1044,[7, 8, 0, 3, 1, 2, 4, 5, 6, 9, 10]),
  (1048,[7, 8, 2, 0, 1, 3, 4, 5, 6, 9, 10]),
  (1057,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (1058,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (1060,[7, 8, 1, 3, 4, 0, 2, 5, 6, 9, 10]),
  (1064,[7, 8, 2, 1, 4, 0, 3, 5, 6, 9, 10])]
def cardinalityElevenReplayTenWires1_2 : List (ℕ×MaskRewire 11) := [
  (1072,[7, 8, 2, 3, 1, 0, 4, 5, 6, 9, 10]),
  (1089,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10]),
  (1090,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10]),
  (1092,[7, 8, 0, 3, 4, 5, 1, 2, 6, 9, 10]),
  (1096,[7, 8, 2, 0, 4, 5, 1, 3, 6, 9, 10]),
  (1104,[7, 8, 2, 3, 0, 5, 1, 4, 6, 9, 10]),
  (1120,[7, 8, 2, 3, 4, 0, 1, 5, 6, 9, 10])]
def cardinalityElevenReplayTenWires1_3 : List (ℕ×MaskRewire 11) := [
  (1153,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10]),
  (1154,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10]),
  (1156,[7, 8, 1, 3, 4, 5, 6, 0, 2, 9, 10]),
  (1160,[7, 8, 2, 1, 4, 5, 6, 0, 3, 9, 10]),
  (1168,[7, 8, 2, 3, 1, 5, 6, 0, 4, 9, 10]),
  (1184,[7, 8, 2, 3, 4, 1, 6, 0, 5, 9, 10]),
  (1216,[7, 8, 2, 3, 4, 5, 1, 0, 6, 9, 10])]
def cardinalityElevenReplayTenWires1_4 : List (ℕ×MaskRewire 11) := [
  (1281,[0, 8, 2, 3, 4, 5, 6, 7, 1, 9, 10]),
  (1282,[8, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10]),
  (1284,[2, 8, 0, 3, 4, 5, 6, 7, 1, 9, 10]),
  (1288,[3, 8, 2, 0, 4, 5, 6, 7, 1, 9, 10]),
  (1296,[4, 8, 2, 3, 0, 5, 6, 7, 1, 9, 10]),
  (1312,[5, 8, 2, 3, 4, 0, 6, 7, 1, 9, 10]),
  (1344,[6, 8, 2, 3, 4, 5, 0, 7, 1, 9, 10])]
def cardinalityElevenReplayTenWires1_5 : List (ℕ×MaskRewire 11) := [
  (1408,[7, 8, 2, 3, 4, 5, 6, 0, 1, 9, 10])]
def cardinalityElevenReplayTenWires1 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires1_0 ++ cardinalityElevenReplayTenWires1_1 ++ cardinalityElevenReplayTenWires1_2 ++ cardinalityElevenReplayTenWires1_3 ++ cardinalityElevenReplayTenWires1_4 ++ cardinalityElevenReplayTenWires1_5
def cardinalityElevenReplayTenFix2 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires1.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix1
def cardinalityElevenReplayTenWires2_0 : List (ℕ×MaskRewire 11) := [
  (1537,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1538,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1540,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1544,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (1552,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (1568,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (1600,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10])]
def cardinalityElevenReplayTenWires2_1 : List (ℕ×MaskRewire 11) := [
  (1664,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10]),
  (1792,[8, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10])]
def cardinalityElevenReplayTenWires2 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires2_0 ++ cardinalityElevenReplayTenWires2_1
def cardinalityElevenReplayTenFix3 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires2.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix2
def cardinalityElevenReplayTenWires3_0 : List (ℕ×MaskRewire 11) := [
  (15,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (23,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (27,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (29,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (30,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (39,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (43,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayTenWires3_1 : List (ℕ×MaskRewire 11) := [
  (45,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (46,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (51,[0, 1, 7, 8, 3, 2, 4, 5, 6, 9, 10]),
  (53,[0, 7, 1, 8, 3, 2, 4, 5, 6, 9, 10]),
  (54,[7, 1, 0, 8, 3, 2, 4, 5, 6, 9, 10]),
  (57,[0, 8, 7, 1, 3, 2, 4, 5, 6, 9, 10]),
  (58,[8, 1, 7, 0, 3, 2, 4, 5, 6, 9, 10])]
def cardinalityElevenReplayTenWires3_2 : List (ℕ×MaskRewire 11) := [
  (60,[8, 6, 1, 2, 0, 3, 7, 5, 4, 9, 10]),
  (71,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (75,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10]),
  (77,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10]),
  (78,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10]),
  (83,[0, 1, 7, 8, 2, 5, 3, 4, 6, 9, 10]),
  (85,[0, 6, 1, 8, 3, 4, 2, 5, 7, 9, 10])]
def cardinalityElevenReplayTenWires3_3 : List (ℕ×MaskRewire 11) := [
  (86,[8, 3, 1, 7, 0, 6, 2, 5, 4, 9, 10]),
  (89,[0, 6, 7, 1, 3, 4, 2, 5, 8, 9, 10]),
  (90,[6, 0, 7, 1, 3, 4, 2, 5, 8, 9, 10]),
  (92,[7, 6, 0, 1, 3, 4, 2, 5, 8, 9, 10]),
  (99,[0, 1, 7, 8, 4, 2, 3, 5, 6, 9, 10]),
  (101,[0, 7, 1, 8, 4, 2, 3, 5, 6, 9, 10]),
  (102,[7, 1, 0, 8, 4, 2, 3, 5, 6, 9, 10])]
def cardinalityElevenReplayTenWires3_4 : List (ℕ×MaskRewire 11) := [
  (105,[0, 8, 7, 1, 4, 2, 3, 5, 6, 9, 10]),
  (106,[8, 1, 7, 0, 4, 2, 3, 5, 6, 9, 10]),
  (108,[8, 6, 1, 0, 4, 3, 2, 5, 7, 9, 10]),
  (113,[0, 4, 7, 8, 1, 2, 3, 5, 6, 9, 10]),
  (114,[4, 1, 7, 8, 0, 2, 3, 5, 6, 9, 10]),
  (116,[8, 6, 1, 7, 0, 3, 2, 5, 4, 9, 10]),
  (120,[4, 6, 7, 1, 3, 0, 2, 5, 8, 9, 10])]
def cardinalityElevenReplayTenWires3_5 : List (ℕ×MaskRewire 11) := [
  (135,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (139,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10]),
  (141,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10]),
  (142,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10]),
  (147,[0, 1, 7, 8, 3, 5, 6, 2, 4, 9, 10]),
  (149,[0, 6, 1, 7, 3, 4, 5, 2, 8, 9, 10]),
  (150,[8, 2, 1, 7, 0, 5, 6, 3, 4, 9, 10])]
def cardinalityElevenReplayTenWires3_6 : List (ℕ×MaskRewire 11) := [
  (153,[0, 6, 7, 1, 3, 4, 5, 2, 8, 9, 10]),
  (154,[6, 0, 7, 1, 3, 4, 5, 2, 8, 9, 10]),
  (156,[7, 6, 0, 1, 3, 4, 5, 2, 8, 9, 10]),
  (163,[0, 1, 7, 8, 4, 3, 6, 2, 5, 9, 10]),
  (165,[0, 6, 1, 7, 4, 3, 5, 2, 8, 9, 10]),
  (166,[6, 0, 1, 7, 4, 3, 5, 2, 8, 9, 10]),
  (169,[0, 6, 7, 1, 4, 3, 5, 2, 8, 9, 10])]
def cardinalityElevenReplayTenWires3_7 : List (ℕ×MaskRewire 11) := [
  (170,[6, 0, 7, 1, 4, 3, 5, 2, 8, 9, 10]),
  (172,[7, 6, 0, 1, 4, 3, 5, 2, 8, 9, 10]),
  (177,[0, 5, 7, 8, 3, 2, 4, 1, 6, 9, 10]),
  (178,[5, 1, 7, 8, 3, 2, 4, 0, 6, 9, 10]),
  (180,[4, 6, 1, 7, 0, 3, 5, 2, 8, 9, 10]),
  (184,[4, 6, 7, 1, 3, 0, 5, 2, 8, 9, 10]),
  (195,[0, 1, 7, 8, 4, 5, 3, 2, 6, 9, 10])]
def cardinalityElevenReplayTenWires3_8 : List (ℕ×MaskRewire 11) := [
  (197,[0, 7, 1, 8, 4, 5, 3, 2, 6, 9, 10]),
  (198,[7, 1, 0, 8, 4, 5, 3, 2, 6, 9, 10]),
  (201,[0, 8, 7, 1, 4, 5, 3, 2, 6, 9, 10]),
  (202,[8, 1, 7, 0, 4, 5, 3, 2, 6, 9, 10]),
  (204,[8, 6, 1, 0, 7, 5, 2, 3, 4, 9, 10]),
  (209,[0, 4, 7, 8, 1, 5, 3, 2, 6, 9, 10]),
  (210,[4, 1, 7, 8, 0, 5, 3, 2, 6, 9, 10])]
def cardinalityElevenReplayTenWires3_9 : List (ℕ×MaskRewire 11) := [
  (212,[8, 6, 1, 7, 0, 5, 2, 3, 4, 9, 10]),
  (216,[5, 6, 7, 1, 3, 4, 2, 0, 8, 9, 10]),
  (225,[0, 5, 7, 8, 4, 1, 3, 2, 6, 9, 10]),
  (226,[5, 1, 7, 8, 4, 0, 3, 2, 6, 9, 10]),
  (228,[5, 6, 1, 7, 4, 3, 0, 2, 8, 9, 10]),
  (232,[5, 6, 7, 1, 4, 3, 0, 2, 8, 9, 10]),
  (240,[8, 6, 5, 7, 0, 3, 2, 1, 4, 9, 10])]
def cardinalityElevenReplayTenWires3_10 : List (ℕ×MaskRewire 11) := [
  (263,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10]),
  (267,[0, 1, 8, 3, 4, 5, 6, 7, 2, 9, 10]),
  (269,[0, 8, 2, 3, 4, 5, 6, 7, 1, 9, 10]),
  (270,[8, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10]),
  (275,[0, 1, 4, 8, 2, 5, 6, 7, 3, 9, 10]),
  (277,[0, 4, 2, 8, 1, 5, 6, 7, 3, 9, 10]),
  (278,[4, 1, 2, 8, 0, 5, 6, 7, 3, 9, 10])]
def cardinalityElevenReplayTenWires3_11 : List (ℕ×MaskRewire 11) := [
  (281,[0, 6, 7, 2, 3, 8, 4, 5, 1, 9, 10]),
  (282,[8, 3, 4, 0, 2, 5, 7, 6, 1, 9, 10]),
  (284,[8, 4, 3, 0, 2, 5, 7, 6, 1, 9, 10]),
  (291,[0, 1, 5, 8, 4, 2, 6, 7, 3, 9, 10]),
  (293,[0, 5, 2, 8, 4, 1, 6, 7, 3, 9, 10]),
  (294,[5, 1, 2, 8, 4, 0, 6, 7, 3, 9, 10]),
  (297,[0, 6, 7, 3, 8, 2, 4, 5, 1, 9, 10])]
def cardinalityElevenReplayTenWires3_12 : List (ℕ×MaskRewire 11) := [
  (298,[8, 3, 4, 0, 7, 2, 5, 6, 1, 9, 10]),
  (300,[8, 6, 1, 2, 4, 3, 5, 7, 0, 9, 10]),
  (305,[0, 6, 7, 8, 3, 2, 4, 5, 1, 9, 10]),
  (306,[6, 1, 7, 8, 3, 2, 4, 5, 0, 9, 10]),
  (308,[7, 6, 0, 8, 3, 2, 4, 5, 1, 9, 10]),
  (312,[8, 6, 7, 0, 3, 2, 4, 5, 1, 9, 10]),
  (323,[0, 1, 6, 8, 4, 5, 2, 7, 3, 9, 10])]
def cardinalityElevenReplayTenWires3_13 : List (ℕ×MaskRewire 11) := [
  (325,[0, 6, 2, 8, 4, 5, 1, 7, 3, 9, 10]),
  (326,[6, 1, 2, 8, 4, 5, 0, 7, 3, 9, 10]),
  (329,[0, 6, 7, 3, 8, 4, 2, 5, 1, 9, 10]),
  (330,[8, 3, 4, 0, 7, 5, 2, 6, 1, 9, 10]),
  (332,[8, 6, 1, 3, 4, 7, 2, 5, 0, 9, 10]),
  (337,[0, 6, 7, 8, 3, 4, 2, 5, 1, 9, 10]),
  (338,[6, 0, 7, 8, 3, 4, 2, 5, 1, 9, 10])]
def cardinalityElevenReplayTenWires3_14 : List (ℕ×MaskRewire 11) := [
  (340,[7, 6, 0, 8, 3, 4, 2, 5, 1, 9, 10]),
  (344,[8, 6, 7, 0, 3, 4, 2, 5, 1, 9, 10]),
  (353,[0, 6, 7, 8, 4, 2, 3, 5, 1, 9, 10]),
  (354,[6, 1, 7, 8, 4, 2, 3, 5, 0, 9, 10]),
  (356,[8, 6, 1, 7, 4, 3, 2, 5, 0, 9, 10]),
  (360,[8, 6, 7, 1, 4, 3, 2, 5, 0, 9, 10]),
  (368,[4, 6, 7, 8, 3, 2, 0, 5, 1, 9, 10])]
def cardinalityElevenReplayTenWires3_15 : List (ℕ×MaskRewire 11) := [
  (387,[0, 1, 7, 8, 4, 5, 6, 2, 3, 9, 10]),
  (389,[0, 7, 2, 8, 4, 5, 6, 1, 3, 9, 10]),
  (390,[7, 1, 2, 8, 4, 5, 6, 0, 3, 9, 10]),
  (393,[0, 8, 7, 1, 4, 5, 6, 2, 3, 9, 10]),
  (394,[8, 1, 7, 0, 4, 5, 6, 2, 3, 9, 10]),
  (396,[8, 6, 1, 3, 4, 7, 5, 2, 0, 9, 10]),
  (401,[0, 4, 7, 8, 1, 5, 6, 2, 3, 9, 10])]
def cardinalityElevenReplayTenWires3_16 : List (ℕ×MaskRewire 11) := [
  (402,[4, 1, 7, 8, 0, 5, 6, 2, 3, 9, 10]),
  (404,[8, 6, 1, 7, 3, 4, 5, 2, 0, 9, 10]),
  (408,[8, 6, 7, 1, 3, 4, 5, 2, 0, 9, 10]),
  (417,[0, 5, 7, 8, 4, 1, 6, 2, 3, 9, 10]),
  (418,[5, 1, 7, 8, 4, 0, 6, 2, 3, 9, 10]),
  (420,[8, 6, 1, 7, 4, 3, 5, 2, 0, 9, 10]),
  (424,[8, 6, 7, 1, 4, 3, 5, 2, 0, 9, 10])]
def cardinalityElevenReplayTenWires3_17 : List (ℕ×MaskRewire 11) := [
  (432,[5, 6, 7, 8, 3, 2, 4, 0, 1, 9, 10]),
  (449,[0, 6, 7, 8, 4, 5, 1, 2, 3, 9, 10]),
  (450,[6, 1, 7, 8, 4, 5, 0, 2, 3, 9, 10]),
  (452,[8, 6, 1, 7, 4, 5, 3, 2, 0, 9, 10]),
  (456,[8, 6, 4, 0, 7, 5, 2, 3, 1, 9, 10]),
  (464,[5, 6, 7, 8, 3, 4, 2, 0, 1, 9, 10]),
  (480,[8, 6, 5, 7, 4, 3, 1, 2, 0, 9, 10])]
def cardinalityElevenReplayTenWires3 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires3_0 ++ cardinalityElevenReplayTenWires3_1 ++ cardinalityElevenReplayTenWires3_2 ++ cardinalityElevenReplayTenWires3_3 ++ cardinalityElevenReplayTenWires3_4 ++ cardinalityElevenReplayTenWires3_5 ++ cardinalityElevenReplayTenWires3_6 ++ cardinalityElevenReplayTenWires3_7 ++ cardinalityElevenReplayTenWires3_8 ++ cardinalityElevenReplayTenWires3_9 ++ cardinalityElevenReplayTenWires3_10 ++ cardinalityElevenReplayTenWires3_11 ++ cardinalityElevenReplayTenWires3_12 ++ cardinalityElevenReplayTenWires3_13 ++ cardinalityElevenReplayTenWires3_14 ++ cardinalityElevenReplayTenWires3_15 ++ cardinalityElevenReplayTenWires3_16 ++ cardinalityElevenReplayTenWires3_17
def cardinalityElevenReplayTenFix4 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires3.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix3
def cardinalityElevenReplayTenWires4_0 : List (ℕ×MaskRewire 11) := [
  (31,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (47,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (55,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (59,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10]),
  (61,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (62,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (79,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10])]
def cardinalityElevenReplayTenWires4_1 : List (ℕ×MaskRewire 11) := [
  (87,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (91,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10]),
  (93,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10]),
  (94,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10]),
  (103,[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10]),
  (107,[0, 1, 7, 2, 8, 3, 4, 5, 6, 9, 10]),
  (109,[0, 7, 2, 1, 8, 3, 4, 5, 6, 9, 10])]
def cardinalityElevenReplayTenWires4_2 : List (ℕ×MaskRewire 11) := [
  (110,[7, 1, 2, 0, 8, 3, 4, 5, 6, 9, 10]),
  (115,[0, 1, 8, 7, 2, 3, 4, 5, 6, 9, 10]),
  (117,[0, 8, 2, 7, 1, 3, 4, 5, 6, 9, 10]),
  (118,[8, 1, 2, 7, 0, 3, 4, 5, 6, 9, 10]),
  (121,[0, 5, 6, 4, 1, 2, 3, 8, 7, 9, 10]),
  (122,[5, 0, 6, 4, 1, 2, 3, 8, 7, 9, 10]),
  (124,[6, 5, 0, 4, 1, 2, 3, 8, 7, 9, 10])]
def cardinalityElevenReplayTenWires4_3 : List (ℕ×MaskRewire 11) := [
  (143,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (151,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (155,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10]),
  (157,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10]),
  (158,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10]),
  (167,[0, 1, 2, 7, 8, 4, 6, 3, 5, 9, 10]),
  (171,[0, 1, 6, 4, 7, 3, 8, 2, 5, 9, 10])]
def cardinalityElevenReplayTenWires4_4 : List (ℕ×MaskRewire 11) := [
  (173,[0, 6, 1, 4, 7, 3, 8, 2, 5, 9, 10]),
  (174,[6, 1, 0, 4, 7, 3, 8, 2, 5, 9, 10]),
  (179,[0, 1, 6, 7, 4, 3, 8, 2, 5, 9, 10]),
  (181,[0, 6, 1, 7, 4, 3, 8, 2, 5, 9, 10]),
  (182,[6, 1, 0, 7, 4, 3, 8, 2, 5, 9, 10]),
  (185,[0, 7, 6, 1, 4, 3, 8, 2, 5, 9, 10]),
  (186,[7, 1, 6, 0, 4, 3, 8, 2, 5, 9, 10])]
def cardinalityElevenReplayTenWires4_5 : List (ℕ×MaskRewire 11) := [
  (188,[7, 5, 0, 3, 1, 2, 8, 4, 6, 9, 10]),
  (199,[0, 1, 2, 7, 8, 5, 4, 3, 6, 9, 10]),
  (203,[0, 1, 7, 2, 8, 5, 4, 3, 6, 9, 10]),
  (205,[0, 7, 2, 1, 8, 5, 4, 3, 6, 9, 10]),
  (206,[7, 1, 2, 0, 8, 5, 4, 3, 6, 9, 10]),
  (211,[0, 1, 8, 7, 2, 5, 4, 3, 6, 9, 10]),
  (213,[0, 8, 2, 7, 1, 5, 4, 3, 6, 9, 10])]
def cardinalityElevenReplayTenWires4_6 : List (ℕ×MaskRewire 11) := [
  (214,[8, 1, 2, 7, 0, 5, 4, 3, 6, 9, 10]),
  (217,[0, 5, 6, 4, 1, 8, 3, 2, 7, 9, 10]),
  (218,[5, 0, 6, 4, 1, 8, 3, 2, 7, 9, 10]),
  (220,[6, 5, 0, 4, 1, 8, 3, 2, 7, 9, 10]),
  (227,[0, 1, 5, 7, 8, 2, 4, 3, 6, 9, 10]),
  (229,[0, 5, 2, 7, 8, 1, 4, 3, 6, 9, 10]),
  (230,[5, 1, 2, 7, 8, 0, 4, 3, 6, 9, 10])]
def cardinalityElevenReplayTenWires4_7 : List (ℕ×MaskRewire 11) := [
  (233,[0, 8, 6, 4, 7, 3, 1, 2, 5, 9, 10]),
  (234,[8, 1, 6, 4, 7, 3, 0, 2, 5, 9, 10]),
  (236,[7, 5, 0, 1, 8, 2, 3, 4, 6, 9, 10]),
  (241,[0, 8, 6, 7, 4, 3, 1, 2, 5, 9, 10]),
  (242,[8, 1, 6, 7, 4, 3, 0, 2, 5, 9, 10]),
  (244,[7, 5, 0, 8, 1, 2, 3, 4, 6, 9, 10]),
  (248,[8, 5, 6, 4, 1, 0, 3, 2, 7, 9, 10])]
def cardinalityElevenReplayTenWires4_8 : List (ℕ×MaskRewire 11) := [
  (271,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10]),
  (279,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10]),
  (283,[0, 1, 8, 3, 4, 5, 6, 7, 2, 9, 10]),
  (285,[0, 8, 2, 3, 4, 5, 6, 7, 1, 9, 10]),
  (286,[8, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10]),
  (295,[0, 1, 2, 5, 8, 3, 6, 7, 4, 9, 10]),
  (299,[0, 1, 5, 3, 8, 2, 6, 7, 4, 9, 10])]
def cardinalityElevenReplayTenWires4_9 : List (ℕ×MaskRewire 11) := [
  (301,[0, 5, 2, 3, 8, 1, 6, 7, 4, 9, 10]),
  (302,[5, 1, 2, 3, 8, 0, 6, 7, 4, 9, 10]),
  (307,[0, 1, 6, 7, 4, 3, 8, 5, 2, 9, 10]),
  (309,[0, 6, 1, 7, 4, 3, 8, 5, 2, 9, 10]),
  (310,[6, 1, 0, 7, 4, 3, 8, 5, 2, 9, 10]),
  (313,[0, 7, 6, 1, 4, 3, 8, 5, 2, 9, 10]),
  (314,[7, 1, 6, 0, 4, 3, 8, 5, 2, 9, 10])]
def cardinalityElevenReplayTenWires4_10 : List (ℕ×MaskRewire 11) := [
  (316,[7, 5, 3, 4, 1, 2, 6, 8, 0, 9, 10]),
  (327,[0, 1, 2, 6, 8, 5, 3, 7, 4, 9, 10]),
  (331,[0, 1, 6, 3, 8, 5, 2, 7, 4, 9, 10]),
  (333,[0, 6, 2, 3, 8, 5, 1, 7, 4, 9, 10]),
  (334,[6, 1, 2, 3, 8, 5, 0, 7, 4, 9, 10]),
  (339,[0, 1, 6, 7, 3, 8, 4, 5, 2, 9, 10]),
  (341,[4, 5, 2, 8, 1, 6, 3, 7, 0, 9, 10])]
def cardinalityElevenReplayTenWires4_11 : List (ℕ×MaskRewire 11) := [
  (342,[7, 4, 2, 8, 1, 6, 3, 5, 0, 9, 10]),
  (345,[0, 5, 6, 4, 2, 8, 3, 7, 1, 9, 10]),
  (346,[7, 2, 6, 4, 1, 5, 3, 8, 0, 9, 10]),
  (348,[7, 5, 2, 4, 1, 6, 3, 8, 0, 9, 10]),
  (355,[0, 1, 6, 7, 8, 3, 4, 5, 2, 9, 10]),
  (357,[0, 6, 2, 7, 8, 3, 4, 5, 1, 9, 10]),
  (358,[6, 1, 2, 7, 8, 3, 4, 5, 0, 9, 10])]
def cardinalityElevenReplayTenWires4_12 : List (ℕ×MaskRewire 11) := [
  (361,[0, 7, 6, 1, 8, 3, 4, 5, 2, 9, 10]),
  (362,[7, 1, 6, 0, 8, 3, 4, 5, 2, 9, 10]),
  (364,[7, 5, 1, 4, 6, 2, 3, 8, 0, 9, 10]),
  (369,[0, 8, 6, 7, 1, 3, 4, 5, 2, 9, 10]),
  (370,[8, 1, 6, 7, 0, 3, 4, 5, 2, 9, 10]),
  (372,[7, 5, 4, 6, 1, 2, 3, 8, 0, 9, 10]),
  (376,[7, 5, 6, 4, 1, 2, 3, 8, 0, 9, 10])]
def cardinalityElevenReplayTenWires4_13 : List (ℕ×MaskRewire 11) := [
  (391,[0, 1, 2, 7, 8, 5, 6, 3, 4, 9, 10]),
  (395,[0, 1, 7, 3, 8, 5, 6, 2, 4, 9, 10]),
  (397,[0, 7, 2, 3, 8, 5, 6, 1, 4, 9, 10]),
  (398,[7, 1, 2, 3, 8, 5, 6, 0, 4, 9, 10]),
  (403,[0, 1, 8, 7, 2, 5, 6, 3, 4, 9, 10]),
  (405,[0, 8, 2, 7, 1, 5, 6, 3, 4, 9, 10]),
  (406,[8, 1, 2, 7, 0, 5, 6, 3, 4, 9, 10])]
def cardinalityElevenReplayTenWires4_14 : List (ℕ×MaskRewire 11) := [
  (409,[0, 5, 6, 4, 3, 7, 8, 2, 1, 9, 10]),
  (410,[7, 0, 5, 3, 1, 6, 8, 4, 2, 9, 10]),
  (412,[7, 5, 0, 3, 1, 6, 8, 4, 2, 9, 10]),
  (419,[0, 1, 5, 7, 8, 2, 6, 3, 4, 9, 10]),
  (421,[0, 5, 2, 7, 8, 1, 6, 3, 4, 9, 10]),
  (422,[5, 1, 2, 7, 8, 0, 6, 3, 4, 9, 10]),
  (425,[0, 5, 6, 4, 7, 3, 8, 2, 1, 9, 10])]
def cardinalityElevenReplayTenWires4_15 : List (ℕ×MaskRewire 11) := [
  (426,[5, 1, 6, 4, 7, 3, 8, 2, 0, 9, 10]),
  (428,[6, 5, 0, 4, 7, 3, 8, 2, 1, 9, 10]),
  (433,[0, 5, 6, 7, 4, 3, 8, 1, 2, 9, 10]),
  (434,[5, 1, 6, 7, 4, 3, 8, 0, 2, 9, 10]),
  (436,[7, 5, 3, 8, 1, 2, 6, 4, 0, 9, 10]),
  (440,[7, 5, 6, 4, 0, 3, 8, 2, 1, 9, 10]),
  (451,[0, 1, 6, 7, 8, 5, 2, 3, 4, 9, 10])]
def cardinalityElevenReplayTenWires4_16 : List (ℕ×MaskRewire 11) := [
  (453,[0, 6, 2, 7, 8, 5, 1, 3, 4, 9, 10]),
  (454,[6, 1, 2, 7, 8, 5, 0, 3, 4, 9, 10]),
  (457,[0, 5, 6, 4, 7, 8, 3, 2, 1, 9, 10]),
  (458,[5, 0, 6, 4, 7, 8, 3, 2, 1, 9, 10]),
  (460,[6, 5, 0, 4, 7, 8, 3, 2, 1, 9, 10]),
  (465,[0, 5, 6, 7, 4, 8, 3, 2, 1, 9, 10]),
  (466,[7, 2, 6, 8, 1, 5, 3, 4, 0, 9, 10])]
def cardinalityElevenReplayTenWires4_17 : List (ℕ×MaskRewire 11) := [
  (468,[7, 5, 2, 8, 1, 6, 3, 4, 0, 9, 10]),
  (472,[7, 5, 6, 4, 0, 8, 3, 2, 1, 9, 10]),
  (481,[0, 5, 6, 7, 8, 3, 4, 1, 2, 9, 10]),
  (482,[5, 1, 6, 7, 8, 3, 4, 0, 2, 9, 10]),
  (484,[7, 5, 1, 8, 6, 2, 3, 4, 0, 9, 10]),
  (488,[8, 5, 6, 4, 7, 3, 0, 2, 1, 9, 10]),
  (496,[7, 5, 6, 8, 1, 2, 3, 4, 0, 9, 10])]
def cardinalityElevenReplayTenWires4 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires4_0 ++ cardinalityElevenReplayTenWires4_1 ++ cardinalityElevenReplayTenWires4_2 ++ cardinalityElevenReplayTenWires4_3 ++ cardinalityElevenReplayTenWires4_4 ++ cardinalityElevenReplayTenWires4_5 ++ cardinalityElevenReplayTenWires4_6 ++ cardinalityElevenReplayTenWires4_7 ++ cardinalityElevenReplayTenWires4_8 ++ cardinalityElevenReplayTenWires4_9 ++ cardinalityElevenReplayTenWires4_10 ++ cardinalityElevenReplayTenWires4_11 ++ cardinalityElevenReplayTenWires4_12 ++ cardinalityElevenReplayTenWires4_13 ++ cardinalityElevenReplayTenWires4_14 ++ cardinalityElevenReplayTenWires4_15 ++ cardinalityElevenReplayTenWires4_16 ++ cardinalityElevenReplayTenWires4_17
def cardinalityElevenReplayTenFix5 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires4.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix4
def cardinalityElevenReplayTenFix6 : List (ℕ×Bool) := (31,true) :: cardinalityElevenReplayTenFix4
def cardinalityElevenReplayTenFix7 : List (ℕ×Bool) := (15,true) :: cardinalityElevenReplayTenFix3
def cardinalityElevenReplayTenWires7_0 : List (ℕ×MaskRewire 11) := [
  (51,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (53,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (54,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (57,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (58,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (60,[2, 3, 1, 0, 5, 4, 7, 8, 6, 9, 10]),
  (83,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10])]
def cardinalityElevenReplayTenWires7_1 : List (ℕ×MaskRewire 11) := [
  (85,[0, 3, 1, 2, 5, 7, 4, 8, 6, 9, 10]),
  (86,[3, 0, 1, 2, 5, 7, 4, 8, 6, 9, 10]),
  (89,[0, 3, 2, 1, 4, 8, 5, 7, 6, 9, 10]),
  (90,[2, 1, 3, 0, 5, 7, 4, 8, 6, 9, 10]),
  (92,[2, 3, 1, 0, 5, 7, 4, 8, 6, 9, 10]),
  (99,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (101,[0, 3, 1, 2, 7, 5, 4, 6, 8, 9, 10])]
def cardinalityElevenReplayTenWires7_2 : List (ℕ×MaskRewire 11) := [
  (102,[2, 0, 1, 3, 7, 5, 4, 8, 6, 9, 10]),
  (105,[0, 3, 2, 1, 7, 4, 5, 8, 6, 9, 10]),
  (106,[2, 1, 3, 0, 7, 5, 4, 8, 6, 9, 10]),
  (108,[2, 3, 1, 0, 7, 5, 4, 8, 6, 9, 10]),
  (147,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (149,[0, 3, 1, 2, 5, 7, 8, 4, 6, 9, 10]),
  (150,[3, 0, 1, 2, 5, 7, 8, 4, 6, 9, 10])]
def cardinalityElevenReplayTenWires7_3 : List (ℕ×MaskRewire 11) := [
  (153,[0, 3, 2, 1, 5, 8, 7, 4, 6, 9, 10]),
  (154,[2, 1, 3, 0, 5, 7, 8, 4, 6, 9, 10]),
  (156,[2, 3, 1, 0, 5, 7, 8, 4, 6, 9, 10]),
  (163,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (165,[0, 3, 1, 2, 7, 5, 8, 4, 6, 9, 10]),
  (166,[3, 0, 1, 2, 7, 5, 8, 4, 6, 9, 10]),
  (169,[0, 3, 2, 1, 7, 5, 8, 4, 6, 9, 10])]
def cardinalityElevenReplayTenWires7_4 : List (ℕ×MaskRewire 11) := [
  (170,[2, 1, 3, 0, 7, 5, 8, 4, 6, 9, 10]),
  (172,[2, 3, 1, 0, 7, 5, 8, 4, 6, 9, 10]),
  (195,[0, 1, 2, 3, 7, 8, 5, 4, 6, 9, 10]),
  (197,[0, 2, 1, 3, 7, 8, 5, 4, 6, 9, 10]),
  (198,[2, 1, 0, 3, 7, 8, 5, 4, 6, 9, 10]),
  (201,[0, 3, 2, 1, 7, 8, 5, 4, 6, 9, 10]),
  (202,[3, 1, 2, 0, 7, 8, 5, 4, 6, 9, 10])]
def cardinalityElevenReplayTenWires7_5 : List (ℕ×MaskRewire 11) := [
  (204,[2, 3, 0, 1, 7, 8, 5, 4, 6, 9, 10]),
  (275,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10]),
  (277,[0, 2, 1, 3, 4, 8, 6, 7, 5, 9, 10]),
  (278,[2, 1, 0, 3, 4, 8, 6, 7, 5, 9, 10]),
  (281,[0, 3, 2, 1, 4, 8, 6, 7, 5, 9, 10]),
  (282,[3, 1, 2, 0, 4, 8, 6, 7, 5, 9, 10]),
  (284,[2, 3, 1, 0, 5, 7, 6, 8, 4, 9, 10])]
def cardinalityElevenReplayTenWires7_6 : List (ℕ×MaskRewire 11) := [
  (291,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10]),
  (293,[0, 3, 1, 2, 7, 5, 8, 6, 4, 9, 10]),
  (294,[3, 0, 1, 2, 7, 5, 8, 6, 4, 9, 10]),
  (297,[0, 3, 2, 1, 7, 5, 8, 6, 4, 9, 10]),
  (298,[3, 0, 2, 1, 7, 5, 8, 6, 4, 9, 10]),
  (300,[2, 3, 0, 1, 7, 5, 8, 6, 4, 9, 10]),
  (323,[0, 1, 2, 3, 6, 8, 4, 7, 5, 9, 10])]
def cardinalityElevenReplayTenWires7_7 : List (ℕ×MaskRewire 11) := [
  (325,[0, 3, 1, 2, 7, 8, 5, 6, 4, 9, 10]),
  (326,[2, 0, 1, 3, 7, 6, 4, 8, 5, 9, 10]),
  (329,[0, 3, 2, 1, 7, 8, 5, 6, 4, 9, 10]),
  (330,[3, 0, 2, 1, 7, 8, 5, 6, 4, 9, 10]),
  (332,[2, 3, 0, 1, 7, 8, 5, 6, 4, 9, 10]),
  (387,[0, 1, 2, 3, 7, 8, 6, 4, 5, 9, 10]),
  (389,[0, 2, 1, 3, 7, 8, 6, 4, 5, 9, 10])]
def cardinalityElevenReplayTenWires7_8 : List (ℕ×MaskRewire 11) := [
  (390,[2, 1, 0, 3, 7, 8, 6, 4, 5, 9, 10]),
  (393,[0, 3, 2, 1, 7, 8, 6, 4, 5, 9, 10]),
  (394,[3, 1, 2, 0, 7, 8, 6, 4, 5, 9, 10]),
  (396,[2, 3, 1, 0, 8, 7, 6, 5, 4, 9, 10])]
def cardinalityElevenReplayTenWires7 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires7_0 ++ cardinalityElevenReplayTenWires7_1 ++ cardinalityElevenReplayTenWires7_2 ++ cardinalityElevenReplayTenWires7_3 ++ cardinalityElevenReplayTenWires7_4 ++ cardinalityElevenReplayTenWires7_5 ++ cardinalityElevenReplayTenWires7_6 ++ cardinalityElevenReplayTenWires7_7 ++ cardinalityElevenReplayTenWires7_8
def cardinalityElevenReplayTenFix8 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires7.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix7
def cardinalityElevenReplayTenFix9 : List (ℕ×Bool) := (51,true) :: cardinalityElevenReplayTenFix7
def cardinalityElevenReplayTenFix10 : List (ℕ×Bool) := (1537,true) :: cardinalityElevenReplayTenFix2
def cardinalityElevenReplayTenFix11 : List (ℕ×Bool) := (1027,true) :: cardinalityElevenReplayTenFix1
def cardinalityElevenReplayTenFix12 : List (ℕ×Bool) := (7,true) :: cardinalityElevenReplayTenFix0
def cardinalityElevenReplayTenWires12_0 : List (ℕ×MaskRewire 11) := [
  (25,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (26,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (28,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (41,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (42,[2, 0, 1, 3, 7, 4, 6, 8, 5, 9, 10]),
  (44,[2, 1, 0, 4, 8, 3, 7, 5, 6, 9, 10]),
  (49,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayTenWires12_1 : List (ℕ×MaskRewire 11) := [
  (50,[2, 0, 1, 7, 3, 4, 8, 6, 5, 9, 10]),
  (52,[2, 1, 0, 7, 4, 3, 8, 5, 6, 9, 10]),
  (73,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (74,[2, 0, 1, 3, 7, 8, 4, 6, 5, 9, 10]),
  (76,[2, 1, 0, 3, 8, 7, 4, 5, 6, 9, 10]),
  (81,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (82,[2, 0, 1, 7, 3, 8, 4, 6, 5, 9, 10])]
def cardinalityElevenReplayTenWires12_2 : List (ℕ×MaskRewire 11) := [
  (84,[2, 1, 0, 7, 3, 8, 4, 5, 6, 9, 10]),
  (97,[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10]),
  (98,[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 10]),
  (100,[2, 1, 0, 7, 8, 3, 4, 5, 6, 9, 10]),
  (137,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (138,[2, 0, 1, 3, 7, 8, 6, 4, 5, 9, 10]),
  (140,[2, 1, 0, 3, 7, 8, 6, 4, 5, 9, 10])]
def cardinalityElevenReplayTenWires12_3 : List (ℕ×MaskRewire 11) := [
  (145,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (146,[2, 0, 1, 7, 3, 8, 6, 4, 5, 9, 10]),
  (148,[2, 1, 0, 7, 3, 8, 6, 4, 5, 9, 10]),
  (161,[0, 1, 2, 7, 8, 4, 6, 3, 5, 9, 10]),
  (162,[2, 0, 1, 8, 7, 3, 6, 4, 5, 9, 10]),
  (164,[2, 1, 0, 7, 8, 3, 5, 4, 6, 9, 10]),
  (193,[0, 1, 2, 7, 8, 5, 4, 3, 6, 9, 10])]
def cardinalityElevenReplayTenWires12_4 : List (ℕ×MaskRewire 11) := [
  (194,[1, 0, 2, 7, 8, 5, 4, 3, 6, 9, 10]),
  (196,[2, 1, 0, 7, 8, 5, 4, 3, 6, 9, 10]),
  (265,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10]),
  (266,[1, 0, 2, 3, 8, 5, 6, 7, 4, 9, 10]),
  (268,[2, 1, 0, 3, 8, 5, 6, 7, 4, 9, 10]),
  (273,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10]),
  (274,[2, 0, 1, 7, 3, 8, 6, 5, 4, 9, 10])]
def cardinalityElevenReplayTenWires12_5 : List (ℕ×MaskRewire 11) := [
  (276,[2, 1, 0, 7, 3, 8, 6, 5, 4, 9, 10]),
  (289,[0, 1, 2, 5, 8, 3, 6, 7, 4, 9, 10]),
  (290,[2, 0, 1, 7, 8, 3, 6, 5, 4, 9, 10]),
  (292,[2, 1, 0, 7, 8, 3, 6, 5, 4, 9, 10]),
  (321,[0, 1, 2, 6, 8, 5, 3, 7, 4, 9, 10]),
  (322,[2, 0, 1, 5, 7, 8, 4, 6, 3, 9, 10]),
  (324,[2, 1, 0, 7, 8, 6, 4, 5, 3, 9, 10])]
def cardinalityElevenReplayTenWires12_6 : List (ℕ×MaskRewire 11) := [
  (385,[0, 1, 2, 7, 8, 5, 6, 3, 4, 9, 10]),
  (386,[1, 0, 2, 7, 8, 5, 6, 3, 4, 9, 10]),
  (388,[2, 1, 0, 7, 8, 5, 6, 3, 4, 9, 10])]
def cardinalityElevenReplayTenWires12 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires12_0 ++ cardinalityElevenReplayTenWires12_1 ++ cardinalityElevenReplayTenWires12_2 ++ cardinalityElevenReplayTenWires12_3 ++ cardinalityElevenReplayTenWires12_4 ++ cardinalityElevenReplayTenWires12_5 ++ cardinalityElevenReplayTenWires12_6
def cardinalityElevenReplayTenFix13 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires12.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix12
def cardinalityElevenReplayTenWires13_0 : List (ℕ×MaskRewire 11) := [
  (56,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (88,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (104,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (112,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (152,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (168,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (176,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10])]
def cardinalityElevenReplayTenWires13_1 : List (ℕ×MaskRewire 11) := [
  (200,[0, 1, 2, 3, 7, 8, 5, 4, 6, 9, 10]),
  (208,[0, 1, 2, 7, 3, 8, 5, 4, 6, 9, 10]),
  (224,[0, 1, 2, 8, 7, 3, 5, 4, 6, 9, 10]),
  (280,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10]),
  (296,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10]),
  (304,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10]),
  (328,[0, 1, 2, 3, 6, 8, 4, 7, 5, 9, 10])]
def cardinalityElevenReplayTenWires13_2 : List (ℕ×MaskRewire 11) := [
  (336,[0, 1, 2, 6, 4, 8, 3, 7, 5, 9, 10]),
  (352,[0, 1, 2, 8, 7, 3, 5, 6, 4, 9, 10]),
  (392,[0, 1, 2, 3, 7, 8, 6, 4, 5, 9, 10]),
  (400,[0, 1, 2, 7, 4, 8, 6, 3, 5, 9, 10]),
  (416,[0, 1, 2, 8, 7, 3, 6, 4, 5, 9, 10]),
  (448,[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10])]
def cardinalityElevenReplayTenWires13 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires13_0 ++ cardinalityElevenReplayTenWires13_1 ++ cardinalityElevenReplayTenWires13_2
def cardinalityElevenReplayTenFix14 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires13.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix13
def cardinalityElevenReplayTenWires14_0 : List (ℕ×MaskRewire 11) := [
  (1033,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1034,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1036,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1041,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (1042,[2, 0, 1, 8, 3, 5, 6, 4, 7, 9, 10]),
  (1044,[2, 1, 0, 8, 3, 5, 6, 7, 4, 9, 10]),
  (1057,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayTenWires14_1 : List (ℕ×MaskRewire 11) := [
  (1058,[2, 0, 1, 8, 4, 3, 6, 5, 7, 9, 10]),
  (1060,[2, 1, 0, 8, 4, 3, 6, 7, 5, 9, 10]),
  (1089,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (1090,[2, 0, 1, 8, 4, 5, 3, 6, 7, 9, 10]),
  (1092,[2, 1, 0, 8, 4, 5, 3, 7, 6, 9, 10]),
  (1153,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (1154,[2, 0, 1, 8, 4, 5, 6, 3, 7, 9, 10])]
def cardinalityElevenReplayTenWires14_2 : List (ℕ×MaskRewire 11) := [
  (1156,[2, 1, 0, 8, 4, 5, 6, 3, 7, 9, 10]),
  (1281,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10]),
  (1282,[1, 0, 2, 8, 4, 5, 6, 7, 3, 9, 10]),
  (1284,[2, 1, 0, 8, 4, 5, 6, 7, 3, 9, 10])]
def cardinalityElevenReplayTenWires14 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires14_0 ++ cardinalityElevenReplayTenWires14_1 ++ cardinalityElevenReplayTenWires14_2
def cardinalityElevenReplayTenFix15 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires14.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix14
def cardinalityElevenReplayTenWires15_0 : List (ℕ×MaskRewire 11) := [
  (11,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (13,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (19,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (21,[0, 2, 1, 8, 3, 5, 6, 7, 4, 9, 10]),
  (22,[2, 0, 1, 8, 3, 5, 6, 4, 7, 9, 10]),
  (35,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayTenWires15_1 : List (ℕ×MaskRewire 11) := [
  (37,[0, 2, 1, 8, 4, 3, 6, 7, 5, 9, 10]),
  (38,[2, 0, 1, 8, 4, 3, 6, 5, 7, 9, 10]),
  (67,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (69,[0, 2, 1, 8, 4, 5, 3, 7, 6, 9, 10]),
  (70,[2, 0, 1, 8, 4, 5, 3, 6, 7, 9, 10]),
  (131,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (133,[0, 2, 1, 8, 4, 5, 6, 3, 7, 9, 10])]
def cardinalityElevenReplayTenWires15_2 : List (ℕ×MaskRewire 11) := [
  (134,[2, 0, 1, 8, 4, 5, 6, 3, 7, 9, 10]),
  (259,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10]),
  (261,[0, 2, 1, 8, 4, 5, 6, 7, 3, 9, 10]),
  (262,[2, 1, 0, 8, 4, 5, 6, 7, 3, 9, 10])]
def cardinalityElevenReplayTenWires15 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires15_0 ++ cardinalityElevenReplayTenWires15_1 ++ cardinalityElevenReplayTenWires15_2
def cardinalityElevenReplayTenFix16 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires15.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix15
def cardinalityElevenReplayTenWires16_0 : List (ℕ×MaskRewire 11) := [
  (1048,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1064,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (1072,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (1096,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (1104,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (1120,[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10]),
  (1160,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10])]
def cardinalityElevenReplayTenWires16_1 : List (ℕ×MaskRewire 11) := [
  (1168,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (1184,[0, 1, 2, 7, 8, 4, 6, 3, 5, 9, 10]),
  (1216,[0, 1, 2, 7, 8, 5, 4, 3, 6, 9, 10]),
  (1288,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10]),
  (1296,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10]),
  (1312,[0, 1, 2, 5, 8, 3, 6, 7, 4, 9, 10]),
  (1344,[0, 1, 2, 6, 8, 5, 3, 7, 4, 9, 10])]
def cardinalityElevenReplayTenWires16_2 : List (ℕ×MaskRewire 11) := [
  (1408,[0, 1, 2, 7, 8, 5, 6, 3, 4, 9, 10])]
def cardinalityElevenReplayTenWires16 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires16_0 ++ cardinalityElevenReplayTenWires16_1 ++ cardinalityElevenReplayTenWires16_2
def cardinalityElevenReplayTenFix17 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires16.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix16
def cardinalityElevenReplayTenWires17_0 : List (ℕ×MaskRewire 11) := [
  (1544,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1552,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (1568,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (1600,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (1664,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (1792,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10])]
def cardinalityElevenReplayTenWires17 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires17_0
def cardinalityElevenReplayTenFix18 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires17.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix17
def cardinalityElevenReplayTenWires18_0 : List (ℕ×MaskRewire 11) := [
  (1537,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1538,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1540,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayTenWires18 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires18_0
def cardinalityElevenReplayTenFix19 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires18.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix18
def cardinalityElevenReplayTenWires19_0 : List (ℕ×MaskRewire 11) := [
  (1027,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1029,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1030,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayTenWires19 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires19_0
def cardinalityElevenReplayTenFix20 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires19.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix19
def cardinalityElevenReplayTenWires20_0 : List (ℕ×MaskRewire 11) := [
  (57,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (58,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (60,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (89,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (90,[2, 0, 1, 5, 4, 6, 3, 8, 7, 9, 10]),
  (92,[2, 1, 0, 5, 4, 6, 3, 8, 7, 9, 10]),
  (105,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10])]
def cardinalityElevenReplayTenWires20_1 : List (ℕ×MaskRewire 11) := [
  (106,[2, 0, 1, 5, 6, 4, 3, 8, 7, 9, 10]),
  (108,[2, 1, 0, 4, 7, 3, 5, 6, 8, 9, 10]),
  (113,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (114,[2, 0, 1, 6, 4, 5, 3, 8, 7, 9, 10]),
  (116,[2, 1, 0, 8, 4, 3, 5, 6, 7, 9, 10]),
  (153,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (154,[2, 0, 1, 5, 4, 6, 8, 3, 7, 9, 10])]
def cardinalityElevenReplayTenWires20_2 : List (ℕ×MaskRewire 11) := [
  (156,[2, 1, 0, 3, 4, 8, 6, 5, 7, 9, 10]),
  (169,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (170,[2, 0, 1, 5, 6, 4, 8, 3, 7, 9, 10]),
  (172,[2, 1, 0, 4, 7, 3, 6, 5, 8, 9, 10]),
  (177,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (178,[2, 0, 1, 8, 4, 3, 6, 5, 7, 9, 10]),
  (180,[2, 1, 0, 8, 4, 3, 6, 5, 7, 9, 10])]
def cardinalityElevenReplayTenWires20_3 : List (ℕ×MaskRewire 11) := [
  (201,[0, 1, 2, 3, 7, 8, 5, 4, 6, 9, 10]),
  (202,[1, 0, 2, 3, 7, 8, 5, 4, 6, 9, 10]),
  (204,[2, 1, 0, 3, 7, 8, 5, 4, 6, 9, 10]),
  (209,[0, 1, 2, 7, 3, 8, 5, 4, 6, 9, 10]),
  (210,[2, 0, 1, 8, 4, 6, 3, 5, 7, 9, 10]),
  (212,[2, 1, 0, 8, 4, 6, 3, 5, 7, 9, 10]),
  (225,[0, 1, 2, 8, 7, 3, 5, 4, 6, 9, 10])]
def cardinalityElevenReplayTenWires20_4 : List (ℕ×MaskRewire 11) := [
  (226,[1, 0, 2, 8, 7, 3, 5, 4, 6, 9, 10]),
  (228,[2, 1, 0, 8, 7, 3, 5, 4, 6, 9, 10]),
  (281,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10]),
  (282,[1, 0, 2, 3, 4, 8, 6, 7, 5, 9, 10]),
  (284,[2, 1, 0, 3, 4, 8, 6, 7, 5, 9, 10]),
  (297,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10]),
  (298,[2, 0, 1, 5, 6, 4, 8, 7, 3, 9, 10])]
def cardinalityElevenReplayTenWires20_5 : List (ℕ×MaskRewire 11) := [
  (300,[2, 1, 0, 5, 7, 3, 8, 6, 4, 9, 10]),
  (305,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10]),
  (306,[2, 0, 1, 6, 5, 4, 8, 7, 3, 9, 10]),
  (308,[2, 1, 0, 8, 5, 3, 7, 6, 4, 9, 10]),
  (329,[0, 1, 2, 3, 6, 8, 4, 7, 5, 9, 10]),
  (330,[2, 0, 1, 5, 7, 6, 3, 8, 4, 9, 10]),
  (332,[2, 1, 0, 3, 7, 8, 5, 6, 4, 9, 10])]
def cardinalityElevenReplayTenWires20_6 : List (ℕ×MaskRewire 11) := [
  (337,[0, 1, 2, 6, 4, 8, 3, 7, 5, 9, 10]),
  (338,[2, 0, 1, 7, 4, 6, 3, 8, 5, 9, 10]),
  (340,[2, 1, 0, 8, 3, 7, 5, 6, 4, 9, 10]),
  (353,[0, 1, 2, 8, 7, 3, 5, 6, 4, 9, 10]),
  (354,[1, 0, 2, 8, 7, 3, 5, 6, 4, 9, 10]),
  (356,[2, 1, 0, 8, 7, 3, 5, 6, 4, 9, 10]),
  (393,[0, 1, 2, 3, 7, 8, 6, 4, 5, 9, 10])]
def cardinalityElevenReplayTenWires20_7 : List (ℕ×MaskRewire 11) := [
  (394,[1, 0, 2, 3, 7, 8, 6, 4, 5, 9, 10]),
  (396,[2, 1, 0, 3, 7, 8, 6, 4, 5, 9, 10]),
  (401,[0, 1, 2, 7, 4, 8, 6, 3, 5, 9, 10]),
  (402,[2, 0, 1, 7, 4, 6, 8, 3, 5, 9, 10]),
  (404,[2, 1, 0, 8, 3, 7, 6, 5, 4, 9, 10]),
  (417,[0, 1, 2, 8, 7, 3, 6, 4, 5, 9, 10]),
  (418,[2, 0, 1, 8, 7, 3, 6, 5, 4, 9, 10])]
def cardinalityElevenReplayTenWires20_8 : List (ℕ×MaskRewire 11) := [
  (420,[2, 1, 0, 8, 7, 3, 6, 5, 4, 9, 10]),
  (449,[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10]),
  (450,[2, 0, 1, 7, 8, 6, 4, 3, 5, 9, 10]),
  (452,[2, 1, 0, 8, 7, 6, 5, 3, 4, 9, 10])]
def cardinalityElevenReplayTenWires20 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires20_0 ++ cardinalityElevenReplayTenWires20_1 ++ cardinalityElevenReplayTenWires20_2 ++ cardinalityElevenReplayTenWires20_3 ++ cardinalityElevenReplayTenWires20_4 ++ cardinalityElevenReplayTenWires20_5 ++ cardinalityElevenReplayTenWires20_6 ++ cardinalityElevenReplayTenWires20_7 ++ cardinalityElevenReplayTenWires20_8
def cardinalityElevenReplayTenFix21 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires20.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix20
def cardinalityElevenReplayTenFix22 : List (ℕ×Bool) := (57,true) :: cardinalityElevenReplayTenFix20
def cardinalityElevenReplayTenFix23 : List (ℕ×Bool) := (1027,true) :: cardinalityElevenReplayTenFix19
def cardinalityElevenReplayTenFix24 : List (ℕ×Bool) := (1537,true) :: cardinalityElevenReplayTenFix18
def cardinalityElevenReplayTenFix25 : List (ℕ×Bool) := (1544,true) :: cardinalityElevenReplayTenFix17
def cardinalityElevenReplayTenFix26 : List (ℕ×Bool) := (1048,true) :: cardinalityElevenReplayTenFix16
def cardinalityElevenReplayTenFix27 : List (ℕ×Bool) := (11,true) :: cardinalityElevenReplayTenFix15
def cardinalityElevenReplayTenFix28 : List (ℕ×Bool) := (1033,true) :: cardinalityElevenReplayTenFix14
def cardinalityElevenReplayTenFix29 : List (ℕ×Bool) := (56,true) :: cardinalityElevenReplayTenFix13
def cardinalityElevenReplayTenWires29_0 : List (ℕ×MaskRewire 11) := [
  (200,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (208,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (224,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (328,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (336,[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10]),
  (352,[0, 1, 2, 5, 4, 3, 6, 8, 7, 9, 10]),
  (392,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplayTenWires29_1 : List (ℕ×MaskRewire 11) := [
  (400,[0, 1, 2, 5, 3, 4, 8, 6, 7, 9, 10]),
  (416,[0, 1, 2, 5, 4, 3, 8, 6, 7, 9, 10])]
def cardinalityElevenReplayTenWires29 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires29_0 ++ cardinalityElevenReplayTenWires29_1
def cardinalityElevenReplayTenFix30 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires29.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix29
def cardinalityElevenReplayTenWires30_0 : List (ℕ×MaskRewire 11) := [
  (1033,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1034,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1036,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1041,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (1042,[2, 0, 1, 5, 3, 4, 6, 7, 8, 9, 10]),
  (1044,[2, 1, 0, 5, 3, 4, 6, 7, 8, 9, 10]),
  (1057,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayTenWires30_1 : List (ℕ×MaskRewire 11) := [
  (1058,[1, 0, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (1060,[2, 1, 0, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayTenWires30 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayTenWires30_0 ++ cardinalityElevenReplayTenWires30_1
def cardinalityElevenReplayTenFix31 : List (ℕ×Bool) := (cardinalityElevenReplayTenWires30.map (fun p => (p.1,false))) ++ cardinalityElevenReplayTenFix30
def cardinalityElevenReplayTenFix32 : List (ℕ×Bool) := (1033,true) :: cardinalityElevenReplayTenFix30
def cardinalityElevenReplayTenFix33 : List (ℕ×Bool) := (200,true) :: cardinalityElevenReplayTenFix29
def cardinalityElevenReplayTenFix34 : List (ℕ×Bool) := (25,true) :: cardinalityElevenReplayTenFix12

end UnionClosedBoundary.FiniteMask
