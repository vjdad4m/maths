import CardinalityOrbitSortedCheck
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityElevenReplayNine0Shape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (2, 0)]
def cardinalityElevenReplayNine0Slots : ℕ := 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448278300006023525235818931516985693761426282609561747006164848926714088127836572555436756168427955778482318954503743266878000166707108218690902459897954603972611422962989579170235433222408734131856822344240047282437690464639310383510241391376014393848247121094660919117106598410887787917444822316075762041492546506696715171469531200835158974415877289750466655174668166659625460560292810936893991448757588148406061624554956119186852903618458389747139764973031440050305
theorem cardinalityElevenReplayNine0Slots_ok : binaryLPSlots 11 cardinalityElevenReplayNine0Shape cardinalityElevenReplayNine0Slots := by decide +kernel
def cardinalityElevenReplayNine0Fix0 : List (ℕ×Bool) := []
def cardinalityElevenReplayNine0Wires0_0 : List (ℕ×MaskRewire 11) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (14,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (21,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (22,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires0_1 : List (ℕ×MaskRewire 11) := [
  (25,[0, 7, 8, 1, 2, 3, 4, 5, 6, 9, 10]),
  (26,[7, 0, 8, 1, 2, 3, 4, 5, 6, 9, 10]),
  (28,[8, 7, 0, 1, 2, 3, 4, 5, 6, 9, 10]),
  (35,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10]),
  (37,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (38,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (41,[0, 7, 8, 2, 4, 1, 3, 5, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires0_2 : List (ℕ×MaskRewire 11) := [
  (42,[6, 0, 7, 2, 4, 1, 5, 3, 8, 9, 10]),
  (44,[6, 7, 0, 1, 4, 2, 3, 5, 8, 9, 10]),
  (49,[0, 7, 8, 3, 2, 1, 4, 5, 6, 9, 10]),
  (50,[7, 0, 8, 3, 2, 1, 4, 5, 6, 9, 10]),
  (52,[8, 7, 0, 3, 2, 1, 4, 5, 6, 9, 10]),
  (56,[3, 7, 8, 0, 2, 1, 4, 5, 6, 9, 10]),
  (67,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires0_3 : List (ℕ×MaskRewire 11) := [
  (69,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10]),
  (70,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10]),
  (73,[0, 7, 8, 1, 4, 5, 2, 3, 6, 9, 10]),
  (74,[6, 0, 8, 1, 4, 3, 2, 5, 7, 9, 10]),
  (76,[6, 7, 0, 1, 4, 3, 2, 5, 8, 9, 10]),
  (81,[0, 7, 8, 3, 1, 5, 2, 4, 6, 9, 10]),
  (82,[6, 0, 7, 3, 1, 4, 2, 5, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires0_4 : List (ℕ×MaskRewire 11) := [
  (84,[6, 7, 0, 4, 1, 3, 2, 5, 8, 9, 10]),
  (88,[4, 7, 8, 1, 2, 3, 0, 5, 6, 9, 10]),
  (97,[0, 7, 8, 3, 4, 1, 2, 5, 6, 9, 10]),
  (98,[7, 0, 8, 3, 4, 1, 2, 5, 6, 9, 10]),
  (100,[8, 7, 0, 3, 4, 1, 2, 5, 6, 9, 10]),
  (104,[3, 7, 8, 0, 4, 1, 2, 5, 6, 9, 10]),
  (112,[4, 7, 8, 3, 0, 1, 2, 5, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires0_5 : List (ℕ×MaskRewire 11) := [
  (131,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10]),
  (133,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10]),
  (134,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10]),
  (137,[0, 7, 8, 2, 4, 5, 6, 1, 3, 9, 10]),
  (138,[6, 0, 7, 1, 4, 3, 5, 2, 8, 9, 10]),
  (140,[6, 7, 0, 1, 4, 3, 5, 2, 8, 9, 10]),
  (145,[0, 7, 8, 3, 2, 5, 6, 1, 4, 9, 10])]
def cardinalityElevenReplayNine0Wires0_6 : List (ℕ×MaskRewire 11) := [
  (146,[6, 0, 7, 3, 1, 4, 5, 2, 8, 9, 10]),
  (148,[6, 7, 0, 4, 1, 3, 5, 2, 8, 9, 10]),
  (152,[5, 7, 8, 1, 2, 3, 4, 0, 6, 9, 10]),
  (161,[0, 7, 8, 3, 4, 2, 6, 1, 5, 9, 10]),
  (162,[6, 0, 7, 3, 4, 1, 5, 2, 8, 9, 10]),
  (164,[6, 7, 0, 3, 4, 1, 5, 2, 8, 9, 10]),
  (168,[6, 7, 3, 1, 4, 0, 5, 2, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires0_7 : List (ℕ×MaskRewire 11) := [
  (176,[5, 7, 8, 3, 2, 1, 4, 0, 6, 9, 10]),
  (193,[0, 7, 8, 3, 4, 5, 2, 1, 6, 9, 10]),
  (194,[7, 0, 8, 3, 4, 5, 2, 1, 6, 9, 10]),
  (196,[8, 7, 0, 3, 4, 5, 2, 1, 6, 9, 10]),
  (200,[3, 7, 8, 0, 4, 5, 2, 1, 6, 9, 10]),
  (208,[4, 7, 8, 3, 0, 5, 2, 1, 6, 9, 10]),
  (224,[5, 7, 8, 3, 4, 0, 2, 1, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires0_8 : List (ℕ×MaskRewire 11) := [
  (259,[0, 1, 8, 3, 4, 5, 6, 7, 2, 9, 10]),
  (261,[0, 8, 2, 3, 4, 5, 6, 7, 1, 9, 10]),
  (262,[8, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10]),
  (265,[0, 3, 8, 1, 4, 5, 6, 7, 2, 9, 10]),
  (266,[3, 1, 8, 0, 4, 5, 6, 7, 2, 9, 10]),
  (268,[6, 7, 2, 1, 8, 3, 4, 5, 0, 9, 10]),
  (273,[0, 4, 8, 3, 1, 5, 6, 7, 2, 9, 10])]
def cardinalityElevenReplayNine0Wires0_9 : List (ℕ×MaskRewire 11) := [
  (274,[4, 1, 8, 3, 0, 5, 6, 7, 2, 9, 10]),
  (276,[6, 7, 1, 8, 2, 3, 4, 5, 0, 9, 10]),
  (280,[6, 7, 8, 1, 2, 3, 4, 5, 0, 9, 10]),
  (289,[0, 5, 8, 3, 4, 1, 6, 7, 2, 9, 10]),
  (290,[5, 1, 8, 3, 4, 0, 6, 7, 2, 9, 10]),
  (292,[6, 7, 0, 3, 4, 1, 5, 8, 2, 9, 10]),
  (296,[6, 7, 8, 1, 3, 2, 4, 5, 0, 9, 10])]
def cardinalityElevenReplayNine0Wires0_10 : List (ℕ×MaskRewire 11) := [
  (304,[6, 7, 8, 3, 2, 1, 4, 5, 0, 9, 10]),
  (321,[0, 6, 8, 3, 4, 5, 1, 7, 2, 9, 10]),
  (322,[6, 1, 8, 3, 4, 5, 0, 7, 2, 9, 10]),
  (324,[6, 7, 1, 8, 4, 3, 2, 5, 0, 9, 10]),
  (328,[6, 7, 8, 1, 4, 3, 2, 5, 0, 9, 10]),
  (336,[6, 7, 8, 4, 2, 3, 1, 5, 0, 9, 10]),
  (352,[6, 7, 8, 3, 4, 1, 2, 5, 0, 9, 10])]
def cardinalityElevenReplayNine0Wires0_11 : List (ℕ×MaskRewire 11) := [
  (385,[0, 7, 8, 3, 4, 5, 6, 1, 2, 9, 10]),
  (386,[7, 1, 8, 3, 4, 5, 6, 0, 2, 9, 10]),
  (388,[8, 7, 0, 3, 4, 5, 6, 1, 2, 9, 10]),
  (392,[3, 7, 8, 0, 4, 5, 6, 1, 2, 9, 10]),
  (400,[4, 7, 8, 3, 0, 5, 6, 1, 2, 9, 10]),
  (416,[5, 7, 8, 3, 4, 0, 6, 1, 2, 9, 10]),
  (448,[6, 7, 8, 3, 4, 5, 0, 1, 2, 9, 10])]
def cardinalityElevenReplayNine0Wires0 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires0_0 ++ cardinalityElevenReplayNine0Wires0_1 ++ cardinalityElevenReplayNine0Wires0_2 ++ cardinalityElevenReplayNine0Wires0_3 ++ cardinalityElevenReplayNine0Wires0_4 ++ cardinalityElevenReplayNine0Wires0_5 ++ cardinalityElevenReplayNine0Wires0_6 ++ cardinalityElevenReplayNine0Wires0_7 ++ cardinalityElevenReplayNine0Wires0_8 ++ cardinalityElevenReplayNine0Wires0_9 ++ cardinalityElevenReplayNine0Wires0_10 ++ cardinalityElevenReplayNine0Wires0_11
def cardinalityElevenReplayNine0Fix1 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires0.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix0
def cardinalityElevenReplayNine0Wires1_0 : List (ℕ×MaskRewire 11) := [
  (1537,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1538,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1540,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1544,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (1552,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (1568,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (1600,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires1_1 : List (ℕ×MaskRewire 11) := [
  (1664,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10]),
  (1792,[8, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10])]
def cardinalityElevenReplayNine0Wires1 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires1_0 ++ cardinalityElevenReplayNine0Wires1_1
def cardinalityElevenReplayNine0Fix2 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires1.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix1
def cardinalityElevenReplayNine0Wires2_0 : List (ℕ×MaskRewire 11) := [
  (15,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (23,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (27,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (29,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (30,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (39,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (43,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires2_1 : List (ℕ×MaskRewire 11) := [
  (45,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (46,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (51,[0, 1, 7, 8, 3, 2, 4, 5, 6, 9, 10]),
  (53,[0, 7, 1, 8, 3, 2, 4, 5, 6, 9, 10]),
  (54,[7, 1, 0, 8, 3, 2, 4, 5, 6, 9, 10]),
  (57,[0, 8, 7, 1, 3, 2, 4, 5, 6, 9, 10]),
  (58,[8, 1, 7, 0, 3, 2, 4, 5, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires2_2 : List (ℕ×MaskRewire 11) := [
  (60,[8, 6, 1, 2, 0, 3, 7, 5, 4, 9, 10]),
  (71,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (75,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10]),
  (77,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10]),
  (78,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10]),
  (83,[0, 1, 7, 8, 2, 5, 3, 4, 6, 9, 10]),
  (85,[0, 6, 1, 8, 3, 4, 2, 5, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires2_3 : List (ℕ×MaskRewire 11) := [
  (86,[8, 3, 1, 7, 0, 6, 2, 5, 4, 9, 10]),
  (89,[0, 6, 7, 1, 3, 4, 2, 5, 8, 9, 10]),
  (90,[6, 0, 7, 1, 3, 4, 2, 5, 8, 9, 10]),
  (92,[7, 6, 0, 1, 3, 4, 2, 5, 8, 9, 10]),
  (99,[0, 1, 7, 8, 4, 2, 3, 5, 6, 9, 10]),
  (101,[0, 7, 1, 8, 4, 2, 3, 5, 6, 9, 10]),
  (102,[7, 1, 0, 8, 4, 2, 3, 5, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires2_4 : List (ℕ×MaskRewire 11) := [
  (105,[0, 8, 7, 1, 4, 2, 3, 5, 6, 9, 10]),
  (106,[8, 1, 7, 0, 4, 2, 3, 5, 6, 9, 10]),
  (108,[8, 6, 1, 0, 4, 3, 2, 5, 7, 9, 10]),
  (113,[0, 4, 7, 8, 1, 2, 3, 5, 6, 9, 10]),
  (114,[4, 1, 7, 8, 0, 2, 3, 5, 6, 9, 10]),
  (116,[8, 6, 1, 7, 0, 3, 2, 5, 4, 9, 10]),
  (120,[4, 6, 7, 1, 3, 0, 2, 5, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires2_5 : List (ℕ×MaskRewire 11) := [
  (135,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (139,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10]),
  (141,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10]),
  (142,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10]),
  (147,[0, 1, 7, 8, 3, 5, 6, 2, 4, 9, 10]),
  (149,[0, 6, 1, 7, 3, 4, 5, 2, 8, 9, 10]),
  (150,[8, 2, 1, 7, 0, 5, 6, 3, 4, 9, 10])]
def cardinalityElevenReplayNine0Wires2_6 : List (ℕ×MaskRewire 11) := [
  (153,[0, 6, 7, 1, 3, 4, 5, 2, 8, 9, 10]),
  (154,[6, 0, 7, 1, 3, 4, 5, 2, 8, 9, 10]),
  (156,[7, 6, 0, 1, 3, 4, 5, 2, 8, 9, 10]),
  (163,[0, 1, 7, 8, 4, 3, 6, 2, 5, 9, 10]),
  (165,[0, 6, 1, 7, 4, 3, 5, 2, 8, 9, 10]),
  (166,[6, 0, 1, 7, 4, 3, 5, 2, 8, 9, 10]),
  (169,[0, 6, 7, 1, 4, 3, 5, 2, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires2_7 : List (ℕ×MaskRewire 11) := [
  (170,[6, 0, 7, 1, 4, 3, 5, 2, 8, 9, 10]),
  (172,[7, 6, 0, 1, 4, 3, 5, 2, 8, 9, 10]),
  (177,[0, 5, 7, 8, 3, 2, 4, 1, 6, 9, 10]),
  (178,[5, 1, 7, 8, 3, 2, 4, 0, 6, 9, 10]),
  (180,[4, 6, 1, 7, 0, 3, 5, 2, 8, 9, 10]),
  (184,[4, 6, 7, 1, 3, 0, 5, 2, 8, 9, 10]),
  (195,[0, 1, 7, 8, 4, 5, 3, 2, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires2_8 : List (ℕ×MaskRewire 11) := [
  (197,[0, 7, 1, 8, 4, 5, 3, 2, 6, 9, 10]),
  (198,[7, 1, 0, 8, 4, 5, 3, 2, 6, 9, 10]),
  (201,[0, 8, 7, 1, 4, 5, 3, 2, 6, 9, 10]),
  (202,[8, 1, 7, 0, 4, 5, 3, 2, 6, 9, 10]),
  (204,[8, 6, 1, 0, 7, 5, 2, 3, 4, 9, 10]),
  (209,[0, 4, 7, 8, 1, 5, 3, 2, 6, 9, 10]),
  (210,[4, 1, 7, 8, 0, 5, 3, 2, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires2_9 : List (ℕ×MaskRewire 11) := [
  (212,[8, 6, 1, 7, 0, 5, 2, 3, 4, 9, 10]),
  (216,[5, 6, 7, 1, 3, 4, 2, 0, 8, 9, 10]),
  (225,[0, 5, 7, 8, 4, 1, 3, 2, 6, 9, 10]),
  (226,[5, 1, 7, 8, 4, 0, 3, 2, 6, 9, 10]),
  (228,[5, 6, 1, 7, 4, 3, 0, 2, 8, 9, 10]),
  (232,[5, 6, 7, 1, 4, 3, 0, 2, 8, 9, 10]),
  (240,[8, 6, 5, 7, 0, 3, 2, 1, 4, 9, 10])]
def cardinalityElevenReplayNine0Wires2_10 : List (ℕ×MaskRewire 11) := [
  (263,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10]),
  (267,[0, 1, 8, 3, 4, 5, 6, 7, 2, 9, 10]),
  (269,[0, 8, 2, 3, 4, 5, 6, 7, 1, 9, 10]),
  (270,[8, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10]),
  (275,[0, 1, 4, 8, 2, 5, 6, 7, 3, 9, 10]),
  (277,[0, 4, 2, 8, 1, 5, 6, 7, 3, 9, 10]),
  (278,[4, 1, 2, 8, 0, 5, 6, 7, 3, 9, 10])]
def cardinalityElevenReplayNine0Wires2_11 : List (ℕ×MaskRewire 11) := [
  (281,[0, 6, 7, 2, 3, 8, 4, 5, 1, 9, 10]),
  (282,[8, 3, 4, 0, 2, 5, 7, 6, 1, 9, 10]),
  (284,[8, 4, 3, 0, 2, 5, 7, 6, 1, 9, 10]),
  (291,[0, 1, 5, 8, 4, 2, 6, 7, 3, 9, 10]),
  (293,[0, 5, 2, 8, 4, 1, 6, 7, 3, 9, 10]),
  (294,[5, 1, 2, 8, 4, 0, 6, 7, 3, 9, 10]),
  (297,[0, 6, 7, 3, 8, 2, 4, 5, 1, 9, 10])]
def cardinalityElevenReplayNine0Wires2_12 : List (ℕ×MaskRewire 11) := [
  (298,[8, 3, 4, 0, 7, 2, 5, 6, 1, 9, 10]),
  (300,[8, 6, 1, 2, 4, 3, 5, 7, 0, 9, 10]),
  (305,[0, 6, 7, 8, 3, 2, 4, 5, 1, 9, 10]),
  (306,[6, 1, 7, 8, 3, 2, 4, 5, 0, 9, 10]),
  (308,[7, 6, 0, 8, 3, 2, 4, 5, 1, 9, 10]),
  (312,[8, 6, 7, 0, 3, 2, 4, 5, 1, 9, 10]),
  (323,[0, 1, 6, 8, 4, 5, 2, 7, 3, 9, 10])]
def cardinalityElevenReplayNine0Wires2_13 : List (ℕ×MaskRewire 11) := [
  (325,[0, 6, 2, 8, 4, 5, 1, 7, 3, 9, 10]),
  (326,[6, 1, 2, 8, 4, 5, 0, 7, 3, 9, 10]),
  (329,[0, 6, 7, 3, 8, 4, 2, 5, 1, 9, 10]),
  (330,[8, 3, 4, 0, 7, 5, 2, 6, 1, 9, 10]),
  (332,[8, 6, 1, 3, 4, 7, 2, 5, 0, 9, 10]),
  (337,[0, 6, 7, 8, 3, 4, 2, 5, 1, 9, 10]),
  (338,[6, 0, 7, 8, 3, 4, 2, 5, 1, 9, 10])]
def cardinalityElevenReplayNine0Wires2_14 : List (ℕ×MaskRewire 11) := [
  (340,[7, 6, 0, 8, 3, 4, 2, 5, 1, 9, 10]),
  (344,[8, 6, 7, 0, 3, 4, 2, 5, 1, 9, 10]),
  (353,[0, 6, 7, 8, 4, 2, 3, 5, 1, 9, 10]),
  (354,[6, 1, 7, 8, 4, 2, 3, 5, 0, 9, 10]),
  (356,[8, 6, 1, 7, 4, 3, 2, 5, 0, 9, 10]),
  (360,[8, 6, 7, 1, 4, 3, 2, 5, 0, 9, 10]),
  (368,[4, 6, 7, 8, 3, 2, 0, 5, 1, 9, 10])]
def cardinalityElevenReplayNine0Wires2_15 : List (ℕ×MaskRewire 11) := [
  (387,[0, 1, 7, 8, 4, 5, 6, 2, 3, 9, 10]),
  (389,[0, 7, 2, 8, 4, 5, 6, 1, 3, 9, 10]),
  (390,[7, 1, 2, 8, 4, 5, 6, 0, 3, 9, 10]),
  (393,[0, 8, 7, 1, 4, 5, 6, 2, 3, 9, 10]),
  (394,[8, 1, 7, 0, 4, 5, 6, 2, 3, 9, 10]),
  (396,[8, 6, 1, 3, 4, 7, 5, 2, 0, 9, 10]),
  (401,[0, 4, 7, 8, 1, 5, 6, 2, 3, 9, 10])]
def cardinalityElevenReplayNine0Wires2_16 : List (ℕ×MaskRewire 11) := [
  (402,[4, 1, 7, 8, 0, 5, 6, 2, 3, 9, 10]),
  (404,[8, 6, 1, 7, 3, 4, 5, 2, 0, 9, 10]),
  (408,[8, 6, 7, 1, 3, 4, 5, 2, 0, 9, 10]),
  (417,[0, 5, 7, 8, 4, 1, 6, 2, 3, 9, 10]),
  (418,[5, 1, 7, 8, 4, 0, 6, 2, 3, 9, 10]),
  (420,[8, 6, 1, 7, 4, 3, 5, 2, 0, 9, 10]),
  (424,[8, 6, 7, 1, 4, 3, 5, 2, 0, 9, 10])]
def cardinalityElevenReplayNine0Wires2_17 : List (ℕ×MaskRewire 11) := [
  (432,[5, 6, 7, 8, 3, 2, 4, 0, 1, 9, 10]),
  (449,[0, 6, 7, 8, 4, 5, 1, 2, 3, 9, 10]),
  (450,[6, 1, 7, 8, 4, 5, 0, 2, 3, 9, 10]),
  (452,[8, 6, 1, 7, 4, 5, 3, 2, 0, 9, 10]),
  (456,[8, 6, 4, 0, 7, 5, 2, 3, 1, 9, 10]),
  (464,[5, 6, 7, 8, 3, 4, 2, 0, 1, 9, 10]),
  (480,[8, 6, 5, 7, 4, 3, 1, 2, 0, 9, 10])]
def cardinalityElevenReplayNine0Wires2 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires2_0 ++ cardinalityElevenReplayNine0Wires2_1 ++ cardinalityElevenReplayNine0Wires2_2 ++ cardinalityElevenReplayNine0Wires2_3 ++ cardinalityElevenReplayNine0Wires2_4 ++ cardinalityElevenReplayNine0Wires2_5 ++ cardinalityElevenReplayNine0Wires2_6 ++ cardinalityElevenReplayNine0Wires2_7 ++ cardinalityElevenReplayNine0Wires2_8 ++ cardinalityElevenReplayNine0Wires2_9 ++ cardinalityElevenReplayNine0Wires2_10 ++ cardinalityElevenReplayNine0Wires2_11 ++ cardinalityElevenReplayNine0Wires2_12 ++ cardinalityElevenReplayNine0Wires2_13 ++ cardinalityElevenReplayNine0Wires2_14 ++ cardinalityElevenReplayNine0Wires2_15 ++ cardinalityElevenReplayNine0Wires2_16 ++ cardinalityElevenReplayNine0Wires2_17
def cardinalityElevenReplayNine0Fix3 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires2.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix2
def cardinalityElevenReplayNine0Wires3_0 : List (ℕ×MaskRewire 11) := [
  (31,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (47,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (55,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (59,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10]),
  (61,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (62,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (79,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires3_1 : List (ℕ×MaskRewire 11) := [
  (87,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (91,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10]),
  (93,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10]),
  (94,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10]),
  (103,[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10]),
  (107,[0, 1, 7, 2, 8, 3, 4, 5, 6, 9, 10]),
  (109,[0, 7, 2, 1, 8, 3, 4, 5, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires3_2 : List (ℕ×MaskRewire 11) := [
  (110,[7, 1, 2, 0, 8, 3, 4, 5, 6, 9, 10]),
  (115,[0, 1, 8, 7, 2, 3, 4, 5, 6, 9, 10]),
  (117,[0, 8, 2, 7, 1, 3, 4, 5, 6, 9, 10]),
  (118,[8, 1, 2, 7, 0, 3, 4, 5, 6, 9, 10]),
  (121,[0, 5, 6, 4, 1, 2, 3, 8, 7, 9, 10]),
  (122,[5, 0, 6, 4, 1, 2, 3, 8, 7, 9, 10]),
  (124,[6, 5, 0, 4, 1, 2, 3, 8, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires3_3 : List (ℕ×MaskRewire 11) := [
  (143,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (151,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (155,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10]),
  (157,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10]),
  (158,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10]),
  (167,[0, 1, 2, 7, 8, 4, 6, 3, 5, 9, 10]),
  (171,[0, 1, 6, 4, 7, 3, 8, 2, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires3_4 : List (ℕ×MaskRewire 11) := [
  (173,[0, 6, 1, 4, 7, 3, 8, 2, 5, 9, 10]),
  (174,[6, 1, 0, 4, 7, 3, 8, 2, 5, 9, 10]),
  (179,[0, 1, 6, 7, 4, 3, 8, 2, 5, 9, 10]),
  (181,[0, 6, 1, 7, 4, 3, 8, 2, 5, 9, 10]),
  (182,[6, 1, 0, 7, 4, 3, 8, 2, 5, 9, 10]),
  (185,[0, 7, 6, 1, 4, 3, 8, 2, 5, 9, 10]),
  (186,[7, 1, 6, 0, 4, 3, 8, 2, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires3_5 : List (ℕ×MaskRewire 11) := [
  (188,[7, 5, 0, 3, 1, 2, 8, 4, 6, 9, 10]),
  (199,[0, 1, 2, 7, 8, 5, 4, 3, 6, 9, 10]),
  (203,[0, 1, 7, 2, 8, 5, 4, 3, 6, 9, 10]),
  (205,[0, 7, 2, 1, 8, 5, 4, 3, 6, 9, 10]),
  (206,[7, 1, 2, 0, 8, 5, 4, 3, 6, 9, 10]),
  (211,[0, 1, 8, 7, 2, 5, 4, 3, 6, 9, 10]),
  (213,[0, 8, 2, 7, 1, 5, 4, 3, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires3_6 : List (ℕ×MaskRewire 11) := [
  (214,[8, 1, 2, 7, 0, 5, 4, 3, 6, 9, 10]),
  (217,[0, 5, 6, 4, 1, 8, 3, 2, 7, 9, 10]),
  (218,[5, 0, 6, 4, 1, 8, 3, 2, 7, 9, 10]),
  (220,[6, 5, 0, 4, 1, 8, 3, 2, 7, 9, 10]),
  (227,[0, 1, 5, 7, 8, 2, 4, 3, 6, 9, 10]),
  (229,[0, 5, 2, 7, 8, 1, 4, 3, 6, 9, 10]),
  (230,[5, 1, 2, 7, 8, 0, 4, 3, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires3_7 : List (ℕ×MaskRewire 11) := [
  (233,[0, 8, 6, 4, 7, 3, 1, 2, 5, 9, 10]),
  (234,[8, 1, 6, 4, 7, 3, 0, 2, 5, 9, 10]),
  (236,[7, 5, 0, 1, 8, 2, 3, 4, 6, 9, 10]),
  (241,[0, 8, 6, 7, 4, 3, 1, 2, 5, 9, 10]),
  (242,[8, 1, 6, 7, 4, 3, 0, 2, 5, 9, 10]),
  (244,[7, 5, 0, 8, 1, 2, 3, 4, 6, 9, 10]),
  (248,[8, 5, 6, 4, 1, 0, 3, 2, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires3_8 : List (ℕ×MaskRewire 11) := [
  (271,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10]),
  (279,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10]),
  (283,[0, 1, 8, 3, 4, 5, 6, 7, 2, 9, 10]),
  (285,[0, 8, 2, 3, 4, 5, 6, 7, 1, 9, 10]),
  (286,[8, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10]),
  (295,[0, 1, 2, 5, 8, 3, 6, 7, 4, 9, 10]),
  (299,[0, 1, 5, 3, 8, 2, 6, 7, 4, 9, 10])]
def cardinalityElevenReplayNine0Wires3_9 : List (ℕ×MaskRewire 11) := [
  (301,[0, 5, 2, 3, 8, 1, 6, 7, 4, 9, 10]),
  (302,[5, 1, 2, 3, 8, 0, 6, 7, 4, 9, 10]),
  (307,[0, 1, 6, 7, 4, 3, 8, 5, 2, 9, 10]),
  (309,[0, 6, 1, 7, 4, 3, 8, 5, 2, 9, 10]),
  (310,[6, 1, 0, 7, 4, 3, 8, 5, 2, 9, 10]),
  (313,[0, 7, 6, 1, 4, 3, 8, 5, 2, 9, 10]),
  (314,[7, 1, 6, 0, 4, 3, 8, 5, 2, 9, 10])]
def cardinalityElevenReplayNine0Wires3_10 : List (ℕ×MaskRewire 11) := [
  (316,[7, 5, 3, 4, 1, 2, 6, 8, 0, 9, 10]),
  (327,[0, 1, 2, 6, 8, 5, 3, 7, 4, 9, 10]),
  (331,[0, 1, 6, 3, 8, 5, 2, 7, 4, 9, 10]),
  (333,[0, 6, 2, 3, 8, 5, 1, 7, 4, 9, 10]),
  (334,[6, 1, 2, 3, 8, 5, 0, 7, 4, 9, 10]),
  (339,[0, 1, 6, 7, 3, 8, 4, 5, 2, 9, 10]),
  (341,[4, 5, 2, 8, 1, 6, 3, 7, 0, 9, 10])]
def cardinalityElevenReplayNine0Wires3_11 : List (ℕ×MaskRewire 11) := [
  (342,[7, 4, 2, 8, 1, 6, 3, 5, 0, 9, 10]),
  (345,[0, 5, 6, 4, 2, 8, 3, 7, 1, 9, 10]),
  (346,[7, 2, 6, 4, 1, 5, 3, 8, 0, 9, 10]),
  (348,[7, 5, 2, 4, 1, 6, 3, 8, 0, 9, 10]),
  (355,[0, 1, 6, 7, 8, 3, 4, 5, 2, 9, 10]),
  (357,[0, 6, 2, 7, 8, 3, 4, 5, 1, 9, 10]),
  (358,[6, 1, 2, 7, 8, 3, 4, 5, 0, 9, 10])]
def cardinalityElevenReplayNine0Wires3_12 : List (ℕ×MaskRewire 11) := [
  (361,[0, 7, 6, 1, 8, 3, 4, 5, 2, 9, 10]),
  (362,[7, 1, 6, 0, 8, 3, 4, 5, 2, 9, 10]),
  (364,[7, 5, 1, 4, 6, 2, 3, 8, 0, 9, 10]),
  (369,[0, 8, 6, 7, 1, 3, 4, 5, 2, 9, 10]),
  (370,[8, 1, 6, 7, 0, 3, 4, 5, 2, 9, 10]),
  (372,[7, 5, 4, 6, 1, 2, 3, 8, 0, 9, 10]),
  (376,[7, 5, 6, 4, 1, 2, 3, 8, 0, 9, 10])]
def cardinalityElevenReplayNine0Wires3_13 : List (ℕ×MaskRewire 11) := [
  (391,[0, 1, 2, 7, 8, 5, 6, 3, 4, 9, 10]),
  (395,[0, 1, 7, 3, 8, 5, 6, 2, 4, 9, 10]),
  (397,[0, 7, 2, 3, 8, 5, 6, 1, 4, 9, 10]),
  (398,[7, 1, 2, 3, 8, 5, 6, 0, 4, 9, 10]),
  (403,[0, 1, 8, 7, 2, 5, 6, 3, 4, 9, 10]),
  (405,[0, 8, 2, 7, 1, 5, 6, 3, 4, 9, 10]),
  (406,[8, 1, 2, 7, 0, 5, 6, 3, 4, 9, 10])]
def cardinalityElevenReplayNine0Wires3_14 : List (ℕ×MaskRewire 11) := [
  (409,[0, 5, 6, 4, 3, 7, 8, 2, 1, 9, 10]),
  (410,[7, 0, 5, 3, 1, 6, 8, 4, 2, 9, 10]),
  (412,[7, 5, 0, 3, 1, 6, 8, 4, 2, 9, 10]),
  (419,[0, 1, 5, 7, 8, 2, 6, 3, 4, 9, 10]),
  (421,[0, 5, 2, 7, 8, 1, 6, 3, 4, 9, 10]),
  (422,[5, 1, 2, 7, 8, 0, 6, 3, 4, 9, 10]),
  (425,[0, 5, 6, 4, 7, 3, 8, 2, 1, 9, 10])]
def cardinalityElevenReplayNine0Wires3_15 : List (ℕ×MaskRewire 11) := [
  (426,[5, 1, 6, 4, 7, 3, 8, 2, 0, 9, 10]),
  (428,[6, 5, 0, 4, 7, 3, 8, 2, 1, 9, 10]),
  (433,[0, 5, 6, 7, 4, 3, 8, 1, 2, 9, 10]),
  (434,[5, 1, 6, 7, 4, 3, 8, 0, 2, 9, 10]),
  (436,[7, 5, 3, 8, 1, 2, 6, 4, 0, 9, 10]),
  (440,[7, 5, 6, 4, 0, 3, 8, 2, 1, 9, 10]),
  (451,[0, 1, 6, 7, 8, 5, 2, 3, 4, 9, 10])]
def cardinalityElevenReplayNine0Wires3_16 : List (ℕ×MaskRewire 11) := [
  (453,[0, 6, 2, 7, 8, 5, 1, 3, 4, 9, 10]),
  (454,[6, 1, 2, 7, 8, 5, 0, 3, 4, 9, 10]),
  (457,[0, 5, 6, 4, 7, 8, 3, 2, 1, 9, 10]),
  (458,[5, 0, 6, 4, 7, 8, 3, 2, 1, 9, 10]),
  (460,[6, 5, 0, 4, 7, 8, 3, 2, 1, 9, 10]),
  (465,[0, 5, 6, 7, 4, 8, 3, 2, 1, 9, 10]),
  (466,[7, 2, 6, 8, 1, 5, 3, 4, 0, 9, 10])]
def cardinalityElevenReplayNine0Wires3_17 : List (ℕ×MaskRewire 11) := [
  (468,[7, 5, 2, 8, 1, 6, 3, 4, 0, 9, 10]),
  (472,[7, 5, 6, 4, 0, 8, 3, 2, 1, 9, 10]),
  (481,[0, 5, 6, 7, 8, 3, 4, 1, 2, 9, 10]),
  (482,[5, 1, 6, 7, 8, 3, 4, 0, 2, 9, 10]),
  (484,[7, 5, 1, 8, 6, 2, 3, 4, 0, 9, 10]),
  (488,[8, 5, 6, 4, 7, 3, 0, 2, 1, 9, 10]),
  (496,[7, 5, 6, 8, 1, 2, 3, 4, 0, 9, 10])]
def cardinalityElevenReplayNine0Wires3 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires3_0 ++ cardinalityElevenReplayNine0Wires3_1 ++ cardinalityElevenReplayNine0Wires3_2 ++ cardinalityElevenReplayNine0Wires3_3 ++ cardinalityElevenReplayNine0Wires3_4 ++ cardinalityElevenReplayNine0Wires3_5 ++ cardinalityElevenReplayNine0Wires3_6 ++ cardinalityElevenReplayNine0Wires3_7 ++ cardinalityElevenReplayNine0Wires3_8 ++ cardinalityElevenReplayNine0Wires3_9 ++ cardinalityElevenReplayNine0Wires3_10 ++ cardinalityElevenReplayNine0Wires3_11 ++ cardinalityElevenReplayNine0Wires3_12 ++ cardinalityElevenReplayNine0Wires3_13 ++ cardinalityElevenReplayNine0Wires3_14 ++ cardinalityElevenReplayNine0Wires3_15 ++ cardinalityElevenReplayNine0Wires3_16 ++ cardinalityElevenReplayNine0Wires3_17
def cardinalityElevenReplayNine0Fix4 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires3.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix3
def cardinalityElevenReplayNine0Fix5 : List (ℕ×Bool) := (31,true) :: cardinalityElevenReplayNine0Fix3
def cardinalityElevenReplayNine0Wires5_0 : List (ℕ×MaskRewire 11) := [
  (103,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (107,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (109,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (110,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (115,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (117,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (118,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires5_1 : List (ℕ×MaskRewire 11) := [
  (121,[0, 3, 4, 2, 1, 5, 6, 8, 7, 9, 10]),
  (122,[3, 0, 4, 2, 1, 5, 6, 8, 7, 9, 10]),
  (124,[4, 3, 0, 2, 1, 5, 6, 8, 7, 9, 10]),
  (167,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (171,[0, 1, 4, 2, 3, 6, 7, 5, 8, 9, 10]),
  (173,[0, 3, 1, 2, 4, 5, 8, 6, 7, 9, 10]),
  (174,[3, 0, 1, 2, 4, 5, 8, 6, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires5_2 : List (ℕ×MaskRewire 11) := [
  (179,[0, 1, 4, 3, 2, 6, 8, 5, 7, 9, 10]),
  (181,[0, 3, 2, 4, 1, 5, 8, 6, 7, 9, 10]),
  (182,[3, 0, 1, 4, 2, 5, 8, 6, 7, 9, 10]),
  (185,[0, 3, 4, 2, 1, 5, 8, 6, 7, 9, 10]),
  (186,[3, 0, 4, 2, 1, 5, 8, 6, 7, 9, 10]),
  (188,[4, 3, 0, 2, 1, 5, 8, 6, 7, 9, 10]),
  (199,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires5_3 : List (ℕ×MaskRewire 11) := [
  (203,[0, 1, 4, 2, 3, 7, 6, 5, 8, 9, 10]),
  (205,[0, 4, 1, 2, 3, 7, 6, 5, 8, 9, 10]),
  (206,[4, 1, 0, 2, 3, 7, 6, 5, 8, 9, 10]),
  (211,[0, 1, 4, 3, 2, 7, 6, 5, 8, 9, 10]),
  (213,[0, 4, 1, 3, 2, 7, 6, 5, 8, 9, 10]),
  (214,[4, 1, 0, 3, 2, 7, 6, 5, 8, 9, 10]),
  (217,[0, 3, 4, 1, 2, 7, 6, 5, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires5_4 : List (ℕ×MaskRewire 11) := [
  (218,[3, 1, 4, 0, 2, 7, 6, 5, 8, 9, 10]),
  (220,[4, 3, 0, 2, 1, 8, 5, 6, 7, 9, 10]),
  (295,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10]),
  (299,[0, 1, 3, 2, 4, 5, 8, 7, 6, 9, 10]),
  (301,[0, 3, 2, 1, 4, 5, 8, 7, 6, 9, 10]),
  (302,[3, 1, 2, 0, 4, 5, 8, 7, 6, 9, 10]),
  (307,[0, 1, 4, 3, 2, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires5_5 : List (ℕ×MaskRewire 11) := [
  (309,[0, 4, 2, 3, 1, 5, 8, 7, 6, 9, 10]),
  (310,[4, 1, 2, 3, 0, 5, 8, 7, 6, 9, 10]),
  (313,[0, 3, 4, 2, 1, 6, 7, 8, 5, 9, 10]),
  (314,[4, 0, 3, 2, 1, 5, 8, 7, 6, 9, 10]),
  (316,[4, 3, 0, 2, 1, 5, 8, 7, 6, 9, 10]),
  (327,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10]),
  (331,[0, 1, 4, 2, 3, 7, 6, 8, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires5_6 : List (ℕ×MaskRewire 11) := [
  (333,[0, 4, 1, 2, 3, 7, 6, 8, 5, 9, 10]),
  (334,[4, 1, 0, 2, 3, 7, 6, 8, 5, 9, 10]),
  (339,[0, 1, 4, 3, 2, 7, 5, 8, 6, 9, 10]),
  (341,[0, 3, 2, 4, 1, 7, 6, 8, 5, 9, 10]),
  (342,[3, 0, 2, 4, 1, 7, 6, 8, 5, 9, 10]),
  (345,[0, 3, 4, 2, 1, 7, 6, 8, 5, 9, 10]),
  (346,[3, 1, 4, 2, 0, 7, 6, 8, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires5_7 : List (ℕ×MaskRewire 11) := [
  (348,[4, 3, 0, 2, 1, 7, 6, 8, 5, 9, 10]),
  (391,[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (395,[0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10]),
  (397,[0, 3, 2, 1, 4, 7, 8, 5, 6, 9, 10]),
  (398,[3, 1, 2, 0, 4, 7, 8, 5, 6, 9, 10]),
  (403,[0, 1, 4, 3, 2, 7, 8, 5, 6, 9, 10]),
  (405,[0, 4, 2, 3, 1, 7, 8, 5, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires5_8 : List (ℕ×MaskRewire 11) := [
  (406,[4, 1, 2, 3, 0, 7, 8, 5, 6, 9, 10]),
  (409,[0, 3, 4, 1, 2, 7, 8, 5, 6, 9, 10]),
  (410,[3, 1, 4, 0, 2, 7, 8, 5, 6, 9, 10]),
  (412,[4, 3, 0, 2, 1, 7, 8, 6, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires5 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires5_0 ++ cardinalityElevenReplayNine0Wires5_1 ++ cardinalityElevenReplayNine0Wires5_2 ++ cardinalityElevenReplayNine0Wires5_3 ++ cardinalityElevenReplayNine0Wires5_4 ++ cardinalityElevenReplayNine0Wires5_5 ++ cardinalityElevenReplayNine0Wires5_6 ++ cardinalityElevenReplayNine0Wires5_7 ++ cardinalityElevenReplayNine0Wires5_8
def cardinalityElevenReplayNine0Fix6 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires5.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix5
def cardinalityElevenReplayNine0Fix7 : List (ℕ×Bool) := (103,true) :: cardinalityElevenReplayNine0Fix5
def cardinalityElevenReplayNine0Fix8 : List (ℕ×Bool) := (15,true) :: cardinalityElevenReplayNine0Fix2
def cardinalityElevenReplayNine0Wires8_0 : List (ℕ×MaskRewire 11) := [
  (51,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (53,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (54,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (57,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (58,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (60,[2, 3, 1, 0, 5, 4, 7, 8, 6, 9, 10]),
  (83,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires8_1 : List (ℕ×MaskRewire 11) := [
  (85,[0, 3, 1, 2, 5, 7, 4, 8, 6, 9, 10]),
  (86,[3, 0, 1, 2, 5, 7, 4, 8, 6, 9, 10]),
  (89,[0, 3, 2, 1, 4, 8, 5, 7, 6, 9, 10]),
  (90,[2, 1, 3, 0, 5, 7, 4, 8, 6, 9, 10]),
  (92,[2, 3, 1, 0, 5, 7, 4, 8, 6, 9, 10]),
  (99,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (101,[0, 3, 1, 2, 7, 5, 4, 6, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires8_2 : List (ℕ×MaskRewire 11) := [
  (102,[2, 0, 1, 3, 7, 5, 4, 8, 6, 9, 10]),
  (105,[0, 3, 2, 1, 7, 4, 5, 8, 6, 9, 10]),
  (106,[2, 1, 3, 0, 7, 5, 4, 8, 6, 9, 10]),
  (108,[2, 3, 1, 0, 7, 5, 4, 8, 6, 9, 10]),
  (147,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (149,[0, 3, 1, 2, 5, 7, 8, 4, 6, 9, 10]),
  (150,[3, 0, 1, 2, 5, 7, 8, 4, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires8_3 : List (ℕ×MaskRewire 11) := [
  (153,[0, 3, 2, 1, 5, 8, 7, 4, 6, 9, 10]),
  (154,[2, 1, 3, 0, 5, 7, 8, 4, 6, 9, 10]),
  (156,[2, 3, 1, 0, 5, 7, 8, 4, 6, 9, 10]),
  (163,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (165,[0, 3, 1, 2, 7, 5, 8, 4, 6, 9, 10]),
  (166,[3, 0, 1, 2, 7, 5, 8, 4, 6, 9, 10]),
  (169,[0, 3, 2, 1, 7, 5, 8, 4, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires8_4 : List (ℕ×MaskRewire 11) := [
  (170,[2, 1, 3, 0, 7, 5, 8, 4, 6, 9, 10]),
  (172,[2, 3, 1, 0, 7, 5, 8, 4, 6, 9, 10]),
  (195,[0, 1, 2, 3, 7, 8, 5, 4, 6, 9, 10]),
  (197,[0, 2, 1, 3, 7, 8, 5, 4, 6, 9, 10]),
  (198,[2, 1, 0, 3, 7, 8, 5, 4, 6, 9, 10]),
  (201,[0, 3, 2, 1, 7, 8, 5, 4, 6, 9, 10]),
  (202,[3, 1, 2, 0, 7, 8, 5, 4, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires8_5 : List (ℕ×MaskRewire 11) := [
  (204,[2, 3, 0, 1, 7, 8, 5, 4, 6, 9, 10]),
  (275,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10]),
  (277,[0, 2, 1, 3, 4, 8, 6, 7, 5, 9, 10]),
  (278,[2, 1, 0, 3, 4, 8, 6, 7, 5, 9, 10]),
  (281,[0, 3, 2, 1, 4, 8, 6, 7, 5, 9, 10]),
  (282,[3, 1, 2, 0, 4, 8, 6, 7, 5, 9, 10]),
  (284,[2, 3, 1, 0, 5, 7, 6, 8, 4, 9, 10])]
def cardinalityElevenReplayNine0Wires8_6 : List (ℕ×MaskRewire 11) := [
  (291,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10]),
  (293,[0, 3, 1, 2, 7, 5, 8, 6, 4, 9, 10]),
  (294,[3, 0, 1, 2, 7, 5, 8, 6, 4, 9, 10]),
  (297,[0, 3, 2, 1, 7, 5, 8, 6, 4, 9, 10]),
  (298,[3, 0, 2, 1, 7, 5, 8, 6, 4, 9, 10]),
  (300,[2, 3, 0, 1, 7, 5, 8, 6, 4, 9, 10]),
  (323,[0, 1, 2, 3, 6, 8, 4, 7, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires8_7 : List (ℕ×MaskRewire 11) := [
  (325,[0, 3, 1, 2, 7, 8, 5, 6, 4, 9, 10]),
  (326,[2, 0, 1, 3, 7, 6, 4, 8, 5, 9, 10]),
  (329,[0, 3, 2, 1, 7, 8, 5, 6, 4, 9, 10]),
  (330,[3, 0, 2, 1, 7, 8, 5, 6, 4, 9, 10]),
  (332,[2, 3, 0, 1, 7, 8, 5, 6, 4, 9, 10]),
  (387,[0, 1, 2, 3, 7, 8, 6, 4, 5, 9, 10]),
  (389,[0, 2, 1, 3, 7, 8, 6, 4, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires8_8 : List (ℕ×MaskRewire 11) := [
  (390,[2, 1, 0, 3, 7, 8, 6, 4, 5, 9, 10]),
  (393,[0, 3, 2, 1, 7, 8, 6, 4, 5, 9, 10]),
  (394,[3, 1, 2, 0, 7, 8, 6, 4, 5, 9, 10]),
  (396,[2, 3, 1, 0, 8, 7, 6, 5, 4, 9, 10])]
def cardinalityElevenReplayNine0Wires8 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires8_0 ++ cardinalityElevenReplayNine0Wires8_1 ++ cardinalityElevenReplayNine0Wires8_2 ++ cardinalityElevenReplayNine0Wires8_3 ++ cardinalityElevenReplayNine0Wires8_4 ++ cardinalityElevenReplayNine0Wires8_5 ++ cardinalityElevenReplayNine0Wires8_6 ++ cardinalityElevenReplayNine0Wires8_7 ++ cardinalityElevenReplayNine0Wires8_8
def cardinalityElevenReplayNine0Fix9 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires8.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix8
def cardinalityElevenReplayNine0Wires9_0 : List (ℕ×MaskRewire 11) := [
  (115,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (117,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (118,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (121,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (122,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (124,[2, 3, 1, 0, 5, 4, 6, 7, 8, 9, 10]),
  (179,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires9_1 : List (ℕ×MaskRewire 11) := [
  (181,[0, 3, 1, 2, 4, 6, 8, 5, 7, 9, 10]),
  (182,[3, 0, 1, 2, 4, 6, 8, 5, 7, 9, 10]),
  (185,[0, 3, 2, 1, 4, 6, 8, 5, 7, 9, 10]),
  (186,[3, 0, 2, 1, 4, 6, 8, 5, 7, 9, 10]),
  (188,[2, 3, 0, 1, 4, 6, 8, 5, 7, 9, 10]),
  (211,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (213,[0, 3, 1, 2, 4, 8, 6, 5, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires9_2 : List (ℕ×MaskRewire 11) := [
  (214,[3, 0, 1, 2, 4, 8, 6, 5, 7, 9, 10]),
  (217,[0, 3, 2, 1, 6, 7, 4, 5, 8, 9, 10]),
  (218,[2, 1, 3, 0, 4, 8, 6, 5, 7, 9, 10]),
  (220,[2, 3, 1, 0, 4, 8, 6, 5, 7, 9, 10]),
  (227,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (229,[0, 3, 1, 2, 8, 6, 4, 5, 7, 9, 10]),
  (230,[2, 0, 1, 3, 8, 4, 5, 6, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires9_3 : List (ℕ×MaskRewire 11) := [
  (233,[0, 3, 2, 1, 8, 6, 4, 5, 7, 9, 10]),
  (234,[3, 0, 2, 1, 8, 6, 4, 5, 7, 9, 10]),
  (236,[2, 3, 0, 1, 8, 6, 4, 5, 7, 9, 10]),
  (307,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10]),
  (309,[0, 2, 1, 3, 4, 5, 8, 7, 6, 9, 10]),
  (310,[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10]),
  (313,[0, 3, 2, 1, 4, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires9_4 : List (ℕ×MaskRewire 11) := [
  (314,[3, 1, 2, 0, 4, 5, 8, 7, 6, 9, 10]),
  (316,[2, 3, 1, 0, 6, 4, 8, 7, 5, 9, 10]),
  (339,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10]),
  (341,[0, 3, 1, 2, 4, 8, 6, 7, 5, 9, 10]),
  (342,[3, 0, 1, 2, 4, 8, 6, 7, 5, 9, 10]),
  (345,[0, 3, 2, 1, 5, 7, 4, 8, 6, 9, 10]),
  (346,[2, 1, 3, 0, 4, 8, 6, 7, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires9_5 : List (ℕ×MaskRewire 11) := [
  (348,[2, 3, 1, 0, 4, 8, 6, 7, 5, 9, 10]),
  (355,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10]),
  (357,[0, 3, 1, 2, 8, 4, 6, 7, 5, 9, 10]),
  (358,[3, 0, 1, 2, 8, 4, 6, 7, 5, 9, 10]),
  (361,[0, 3, 2, 1, 8, 5, 4, 7, 6, 9, 10]),
  (362,[2, 1, 3, 0, 8, 4, 6, 7, 5, 9, 10]),
  (364,[2, 3, 1, 0, 8, 4, 6, 7, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires9_6 : List (ℕ×MaskRewire 11) := [
  (403,[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (405,[0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (406,[2, 1, 0, 3, 4, 7, 8, 5, 6, 9, 10]),
  (409,[0, 3, 2, 1, 4, 7, 8, 5, 6, 9, 10]),
  (410,[3, 1, 2, 0, 4, 7, 8, 5, 6, 9, 10]),
  (412,[2, 3, 1, 0, 4, 8, 7, 6, 5, 9, 10]),
  (419,[0, 1, 2, 3, 7, 5, 8, 4, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires9_7 : List (ℕ×MaskRewire 11) := [
  (421,[0, 3, 1, 2, 7, 6, 8, 5, 4, 9, 10]),
  (422,[2, 0, 1, 3, 8, 4, 7, 6, 5, 9, 10]),
  (425,[0, 3, 2, 1, 8, 4, 7, 5, 6, 9, 10]),
  (426,[2, 1, 3, 0, 8, 4, 7, 6, 5, 9, 10]),
  (428,[2, 3, 1, 0, 8, 4, 7, 6, 5, 9, 10]),
  (451,[0, 1, 2, 3, 8, 7, 4, 5, 6, 9, 10]),
  (453,[0, 2, 1, 3, 8, 7, 4, 5, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires9_8 : List (ℕ×MaskRewire 11) := [
  (454,[2, 1, 0, 3, 8, 7, 4, 5, 6, 9, 10]),
  (457,[0, 3, 2, 1, 8, 7, 4, 5, 6, 9, 10]),
  (458,[3, 1, 2, 0, 8, 7, 4, 5, 6, 9, 10]),
  (460,[2, 3, 0, 1, 8, 7, 4, 5, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires9 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires9_0 ++ cardinalityElevenReplayNine0Wires9_1 ++ cardinalityElevenReplayNine0Wires9_2 ++ cardinalityElevenReplayNine0Wires9_3 ++ cardinalityElevenReplayNine0Wires9_4 ++ cardinalityElevenReplayNine0Wires9_5 ++ cardinalityElevenReplayNine0Wires9_6 ++ cardinalityElevenReplayNine0Wires9_7 ++ cardinalityElevenReplayNine0Wires9_8
def cardinalityElevenReplayNine0Fix10 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires9.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix9
def cardinalityElevenReplayNine0Wires10_0 : List (ℕ×MaskRewire 11) := [
  (113,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (114,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (116,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (120,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (177,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (178,[3, 0, 2, 1, 4, 6, 8, 5, 7, 9, 10]),
  (180,[3, 1, 0, 2, 4, 6, 8, 5, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires10_1 : List (ℕ×MaskRewire 11) := [
  (184,[3, 1, 2, 0, 4, 6, 8, 5, 7, 9, 10]),
  (209,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (210,[3, 0, 1, 2, 4, 8, 6, 5, 7, 9, 10]),
  (212,[3, 1, 0, 2, 4, 8, 6, 5, 7, 9, 10]),
  (216,[3, 1, 2, 0, 6, 7, 4, 5, 8, 9, 10]),
  (225,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (226,[3, 0, 2, 1, 8, 6, 4, 5, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires10_2 : List (ℕ×MaskRewire 11) := [
  (228,[3, 1, 0, 2, 8, 6, 4, 5, 7, 9, 10]),
  (232,[3, 1, 2, 0, 8, 6, 4, 5, 7, 9, 10]),
  (305,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10]),
  (306,[1, 0, 2, 3, 4, 5, 8, 7, 6, 9, 10]),
  (308,[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10]),
  (312,[3, 1, 2, 0, 4, 5, 8, 7, 6, 9, 10]),
  (337,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires10_3 : List (ℕ×MaskRewire 11) := [
  (338,[3, 0, 1, 2, 4, 8, 6, 7, 5, 9, 10]),
  (340,[3, 1, 0, 2, 4, 8, 6, 7, 5, 9, 10]),
  (344,[3, 1, 2, 0, 5, 7, 4, 8, 6, 9, 10]),
  (353,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10]),
  (354,[3, 0, 1, 2, 8, 4, 6, 7, 5, 9, 10]),
  (356,[3, 1, 0, 2, 8, 4, 6, 7, 5, 9, 10]),
  (360,[3, 1, 2, 0, 8, 5, 4, 7, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires10_4 : List (ℕ×MaskRewire 11) := [
  (401,[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (402,[1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (404,[2, 1, 0, 3, 4, 7, 8, 5, 6, 9, 10]),
  (408,[3, 1, 2, 0, 4, 7, 8, 5, 6, 9, 10]),
  (417,[0, 1, 2, 3, 7, 5, 8, 4, 6, 9, 10]),
  (418,[3, 0, 1, 2, 8, 4, 7, 6, 5, 9, 10]),
  (420,[3, 1, 0, 2, 7, 6, 8, 5, 4, 9, 10])]
def cardinalityElevenReplayNine0Wires10_5 : List (ℕ×MaskRewire 11) := [
  (424,[3, 1, 2, 0, 8, 4, 7, 5, 6, 9, 10]),
  (449,[0, 1, 2, 3, 8, 7, 4, 5, 6, 9, 10]),
  (450,[1, 0, 2, 3, 8, 7, 4, 5, 6, 9, 10]),
  (452,[2, 1, 0, 3, 8, 7, 4, 5, 6, 9, 10]),
  (456,[3, 1, 2, 0, 8, 7, 4, 5, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires10 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires10_0 ++ cardinalityElevenReplayNine0Wires10_1 ++ cardinalityElevenReplayNine0Wires10_2 ++ cardinalityElevenReplayNine0Wires10_3 ++ cardinalityElevenReplayNine0Wires10_4 ++ cardinalityElevenReplayNine0Wires10_5
def cardinalityElevenReplayNine0Fix11 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires10.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix10
def cardinalityElevenReplayNine0Fix12 : List (ℕ×Bool) := (113,true) :: cardinalityElevenReplayNine0Fix10
def cardinalityElevenReplayNine0Fix13 : List (ℕ×Bool) := (115,true) :: cardinalityElevenReplayNine0Fix9
def cardinalityElevenReplayNine0Wires13_0 : List (ℕ×MaskRewire 11) := [
  (181,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (182,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (185,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (186,[1, 0, 3, 2, 5, 4, 6, 7, 8, 9, 10]),
  (213,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (214,[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (217,[0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires13_1 : List (ℕ×MaskRewire 11) := [
  (218,[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10]),
  (229,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (230,[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10]),
  (233,[0, 1, 3, 2, 6, 4, 5, 7, 8, 9, 10]),
  (234,[1, 0, 3, 2, 6, 4, 5, 7, 8, 9, 10]),
  (309,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (310,[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires13_2 : List (ℕ×MaskRewire 11) := [
  (313,[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10]),
  (314,[1, 0, 3, 2, 5, 4, 6, 8, 7, 9, 10]),
  (341,[0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10]),
  (342,[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10]),
  (345,[0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10]),
  (346,[1, 0, 3, 2, 4, 6, 5, 8, 7, 9, 10]),
  (357,[0, 1, 2, 3, 6, 5, 4, 8, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires13_3 : List (ℕ×MaskRewire 11) := [
  (358,[1, 0, 2, 3, 6, 4, 5, 8, 7, 9, 10]),
  (361,[0, 1, 3, 2, 6, 4, 5, 8, 7, 9, 10]),
  (362,[1, 0, 3, 2, 6, 4, 5, 8, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires13 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires13_0 ++ cardinalityElevenReplayNine0Wires13_1 ++ cardinalityElevenReplayNine0Wires13_2 ++ cardinalityElevenReplayNine0Wires13_3
def cardinalityElevenReplayNine0Fix14 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires13.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix13
def cardinalityElevenReplayNine0Wires14_0 : List (ℕ×MaskRewire 11) := [
  (1685,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1686,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1689,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (1690,[1, 0, 3, 2, 4, 6, 5, 7, 8, 9, 10]),
  (1701,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (1702,[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10]),
  (1705,[0, 1, 3, 2, 6, 4, 5, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires14_1 : List (ℕ×MaskRewire 11) := [
  (1706,[1, 0, 3, 2, 6, 4, 5, 7, 8, 9, 10]),
  (1733,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (1734,[1, 0, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (1737,[0, 1, 3, 2, 6, 5, 4, 7, 8, 9, 10]),
  (1738,[1, 0, 3, 2, 6, 5, 4, 7, 8, 9, 10]),
  (1813,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (1814,[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires14_2 : List (ℕ×MaskRewire 11) := [
  (1817,[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10]),
  (1818,[1, 0, 3, 2, 4, 6, 5, 8, 7, 9, 10]),
  (1829,[0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10]),
  (1830,[1, 0, 2, 3, 6, 4, 5, 8, 7, 9, 10]),
  (1833,[0, 1, 3, 2, 6, 4, 5, 8, 7, 9, 10]),
  (1834,[1, 0, 3, 2, 6, 4, 5, 8, 7, 9, 10]),
  (1861,[0, 1, 2, 3, 6, 5, 4, 8, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires14_3 : List (ℕ×MaskRewire 11) := [
  (1862,[1, 0, 2, 3, 6, 5, 4, 8, 7, 9, 10]),
  (1865,[0, 1, 3, 2, 6, 5, 4, 8, 7, 9, 10]),
  (1866,[1, 0, 3, 2, 6, 5, 4, 8, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires14 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires14_0 ++ cardinalityElevenReplayNine0Wires14_1 ++ cardinalityElevenReplayNine0Wires14_2 ++ cardinalityElevenReplayNine0Wires14_3
def cardinalityElevenReplayNine0Fix15 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires14.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix14
def cardinalityElevenReplayNine0Wires15_0 : List (ℕ×MaskRewire 11) := [
  (177,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (178,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (209,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (210,[1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (225,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (226,[1, 0, 2, 3, 6, 4, 5, 7, 8, 9, 10]),
  (305,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires15_1 : List (ℕ×MaskRewire 11) := [
  (306,[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (337,[0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10]),
  (338,[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10]),
  (353,[0, 1, 2, 3, 6, 5, 4, 8, 7, 9, 10]),
  (354,[1, 0, 2, 3, 6, 4, 5, 8, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires15 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires15_0 ++ cardinalityElevenReplayNine0Wires15_1
def cardinalityElevenReplayNine0Fix16 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires15.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix15
def cardinalityElevenReplayNine0Fix17 : List (ℕ×Bool) := (177,true) :: cardinalityElevenReplayNine0Fix15
def cardinalityElevenReplayNine0Fix18 : List (ℕ×Bool) := (1685,true) :: cardinalityElevenReplayNine0Fix14
def cardinalityElevenReplayNine0Fix19 : List (ℕ×Bool) := (181,true) :: cardinalityElevenReplayNine0Fix13
def cardinalityElevenReplayNine0Fix20 : List (ℕ×Bool) := (51,true) :: cardinalityElevenReplayNine0Fix8
def cardinalityElevenReplayNine0Wires20_0 : List (ℕ×MaskRewire 11) := [
  (85,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (86,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (89,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (90,[1, 0, 3, 2, 4, 5, 6, 8, 7, 9, 10]),
  (101,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (102,[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10]),
  (105,[0, 1, 3, 2, 5, 4, 6, 8, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires20_1 : List (ℕ×MaskRewire 11) := [
  (106,[1, 0, 3, 2, 5, 4, 6, 8, 7, 9, 10]),
  (149,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (150,[1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (153,[0, 1, 3, 2, 4, 5, 8, 6, 7, 9, 10]),
  (154,[1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10]),
  (165,[0, 1, 2, 3, 5, 4, 8, 6, 7, 9, 10]),
  (166,[1, 0, 2, 3, 5, 4, 8, 6, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires20_2 : List (ℕ×MaskRewire 11) := [
  (169,[0, 1, 3, 2, 5, 4, 8, 6, 7, 9, 10]),
  (170,[1, 0, 3, 2, 5, 4, 8, 6, 7, 9, 10]),
  (277,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10]),
  (278,[1, 0, 2, 3, 4, 5, 8, 7, 6, 9, 10]),
  (281,[0, 1, 3, 2, 4, 5, 8, 7, 6, 9, 10]),
  (282,[1, 0, 3, 2, 4, 5, 7, 8, 6, 9, 10]),
  (293,[0, 1, 2, 3, 5, 4, 8, 7, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires20_3 : List (ℕ×MaskRewire 11) := [
  (294,[1, 0, 2, 3, 5, 4, 8, 7, 6, 9, 10]),
  (297,[0, 1, 3, 2, 5, 4, 8, 7, 6, 9, 10]),
  (298,[1, 0, 3, 2, 5, 4, 7, 8, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires20 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires20_0 ++ cardinalityElevenReplayNine0Wires20_1 ++ cardinalityElevenReplayNine0Wires20_2 ++ cardinalityElevenReplayNine0Wires20_3
def cardinalityElevenReplayNine0Fix21 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires20.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix20
def cardinalityElevenReplayNine0Wires21_0 : List (ℕ×MaskRewire 11) := [
  (213,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (214,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (217,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (218,[1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10]),
  (229,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (230,[1, 0, 2, 3, 5, 4, 7, 6, 8, 9, 10]),
  (233,[0, 1, 3, 2, 5, 4, 7, 6, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires21_1 : List (ℕ×MaskRewire 11) := [
  (234,[1, 0, 3, 2, 5, 4, 7, 6, 8, 9, 10]),
  (341,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (342,[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (345,[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10]),
  (346,[1, 0, 3, 2, 4, 5, 7, 8, 6, 9, 10]),
  (357,[0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10]),
  (358,[1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires21_2 : List (ℕ×MaskRewire 11) := [
  (361,[0, 1, 3, 2, 5, 4, 6, 8, 7, 9, 10]),
  (362,[1, 0, 3, 2, 5, 4, 7, 8, 6, 9, 10]),
  (405,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10]),
  (406,[1, 0, 2, 3, 4, 5, 8, 7, 6, 9, 10]),
  (409,[0, 1, 3, 2, 4, 5, 8, 6, 7, 9, 10]),
  (410,[1, 0, 3, 2, 4, 5, 8, 7, 6, 9, 10]),
  (421,[0, 1, 2, 3, 5, 4, 8, 6, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires21_3 : List (ℕ×MaskRewire 11) := [
  (422,[1, 0, 2, 3, 5, 4, 8, 6, 7, 9, 10]),
  (425,[0, 1, 3, 2, 5, 4, 8, 6, 7, 9, 10]),
  (426,[1, 0, 3, 2, 5, 4, 8, 6, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires21 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires21_0 ++ cardinalityElevenReplayNine0Wires21_1 ++ cardinalityElevenReplayNine0Wires21_2 ++ cardinalityElevenReplayNine0Wires21_3
def cardinalityElevenReplayNine0Fix22 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires21.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix21
def cardinalityElevenReplayNine0Fix23 : List (ℕ×Bool) := (213,true) :: cardinalityElevenReplayNine0Fix21
def cardinalityElevenReplayNine0Fix24 : List (ℕ×Bool) := (85,true) :: cardinalityElevenReplayNine0Fix20
def cardinalityElevenReplayNine0Fix25 : List (ℕ×Bool) := (1537,true) :: cardinalityElevenReplayNine0Fix1
def cardinalityElevenReplayNine0Fix26 : List (ℕ×Bool) := (7,true) :: cardinalityElevenReplayNine0Fix0
def cardinalityElevenReplayNine0Wires26_0 : List (ℕ×MaskRewire 11) := [
  (25,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (26,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (28,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (41,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (42,[2, 0, 1, 3, 7, 4, 6, 8, 5, 9, 10]),
  (44,[2, 1, 0, 4, 8, 3, 7, 5, 6, 9, 10]),
  (49,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires26_1 : List (ℕ×MaskRewire 11) := [
  (50,[2, 0, 1, 7, 3, 4, 8, 6, 5, 9, 10]),
  (52,[2, 1, 0, 7, 4, 3, 8, 5, 6, 9, 10]),
  (73,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (74,[2, 0, 1, 3, 7, 8, 4, 6, 5, 9, 10]),
  (76,[2, 1, 0, 3, 8, 7, 4, 5, 6, 9, 10]),
  (81,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (82,[2, 0, 1, 7, 3, 8, 4, 6, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires26_2 : List (ℕ×MaskRewire 11) := [
  (84,[2, 1, 0, 7, 3, 8, 4, 5, 6, 9, 10]),
  (97,[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10]),
  (98,[1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 10]),
  (100,[2, 1, 0, 7, 8, 3, 4, 5, 6, 9, 10]),
  (137,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (138,[2, 0, 1, 3, 7, 8, 6, 4, 5, 9, 10]),
  (140,[2, 1, 0, 3, 7, 8, 6, 4, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires26_3 : List (ℕ×MaskRewire 11) := [
  (145,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (146,[2, 0, 1, 7, 3, 8, 6, 4, 5, 9, 10]),
  (148,[2, 1, 0, 7, 3, 8, 6, 4, 5, 9, 10]),
  (161,[0, 1, 2, 7, 8, 4, 6, 3, 5, 9, 10]),
  (162,[2, 0, 1, 8, 7, 3, 6, 4, 5, 9, 10]),
  (164,[2, 1, 0, 7, 8, 3, 5, 4, 6, 9, 10]),
  (193,[0, 1, 2, 7, 8, 5, 4, 3, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires26_4 : List (ℕ×MaskRewire 11) := [
  (194,[1, 0, 2, 7, 8, 5, 4, 3, 6, 9, 10]),
  (196,[2, 1, 0, 7, 8, 5, 4, 3, 6, 9, 10]),
  (265,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10]),
  (266,[1, 0, 2, 3, 8, 5, 6, 7, 4, 9, 10]),
  (268,[2, 1, 0, 3, 8, 5, 6, 7, 4, 9, 10]),
  (273,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10]),
  (274,[2, 0, 1, 7, 3, 8, 6, 5, 4, 9, 10])]
def cardinalityElevenReplayNine0Wires26_5 : List (ℕ×MaskRewire 11) := [
  (276,[2, 1, 0, 7, 3, 8, 6, 5, 4, 9, 10]),
  (289,[0, 1, 2, 5, 8, 3, 6, 7, 4, 9, 10]),
  (290,[2, 0, 1, 7, 8, 3, 6, 5, 4, 9, 10]),
  (292,[2, 1, 0, 7, 8, 3, 6, 5, 4, 9, 10]),
  (321,[0, 1, 2, 6, 8, 5, 3, 7, 4, 9, 10]),
  (322,[2, 0, 1, 5, 7, 8, 4, 6, 3, 9, 10]),
  (324,[2, 1, 0, 7, 8, 6, 4, 5, 3, 9, 10])]
def cardinalityElevenReplayNine0Wires26_6 : List (ℕ×MaskRewire 11) := [
  (385,[0, 1, 2, 7, 8, 5, 6, 3, 4, 9, 10]),
  (386,[1, 0, 2, 7, 8, 5, 6, 3, 4, 9, 10]),
  (388,[2, 1, 0, 7, 8, 5, 6, 3, 4, 9, 10])]
def cardinalityElevenReplayNine0Wires26 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires26_0 ++ cardinalityElevenReplayNine0Wires26_1 ++ cardinalityElevenReplayNine0Wires26_2 ++ cardinalityElevenReplayNine0Wires26_3 ++ cardinalityElevenReplayNine0Wires26_4 ++ cardinalityElevenReplayNine0Wires26_5 ++ cardinalityElevenReplayNine0Wires26_6
def cardinalityElevenReplayNine0Fix27 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires26.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix26
def cardinalityElevenReplayNine0Wires27_0 : List (ℕ×MaskRewire 11) := [
  (56,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (88,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (104,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (112,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (152,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (168,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (176,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires27_1 : List (ℕ×MaskRewire 11) := [
  (200,[0, 1, 2, 3, 7, 8, 5, 4, 6, 9, 10]),
  (208,[0, 1, 2, 7, 3, 8, 5, 4, 6, 9, 10]),
  (224,[0, 1, 2, 8, 7, 3, 5, 4, 6, 9, 10]),
  (280,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10]),
  (296,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10]),
  (304,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10]),
  (328,[0, 1, 2, 3, 6, 8, 4, 7, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires27_2 : List (ℕ×MaskRewire 11) := [
  (336,[0, 1, 2, 6, 4, 8, 3, 7, 5, 9, 10]),
  (352,[0, 1, 2, 8, 7, 3, 5, 6, 4, 9, 10]),
  (392,[0, 1, 2, 3, 7, 8, 6, 4, 5, 9, 10]),
  (400,[0, 1, 2, 7, 4, 8, 6, 3, 5, 9, 10]),
  (416,[0, 1, 2, 8, 7, 3, 6, 4, 5, 9, 10]),
  (448,[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires27 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires27_0 ++ cardinalityElevenReplayNine0Wires27_1 ++ cardinalityElevenReplayNine0Wires27_2
def cardinalityElevenReplayNine0Fix28 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires27.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix27
def cardinalityElevenReplayNine0Wires28_0 : List (ℕ×MaskRewire 11) := [
  (11,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (13,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (19,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (21,[0, 2, 1, 8, 3, 5, 6, 7, 4, 9, 10]),
  (22,[2, 0, 1, 8, 3, 5, 6, 4, 7, 9, 10]),
  (35,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires28_1 : List (ℕ×MaskRewire 11) := [
  (37,[0, 2, 1, 8, 4, 3, 6, 7, 5, 9, 10]),
  (38,[2, 0, 1, 8, 4, 3, 6, 5, 7, 9, 10]),
  (67,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (69,[0, 2, 1, 8, 4, 5, 3, 7, 6, 9, 10]),
  (70,[2, 0, 1, 8, 4, 5, 3, 6, 7, 9, 10]),
  (131,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (133,[0, 2, 1, 8, 4, 5, 6, 3, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires28_2 : List (ℕ×MaskRewire 11) := [
  (134,[2, 0, 1, 8, 4, 5, 6, 3, 7, 9, 10]),
  (259,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10]),
  (261,[0, 2, 1, 8, 4, 5, 6, 7, 3, 9, 10]),
  (262,[2, 1, 0, 8, 4, 5, 6, 7, 3, 9, 10])]
def cardinalityElevenReplayNine0Wires28 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires28_0 ++ cardinalityElevenReplayNine0Wires28_1 ++ cardinalityElevenReplayNine0Wires28_2
def cardinalityElevenReplayNine0Fix29 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires28.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix28
def cardinalityElevenReplayNine0Wires29_0 : List (ℕ×MaskRewire 11) := [
  (1544,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1552,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (1568,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (1600,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (1664,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (1792,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10])]
def cardinalityElevenReplayNine0Wires29 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires29_0
def cardinalityElevenReplayNine0Fix30 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires29.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix29
def cardinalityElevenReplayNine0Wires30_0 : List (ℕ×MaskRewire 11) := [
  (1537,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1538,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1540,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires30 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires30_0
def cardinalityElevenReplayNine0Fix31 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires30.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix30
def cardinalityElevenReplayNine0Wires31_0 : List (ℕ×MaskRewire 11) := [
  (57,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (58,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (60,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (89,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (90,[2, 0, 1, 5, 4, 6, 3, 8, 7, 9, 10]),
  (92,[2, 1, 0, 5, 4, 6, 3, 8, 7, 9, 10]),
  (105,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires31_1 : List (ℕ×MaskRewire 11) := [
  (106,[2, 0, 1, 5, 6, 4, 3, 8, 7, 9, 10]),
  (108,[2, 1, 0, 4, 7, 3, 5, 6, 8, 9, 10]),
  (113,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (114,[2, 0, 1, 6, 4, 5, 3, 8, 7, 9, 10]),
  (116,[2, 1, 0, 8, 4, 3, 5, 6, 7, 9, 10]),
  (153,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (154,[2, 0, 1, 5, 4, 6, 8, 3, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires31_2 : List (ℕ×MaskRewire 11) := [
  (156,[2, 1, 0, 3, 4, 8, 6, 5, 7, 9, 10]),
  (169,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (170,[2, 0, 1, 5, 6, 4, 8, 3, 7, 9, 10]),
  (172,[2, 1, 0, 4, 7, 3, 6, 5, 8, 9, 10]),
  (177,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (178,[2, 0, 1, 8, 4, 3, 6, 5, 7, 9, 10]),
  (180,[2, 1, 0, 8, 4, 3, 6, 5, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires31_3 : List (ℕ×MaskRewire 11) := [
  (201,[0, 1, 2, 3, 7, 8, 5, 4, 6, 9, 10]),
  (202,[1, 0, 2, 3, 7, 8, 5, 4, 6, 9, 10]),
  (204,[2, 1, 0, 3, 7, 8, 5, 4, 6, 9, 10]),
  (209,[0, 1, 2, 7, 3, 8, 5, 4, 6, 9, 10]),
  (210,[2, 0, 1, 8, 4, 6, 3, 5, 7, 9, 10]),
  (212,[2, 1, 0, 8, 4, 6, 3, 5, 7, 9, 10]),
  (225,[0, 1, 2, 8, 7, 3, 5, 4, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires31_4 : List (ℕ×MaskRewire 11) := [
  (226,[1, 0, 2, 8, 7, 3, 5, 4, 6, 9, 10]),
  (228,[2, 1, 0, 8, 7, 3, 5, 4, 6, 9, 10]),
  (281,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10]),
  (282,[1, 0, 2, 3, 4, 8, 6, 7, 5, 9, 10]),
  (284,[2, 1, 0, 3, 4, 8, 6, 7, 5, 9, 10]),
  (297,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10]),
  (298,[2, 0, 1, 5, 6, 4, 8, 7, 3, 9, 10])]
def cardinalityElevenReplayNine0Wires31_5 : List (ℕ×MaskRewire 11) := [
  (300,[2, 1, 0, 5, 7, 3, 8, 6, 4, 9, 10]),
  (305,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10]),
  (306,[2, 0, 1, 6, 5, 4, 8, 7, 3, 9, 10]),
  (308,[2, 1, 0, 8, 5, 3, 7, 6, 4, 9, 10]),
  (329,[0, 1, 2, 3, 6, 8, 4, 7, 5, 9, 10]),
  (330,[2, 0, 1, 5, 7, 6, 3, 8, 4, 9, 10]),
  (332,[2, 1, 0, 3, 7, 8, 5, 6, 4, 9, 10])]
def cardinalityElevenReplayNine0Wires31_6 : List (ℕ×MaskRewire 11) := [
  (337,[0, 1, 2, 6, 4, 8, 3, 7, 5, 9, 10]),
  (338,[2, 0, 1, 7, 4, 6, 3, 8, 5, 9, 10]),
  (340,[2, 1, 0, 8, 3, 7, 5, 6, 4, 9, 10]),
  (353,[0, 1, 2, 8, 7, 3, 5, 6, 4, 9, 10]),
  (354,[1, 0, 2, 8, 7, 3, 5, 6, 4, 9, 10]),
  (356,[2, 1, 0, 8, 7, 3, 5, 6, 4, 9, 10]),
  (393,[0, 1, 2, 3, 7, 8, 6, 4, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires31_7 : List (ℕ×MaskRewire 11) := [
  (394,[1, 0, 2, 3, 7, 8, 6, 4, 5, 9, 10]),
  (396,[2, 1, 0, 3, 7, 8, 6, 4, 5, 9, 10]),
  (401,[0, 1, 2, 7, 4, 8, 6, 3, 5, 9, 10]),
  (402,[2, 0, 1, 7, 4, 6, 8, 3, 5, 9, 10]),
  (404,[2, 1, 0, 8, 3, 7, 6, 5, 4, 9, 10]),
  (417,[0, 1, 2, 8, 7, 3, 6, 4, 5, 9, 10]),
  (418,[2, 0, 1, 8, 7, 3, 6, 5, 4, 9, 10])]
def cardinalityElevenReplayNine0Wires31_8 : List (ℕ×MaskRewire 11) := [
  (420,[2, 1, 0, 8, 7, 3, 6, 5, 4, 9, 10]),
  (449,[0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10]),
  (450,[2, 0, 1, 7, 8, 6, 4, 3, 5, 9, 10]),
  (452,[2, 1, 0, 8, 7, 6, 5, 3, 4, 9, 10])]
def cardinalityElevenReplayNine0Wires31 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires31_0 ++ cardinalityElevenReplayNine0Wires31_1 ++ cardinalityElevenReplayNine0Wires31_2 ++ cardinalityElevenReplayNine0Wires31_3 ++ cardinalityElevenReplayNine0Wires31_4 ++ cardinalityElevenReplayNine0Wires31_5 ++ cardinalityElevenReplayNine0Wires31_6 ++ cardinalityElevenReplayNine0Wires31_7 ++ cardinalityElevenReplayNine0Wires31_8
def cardinalityElevenReplayNine0Fix32 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires31.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix31
def cardinalityElevenReplayNine0Wires32_0 : List (ℕ×MaskRewire 11) := [
  (27,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (29,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (30,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (43,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (45,[0, 2, 1, 4, 8, 3, 7, 5, 6, 9, 10]),
  (46,[2, 0, 1, 3, 7, 4, 6, 8, 5, 9, 10]),
  (51,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires32_1 : List (ℕ×MaskRewire 11) := [
  (53,[0, 2, 1, 7, 4, 3, 8, 5, 6, 9, 10]),
  (54,[2, 0, 1, 7, 3, 4, 8, 6, 5, 9, 10]),
  (75,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (77,[0, 2, 1, 3, 8, 7, 4, 5, 6, 9, 10]),
  (78,[2, 0, 1, 3, 7, 8, 4, 6, 5, 9, 10]),
  (83,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (85,[0, 2, 1, 7, 3, 8, 4, 5, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires32_2 : List (ℕ×MaskRewire 11) := [
  (86,[2, 0, 1, 7, 3, 8, 4, 6, 5, 9, 10]),
  (99,[0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10]),
  (101,[0, 2, 1, 7, 8, 3, 4, 5, 6, 9, 10]),
  (102,[2, 1, 0, 7, 8, 3, 4, 5, 6, 9, 10]),
  (139,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (141,[0, 2, 1, 3, 7, 8, 6, 4, 5, 9, 10]),
  (142,[2, 0, 1, 3, 7, 8, 6, 4, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires32_3 : List (ℕ×MaskRewire 11) := [
  (147,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (149,[0, 2, 1, 7, 3, 8, 6, 4, 5, 9, 10]),
  (150,[2, 0, 1, 7, 3, 8, 6, 4, 5, 9, 10]),
  (163,[0, 1, 2, 7, 8, 4, 6, 3, 5, 9, 10]),
  (165,[0, 2, 1, 7, 8, 3, 5, 4, 6, 9, 10]),
  (166,[2, 0, 1, 8, 7, 3, 6, 4, 5, 9, 10]),
  (195,[0, 1, 2, 7, 8, 5, 4, 3, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires32_4 : List (ℕ×MaskRewire 11) := [
  (197,[0, 2, 1, 7, 8, 5, 4, 3, 6, 9, 10]),
  (198,[2, 1, 0, 7, 8, 5, 4, 3, 6, 9, 10]),
  (267,[0, 1, 2, 3, 8, 5, 6, 7, 4, 9, 10]),
  (269,[0, 2, 1, 3, 8, 5, 6, 7, 4, 9, 10]),
  (270,[2, 1, 0, 3, 8, 5, 6, 7, 4, 9, 10]),
  (275,[0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10]),
  (277,[0, 2, 1, 7, 3, 8, 6, 5, 4, 9, 10])]
def cardinalityElevenReplayNine0Wires32_5 : List (ℕ×MaskRewire 11) := [
  (278,[2, 0, 1, 7, 3, 8, 6, 5, 4, 9, 10]),
  (291,[0, 1, 2, 5, 8, 3, 6, 7, 4, 9, 10]),
  (293,[0, 2, 1, 7, 8, 3, 6, 5, 4, 9, 10]),
  (294,[2, 0, 1, 7, 8, 3, 6, 5, 4, 9, 10]),
  (323,[0, 1, 2, 6, 8, 5, 3, 7, 4, 9, 10]),
  (325,[0, 2, 1, 7, 8, 6, 4, 5, 3, 9, 10]),
  (326,[2, 0, 1, 5, 7, 8, 4, 6, 3, 9, 10])]
def cardinalityElevenReplayNine0Wires32_6 : List (ℕ×MaskRewire 11) := [
  (387,[0, 1, 2, 7, 8, 5, 6, 3, 4, 9, 10]),
  (389,[0, 2, 1, 7, 8, 5, 6, 3, 4, 9, 10]),
  (390,[2, 1, 0, 7, 8, 5, 6, 3, 4, 9, 10])]
def cardinalityElevenReplayNine0Wires32 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires32_0 ++ cardinalityElevenReplayNine0Wires32_1 ++ cardinalityElevenReplayNine0Wires32_2 ++ cardinalityElevenReplayNine0Wires32_3 ++ cardinalityElevenReplayNine0Wires32_4 ++ cardinalityElevenReplayNine0Wires32_5 ++ cardinalityElevenReplayNine0Wires32_6
def cardinalityElevenReplayNine0Fix33 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires32.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix32
def cardinalityElevenReplayNine0Fix34 : List (ℕ×Bool) := (27,true) :: cardinalityElevenReplayNine0Fix32
def cardinalityElevenReplayNine0Fix35 : List (ℕ×Bool) := (57,true) :: cardinalityElevenReplayNine0Fix31
def cardinalityElevenReplayNine0Fix36 : List (ℕ×Bool) := (1537,true) :: cardinalityElevenReplayNine0Fix30
def cardinalityElevenReplayNine0Fix37 : List (ℕ×Bool) := (1544,true) :: cardinalityElevenReplayNine0Fix29
def cardinalityElevenReplayNine0Fix38 : List (ℕ×Bool) := (11,true) :: cardinalityElevenReplayNine0Fix28
def cardinalityElevenReplayNine0Fix39 : List (ℕ×Bool) := (56,true) :: cardinalityElevenReplayNine0Fix27
def cardinalityElevenReplayNine0Wires39_0 : List (ℕ×MaskRewire 11) := [
  (67,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (131,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (133,[0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10]),
  (134,[2, 0, 1, 3, 4, 5, 8, 6, 7, 9, 10]),
  (259,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires39_1 : List (ℕ×MaskRewire 11) := [
  (261,[0, 2, 1, 3, 4, 5, 8, 7, 6, 9, 10]),
  (262,[2, 1, 0, 3, 4, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires39 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires39_0 ++ cardinalityElevenReplayNine0Wires39_1
def cardinalityElevenReplayNine0Fix40 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires39.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix39
def cardinalityElevenReplayNine0Wires40_0 : List (ℕ×MaskRewire 11) := [
  (11,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (13,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (19,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (21,[0, 2, 1, 5, 3, 4, 6, 7, 8, 9, 10]),
  (22,[2, 0, 1, 5, 3, 4, 6, 7, 8, 9, 10]),
  (35,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires40_1 : List (ℕ×MaskRewire 11) := [
  (37,[0, 2, 1, 5, 4, 3, 6, 7, 8, 9, 10]),
  (38,[2, 1, 0, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires40 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires40_0 ++ cardinalityElevenReplayNine0Wires40_1
def cardinalityElevenReplayNine0Fix41 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires40.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix40
def cardinalityElevenReplayNine0Wires41_0 : List (ℕ×MaskRewire 11) := [
  (88,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (104,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (112,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (152,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (168,[0, 1, 2, 3, 5, 4, 8, 6, 7, 9, 10]),
  (176,[0, 1, 2, 5, 3, 4, 8, 6, 7, 9, 10]),
  (280,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires41_1 : List (ℕ×MaskRewire 11) := [
  (296,[0, 1, 2, 3, 5, 4, 8, 7, 6, 9, 10]),
  (304,[0, 1, 2, 5, 4, 3, 8, 7, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires41 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires41_0 ++ cardinalityElevenReplayNine0Wires41_1
def cardinalityElevenReplayNine0Fix42 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires41.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix41
def cardinalityElevenReplayNine0Wires42_0 : List (ℕ×MaskRewire 11) := [
  (200,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (208,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (224,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (328,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (336,[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10]),
  (352,[0, 1, 2, 5, 4, 3, 6, 8, 7, 9, 10]),
  (392,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires42_1 : List (ℕ×MaskRewire 11) := [
  (400,[0, 1, 2, 5, 3, 4, 8, 6, 7, 9, 10]),
  (416,[0, 1, 2, 5, 4, 3, 8, 6, 7, 9, 10])]
def cardinalityElevenReplayNine0Wires42 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires42_0 ++ cardinalityElevenReplayNine0Wires42_1
def cardinalityElevenReplayNine0Fix43 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires42.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix42
def cardinalityElevenReplayNine0Wires43_0 : List (ℕ×MaskRewire 11) := [
  (1537,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1538,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1540,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires43 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires43_0
def cardinalityElevenReplayNine0Fix44 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires43.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix43
def cardinalityElevenReplayNine0Wires44_0 : List (ℕ×MaskRewire 11) := [
  (1544,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1552,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (1568,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine0Wires44 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires44_0
def cardinalityElevenReplayNine0Fix45 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires44.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix44
def cardinalityElevenReplayNine0Wires45_0 : List (ℕ×MaskRewire 11) := [
  (1600,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1664,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (1792,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires45 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires45_0
def cardinalityElevenReplayNine0Fix46 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires45.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix45
def cardinalityElevenReplayNine0Fix47 : List (ℕ×Bool) := (1600,true) :: cardinalityElevenReplayNine0Fix45
def cardinalityElevenReplayNine0Fix48 : List (ℕ×Bool) := (1544,true) :: cardinalityElevenReplayNine0Fix44
def cardinalityElevenReplayNine0Fix49 : List (ℕ×Bool) := (1537,true) :: cardinalityElevenReplayNine0Fix43
def cardinalityElevenReplayNine0Fix50 : List (ℕ×Bool) := (200,true) :: cardinalityElevenReplayNine0Fix42
def cardinalityElevenReplayNine0Fix51 : List (ℕ×Bool) := (88,true) :: cardinalityElevenReplayNine0Fix41
def cardinalityElevenReplayNine0Fix52 : List (ℕ×Bool) := (11,true) :: cardinalityElevenReplayNine0Fix40
def cardinalityElevenReplayNine0Fix53 : List (ℕ×Bool) := (67,true) :: cardinalityElevenReplayNine0Fix39
def cardinalityElevenReplayNine0Fix54 : List (ℕ×Bool) := (25,true) :: cardinalityElevenReplayNine0Fix26
def cardinalityElevenReplayNine0Wires54_0 : List (ℕ×MaskRewire 11) := [
  (42,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (44,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (50,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (52,[0, 2, 1, 4, 3, 5, 6, 8, 7, 9, 10]),
  (74,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (76,[0, 2, 1, 3, 4, 8, 5, 6, 7, 9, 10]),
  (82,[0, 1, 2, 4, 3, 8, 5, 7, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires54_1 : List (ℕ×MaskRewire 11) := [
  (84,[0, 2, 1, 4, 3, 8, 5, 6, 7, 9, 10]),
  (138,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (140,[0, 2, 1, 3, 4, 8, 6, 5, 7, 9, 10]),
  (146,[0, 1, 2, 4, 3, 8, 6, 5, 7, 9, 10]),
  (148,[0, 2, 1, 4, 3, 8, 6, 5, 7, 9, 10]),
  (266,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10]),
  (268,[0, 2, 1, 3, 4, 8, 6, 7, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires54_2 : List (ℕ×MaskRewire 11) := [
  (274,[0, 1, 2, 4, 3, 8, 6, 7, 5, 9, 10]),
  (276,[0, 2, 1, 4, 3, 8, 6, 7, 5, 9, 10])]
def cardinalityElevenReplayNine0Wires54 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires54_0 ++ cardinalityElevenReplayNine0Wires54_1 ++ cardinalityElevenReplayNine0Wires54_2
def cardinalityElevenReplayNine0Fix55 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires54.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix54
def cardinalityElevenReplayNine0Wires55_0 : List (ℕ×MaskRewire 11) := [
  (104,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (112,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (168,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (176,[0, 1, 2, 4, 3, 6, 8, 5, 7, 9, 10]),
  (200,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (208,[0, 1, 2, 4, 3, 7, 6, 5, 8, 9, 10]),
  (296,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires55_1 : List (ℕ×MaskRewire 11) := [
  (304,[0, 1, 2, 4, 3, 5, 8, 7, 6, 9, 10]),
  (328,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10]),
  (336,[0, 1, 2, 4, 3, 7, 5, 8, 6, 9, 10]),
  (392,[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (400,[0, 1, 2, 4, 3, 7, 8, 5, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires55 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires55_0 ++ cardinalityElevenReplayNine0Wires55_1
def cardinalityElevenReplayNine0Fix56 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires55.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix55
def cardinalityElevenReplayNine0Wires56_0 : List (ℕ×MaskRewire 11) := [
  (98,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (100,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (162,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (164,[0, 2, 1, 3, 4, 6, 8, 5, 7, 9, 10]),
  (194,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (196,[0, 2, 1, 3, 4, 7, 6, 5, 8, 9, 10]),
  (290,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires56_1 : List (ℕ×MaskRewire 11) := [
  (292,[0, 2, 1, 3, 4, 5, 8, 7, 6, 9, 10]),
  (322,[0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10]),
  (324,[0, 2, 1, 3, 4, 7, 5, 8, 6, 9, 10]),
  (386,[0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (388,[0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10])]
def cardinalityElevenReplayNine0Wires56 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine0Wires56_0 ++ cardinalityElevenReplayNine0Wires56_1
def cardinalityElevenReplayNine0Fix57 : List (ℕ×Bool) := (cardinalityElevenReplayNine0Wires56.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine0Fix56
def cardinalityElevenReplayNine0Fix58 : List (ℕ×Bool) := (98,true) :: cardinalityElevenReplayNine0Fix56
def cardinalityElevenReplayNine0Fix59 : List (ℕ×Bool) := (104,true) :: cardinalityElevenReplayNine0Fix55
def cardinalityElevenReplayNine0Fix60 : List (ℕ×Bool) := (42,true) :: cardinalityElevenReplayNine0Fix54

end UnionClosedBoundary.FiniteMask
