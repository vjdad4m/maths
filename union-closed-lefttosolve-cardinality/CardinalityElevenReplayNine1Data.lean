import CardinalityOrbitSortedCheck
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityElevenReplayNine1Shape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 2)]
def cardinalityElevenReplayNine1Slots : ℕ := 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448278300006023525235818931516985693761426282609561747006164848926714088127836572576252620557756753942332799609231914344047352333747670759853778608467005904185164048644914752173269235322888940708866314408543991321055303587696412253024155415125920154482576544170713412926568124814424763194560699405574545781726415468811818846663614573740627982152542903112662698972367522073987059720652602777784678014243974611978098113320661646617580427853314466256353662326115033213057
theorem cardinalityElevenReplayNine1Slots_ok : binaryLPSlots 11 cardinalityElevenReplayNine1Shape cardinalityElevenReplayNine1Slots := by decide +kernel
def cardinalityElevenReplayNine1Fix0 : List (ℕ×Bool) := []
def cardinalityElevenReplayNine1Wires0_0 : List (ℕ×MaskRewire 11) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (14,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (21,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (22,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires0_1 : List (ℕ×MaskRewire 11) := [
  (25,[0, 6, 7, 2, 1, 3, 4, 5, 8, 9, 10]),
  (26,[6, 0, 7, 2, 1, 3, 4, 5, 8, 9, 10]),
  (28,[7, 6, 0, 2, 1, 3, 4, 5, 8, 9, 10]),
  (35,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10]),
  (37,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (38,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (41,[0, 6, 7, 1, 4, 2, 3, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires0_2 : List (ℕ×MaskRewire 11) := [
  (42,[5, 0, 7, 2, 3, 1, 4, 6, 8, 9, 10]),
  (44,[5, 6, 0, 2, 3, 1, 4, 7, 8, 9, 10]),
  (49,[0, 6, 7, 3, 1, 2, 4, 5, 8, 9, 10]),
  (50,[6, 0, 7, 3, 1, 2, 4, 5, 8, 9, 10]),
  (52,[7, 6, 0, 3, 1, 2, 4, 5, 8, 9, 10]),
  (56,[3, 6, 7, 0, 1, 2, 4, 5, 8, 9, 10]),
  (67,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires0_3 : List (ℕ×MaskRewire 11) := [
  (69,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10]),
  (70,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10]),
  (73,[0, 6, 7, 2, 4, 5, 1, 3, 8, 9, 10]),
  (74,[5, 0, 6, 2, 3, 4, 1, 7, 8, 9, 10]),
  (76,[5, 6, 0, 2, 3, 4, 1, 7, 8, 9, 10]),
  (81,[0, 6, 7, 3, 2, 5, 1, 4, 8, 9, 10]),
  (82,[5, 0, 6, 3, 2, 4, 1, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires0_4 : List (ℕ×MaskRewire 11) := [
  (84,[5, 6, 0, 3, 2, 4, 1, 7, 8, 9, 10]),
  (88,[4, 6, 7, 2, 1, 3, 0, 5, 8, 9, 10]),
  (97,[0, 6, 7, 3, 4, 2, 1, 5, 8, 9, 10]),
  (98,[6, 0, 7, 3, 4, 2, 1, 5, 8, 9, 10]),
  (100,[7, 6, 0, 3, 4, 2, 1, 5, 8, 9, 10]),
  (104,[3, 6, 7, 0, 4, 2, 1, 5, 8, 9, 10]),
  (112,[4, 6, 7, 3, 0, 2, 1, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires0_5 : List (ℕ×MaskRewire 11) := [
  (131,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10]),
  (133,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10]),
  (134,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10]),
  (137,[0, 3, 7, 1, 4, 5, 6, 2, 8, 9, 10]),
  (138,[3, 1, 7, 0, 4, 5, 6, 2, 8, 9, 10]),
  (140,[5, 6, 1, 2, 7, 3, 4, 0, 8, 9, 10]),
  (145,[0, 4, 7, 3, 1, 5, 6, 2, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires0_6 : List (ℕ×MaskRewire 11) := [
  (146,[4, 1, 7, 3, 0, 5, 6, 2, 8, 9, 10]),
  (148,[5, 6, 2, 7, 1, 3, 4, 0, 8, 9, 10]),
  (152,[5, 6, 7, 2, 1, 3, 4, 0, 8, 9, 10]),
  (161,[0, 5, 7, 3, 4, 1, 6, 2, 8, 9, 10]),
  (162,[5, 1, 7, 3, 4, 0, 6, 2, 8, 9, 10]),
  (164,[5, 6, 2, 7, 3, 1, 4, 0, 8, 9, 10]),
  (168,[5, 6, 7, 2, 3, 1, 4, 0, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires0_7 : List (ℕ×MaskRewire 11) := [
  (176,[5, 6, 7, 3, 1, 2, 4, 0, 8, 9, 10]),
  (193,[0, 6, 7, 3, 4, 5, 1, 2, 8, 9, 10]),
  (194,[6, 1, 7, 3, 4, 5, 0, 2, 8, 9, 10]),
  (196,[7, 6, 0, 3, 4, 5, 1, 2, 8, 9, 10]),
  (200,[3, 6, 7, 0, 4, 5, 1, 2, 8, 9, 10]),
  (208,[4, 6, 7, 3, 0, 5, 1, 2, 8, 9, 10]),
  (224,[5, 6, 7, 3, 4, 0, 1, 2, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires0 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires0_0 ++ cardinalityElevenReplayNine1Wires0_1 ++ cardinalityElevenReplayNine1Wires0_2 ++ cardinalityElevenReplayNine1Wires0_3 ++ cardinalityElevenReplayNine1Wires0_4 ++ cardinalityElevenReplayNine1Wires0_5 ++ cardinalityElevenReplayNine1Wires0_6 ++ cardinalityElevenReplayNine1Wires0_7
def cardinalityElevenReplayNine1Fix1 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires0.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix0
def cardinalityElevenReplayNine1Wires1_0 : List (ℕ×MaskRewire 11) := [
  (515,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (517,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (518,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (521,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (522,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (524,[6, 7, 0, 1, 2, 3, 4, 5, 8, 9, 10]),
  (529,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires1_1 : List (ℕ×MaskRewire 11) := [
  (530,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (532,[6, 7, 1, 3, 0, 2, 4, 5, 8, 9, 10]),
  (536,[6, 7, 2, 1, 0, 3, 4, 5, 8, 9, 10]),
  (545,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (546,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (548,[6, 7, 0, 3, 4, 1, 2, 5, 8, 9, 10]),
  (552,[6, 7, 2, 0, 4, 1, 3, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires1_2 : List (ℕ×MaskRewire 11) := [
  (560,[6, 7, 2, 3, 0, 1, 4, 5, 8, 9, 10]),
  (577,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10]),
  (578,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10]),
  (580,[6, 7, 1, 3, 4, 5, 0, 2, 8, 9, 10]),
  (584,[6, 7, 2, 1, 4, 5, 0, 3, 8, 9, 10]),
  (592,[6, 7, 2, 3, 1, 5, 0, 4, 8, 9, 10]),
  (608,[6, 7, 2, 3, 4, 1, 0, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires1_3 : List (ℕ×MaskRewire 11) := [
  (641,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10]),
  (642,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10]),
  (644,[2, 7, 0, 3, 4, 5, 6, 1, 8, 9, 10]),
  (648,[3, 7, 2, 0, 4, 5, 6, 1, 8, 9, 10]),
  (656,[4, 7, 2, 3, 0, 5, 6, 1, 8, 9, 10]),
  (672,[5, 7, 2, 3, 4, 0, 6, 1, 8, 9, 10]),
  (704,[6, 7, 2, 3, 4, 5, 0, 1, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires1_4 : List (ℕ×MaskRewire 11) := [
  (1027,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1029,[1, 7, 0, 6, 2, 3, 4, 5, 8, 10, 9]),
  (1030,[6, 1, 0, 7, 2, 3, 4, 5, 8, 10, 9]),
  (1033,[0, 7, 6, 1, 2, 3, 4, 5, 8, 10, 9]),
  (1034,[6, 0, 7, 1, 2, 3, 4, 5, 8, 10, 9]),
  (1036,[6, 7, 0, 1, 2, 3, 4, 5, 8, 10, 9]),
  (1041,[0, 2, 3, 5, 1, 4, 6, 7, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires1_5 : List (ℕ×MaskRewire 11) := [
  (1042,[6, 1, 3, 5, 0, 2, 4, 7, 8, 10, 9]),
  (1044,[6, 7, 0, 2, 1, 3, 4, 5, 8, 10, 9]),
  (1048,[6, 7, 2, 1, 0, 3, 4, 5, 8, 10, 9]),
  (1057,[1, 7, 3, 5, 2, 0, 4, 6, 8, 10, 9]),
  (1058,[6, 1, 3, 5, 2, 0, 4, 7, 8, 10, 9]),
  (1060,[6, 7, 0, 3, 2, 1, 4, 5, 8, 10, 9]),
  (1064,[6, 7, 3, 1, 2, 0, 4, 5, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires1_6 : List (ℕ×MaskRewire 11) := [
  (1072,[6, 7, 2, 3, 0, 1, 4, 5, 8, 10, 9]),
  (1089,[1, 6, 3, 5, 2, 4, 0, 7, 8, 10, 9]),
  (1090,[6, 1, 3, 5, 2, 4, 0, 7, 8, 10, 9]),
  (1092,[6, 7, 0, 4, 2, 3, 1, 5, 8, 10, 9]),
  (1096,[6, 7, 4, 1, 2, 3, 0, 5, 8, 10, 9]),
  (1104,[6, 2, 3, 5, 1, 4, 0, 7, 8, 10, 9]),
  (1120,[6, 7, 2, 3, 4, 1, 0, 5, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires1_7 : List (ℕ×MaskRewire 11) := [
  (1153,[0, 7, 2, 3, 4, 5, 6, 1, 8, 10, 9]),
  (1154,[6, 0, 7, 5, 2, 3, 4, 1, 8, 10, 9]),
  (1156,[6, 7, 0, 5, 2, 3, 4, 1, 8, 10, 9]),
  (1160,[6, 7, 5, 1, 2, 3, 4, 0, 8, 10, 9]),
  (1168,[6, 7, 2, 5, 0, 3, 4, 1, 8, 10, 9]),
  (1184,[6, 7, 3, 5, 2, 0, 4, 1, 8, 10, 9]),
  (1216,[6, 7, 2, 3, 4, 5, 0, 1, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires1 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires1_0 ++ cardinalityElevenReplayNine1Wires1_1 ++ cardinalityElevenReplayNine1Wires1_2 ++ cardinalityElevenReplayNine1Wires1_3 ++ cardinalityElevenReplayNine1Wires1_4 ++ cardinalityElevenReplayNine1Wires1_5 ++ cardinalityElevenReplayNine1Wires1_6 ++ cardinalityElevenReplayNine1Wires1_7
def cardinalityElevenReplayNine1Fix2 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires1.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix1
def cardinalityElevenReplayNine1Wires2_0 : List (ℕ×MaskRewire 11) := [
  (1537,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1538,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1540,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1544,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (1552,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (1568,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (1600,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires2_1 : List (ℕ×MaskRewire 11) := [
  (1664,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires2 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires2_0 ++ cardinalityElevenReplayNine1Wires2_1
def cardinalityElevenReplayNine1Fix3 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires2.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix2
def cardinalityElevenReplayNine1Wires3_0 : List (ℕ×MaskRewire 11) := [
  (1792,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires3 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires3_0
def cardinalityElevenReplayNine1Fix4 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires3.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix3
def cardinalityElevenReplayNine1Wires4_0 : List (ℕ×MaskRewire 11) := [
  (527,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (535,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (539,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (541,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (542,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (551,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (555,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires4_1 : List (ℕ×MaskRewire 11) := [
  (557,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (558,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (563,[0, 1, 6, 7, 2, 3, 4, 5, 8, 9, 10]),
  (565,[0, 6, 1, 7, 2, 3, 4, 5, 8, 9, 10]),
  (566,[6, 1, 0, 7, 2, 3, 4, 5, 8, 9, 10]),
  (569,[0, 7, 6, 1, 2, 3, 4, 5, 8, 9, 10]),
  (570,[7, 1, 6, 0, 2, 3, 4, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires4_2 : List (ℕ×MaskRewire 11) := [
  (572,[4, 5, 3, 0, 1, 2, 7, 6, 8, 9, 10]),
  (583,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (587,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10]),
  (589,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10]),
  (590,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10]),
  (595,[0, 1, 6, 7, 3, 5, 2, 4, 8, 9, 10]),
  (597,[0, 5, 3, 6, 2, 7, 1, 4, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires4_3 : List (ℕ×MaskRewire 11) := [
  (598,[5, 0, 3, 6, 2, 7, 1, 4, 8, 9, 10]),
  (601,[0, 5, 6, 3, 2, 7, 1, 4, 8, 9, 10]),
  (602,[5, 0, 6, 3, 2, 7, 1, 4, 8, 9, 10]),
  (604,[6, 5, 0, 3, 2, 7, 1, 4, 8, 9, 10]),
  (611,[0, 1, 6, 7, 4, 3, 2, 5, 8, 9, 10]),
  (613,[0, 6, 1, 7, 4, 3, 2, 5, 8, 9, 10]),
  (614,[6, 1, 0, 7, 4, 3, 2, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires4_4 : List (ℕ×MaskRewire 11) := [
  (617,[0, 7, 6, 1, 4, 3, 2, 5, 8, 9, 10]),
  (618,[7, 1, 6, 0, 4, 3, 2, 5, 8, 9, 10]),
  (620,[4, 5, 3, 0, 7, 2, 1, 6, 8, 9, 10]),
  (625,[0, 4, 6, 7, 1, 3, 2, 5, 8, 9, 10]),
  (626,[4, 1, 6, 7, 0, 3, 2, 5, 8, 9, 10]),
  (628,[7, 5, 3, 6, 2, 0, 1, 4, 8, 9, 10]),
  (632,[7, 5, 6, 3, 2, 0, 1, 4, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires4_5 : List (ℕ×MaskRewire 11) := [
  (647,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (651,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10]),
  (653,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10]),
  (654,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10]),
  (659,[0, 1, 4, 7, 2, 5, 6, 3, 8, 9, 10]),
  (661,[0, 4, 2, 7, 1, 5, 6, 3, 8, 9, 10]),
  (662,[4, 1, 2, 7, 0, 5, 6, 3, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires4_6 : List (ℕ×MaskRewire 11) := [
  (665,[0, 5, 6, 3, 2, 7, 4, 1, 8, 9, 10]),
  (666,[5, 0, 6, 3, 2, 7, 4, 1, 8, 9, 10]),
  (668,[6, 5, 0, 3, 2, 7, 4, 1, 8, 9, 10]),
  (675,[0, 1, 5, 7, 4, 2, 6, 3, 8, 9, 10]),
  (677,[0, 5, 2, 7, 4, 1, 6, 3, 8, 9, 10]),
  (678,[5, 1, 2, 7, 4, 0, 6, 3, 8, 9, 10]),
  (681,[0, 5, 6, 2, 7, 3, 4, 1, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires4_7 : List (ℕ×MaskRewire 11) := [
  (682,[4, 1, 6, 0, 7, 3, 5, 2, 8, 9, 10]),
  (684,[4, 5, 3, 1, 7, 2, 6, 0, 8, 9, 10]),
  (689,[0, 5, 6, 7, 2, 3, 4, 1, 8, 9, 10]),
  (690,[5, 1, 6, 7, 2, 3, 4, 0, 8, 9, 10]),
  (692,[6, 5, 0, 7, 2, 3, 4, 1, 8, 9, 10]),
  (696,[7, 5, 6, 0, 2, 3, 4, 1, 8, 9, 10]),
  (707,[0, 1, 6, 7, 4, 5, 2, 3, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires4_8 : List (ℕ×MaskRewire 11) := [
  (709,[0, 6, 2, 7, 4, 5, 1, 3, 8, 9, 10]),
  (710,[6, 1, 2, 7, 4, 5, 0, 3, 8, 9, 10]),
  (713,[0, 7, 6, 1, 4, 5, 2, 3, 8, 9, 10]),
  (714,[7, 1, 6, 0, 4, 5, 2, 3, 8, 9, 10]),
  (716,[4, 5, 3, 2, 6, 7, 1, 0, 8, 9, 10]),
  (721,[0, 4, 6, 7, 1, 5, 2, 3, 8, 9, 10]),
  (722,[4, 1, 6, 7, 0, 5, 2, 3, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires4_9 : List (ℕ×MaskRewire 11) := [
  (724,[4, 5, 3, 6, 2, 7, 1, 0, 8, 9, 10]),
  (728,[4, 5, 6, 3, 2, 7, 0, 1, 8, 9, 10]),
  (737,[0, 5, 6, 7, 4, 1, 2, 3, 8, 9, 10]),
  (738,[5, 1, 6, 7, 4, 0, 2, 3, 8, 9, 10]),
  (740,[4, 5, 3, 6, 7, 2, 1, 0, 8, 9, 10]),
  (744,[4, 5, 6, 3, 7, 2, 1, 0, 8, 9, 10]),
  (752,[4, 5, 6, 7, 2, 3, 0, 1, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires4_10 : List (ℕ×MaskRewire 11) := [
  (1039,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1047,[1, 2, 3, 6, 0, 7, 4, 5, 8, 10, 9]),
  (1051,[1, 2, 6, 3, 0, 7, 4, 5, 8, 10, 9]),
  (1053,[2, 5, 3, 0, 1, 4, 7, 6, 8, 10, 9]),
  (1054,[4, 2, 3, 0, 1, 5, 7, 6, 8, 10, 9]),
  (1063,[1, 2, 0, 7, 5, 3, 4, 6, 8, 10, 9]),
  (1067,[1, 2, 6, 3, 7, 0, 4, 5, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires4_11 : List (ℕ×MaskRewire 11) := [
  (1069,[1, 5, 3, 0, 4, 2, 7, 6, 8, 10, 9]),
  (1070,[4, 1, 3, 0, 5, 2, 7, 6, 8, 10, 9]),
  (1075,[0, 1, 6, 7, 2, 3, 4, 5, 8, 10, 9]),
  (1077,[0, 5, 3, 4, 1, 2, 7, 6, 8, 10, 9]),
  (1078,[4, 0, 3, 5, 1, 2, 7, 6, 8, 10, 9]),
  (1081,[3, 5, 4, 0, 1, 2, 7, 6, 8, 10, 9]),
  (1082,[4, 3, 5, 0, 1, 2, 7, 6, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires4_12 : List (ℕ×MaskRewire 11) := [
  (1084,[4, 5, 3, 0, 1, 2, 7, 6, 8, 10, 9]),
  (1095,[1, 2, 0, 7, 5, 4, 3, 6, 8, 10, 9]),
  (1099,[0, 2, 6, 3, 4, 7, 1, 5, 8, 10, 9]),
  (1101,[2, 5, 3, 0, 7, 6, 1, 4, 8, 10, 9]),
  (1102,[4, 2, 3, 0, 7, 6, 1, 5, 8, 10, 9]),
  (1107,[3, 2, 6, 7, 0, 4, 1, 5, 8, 10, 9]),
  (1109,[0, 5, 3, 6, 2, 7, 1, 4, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires4_13 : List (ℕ×MaskRewire 11) := [
  (1110,[4, 2, 3, 7, 0, 6, 1, 5, 8, 10, 9]),
  (1113,[0, 5, 6, 3, 2, 7, 1, 4, 8, 10, 9]),
  (1114,[4, 2, 6, 3, 0, 7, 1, 5, 8, 10, 9]),
  (1116,[4, 5, 3, 0, 1, 7, 2, 6, 8, 10, 9]),
  (1123,[0, 1, 6, 7, 4, 3, 2, 5, 8, 10, 9]),
  (1125,[1, 4, 0, 7, 5, 3, 2, 6, 8, 10, 9]),
  (1126,[4, 2, 0, 7, 6, 3, 1, 5, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires4_14 : List (ℕ×MaskRewire 11) := [
  (1129,[2, 5, 6, 0, 7, 3, 1, 4, 8, 10, 9]),
  (1130,[4, 2, 6, 0, 7, 3, 1, 5, 8, 10, 9]),
  (1132,[4, 5, 3, 0, 7, 2, 1, 6, 8, 10, 9]),
  (1137,[2, 5, 6, 7, 0, 3, 1, 4, 8, 10, 9]),
  (1138,[4, 2, 6, 7, 0, 3, 1, 5, 8, 10, 9]),
  (1140,[4, 5, 3, 7, 1, 2, 0, 6, 8, 10, 9]),
  (1144,[4, 5, 7, 0, 1, 2, 3, 6, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires4_15 : List (ℕ×MaskRewire 11) := [
  (1159,[0, 1, 2, 7, 4, 5, 6, 3, 8, 10, 9]),
  (1163,[1, 2, 6, 3, 5, 7, 4, 0, 8, 10, 9]),
  (1165,[1, 5, 3, 0, 4, 6, 7, 2, 8, 10, 9]),
  (1166,[4, 1, 3, 0, 5, 6, 7, 2, 8, 10, 9]),
  (1171,[1, 2, 6, 5, 0, 7, 4, 3, 8, 10, 9]),
  (1173,[0, 5, 3, 4, 1, 6, 7, 2, 8, 10, 9]),
  (1174,[4, 0, 3, 5, 1, 6, 7, 2, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires4_16 : List (ℕ×MaskRewire 11) := [
  (1177,[0, 5, 6, 3, 2, 7, 4, 1, 8, 10, 9]),
  (1178,[4, 3, 5, 0, 1, 6, 7, 2, 8, 10, 9]),
  (1180,[4, 5, 3, 0, 1, 6, 7, 2, 8, 10, 9]),
  (1187,[1, 2, 6, 7, 5, 3, 4, 0, 8, 10, 9]),
  (1189,[1, 6, 2, 7, 5, 3, 4, 0, 8, 10, 9]),
  (1190,[6, 2, 1, 7, 5, 3, 4, 0, 8, 10, 9]),
  (1193,[1, 5, 6, 0, 7, 3, 4, 2, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires4_17 : List (ℕ×MaskRewire 11) := [
  (1194,[4, 1, 6, 0, 7, 3, 5, 2, 8, 10, 9]),
  (1196,[4, 5, 3, 0, 6, 2, 7, 1, 8, 10, 9]),
  (1201,[0, 5, 6, 7, 2, 3, 4, 1, 8, 10, 9]),
  (1202,[4, 1, 6, 7, 0, 3, 5, 2, 8, 10, 9]),
  (1204,[4, 5, 3, 6, 1, 2, 7, 0, 8, 10, 9]),
  (1208,[4, 5, 6, 0, 1, 2, 7, 3, 8, 10, 9]),
  (1219,[0, 1, 6, 7, 4, 5, 2, 3, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires4_18 : List (ℕ×MaskRewire 11) := [
  (1221,[0, 5, 3, 4, 7, 6, 1, 2, 8, 10, 9]),
  (1222,[4, 0, 3, 5, 7, 6, 1, 2, 8, 10, 9]),
  (1225,[3, 5, 4, 0, 7, 6, 1, 2, 8, 10, 9]),
  (1226,[4, 3, 5, 0, 7, 6, 1, 2, 8, 10, 9]),
  (1228,[4, 5, 3, 0, 7, 6, 1, 2, 8, 10, 9]),
  (1233,[3, 5, 6, 7, 0, 4, 1, 2, 8, 10, 9]),
  (1234,[4, 3, 6, 7, 0, 5, 1, 2, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires4_19 : List (ℕ×MaskRewire 11) := [
  (1236,[4, 5, 3, 6, 2, 7, 1, 0, 8, 10, 9]),
  (1240,[4, 5, 7, 0, 1, 6, 3, 2, 8, 10, 9]),
  (1249,[0, 5, 6, 4, 7, 3, 1, 2, 8, 10, 9]),
  (1250,[4, 0, 6, 5, 7, 3, 1, 2, 8, 10, 9]),
  (1252,[4, 5, 3, 6, 7, 2, 1, 0, 8, 10, 9]),
  (1256,[4, 5, 6, 0, 7, 3, 1, 2, 8, 10, 9]),
  (1264,[4, 5, 6, 7, 0, 3, 1, 2, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires4 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires4_0 ++ cardinalityElevenReplayNine1Wires4_1 ++ cardinalityElevenReplayNine1Wires4_2 ++ cardinalityElevenReplayNine1Wires4_3 ++ cardinalityElevenReplayNine1Wires4_4 ++ cardinalityElevenReplayNine1Wires4_5 ++ cardinalityElevenReplayNine1Wires4_6 ++ cardinalityElevenReplayNine1Wires4_7 ++ cardinalityElevenReplayNine1Wires4_8 ++ cardinalityElevenReplayNine1Wires4_9 ++ cardinalityElevenReplayNine1Wires4_10 ++ cardinalityElevenReplayNine1Wires4_11 ++ cardinalityElevenReplayNine1Wires4_12 ++ cardinalityElevenReplayNine1Wires4_13 ++ cardinalityElevenReplayNine1Wires4_14 ++ cardinalityElevenReplayNine1Wires4_15 ++ cardinalityElevenReplayNine1Wires4_16 ++ cardinalityElevenReplayNine1Wires4_17 ++ cardinalityElevenReplayNine1Wires4_18 ++ cardinalityElevenReplayNine1Wires4_19
def cardinalityElevenReplayNine1Fix5 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires4.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix4
def cardinalityElevenReplayNine1Wires5_0 : List (ℕ×MaskRewire 11) := [
  (519,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (523,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (525,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (526,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (531,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (533,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (534,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires5_1 : List (ℕ×MaskRewire 11) := [
  (537,[0, 6, 7, 2, 1, 3, 4, 5, 8, 9, 10]),
  (538,[6, 0, 7, 2, 1, 3, 4, 5, 8, 9, 10]),
  (540,[7, 6, 0, 2, 1, 3, 4, 5, 8, 9, 10]),
  (547,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10]),
  (549,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (550,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (553,[0, 6, 7, 1, 4, 2, 3, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires5_2 : List (ℕ×MaskRewire 11) := [
  (554,[5, 0, 7, 2, 3, 1, 4, 6, 8, 9, 10]),
  (556,[5, 6, 0, 2, 3, 1, 4, 7, 8, 9, 10]),
  (561,[0, 6, 7, 3, 1, 2, 4, 5, 8, 9, 10]),
  (562,[6, 0, 7, 3, 1, 2, 4, 5, 8, 9, 10]),
  (564,[7, 6, 0, 3, 1, 2, 4, 5, 8, 9, 10]),
  (568,[3, 6, 7, 0, 1, 2, 4, 5, 8, 9, 10]),
  (579,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires5_3 : List (ℕ×MaskRewire 11) := [
  (581,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10]),
  (582,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10]),
  (585,[0, 6, 7, 2, 4, 5, 1, 3, 8, 9, 10]),
  (586,[5, 0, 6, 2, 3, 4, 1, 7, 8, 9, 10]),
  (588,[5, 6, 0, 2, 3, 4, 1, 7, 8, 9, 10]),
  (593,[0, 6, 7, 3, 2, 5, 1, 4, 8, 9, 10]),
  (594,[5, 0, 6, 3, 2, 4, 1, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires5_4 : List (ℕ×MaskRewire 11) := [
  (596,[5, 6, 0, 3, 2, 4, 1, 7, 8, 9, 10]),
  (600,[4, 6, 7, 2, 1, 3, 0, 5, 8, 9, 10]),
  (609,[0, 6, 7, 3, 4, 2, 1, 5, 8, 9, 10]),
  (610,[6, 0, 7, 3, 4, 2, 1, 5, 8, 9, 10]),
  (612,[7, 6, 0, 3, 4, 2, 1, 5, 8, 9, 10]),
  (616,[3, 6, 7, 0, 4, 2, 1, 5, 8, 9, 10]),
  (624,[4, 6, 7, 3, 0, 2, 1, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires5_5 : List (ℕ×MaskRewire 11) := [
  (643,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10]),
  (645,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10]),
  (646,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10]),
  (649,[0, 3, 7, 1, 4, 5, 6, 2, 8, 9, 10]),
  (650,[3, 1, 7, 0, 4, 5, 6, 2, 8, 9, 10]),
  (652,[5, 6, 1, 2, 7, 3, 4, 0, 8, 9, 10]),
  (657,[0, 4, 7, 3, 1, 5, 6, 2, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires5_6 : List (ℕ×MaskRewire 11) := [
  (658,[4, 1, 7, 3, 0, 5, 6, 2, 8, 9, 10]),
  (660,[5, 6, 2, 7, 1, 3, 4, 0, 8, 9, 10]),
  (664,[5, 6, 7, 2, 1, 3, 4, 0, 8, 9, 10]),
  (673,[0, 5, 7, 3, 4, 1, 6, 2, 8, 9, 10]),
  (674,[5, 1, 7, 3, 4, 0, 6, 2, 8, 9, 10]),
  (676,[5, 6, 2, 7, 3, 1, 4, 0, 8, 9, 10]),
  (680,[5, 6, 7, 2, 3, 1, 4, 0, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires5_7 : List (ℕ×MaskRewire 11) := [
  (688,[5, 6, 7, 3, 1, 2, 4, 0, 8, 9, 10]),
  (705,[0, 6, 7, 3, 4, 5, 1, 2, 8, 9, 10]),
  (706,[6, 1, 7, 3, 4, 5, 0, 2, 8, 9, 10]),
  (708,[7, 6, 0, 3, 4, 5, 1, 2, 8, 9, 10]),
  (712,[3, 6, 7, 0, 4, 5, 1, 2, 8, 9, 10]),
  (720,[4, 6, 7, 3, 0, 5, 1, 2, 8, 9, 10]),
  (736,[5, 6, 7, 3, 4, 0, 1, 2, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires5_8 : List (ℕ×MaskRewire 11) := [
  (1031,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1035,[2, 0, 6, 1, 4, 5, 7, 3, 8, 10, 9]),
  (1037,[0, 5, 2, 1, 4, 6, 7, 3, 8, 10, 9]),
  (1038,[5, 0, 2, 1, 4, 6, 7, 3, 8, 10, 9]),
  (1043,[1, 0, 6, 3, 2, 4, 5, 7, 8, 10, 9]),
  (1045,[0, 3, 2, 7, 1, 5, 4, 6, 8, 10, 9]),
  (1046,[5, 0, 1, 3, 2, 4, 6, 7, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires5_9 : List (ℕ×MaskRewire 11) := [
  (1049,[0, 6, 7, 2, 1, 3, 4, 5, 8, 10, 9]),
  (1050,[5, 0, 6, 1, 2, 4, 3, 7, 8, 10, 9]),
  (1052,[5, 4, 2, 1, 0, 6, 7, 3, 8, 10, 9]),
  (1059,[1, 0, 6, 3, 4, 2, 7, 5, 8, 10, 9]),
  (1061,[1, 3, 2, 7, 4, 0, 5, 6, 8, 10, 9]),
  (1062,[5, 0, 1, 3, 4, 2, 7, 6, 8, 10, 9]),
  (1065,[0, 5, 6, 1, 4, 2, 7, 3, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires5_10 : List (ℕ×MaskRewire 11) := [
  (1066,[5, 0, 6, 1, 4, 2, 7, 3, 8, 10, 9]),
  (1068,[5, 6, 0, 2, 3, 1, 4, 7, 8, 10, 9]),
  (1073,[0, 6, 7, 3, 1, 2, 4, 5, 8, 10, 9]),
  (1074,[5, 0, 6, 3, 2, 1, 4, 7, 8, 10, 9]),
  (1076,[5, 3, 2, 7, 1, 0, 4, 6, 8, 10, 9]),
  (1080,[5, 4, 6, 1, 0, 2, 7, 3, 8, 10, 9]),
  (1091,[2, 0, 6, 3, 5, 4, 1, 7, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires5_11 : List (ℕ×MaskRewire 11) := [
  (1093,[0, 3, 2, 7, 4, 6, 1, 5, 8, 10, 9]),
  (1094,[5, 0, 2, 3, 6, 4, 1, 7, 8, 10, 9]),
  (1097,[0, 3, 7, 2, 4, 6, 1, 5, 8, 10, 9]),
  (1098,[5, 0, 6, 2, 3, 4, 1, 7, 8, 10, 9]),
  (1100,[5, 6, 0, 2, 3, 4, 1, 7, 8, 10, 9]),
  (1105,[0, 5, 6, 3, 2, 4, 1, 7, 8, 10, 9]),
  (1106,[5, 0, 6, 3, 2, 4, 1, 7, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires5_12 : List (ℕ×MaskRewire 11) := [
  (1108,[5, 6, 0, 3, 2, 4, 1, 7, 8, 10, 9]),
  (1112,[5, 3, 6, 0, 2, 4, 1, 7, 8, 10, 9]),
  (1121,[0, 6, 7, 3, 4, 2, 1, 5, 8, 10, 9]),
  (1122,[5, 0, 6, 3, 4, 2, 1, 7, 8, 10, 9]),
  (1124,[5, 3, 2, 7, 4, 0, 1, 6, 8, 10, 9]),
  (1128,[5, 7, 6, 1, 4, 2, 0, 3, 8, 10, 9]),
  (1136,[5, 4, 6, 3, 2, 0, 1, 7, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires5_13 : List (ℕ×MaskRewire 11) := [
  (1155,[0, 1, 7, 3, 4, 5, 6, 2, 8, 10, 9]),
  (1157,[1, 3, 2, 5, 4, 6, 7, 0, 8, 10, 9]),
  (1158,[5, 0, 2, 3, 6, 4, 7, 1, 8, 10, 9]),
  (1161,[2, 3, 5, 1, 4, 6, 7, 0, 8, 10, 9]),
  (1162,[5, 0, 6, 2, 3, 4, 7, 1, 8, 10, 9]),
  (1164,[5, 3, 2, 1, 4, 6, 7, 0, 8, 10, 9]),
  (1169,[0, 5, 6, 3, 2, 4, 7, 1, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires5_14 : List (ℕ×MaskRewire 11) := [
  (1170,[5, 0, 6, 3, 2, 4, 7, 1, 8, 10, 9]),
  (1172,[5, 6, 0, 3, 2, 4, 7, 1, 8, 10, 9]),
  (1176,[5, 6, 7, 2, 1, 3, 4, 0, 8, 10, 9]),
  (1185,[0, 5, 6, 3, 4, 2, 7, 1, 8, 10, 9]),
  (1186,[5, 0, 6, 3, 4, 2, 7, 1, 8, 10, 9]),
  (1188,[5, 6, 0, 3, 4, 2, 7, 1, 8, 10, 9]),
  (1192,[5, 6, 7, 2, 3, 1, 4, 0, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires5_15 : List (ℕ×MaskRewire 11) := [
  (1200,[5, 4, 6, 3, 2, 0, 7, 1, 8, 10, 9]),
  (1217,[0, 6, 7, 3, 4, 5, 1, 2, 8, 10, 9]),
  (1218,[5, 0, 6, 3, 7, 4, 1, 2, 8, 10, 9]),
  (1220,[5, 3, 2, 7, 4, 6, 1, 0, 8, 10, 9]),
  (1224,[5, 3, 7, 1, 4, 6, 2, 0, 8, 10, 9]),
  (1232,[5, 7, 6, 3, 2, 4, 1, 0, 8, 10, 9]),
  (1248,[5, 7, 6, 3, 4, 2, 0, 1, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires5 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires5_0 ++ cardinalityElevenReplayNine1Wires5_1 ++ cardinalityElevenReplayNine1Wires5_2 ++ cardinalityElevenReplayNine1Wires5_3 ++ cardinalityElevenReplayNine1Wires5_4 ++ cardinalityElevenReplayNine1Wires5_5 ++ cardinalityElevenReplayNine1Wires5_6 ++ cardinalityElevenReplayNine1Wires5_7 ++ cardinalityElevenReplayNine1Wires5_8 ++ cardinalityElevenReplayNine1Wires5_9 ++ cardinalityElevenReplayNine1Wires5_10 ++ cardinalityElevenReplayNine1Wires5_11 ++ cardinalityElevenReplayNine1Wires5_12 ++ cardinalityElevenReplayNine1Wires5_13 ++ cardinalityElevenReplayNine1Wires5_14 ++ cardinalityElevenReplayNine1Wires5_15
def cardinalityElevenReplayNine1Fix6 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires5.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix5
def cardinalityElevenReplayNine1Wires6_0 : List (ℕ×MaskRewire 11) := [
  (15,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (23,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (27,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (29,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (30,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (39,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (43,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires6_1 : List (ℕ×MaskRewire 11) := [
  (45,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (46,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (51,[0, 1, 6, 7, 2, 3, 4, 5, 8, 9, 10]),
  (53,[0, 6, 1, 7, 2, 3, 4, 5, 8, 9, 10]),
  (54,[6, 1, 0, 7, 2, 3, 4, 5, 8, 9, 10]),
  (57,[0, 7, 6, 1, 2, 3, 4, 5, 8, 9, 10]),
  (58,[7, 1, 6, 0, 2, 3, 4, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires6_2 : List (ℕ×MaskRewire 11) := [
  (60,[4, 5, 3, 0, 1, 2, 7, 6, 8, 9, 10]),
  (71,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (75,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10]),
  (77,[0, 6, 2, 3, 4, 5, 1, 7, 8, 9, 10]),
  (78,[6, 1, 2, 3, 4, 5, 0, 7, 8, 9, 10]),
  (83,[0, 1, 6, 7, 3, 5, 2, 4, 8, 9, 10]),
  (85,[0, 5, 3, 6, 2, 7, 1, 4, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires6_3 : List (ℕ×MaskRewire 11) := [
  (86,[5, 0, 3, 6, 2, 7, 1, 4, 8, 9, 10]),
  (89,[0, 5, 6, 3, 2, 7, 1, 4, 8, 9, 10]),
  (90,[5, 0, 6, 3, 2, 7, 1, 4, 8, 9, 10]),
  (92,[6, 5, 0, 3, 2, 7, 1, 4, 8, 9, 10]),
  (99,[0, 1, 6, 7, 4, 3, 2, 5, 8, 9, 10]),
  (101,[0, 6, 1, 7, 4, 3, 2, 5, 8, 9, 10]),
  (102,[6, 1, 0, 7, 4, 3, 2, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires6_4 : List (ℕ×MaskRewire 11) := [
  (105,[0, 7, 6, 1, 4, 3, 2, 5, 8, 9, 10]),
  (106,[7, 1, 6, 0, 4, 3, 2, 5, 8, 9, 10]),
  (108,[4, 5, 3, 0, 7, 2, 1, 6, 8, 9, 10]),
  (113,[0, 4, 6, 7, 1, 3, 2, 5, 8, 9, 10]),
  (114,[4, 1, 6, 7, 0, 3, 2, 5, 8, 9, 10]),
  (116,[7, 5, 3, 6, 2, 0, 1, 4, 8, 9, 10]),
  (120,[7, 5, 6, 3, 2, 0, 1, 4, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires6_5 : List (ℕ×MaskRewire 11) := [
  (135,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (139,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10]),
  (141,[0, 7, 2, 3, 4, 5, 6, 1, 8, 9, 10]),
  (142,[7, 1, 2, 3, 4, 5, 6, 0, 8, 9, 10]),
  (147,[0, 1, 4, 7, 2, 5, 6, 3, 8, 9, 10]),
  (149,[0, 4, 2, 7, 1, 5, 6, 3, 8, 9, 10]),
  (150,[4, 1, 2, 7, 0, 5, 6, 3, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires6_6 : List (ℕ×MaskRewire 11) := [
  (153,[0, 5, 6, 3, 2, 7, 4, 1, 8, 9, 10]),
  (154,[5, 0, 6, 3, 2, 7, 4, 1, 8, 9, 10]),
  (156,[6, 5, 0, 3, 2, 7, 4, 1, 8, 9, 10]),
  (163,[0, 1, 5, 7, 4, 2, 6, 3, 8, 9, 10]),
  (165,[0, 5, 2, 7, 4, 1, 6, 3, 8, 9, 10]),
  (166,[5, 1, 2, 7, 4, 0, 6, 3, 8, 9, 10]),
  (169,[0, 5, 6, 2, 7, 3, 4, 1, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires6_7 : List (ℕ×MaskRewire 11) := [
  (170,[4, 3, 5, 1, 7, 2, 6, 0, 8, 9, 10]),
  (172,[4, 5, 3, 1, 7, 2, 6, 0, 8, 9, 10]),
  (177,[0, 5, 6, 7, 2, 3, 4, 1, 8, 9, 10]),
  (178,[5, 1, 6, 7, 2, 3, 4, 0, 8, 9, 10]),
  (180,[6, 5, 0, 7, 2, 3, 4, 1, 8, 9, 10]),
  (184,[7, 5, 6, 0, 2, 3, 4, 1, 8, 9, 10]),
  (195,[0, 1, 6, 7, 4, 5, 2, 3, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires6_8 : List (ℕ×MaskRewire 11) := [
  (197,[0, 6, 2, 7, 4, 5, 1, 3, 8, 9, 10]),
  (198,[6, 1, 2, 7, 4, 5, 0, 3, 8, 9, 10]),
  (201,[0, 7, 6, 1, 4, 5, 2, 3, 8, 9, 10]),
  (202,[7, 1, 6, 0, 4, 5, 2, 3, 8, 9, 10]),
  (204,[4, 5, 3, 2, 6, 7, 1, 0, 8, 9, 10]),
  (209,[0, 4, 6, 7, 1, 5, 2, 3, 8, 9, 10]),
  (210,[4, 1, 6, 7, 0, 5, 2, 3, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires6_9 : List (ℕ×MaskRewire 11) := [
  (212,[4, 5, 3, 6, 2, 7, 1, 0, 8, 9, 10]),
  (216,[4, 5, 6, 3, 2, 7, 0, 1, 8, 9, 10]),
  (225,[0, 5, 6, 7, 4, 1, 2, 3, 8, 9, 10]),
  (226,[5, 1, 6, 7, 4, 0, 2, 3, 8, 9, 10]),
  (228,[4, 5, 3, 6, 7, 2, 1, 0, 8, 9, 10]),
  (232,[4, 5, 6, 3, 7, 2, 1, 0, 8, 9, 10]),
  (240,[4, 5, 6, 7, 2, 3, 0, 1, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires6 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires6_0 ++ cardinalityElevenReplayNine1Wires6_1 ++ cardinalityElevenReplayNine1Wires6_2 ++ cardinalityElevenReplayNine1Wires6_3 ++ cardinalityElevenReplayNine1Wires6_4 ++ cardinalityElevenReplayNine1Wires6_5 ++ cardinalityElevenReplayNine1Wires6_6 ++ cardinalityElevenReplayNine1Wires6_7 ++ cardinalityElevenReplayNine1Wires6_8 ++ cardinalityElevenReplayNine1Wires6_9
def cardinalityElevenReplayNine1Fix7 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires6.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix6
def cardinalityElevenReplayNine1Fix8 : List (ℕ×Bool) := (15,true) :: cardinalityElevenReplayNine1Fix6
def cardinalityElevenReplayNine1Fix9 : List (ℕ×Bool) := (519,true) :: cardinalityElevenReplayNine1Fix5
def cardinalityElevenReplayNine1Fix10 : List (ℕ×Bool) := (527,true) :: cardinalityElevenReplayNine1Fix4
def cardinalityElevenReplayNine1Wires10_0 : List (ℕ×MaskRewire 11) := [
  (51,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (53,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (54,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (57,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (58,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (60,[2, 3, 1, 0, 4, 5, 7, 6, 8, 9, 10]),
  (83,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires10_1 : List (ℕ×MaskRewire 11) := [
  (85,[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10]),
  (86,[2, 0, 1, 3, 4, 7, 5, 6, 8, 9, 10]),
  (89,[0, 3, 2, 1, 5, 7, 4, 6, 8, 9, 10]),
  (90,[2, 1, 3, 0, 4, 7, 5, 6, 8, 9, 10]),
  (92,[2, 3, 1, 0, 4, 7, 5, 6, 8, 9, 10]),
  (99,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (101,[0, 3, 1, 2, 6, 5, 4, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires10_2 : List (ℕ×MaskRewire 11) := [
  (102,[3, 0, 1, 2, 6, 5, 4, 7, 8, 9, 10]),
  (105,[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10]),
  (106,[3, 0, 2, 1, 6, 5, 4, 7, 8, 9, 10]),
  (108,[2, 3, 0, 1, 6, 5, 4, 7, 8, 9, 10]),
  (147,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (149,[0, 2, 1, 3, 4, 7, 6, 5, 8, 9, 10]),
  (150,[2, 1, 0, 3, 4, 7, 6, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires10_3 : List (ℕ×MaskRewire 11) := [
  (153,[0, 3, 2, 1, 4, 7, 6, 5, 8, 9, 10]),
  (154,[3, 1, 2, 0, 4, 7, 6, 5, 8, 9, 10]),
  (156,[2, 3, 1, 0, 5, 6, 7, 4, 8, 9, 10]),
  (163,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (165,[0, 3, 1, 2, 6, 5, 7, 4, 8, 9, 10]),
  (166,[3, 0, 1, 2, 6, 5, 7, 4, 8, 9, 10]),
  (169,[0, 3, 2, 1, 6, 4, 7, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires10_4 : List (ℕ×MaskRewire 11) := [
  (170,[2, 1, 3, 0, 6, 5, 7, 4, 8, 9, 10]),
  (172,[2, 3, 1, 0, 6, 5, 7, 4, 8, 9, 10]),
  (195,[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10]),
  (197,[0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10]),
  (198,[2, 1, 0, 3, 6, 7, 4, 5, 8, 9, 10]),
  (201,[0, 3, 2, 1, 6, 7, 4, 5, 8, 9, 10]),
  (202,[3, 1, 2, 0, 6, 7, 4, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires10_5 : List (ℕ×MaskRewire 11) := [
  (204,[2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires10 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires10_0 ++ cardinalityElevenReplayNine1Wires10_1 ++ cardinalityElevenReplayNine1Wires10_2 ++ cardinalityElevenReplayNine1Wires10_3 ++ cardinalityElevenReplayNine1Wires10_4 ++ cardinalityElevenReplayNine1Wires10_5
def cardinalityElevenReplayNine1Fix11 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires10.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix10
def cardinalityElevenReplayNine1Wires11_0 : List (ℕ×MaskRewire 11) := [
  (563,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (565,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (566,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (569,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (570,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (572,[2, 3, 1, 0, 4, 5, 7, 6, 8, 9, 10]),
  (595,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires11_1 : List (ℕ×MaskRewire 11) := [
  (597,[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10]),
  (598,[2, 0, 1, 3, 4, 7, 5, 6, 8, 9, 10]),
  (601,[0, 3, 2, 1, 5, 7, 4, 6, 8, 9, 10]),
  (602,[2, 1, 3, 0, 4, 7, 5, 6, 8, 9, 10]),
  (604,[2, 3, 1, 0, 4, 7, 5, 6, 8, 9, 10]),
  (611,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (613,[0, 3, 1, 2, 6, 5, 4, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires11_2 : List (ℕ×MaskRewire 11) := [
  (614,[3, 0, 1, 2, 6, 5, 4, 7, 8, 9, 10]),
  (617,[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10]),
  (618,[3, 0, 2, 1, 6, 5, 4, 7, 8, 9, 10]),
  (620,[2, 3, 0, 1, 6, 5, 4, 7, 8, 9, 10]),
  (659,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (661,[0, 2, 1, 3, 4, 7, 6, 5, 8, 9, 10]),
  (662,[2, 1, 0, 3, 4, 7, 6, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires11_3 : List (ℕ×MaskRewire 11) := [
  (665,[0, 3, 2, 1, 4, 7, 6, 5, 8, 9, 10]),
  (666,[3, 1, 2, 0, 4, 7, 6, 5, 8, 9, 10]),
  (668,[2, 3, 1, 0, 5, 6, 7, 4, 8, 9, 10]),
  (675,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (677,[0, 3, 1, 2, 6, 5, 7, 4, 8, 9, 10]),
  (678,[3, 0, 1, 2, 6, 5, 7, 4, 8, 9, 10]),
  (681,[0, 3, 2, 1, 6, 4, 7, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires11_4 : List (ℕ×MaskRewire 11) := [
  (682,[2, 1, 3, 0, 6, 5, 7, 4, 8, 9, 10]),
  (684,[2, 3, 1, 0, 6, 5, 7, 4, 8, 9, 10]),
  (707,[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10]),
  (709,[0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10]),
  (710,[2, 1, 0, 3, 6, 7, 4, 5, 8, 9, 10]),
  (713,[0, 3, 2, 1, 6, 7, 4, 5, 8, 9, 10]),
  (714,[3, 1, 2, 0, 6, 7, 4, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires11_5 : List (ℕ×MaskRewire 11) := [
  (716,[2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires11 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires11_0 ++ cardinalityElevenReplayNine1Wires11_1 ++ cardinalityElevenReplayNine1Wires11_2 ++ cardinalityElevenReplayNine1Wires11_3 ++ cardinalityElevenReplayNine1Wires11_4 ++ cardinalityElevenReplayNine1Wires11_5
def cardinalityElevenReplayNine1Fix12 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires11.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix11
def cardinalityElevenReplayNine1Wires12_0 : List (ℕ×MaskRewire 11) := [
  (1075,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1077,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1078,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1081,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (1082,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (1084,[2, 3, 1, 0, 4, 5, 7, 6, 8, 9, 10]),
  (1107,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires12_1 : List (ℕ×MaskRewire 11) := [
  (1109,[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 10]),
  (1110,[2, 0, 1, 3, 4, 7, 5, 6, 8, 9, 10]),
  (1113,[0, 3, 2, 1, 5, 7, 4, 6, 8, 9, 10]),
  (1114,[2, 1, 3, 0, 4, 7, 5, 6, 8, 9, 10]),
  (1116,[2, 3, 1, 0, 4, 7, 5, 6, 8, 9, 10]),
  (1123,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (1125,[0, 3, 1, 2, 6, 5, 4, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires12_2 : List (ℕ×MaskRewire 11) := [
  (1126,[3, 0, 1, 2, 6, 5, 4, 7, 8, 9, 10]),
  (1129,[0, 3, 2, 1, 6, 5, 4, 7, 8, 9, 10]),
  (1130,[3, 0, 2, 1, 6, 5, 4, 7, 8, 9, 10]),
  (1132,[2, 3, 0, 1, 6, 5, 4, 7, 8, 9, 10]),
  (1171,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (1173,[0, 2, 1, 3, 4, 7, 6, 5, 8, 9, 10]),
  (1174,[2, 1, 0, 3, 4, 7, 6, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires12_3 : List (ℕ×MaskRewire 11) := [
  (1177,[0, 3, 2, 1, 4, 7, 6, 5, 8, 9, 10]),
  (1178,[3, 1, 2, 0, 4, 7, 6, 5, 8, 9, 10]),
  (1180,[2, 3, 1, 0, 5, 6, 7, 4, 8, 9, 10]),
  (1187,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (1189,[0, 3, 1, 2, 6, 5, 7, 4, 8, 9, 10]),
  (1190,[3, 0, 1, 2, 6, 5, 7, 4, 8, 9, 10]),
  (1193,[0, 3, 2, 1, 6, 4, 7, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires12_4 : List (ℕ×MaskRewire 11) := [
  (1194,[2, 1, 3, 0, 6, 5, 7, 4, 8, 9, 10]),
  (1196,[2, 3, 1, 0, 6, 5, 7, 4, 8, 9, 10]),
  (1219,[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10]),
  (1221,[0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10]),
  (1222,[2, 1, 0, 3, 6, 7, 4, 5, 8, 9, 10]),
  (1225,[0, 3, 2, 1, 6, 7, 4, 5, 8, 9, 10]),
  (1226,[3, 1, 2, 0, 6, 7, 4, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires12_5 : List (ℕ×MaskRewire 11) := [
  (1228,[2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires12 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires12_0 ++ cardinalityElevenReplayNine1Wires12_1 ++ cardinalityElevenReplayNine1Wires12_2 ++ cardinalityElevenReplayNine1Wires12_3 ++ cardinalityElevenReplayNine1Wires12_4 ++ cardinalityElevenReplayNine1Wires12_5
def cardinalityElevenReplayNine1Fix13 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires12.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix12
def cardinalityElevenReplayNine1Wires13_0 : List (ℕ×MaskRewire 11) := [
  (531,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (533,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (534,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (537,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (538,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (540,[2, 3, 1, 0, 4, 7, 5, 6, 8, 9, 10]),
  (547,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires13_1 : List (ℕ×MaskRewire 11) := [
  (549,[0, 3, 1, 2, 7, 4, 5, 6, 8, 9, 10]),
  (550,[3, 0, 1, 2, 7, 4, 5, 6, 8, 9, 10]),
  (553,[0, 3, 2, 1, 7, 4, 6, 5, 8, 9, 10]),
  (554,[2, 1, 3, 0, 7, 4, 5, 6, 8, 9, 10]),
  (556,[2, 3, 1, 0, 7, 4, 5, 6, 8, 9, 10]),
  (579,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (581,[0, 3, 1, 2, 7, 5, 4, 6, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires13_2 : List (ℕ×MaskRewire 11) := [
  (582,[3, 0, 1, 2, 7, 5, 4, 6, 8, 9, 10]),
  (585,[0, 3, 2, 1, 7, 5, 4, 6, 8, 9, 10]),
  (586,[3, 0, 2, 1, 7, 5, 4, 6, 8, 9, 10]),
  (588,[2, 3, 0, 1, 7, 5, 4, 6, 8, 9, 10]),
  (643,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (645,[0, 2, 1, 3, 7, 5, 6, 4, 8, 9, 10]),
  (646,[2, 1, 0, 3, 7, 5, 6, 4, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires13_3 : List (ℕ×MaskRewire 11) := [
  (649,[0, 3, 2, 1, 7, 5, 6, 4, 8, 9, 10]),
  (650,[3, 1, 2, 0, 7, 5, 6, 4, 8, 9, 10]),
  (652,[2, 3, 0, 1, 7, 5, 6, 4, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires13 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires13_0 ++ cardinalityElevenReplayNine1Wires13_1 ++ cardinalityElevenReplayNine1Wires13_2 ++ cardinalityElevenReplayNine1Wires13_3
def cardinalityElevenReplayNine1Fix14 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires13.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix13
def cardinalityElevenReplayNine1Wires14_0 : List (ℕ×MaskRewire 11) := [
  (561,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (562,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (564,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (568,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (593,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (594,[3, 0, 1, 2, 5, 6, 4, 7, 8, 9, 10]),
  (596,[3, 1, 0, 2, 5, 6, 4, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires14_1 : List (ℕ×MaskRewire 11) := [
  (600,[3, 1, 2, 0, 5, 7, 4, 6, 8, 9, 10]),
  (609,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (610,[3, 0, 2, 1, 6, 5, 4, 7, 8, 9, 10]),
  (612,[3, 1, 0, 2, 6, 5, 4, 7, 8, 9, 10]),
  (616,[3, 1, 2, 0, 6, 5, 4, 7, 8, 9, 10]),
  (657,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (658,[1, 0, 2, 3, 4, 7, 6, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires14_2 : List (ℕ×MaskRewire 11) := [
  (660,[2, 1, 0, 3, 4, 7, 6, 5, 8, 9, 10]),
  (664,[3, 1, 2, 0, 4, 7, 6, 5, 8, 9, 10]),
  (673,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (674,[3, 0, 1, 2, 6, 5, 7, 4, 8, 9, 10]),
  (676,[3, 1, 0, 2, 6, 5, 7, 4, 8, 9, 10]),
  (680,[3, 1, 2, 0, 6, 4, 7, 5, 8, 9, 10]),
  (705,[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires14_3 : List (ℕ×MaskRewire 11) := [
  (706,[1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10]),
  (708,[2, 1, 0, 3, 6, 7, 4, 5, 8, 9, 10]),
  (712,[3, 1, 2, 0, 6, 7, 4, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires14 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires14_0 ++ cardinalityElevenReplayNine1Wires14_1 ++ cardinalityElevenReplayNine1Wires14_2 ++ cardinalityElevenReplayNine1Wires14_3
def cardinalityElevenReplayNine1Fix15 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires14.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix14
def cardinalityElevenReplayNine1Fix16 : List (ℕ×Bool) := (561,true) :: cardinalityElevenReplayNine1Fix14
def cardinalityElevenReplayNine1Fix17 : List (ℕ×Bool) := (531,true) :: cardinalityElevenReplayNine1Fix13
def cardinalityElevenReplayNine1Fix18 : List (ℕ×Bool) := (1075,true) :: cardinalityElevenReplayNine1Fix12
def cardinalityElevenReplayNine1Fix19 : List (ℕ×Bool) := (563,true) :: cardinalityElevenReplayNine1Fix11
def cardinalityElevenReplayNine1Fix20 : List (ℕ×Bool) := (51,true) :: cardinalityElevenReplayNine1Fix10
def cardinalityElevenReplayNine1Fix21 : List (ℕ×Bool) := (1792,true) :: cardinalityElevenReplayNine1Fix3
def cardinalityElevenReplayNine1Fix22 : List (ℕ×Bool) := (1537,true) :: cardinalityElevenReplayNine1Fix2
def cardinalityElevenReplayNine1Fix23 : List (ℕ×Bool) := (515,true) :: cardinalityElevenReplayNine1Fix1
def cardinalityElevenReplayNine1Wires23_0 : List (ℕ×MaskRewire 11) := [
  (1036,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1044,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (1048,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (1060,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (1064,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10]),
  (1072,[0, 1, 6, 7, 2, 3, 4, 5, 8, 9, 10]),
  (1092,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires23_1 : List (ℕ×MaskRewire 11) := [
  (1096,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10]),
  (1104,[0, 1, 6, 7, 3, 5, 2, 4, 8, 9, 10]),
  (1120,[0, 1, 6, 7, 4, 3, 2, 5, 8, 9, 10]),
  (1156,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (1160,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10]),
  (1168,[0, 1, 4, 7, 2, 5, 6, 3, 8, 9, 10]),
  (1184,[0, 1, 5, 7, 4, 2, 6, 3, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires23_2 : List (ℕ×MaskRewire 11) := [
  (1216,[0, 1, 6, 7, 4, 5, 2, 3, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires23 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires23_0 ++ cardinalityElevenReplayNine1Wires23_1 ++ cardinalityElevenReplayNine1Wires23_2
def cardinalityElevenReplayNine1Fix24 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires23.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix23
def cardinalityElevenReplayNine1Wires24_0 : List (ℕ×MaskRewire 11) := [
  (1029,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1030,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1033,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (1034,[1, 0, 7, 2, 4, 5, 6, 3, 8, 9, 10]),
  (1041,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (1042,[1, 0, 7, 3, 2, 5, 6, 4, 8, 9, 10]),
  (1057,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires24_1 : List (ℕ×MaskRewire 11) := [
  (1058,[1, 0, 7, 3, 4, 2, 6, 5, 8, 9, 10]),
  (1089,[0, 1, 6, 3, 4, 5, 2, 7, 8, 9, 10]),
  (1090,[1, 0, 7, 3, 4, 5, 2, 6, 8, 9, 10]),
  (1153,[0, 1, 7, 3, 4, 5, 6, 2, 8, 9, 10]),
  (1154,[1, 0, 7, 3, 4, 5, 6, 2, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires24 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires24_0 ++ cardinalityElevenReplayNine1Wires24_1
def cardinalityElevenReplayNine1Fix25 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires24.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix24
def cardinalityElevenReplayNine1Fix26 : List (ℕ×Bool) := (1029,true) :: cardinalityElevenReplayNine1Fix24
def cardinalityElevenReplayNine1Fix27 : List (ℕ×Bool) := (1036,true) :: cardinalityElevenReplayNine1Fix23
def cardinalityElevenReplayNine1Fix28 : List (ℕ×Bool) := (7,true) :: cardinalityElevenReplayNine1Fix0
def cardinalityElevenReplayNine1Wires28_0 : List (ℕ×MaskRewire 11) := [
  (25,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (26,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (28,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (41,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (42,[2, 0, 1, 4, 6, 3, 7, 5, 8, 9, 10]),
  (44,[2, 1, 0, 3, 7, 4, 6, 5, 8, 9, 10]),
  (49,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires28_1 : List (ℕ×MaskRewire 11) := [
  (50,[2, 0, 1, 6, 4, 3, 5, 7, 8, 9, 10]),
  (52,[2, 1, 0, 6, 3, 4, 7, 5, 8, 9, 10]),
  (73,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (74,[2, 0, 1, 4, 6, 7, 3, 5, 8, 9, 10]),
  (76,[2, 1, 0, 4, 7, 6, 3, 5, 8, 9, 10]),
  (81,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (82,[2, 0, 1, 6, 4, 7, 3, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires28_2 : List (ℕ×MaskRewire 11) := [
  (84,[2, 1, 0, 6, 4, 7, 3, 5, 8, 9, 10]),
  (97,[0, 1, 2, 6, 7, 4, 3, 5, 8, 9, 10]),
  (98,[1, 0, 2, 6, 7, 4, 3, 5, 8, 9, 10]),
  (100,[2, 1, 0, 6, 7, 4, 3, 5, 8, 9, 10]),
  (137,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (138,[1, 0, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (140,[2, 1, 0, 3, 7, 5, 6, 4, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires28_3 : List (ℕ×MaskRewire 11) := [
  (145,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (146,[2, 0, 1, 6, 4, 7, 5, 3, 8, 9, 10]),
  (148,[2, 1, 0, 6, 4, 7, 5, 3, 8, 9, 10]),
  (161,[0, 1, 2, 5, 7, 3, 6, 4, 8, 9, 10]),
  (162,[2, 0, 1, 6, 7, 4, 5, 3, 8, 9, 10]),
  (164,[2, 1, 0, 6, 7, 4, 5, 3, 8, 9, 10]),
  (193,[0, 1, 2, 6, 7, 5, 3, 4, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires28_4 : List (ℕ×MaskRewire 11) := [
  (194,[1, 0, 2, 6, 7, 5, 3, 4, 8, 9, 10]),
  (196,[2, 1, 0, 6, 7, 5, 3, 4, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires28 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires28_0 ++ cardinalityElevenReplayNine1Wires28_1 ++ cardinalityElevenReplayNine1Wires28_2 ++ cardinalityElevenReplayNine1Wires28_3 ++ cardinalityElevenReplayNine1Wires28_4
def cardinalityElevenReplayNine1Fix29 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires28.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix28
def cardinalityElevenReplayNine1Wires29_0 : List (ℕ×MaskRewire 11) := [
  (521,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (522,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (524,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (529,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (530,[2, 0, 1, 7, 3, 5, 4, 6, 8, 9, 10]),
  (532,[2, 1, 0, 7, 3, 5, 6, 4, 8, 9, 10]),
  (545,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires29_1 : List (ℕ×MaskRewire 11) := [
  (546,[2, 0, 1, 7, 4, 3, 5, 6, 8, 9, 10]),
  (548,[2, 1, 0, 7, 4, 3, 6, 5, 8, 9, 10]),
  (577,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (578,[2, 0, 1, 7, 4, 5, 3, 6, 8, 9, 10]),
  (580,[2, 1, 0, 7, 4, 5, 3, 6, 8, 9, 10]),
  (641,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (642,[1, 0, 2, 7, 4, 5, 6, 3, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires29_2 : List (ℕ×MaskRewire 11) := [
  (644,[2, 1, 0, 7, 4, 5, 6, 3, 8, 9, 10]),
  (1033,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1034,[2, 0, 1, 3, 4, 7, 5, 6, 8, 10, 9]),
  (1036,[2, 1, 0, 3, 7, 4, 5, 6, 8, 10, 9]),
  (1041,[0, 2, 1, 7, 3, 4, 5, 6, 8, 10, 9]),
  (1042,[2, 0, 1, 7, 3, 4, 5, 6, 8, 10, 9]),
  (1044,[2, 1, 0, 7, 3, 4, 5, 6, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires29_3 : List (ℕ×MaskRewire 11) := [
  (1057,[0, 2, 1, 7, 4, 3, 5, 6, 8, 10, 9]),
  (1058,[2, 0, 1, 7, 4, 3, 5, 6, 8, 10, 9]),
  (1060,[2, 1, 0, 7, 4, 3, 5, 6, 8, 10, 9]),
  (1089,[0, 2, 1, 7, 5, 4, 3, 6, 8, 10, 9]),
  (1090,[2, 0, 1, 7, 4, 5, 3, 6, 8, 10, 9]),
  (1092,[2, 1, 0, 7, 4, 5, 3, 6, 8, 10, 9]),
  (1153,[0, 1, 2, 7, 4, 5, 6, 3, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires29_4 : List (ℕ×MaskRewire 11) := [
  (1154,[2, 0, 1, 7, 4, 6, 5, 3, 8, 10, 9]),
  (1156,[2, 1, 0, 7, 4, 5, 6, 3, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires29 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires29_0 ++ cardinalityElevenReplayNine1Wires29_1 ++ cardinalityElevenReplayNine1Wires29_2 ++ cardinalityElevenReplayNine1Wires29_3 ++ cardinalityElevenReplayNine1Wires29_4
def cardinalityElevenReplayNine1Fix30 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires29.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix29
def cardinalityElevenReplayNine1Wires30_0 : List (ℕ×MaskRewire 11) := [
  (536,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (552,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (560,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (584,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (592,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (608,[0, 1, 2, 6, 7, 4, 3, 5, 8, 9, 10]),
  (648,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires30_1 : List (ℕ×MaskRewire 11) := [
  (656,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (672,[0, 1, 2, 5, 7, 3, 6, 4, 8, 9, 10]),
  (704,[0, 1, 2, 6, 7, 5, 3, 4, 8, 9, 10]),
  (1048,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1064,[0, 1, 2, 3, 7, 4, 6, 5, 8, 10, 9]),
  (1072,[0, 1, 2, 6, 3, 4, 7, 5, 8, 10, 9]),
  (1096,[0, 1, 2, 4, 7, 6, 3, 5, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires30_2 : List (ℕ×MaskRewire 11) := [
  (1104,[0, 1, 2, 6, 4, 7, 3, 5, 8, 10, 9]),
  (1120,[0, 1, 2, 6, 7, 4, 3, 5, 8, 10, 9]),
  (1160,[0, 1, 2, 3, 7, 5, 6, 4, 8, 10, 9]),
  (1168,[0, 1, 2, 6, 4, 7, 5, 3, 8, 10, 9]),
  (1184,[0, 1, 2, 6, 7, 4, 5, 3, 8, 10, 9]),
  (1216,[0, 1, 2, 6, 7, 5, 3, 4, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires30 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires30_0 ++ cardinalityElevenReplayNine1Wires30_1 ++ cardinalityElevenReplayNine1Wires30_2
def cardinalityElevenReplayNine1Fix31 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires30.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix30
def cardinalityElevenReplayNine1Wires31_0 : List (ℕ×MaskRewire 11) := [
  (11,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (13,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (19,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (21,[0, 2, 1, 7, 3, 5, 6, 4, 8, 9, 10]),
  (22,[2, 0, 1, 7, 3, 5, 4, 6, 8, 9, 10]),
  (35,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires31_1 : List (ℕ×MaskRewire 11) := [
  (37,[0, 2, 1, 7, 4, 3, 6, 5, 8, 9, 10]),
  (38,[2, 0, 1, 7, 4, 3, 5, 6, 8, 9, 10]),
  (67,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (69,[0, 2, 1, 7, 4, 5, 3, 6, 8, 9, 10]),
  (70,[2, 0, 1, 7, 4, 5, 3, 6, 8, 9, 10]),
  (131,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (133,[0, 2, 1, 7, 4, 5, 6, 3, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires31_2 : List (ℕ×MaskRewire 11) := [
  (134,[2, 1, 0, 7, 4, 5, 6, 3, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires31 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires31_0 ++ cardinalityElevenReplayNine1Wires31_1 ++ cardinalityElevenReplayNine1Wires31_2
def cardinalityElevenReplayNine1Fix32 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires31.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix31
def cardinalityElevenReplayNine1Wires32_0 : List (ℕ×MaskRewire 11) := [
  (56,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (88,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (104,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (112,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (152,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (168,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (176,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires32_1 : List (ℕ×MaskRewire 11) := [
  (200,[0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10]),
  (208,[0, 1, 2, 6, 4, 7, 3, 5, 8, 9, 10]),
  (224,[0, 1, 2, 7, 6, 3, 4, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires32 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires32_0 ++ cardinalityElevenReplayNine1Wires32_1
def cardinalityElevenReplayNine1Fix33 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires32.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix32
def cardinalityElevenReplayNine1Wires33_0 : List (ℕ×MaskRewire 11) := [
  (515,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (517,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (518,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1027,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1029,[0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1030,[2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires33 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires33_0
def cardinalityElevenReplayNine1Fix34 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires33.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix33
def cardinalityElevenReplayNine1Wires34_0 : List (ℕ×MaskRewire 11) := [
  (1544,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1552,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (1568,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (1600,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (1664,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires34 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires34_0
def cardinalityElevenReplayNine1Fix35 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires34.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix34
def cardinalityElevenReplayNine1Wires35_0 : List (ℕ×MaskRewire 11) := [
  (1537,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1538,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1540,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires35 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires35_0
def cardinalityElevenReplayNine1Fix36 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires35.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix35
def cardinalityElevenReplayNine1Wires36_0 : List (ℕ×MaskRewire 11) := [
  (1792,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires36 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires36_0
def cardinalityElevenReplayNine1Fix37 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires36.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix36
def cardinalityElevenReplayNine1Wires37_0 : List (ℕ×MaskRewire 11) := [
  (537,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (538,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (540,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (553,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (554,[2, 0, 1, 4, 6, 3, 7, 5, 8, 9, 10]),
  (556,[2, 1, 0, 3, 7, 4, 6, 5, 8, 9, 10]),
  (561,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires37_1 : List (ℕ×MaskRewire 11) := [
  (562,[2, 0, 1, 6, 4, 3, 5, 7, 8, 9, 10]),
  (564,[2, 1, 0, 6, 3, 4, 7, 5, 8, 9, 10]),
  (585,[0, 1, 2, 3, 6, 5, 4, 7, 8, 9, 10]),
  (586,[2, 0, 1, 4, 6, 7, 3, 5, 8, 9, 10]),
  (588,[2, 1, 0, 4, 7, 6, 3, 5, 8, 9, 10]),
  (593,[0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10]),
  (594,[2, 0, 1, 6, 4, 7, 3, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires37_2 : List (ℕ×MaskRewire 11) := [
  (596,[2, 1, 0, 6, 4, 7, 3, 5, 8, 9, 10]),
  (609,[0, 1, 2, 6, 7, 4, 3, 5, 8, 9, 10]),
  (610,[1, 0, 2, 6, 7, 4, 3, 5, 8, 9, 10]),
  (612,[2, 1, 0, 6, 7, 4, 3, 5, 8, 9, 10]),
  (649,[0, 1, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (650,[1, 0, 2, 3, 7, 5, 6, 4, 8, 9, 10]),
  (652,[2, 1, 0, 3, 7, 5, 6, 4, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires37_3 : List (ℕ×MaskRewire 11) := [
  (657,[0, 1, 2, 7, 4, 5, 6, 3, 8, 9, 10]),
  (658,[2, 0, 1, 6, 4, 7, 5, 3, 8, 9, 10]),
  (660,[2, 1, 0, 6, 4, 7, 5, 3, 8, 9, 10]),
  (673,[0, 1, 2, 5, 7, 3, 6, 4, 8, 9, 10]),
  (674,[2, 0, 1, 6, 7, 4, 5, 3, 8, 9, 10]),
  (676,[2, 1, 0, 6, 7, 4, 5, 3, 8, 9, 10]),
  (705,[0, 1, 2, 6, 7, 5, 3, 4, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires37_4 : List (ℕ×MaskRewire 11) := [
  (706,[1, 0, 2, 6, 7, 5, 3, 4, 8, 9, 10]),
  (708,[2, 1, 0, 6, 7, 5, 3, 4, 8, 9, 10]),
  (1049,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1050,[2, 0, 1, 4, 3, 6, 7, 5, 8, 10, 9]),
  (1052,[2, 1, 0, 4, 3, 5, 7, 6, 8, 10, 9]),
  (1065,[0, 2, 1, 4, 6, 3, 7, 5, 8, 10, 9]),
  (1066,[2, 0, 1, 4, 6, 3, 7, 5, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires37_5 : List (ℕ×MaskRewire 11) := [
  (1068,[2, 1, 0, 4, 6, 3, 7, 5, 8, 10, 9]),
  (1073,[0, 1, 2, 7, 3, 4, 5, 6, 8, 10, 9]),
  (1074,[2, 0, 1, 6, 4, 3, 7, 5, 8, 10, 9]),
  (1076,[2, 1, 0, 7, 3, 4, 5, 6, 8, 10, 9]),
  (1097,[0, 1, 2, 3, 7, 5, 4, 6, 8, 10, 9]),
  (1098,[2, 0, 1, 4, 6, 7, 3, 5, 8, 10, 9]),
  (1100,[2, 1, 0, 3, 6, 5, 4, 7, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires37_6 : List (ℕ×MaskRewire 11) := [
  (1105,[0, 1, 2, 7, 3, 5, 4, 6, 8, 10, 9]),
  (1106,[2, 0, 1, 6, 4, 7, 3, 5, 8, 10, 9]),
  (1108,[2, 1, 0, 7, 3, 5, 4, 6, 8, 10, 9]),
  (1121,[0, 1, 2, 6, 7, 4, 3, 5, 8, 10, 9]),
  (1122,[2, 0, 1, 7, 6, 3, 4, 5, 8, 10, 9]),
  (1124,[2, 1, 0, 6, 7, 4, 3, 5, 8, 10, 9]),
  (1161,[0, 1, 2, 3, 7, 5, 6, 4, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires37_7 : List (ℕ×MaskRewire 11) := [
  (1162,[2, 0, 1, 4, 6, 5, 7, 3, 8, 10, 9]),
  (1164,[2, 1, 0, 4, 6, 5, 7, 3, 8, 10, 9]),
  (1169,[0, 1, 2, 7, 3, 6, 5, 4, 8, 10, 9]),
  (1170,[2, 0, 1, 6, 4, 7, 5, 3, 8, 10, 9]),
  (1172,[2, 1, 0, 6, 4, 7, 5, 3, 8, 10, 9]),
  (1185,[0, 1, 2, 7, 6, 4, 5, 3, 8, 10, 9]),
  (1186,[2, 0, 1, 5, 6, 3, 7, 4, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires37_8 : List (ℕ×MaskRewire 11) := [
  (1188,[2, 1, 0, 6, 7, 4, 5, 3, 8, 10, 9]),
  (1217,[0, 1, 2, 6, 7, 5, 3, 4, 8, 10, 9]),
  (1218,[2, 0, 1, 7, 6, 5, 4, 3, 8, 10, 9]),
  (1220,[2, 1, 0, 7, 6, 5, 4, 3, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires37 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires37_0 ++ cardinalityElevenReplayNine1Wires37_1 ++ cardinalityElevenReplayNine1Wires37_2 ++ cardinalityElevenReplayNine1Wires37_3 ++ cardinalityElevenReplayNine1Wires37_4 ++ cardinalityElevenReplayNine1Wires37_5 ++ cardinalityElevenReplayNine1Wires37_6 ++ cardinalityElevenReplayNine1Wires37_7 ++ cardinalityElevenReplayNine1Wires37_8
def cardinalityElevenReplayNine1Fix38 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires37.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix37
def cardinalityElevenReplayNine1Fix39 : List (ℕ×Bool) := (537,true) :: cardinalityElevenReplayNine1Fix37
def cardinalityElevenReplayNine1Fix40 : List (ℕ×Bool) := (1792,true) :: cardinalityElevenReplayNine1Fix36
def cardinalityElevenReplayNine1Fix41 : List (ℕ×Bool) := (1537,true) :: cardinalityElevenReplayNine1Fix35
def cardinalityElevenReplayNine1Fix42 : List (ℕ×Bool) := (1544,true) :: cardinalityElevenReplayNine1Fix34
def cardinalityElevenReplayNine1Fix43 : List (ℕ×Bool) := (515,true) :: cardinalityElevenReplayNine1Fix33
def cardinalityElevenReplayNine1Fix44 : List (ℕ×Bool) := (56,true) :: cardinalityElevenReplayNine1Fix32
def cardinalityElevenReplayNine1Fix45 : List (ℕ×Bool) := (11,true) :: cardinalityElevenReplayNine1Fix31
def cardinalityElevenReplayNine1Fix46 : List (ℕ×Bool) := (536,true) :: cardinalityElevenReplayNine1Fix30
def cardinalityElevenReplayNine1Fix47 : List (ℕ×Bool) := (521,true) :: cardinalityElevenReplayNine1Fix29
def cardinalityElevenReplayNine1Fix48 : List (ℕ×Bool) := (25,true) :: cardinalityElevenReplayNine1Fix28
def cardinalityElevenReplayNine1Wires48_0 : List (ℕ×MaskRewire 11) := [
  (42,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (44,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (50,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (52,[0, 2, 1, 4, 3, 5, 7, 6, 8, 9, 10]),
  (74,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (76,[0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10]),
  (82,[0, 1, 2, 4, 3, 7, 5, 6, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires48_1 : List (ℕ×MaskRewire 11) := [
  (84,[0, 2, 1, 4, 3, 7, 5, 6, 8, 9, 10]),
  (138,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (140,[0, 2, 1, 3, 4, 7, 6, 5, 8, 9, 10]),
  (146,[0, 1, 2, 4, 3, 7, 6, 5, 8, 9, 10]),
  (148,[0, 2, 1, 4, 3, 7, 6, 5, 8, 9, 10])]
def cardinalityElevenReplayNine1Wires48 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires48_0 ++ cardinalityElevenReplayNine1Wires48_1
def cardinalityElevenReplayNine1Fix49 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires48.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix48
def cardinalityElevenReplayNine1Wires49_0 : List (ℕ×MaskRewire 11) := [
  (546,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (548,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (578,[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (580,[0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10]),
  (642,[0, 1, 2, 3, 4, 7, 6, 5, 8, 9, 10]),
  (644,[0, 2, 1, 3, 4, 7, 6, 5, 8, 9, 10]),
  (1058,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires49_1 : List (ℕ×MaskRewire 11) := [
  (1060,[0, 2, 1, 3, 4, 5, 7, 6, 8, 10, 9]),
  (1090,[0, 1, 2, 3, 4, 7, 5, 6, 8, 10, 9]),
  (1092,[0, 2, 1, 3, 4, 7, 5, 6, 8, 10, 9]),
  (1154,[0, 1, 2, 3, 4, 7, 6, 5, 8, 10, 9]),
  (1156,[0, 2, 1, 3, 4, 7, 6, 5, 8, 10, 9])]
def cardinalityElevenReplayNine1Wires49 : List (ℕ×MaskRewire 11) := cardinalityElevenReplayNine1Wires49_0 ++ cardinalityElevenReplayNine1Wires49_1
def cardinalityElevenReplayNine1Fix50 : List (ℕ×Bool) := (cardinalityElevenReplayNine1Wires49.map (fun p => (p.1,false))) ++ cardinalityElevenReplayNine1Fix49
def cardinalityElevenReplayNine1Fix51 : List (ℕ×Bool) := (546,true) :: cardinalityElevenReplayNine1Fix49
def cardinalityElevenReplayNine1Fix52 : List (ℕ×Bool) := (42,true) :: cardinalityElevenReplayNine1Fix48

end UnionClosedBoundary.FiniteMask
