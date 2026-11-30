import CardinalityOrbitSortedCheck
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityElevenReplaySixShape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 5)]
def cardinalityElevenReplaySixSlots : ℕ := 32317006071311007298962968279540718385743779249013532025977814927265418155473863564923148252728620067025631888179711202666879006157272580407903395267699928242936908068071859786958233625017789797332918652460948953964804480194713616273729991361881788913500468086159579768785212805915738406575169279010750227176929355638472885818338197298532552611436285739223221139684589265621411795429881725745352373042155029019372094911939568219708728031093207674151149642734301035844922890014906732644428659018194119458953914921762279707711770239162252620232142528441495628852366898725574149215093175790114498607092970031884217673857
theorem cardinalityElevenReplaySixSlots_ok : binaryLPSlots 11 cardinalityElevenReplaySixShape cardinalityElevenReplaySixSlots := by decide +kernel
def cardinalityElevenReplaySixFix0 : List (ℕ×Bool) := []
def cardinalityElevenReplaySixWires0_0 : List (ℕ×MaskRewire 11) := [
  (67,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (74,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (76,[3, 4, 1, 0, 2, 5, 6, 7, 8, 9, 10]),
  (81,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires0_1 : List (ℕ×MaskRewire 11) := [
  (82,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (84,[2, 4, 0, 3, 1, 5, 6, 7, 8, 9, 10]),
  (88,[3, 4, 2, 0, 1, 5, 6, 7, 8, 9, 10]),
  (131,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (133,[1, 3, 0, 4, 2, 5, 10, 6, 8, 7, 9]),
  (134,[3, 1, 0, 4, 2, 5, 10, 6, 7, 8, 9]),
  (137,[1, 3, 4, 0, 2, 5, 10, 6, 8, 7, 9])]
def cardinalityElevenReplaySixWires0_2 : List (ℕ×MaskRewire 11) := [
  (138,[3, 1, 4, 0, 2, 5, 10, 6, 8, 7, 9]),
  (140,[3, 4, 1, 0, 2, 5, 7, 6, 8, 9, 10]),
  (145,[0, 4, 2, 3, 1, 5, 7, 6, 8, 9, 10]),
  (146,[3, 1, 4, 2, 0, 5, 10, 6, 8, 9, 7]),
  (148,[3, 4, 1, 2, 0, 5, 10, 6, 8, 9, 7]),
  (152,[3, 4, 2, 0, 1, 5, 7, 6, 8, 9, 10]),
  (259,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplaySixWires0_3 : List (ℕ×MaskRewire 11) := [
  (261,[1, 3, 0, 4, 2, 5, 10, 7, 6, 8, 9]),
  (262,[3, 1, 0, 4, 2, 5, 10, 7, 6, 8, 9]),
  (265,[1, 3, 4, 0, 2, 5, 10, 7, 6, 8, 9]),
  (266,[3, 1, 4, 0, 2, 5, 10, 7, 6, 8, 9]),
  (268,[3, 4, 1, 0, 2, 5, 8, 7, 6, 9, 10]),
  (273,[0, 4, 2, 3, 1, 5, 8, 7, 6, 9, 10]),
  (274,[3, 1, 4, 2, 0, 5, 10, 7, 6, 9, 8])]
def cardinalityElevenReplaySixWires0_4 : List (ℕ×MaskRewire 11) := [
  (276,[3, 4, 1, 2, 0, 5, 10, 7, 6, 9, 8]),
  (280,[3, 4, 2, 0, 1, 5, 8, 7, 6, 9, 10]),
  (515,[0, 1, 2, 3, 4, 5, 9, 7, 8, 6, 10]),
  (517,[1, 3, 0, 4, 2, 5, 10, 7, 8, 6, 9]),
  (518,[3, 1, 0, 2, 4, 5, 10, 7, 8, 6, 9]),
  (521,[1, 3, 4, 0, 2, 5, 10, 7, 8, 6, 9]),
  (522,[3, 1, 4, 0, 2, 5, 10, 7, 8, 6, 9])]
def cardinalityElevenReplaySixWires0_5 : List (ℕ×MaskRewire 11) := [
  (524,[3, 4, 1, 0, 2, 5, 9, 7, 8, 6, 10]),
  (529,[0, 4, 2, 3, 1, 5, 9, 7, 8, 6, 10]),
  (530,[3, 1, 4, 2, 0, 5, 10, 7, 8, 6, 9]),
  (532,[3, 4, 1, 2, 0, 5, 10, 7, 8, 6, 9]),
  (536,[3, 4, 2, 0, 1, 5, 9, 7, 8, 6, 10]),
  (1027,[0, 1, 2, 3, 4, 5, 10, 7, 8, 9, 6]),
  (1029,[0, 4, 1, 3, 2, 5, 10, 7, 8, 9, 6])]
def cardinalityElevenReplaySixWires0_6 : List (ℕ×MaskRewire 11) := [
  (1030,[3, 0, 1, 4, 2, 5, 10, 7, 8, 9, 6]),
  (1033,[1, 4, 3, 0, 2, 5, 10, 7, 8, 9, 6]),
  (1034,[3, 1, 4, 0, 2, 5, 10, 7, 8, 9, 6]),
  (1036,[3, 4, 1, 0, 2, 5, 10, 7, 8, 9, 6]),
  (1041,[0, 4, 2, 3, 1, 5, 10, 7, 8, 9, 6]),
  (1042,[3, 1, 4, 2, 0, 5, 10, 7, 8, 9, 6]),
  (1044,[3, 4, 1, 2, 0, 5, 10, 7, 8, 9, 6])]
def cardinalityElevenReplaySixWires0_7 : List (ℕ×MaskRewire 11) := [
  (1048,[3, 4, 2, 0, 1, 5, 10, 7, 8, 9, 6])]
def cardinalityElevenReplaySixWires0 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires0_0 ++ cardinalityElevenReplaySixWires0_1 ++ cardinalityElevenReplaySixWires0_2 ++ cardinalityElevenReplaySixWires0_3 ++ cardinalityElevenReplaySixWires0_4 ++ cardinalityElevenReplaySixWires0_5 ++ cardinalityElevenReplaySixWires0_6 ++ cardinalityElevenReplaySixWires0_7
def cardinalityElevenReplaySixFix1 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires0.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix0
def cardinalityElevenReplaySixWires1_0 : List (ℕ×MaskRewire 11) := [
  (193,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (196,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (200,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (208,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (321,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (322,[4, 0, 1, 2, 3, 5, 6, 10, 7, 8, 9])]
def cardinalityElevenReplaySixWires1_1 : List (ℕ×MaskRewire 11) := [
  (324,[4, 1, 0, 2, 3, 5, 6, 10, 7, 8, 9]),
  (328,[4, 1, 2, 0, 3, 5, 6, 10, 7, 9, 8]),
  (336,[4, 1, 2, 3, 0, 5, 6, 8, 7, 9, 10]),
  (385,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10]),
  (386,[4, 0, 1, 2, 3, 5, 10, 6, 7, 8, 9]),
  (388,[4, 1, 0, 2, 3, 5, 10, 6, 7, 8, 9]),
  (392,[4, 2, 1, 0, 3, 5, 10, 6, 7, 8, 9])]
def cardinalityElevenReplaySixWires1_2 : List (ℕ×MaskRewire 11) := [
  (400,[4, 1, 2, 3, 0, 5, 8, 7, 6, 9, 10]),
  (577,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (578,[4, 0, 2, 1, 3, 5, 6, 10, 8, 7, 9]),
  (580,[4, 1, 0, 2, 3, 5, 6, 10, 8, 7, 9]),
  (584,[4, 1, 2, 0, 3, 5, 6, 10, 8, 7, 9]),
  (592,[4, 1, 2, 3, 0, 5, 6, 9, 8, 7, 10]),
  (641,[0, 1, 2, 3, 4, 5, 9, 7, 8, 6, 10])]
def cardinalityElevenReplaySixWires1_3 : List (ℕ×MaskRewire 11) := [
  (642,[4, 0, 1, 2, 3, 5, 9, 6, 8, 7, 10]),
  (644,[4, 1, 0, 2, 3, 5, 10, 6, 8, 7, 9]),
  (648,[4, 1, 2, 0, 3, 5, 10, 6, 8, 7, 9]),
  (656,[4, 1, 2, 3, 0, 5, 9, 7, 8, 6, 10]),
  (769,[0, 4, 1, 2, 3, 5, 9, 10, 7, 6, 8]),
  (770,[4, 0, 1, 2, 3, 5, 8, 10, 7, 6, 9]),
  (772,[4, 1, 0, 2, 3, 5, 8, 10, 6, 7, 9])]
def cardinalityElevenReplaySixWires1_4 : List (ℕ×MaskRewire 11) := [
  (776,[4, 1, 2, 0, 3, 5, 8, 10, 6, 7, 9]),
  (784,[3, 4, 1, 2, 0, 5, 9, 10, 7, 6, 8]),
  (1089,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1090,[4, 0, 2, 3, 1, 5, 6, 10, 8, 9, 7]),
  (1092,[4, 1, 0, 3, 2, 5, 6, 10, 8, 9, 7]),
  (1096,[4, 1, 2, 0, 3, 5, 6, 10, 8, 9, 7]),
  (1104,[4, 1, 2, 3, 0, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySixWires1_5 : List (ℕ×MaskRewire 11) := [
  (1153,[0, 1, 2, 3, 4, 5, 10, 7, 8, 9, 6]),
  (1154,[4, 0, 1, 2, 3, 5, 9, 7, 10, 8, 6]),
  (1156,[4, 1, 0, 2, 3, 5, 9, 7, 10, 8, 6]),
  (1160,[4, 1, 2, 0, 3, 5, 10, 6, 8, 9, 7]),
  (1168,[4, 1, 2, 3, 0, 5, 10, 7, 8, 9, 6]),
  (1281,[0, 4, 1, 2, 3, 5, 9, 10, 7, 8, 6]),
  (1282,[4, 0, 1, 2, 3, 5, 9, 10, 7, 8, 6])]
def cardinalityElevenReplaySixWires1_6 : List (ℕ×MaskRewire 11) := [
  (1284,[4, 1, 0, 2, 3, 5, 9, 10, 7, 8, 6]),
  (1288,[4, 1, 2, 0, 3, 5, 8, 10, 6, 9, 7]),
  (1296,[4, 1, 2, 3, 0, 5, 8, 10, 6, 9, 7]),
  (1537,[0, 4, 1, 2, 3, 5, 9, 10, 8, 7, 6]),
  (1538,[4, 0, 1, 2, 3, 5, 9, 10, 8, 7, 6]),
  (1540,[4, 1, 0, 2, 3, 5, 9, 10, 8, 7, 6]),
  (1544,[4, 1, 2, 0, 3, 5, 9, 10, 8, 6, 7])]
def cardinalityElevenReplaySixWires1_7 : List (ℕ×MaskRewire 11) := [
  (1552,[4, 1, 2, 3, 0, 5, 9, 10, 8, 6, 7])]
def cardinalityElevenReplaySixWires1 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires1_0 ++ cardinalityElevenReplaySixWires1_1 ++ cardinalityElevenReplaySixWires1_2 ++ cardinalityElevenReplaySixWires1_3 ++ cardinalityElevenReplaySixWires1_4 ++ cardinalityElevenReplaySixWires1_5 ++ cardinalityElevenReplaySixWires1_6 ++ cardinalityElevenReplaySixWires1_7
def cardinalityElevenReplaySixFix2 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires1.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix1
def cardinalityElevenReplaySixWires2_0 : List (ℕ×MaskRewire 11) := [
  (448,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (704,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (832,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (896,[0, 1, 2, 3, 4, 5, 9, 7, 8, 6, 10]),
  (1216,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1344,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1408,[0, 1, 2, 3, 4, 5, 10, 7, 8, 9, 6])]
def cardinalityElevenReplaySixWires2_1 : List (ℕ×MaskRewire 11) := [
  (1600,[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1664,[0, 1, 2, 3, 4, 5, 9, 7, 10, 6, 8]),
  (1792,[0, 1, 2, 3, 4, 5, 10, 9, 6, 7, 8])]
def cardinalityElevenReplaySixWires2 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires2_0 ++ cardinalityElevenReplaySixWires2_1
def cardinalityElevenReplaySixFix3 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires2.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix2
def cardinalityElevenReplaySixWires3_0 : List (ℕ×MaskRewire 11) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (14,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (21,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (22,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires3_1 : List (ℕ×MaskRewire 11) := [
  (25,[0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26,[3, 1, 4, 0, 2, 5, 6, 7, 8, 9, 10]),
  (28,[4, 3, 0, 1, 2, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires3 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires3_0 ++ cardinalityElevenReplaySixWires3_1
def cardinalityElevenReplaySixFix4 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires3.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix3
def cardinalityElevenReplaySixWires4_0 : List (ℕ×MaskRewire 11) := [
  (195,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (197,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (198,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (201,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (202,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (204,[3, 4, 1, 0, 2, 5, 6, 7, 8, 9, 10]),
  (209,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires4_1 : List (ℕ×MaskRewire 11) := [
  (210,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (212,[2, 4, 0, 3, 1, 5, 6, 7, 8, 9, 10]),
  (216,[3, 4, 2, 0, 1, 5, 6, 7, 8, 9, 10]),
  (323,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (325,[1, 3, 0, 4, 2, 5, 6, 10, 7, 8, 9]),
  (326,[3, 1, 0, 4, 2, 5, 6, 10, 7, 8, 9]),
  (329,[1, 3, 4, 0, 2, 5, 6, 10, 7, 8, 9])]
def cardinalityElevenReplaySixWires4_2 : List (ℕ×MaskRewire 11) := [
  (330,[3, 1, 4, 0, 2, 5, 6, 10, 7, 8, 9]),
  (332,[3, 4, 1, 0, 2, 5, 6, 8, 7, 9, 10]),
  (337,[0, 4, 2, 3, 1, 5, 6, 8, 7, 9, 10]),
  (338,[3, 1, 4, 2, 0, 5, 6, 10, 7, 9, 8]),
  (340,[3, 4, 1, 2, 0, 5, 6, 10, 7, 9, 8]),
  (344,[3, 4, 2, 0, 1, 5, 6, 8, 7, 9, 10]),
  (387,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplaySixWires4_3 : List (ℕ×MaskRewire 11) := [
  (389,[1, 3, 0, 4, 2, 5, 10, 6, 7, 8, 9]),
  (390,[3, 1, 0, 4, 2, 5, 10, 6, 7, 8, 9]),
  (393,[1, 3, 4, 0, 2, 5, 9, 6, 7, 8, 10]),
  (394,[3, 1, 4, 0, 2, 5, 9, 6, 7, 8, 10]),
  (396,[3, 4, 1, 0, 2, 5, 8, 7, 6, 9, 10]),
  (401,[0, 4, 2, 3, 1, 5, 8, 7, 6, 9, 10]),
  (402,[4, 0, 2, 3, 1, 5, 9, 6, 7, 10, 8])]
def cardinalityElevenReplaySixWires4_4 : List (ℕ×MaskRewire 11) := [
  (404,[4, 2, 0, 3, 1, 5, 9, 6, 7, 10, 8]),
  (408,[3, 4, 2, 0, 1, 5, 8, 7, 6, 9, 10]),
  (579,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (581,[1, 3, 0, 4, 2, 5, 6, 10, 8, 7, 9]),
  (582,[3, 1, 0, 2, 4, 5, 6, 10, 8, 7, 9]),
  (585,[1, 3, 4, 0, 2, 5, 6, 10, 8, 7, 9]),
  (586,[3, 1, 4, 0, 2, 5, 6, 10, 8, 7, 9])]
def cardinalityElevenReplaySixWires4_5 : List (ℕ×MaskRewire 11) := [
  (588,[3, 4, 1, 0, 2, 5, 6, 9, 8, 7, 10]),
  (593,[0, 4, 2, 3, 1, 5, 6, 9, 8, 7, 10]),
  (594,[3, 1, 4, 2, 0, 5, 6, 10, 8, 7, 9]),
  (596,[3, 4, 1, 2, 0, 5, 6, 10, 8, 7, 9]),
  (600,[3, 4, 2, 0, 1, 5, 6, 9, 8, 7, 10]),
  (643,[0, 1, 2, 3, 4, 5, 9, 7, 8, 6, 10]),
  (645,[1, 3, 0, 4, 2, 5, 10, 6, 8, 7, 9])]
def cardinalityElevenReplaySixWires4_6 : List (ℕ×MaskRewire 11) := [
  (646,[4, 1, 0, 3, 2, 5, 9, 7, 10, 6, 8]),
  (649,[1, 3, 4, 0, 2, 5, 10, 6, 8, 7, 9]),
  (650,[3, 1, 4, 0, 2, 5, 10, 6, 8, 7, 9]),
  (652,[3, 4, 1, 0, 2, 5, 9, 7, 8, 6, 10]),
  (657,[0, 4, 2, 3, 1, 5, 9, 7, 8, 6, 10]),
  (658,[3, 1, 4, 2, 0, 5, 10, 6, 8, 7, 9]),
  (660,[4, 2, 0, 3, 1, 5, 9, 7, 10, 6, 8])]
def cardinalityElevenReplaySixWires4_7 : List (ℕ×MaskRewire 11) := [
  (664,[3, 4, 2, 0, 1, 5, 9, 7, 8, 6, 10]),
  (771,[0, 1, 4, 3, 2, 5, 9, 10, 7, 6, 8]),
  (773,[1, 3, 0, 4, 2, 5, 8, 10, 6, 7, 9]),
  (774,[3, 1, 0, 4, 2, 5, 8, 10, 7, 6, 9]),
  (777,[1, 3, 4, 0, 2, 5, 8, 10, 6, 7, 9]),
  (778,[3, 1, 4, 0, 2, 5, 8, 10, 6, 7, 9]),
  (780,[4, 2, 0, 1, 3, 5, 9, 10, 7, 6, 8])]
def cardinalityElevenReplaySixWires4_8 : List (ℕ×MaskRewire 11) := [
  (785,[0, 2, 4, 3, 1, 5, 9, 10, 7, 6, 8]),
  (786,[3, 1, 4, 2, 0, 5, 8, 10, 6, 7, 9]),
  (788,[4, 2, 0, 3, 1, 5, 9, 10, 7, 6, 8]),
  (792,[3, 2, 4, 0, 1, 5, 9, 10, 7, 6, 8]),
  (1091,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1093,[0, 4, 1, 3, 2, 5, 6, 10, 8, 9, 7]),
  (1094,[3, 0, 1, 4, 2, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySixWires4_9 : List (ℕ×MaskRewire 11) := [
  (1097,[1, 4, 3, 0, 2, 5, 6, 10, 8, 9, 7]),
  (1098,[3, 1, 4, 0, 2, 5, 6, 10, 8, 9, 7]),
  (1100,[3, 4, 1, 0, 2, 5, 6, 10, 8, 9, 7]),
  (1105,[0, 4, 2, 3, 1, 5, 6, 10, 8, 9, 7]),
  (1106,[3, 1, 4, 2, 0, 5, 6, 10, 8, 9, 7]),
  (1108,[3, 4, 1, 2, 0, 5, 6, 10, 8, 9, 7]),
  (1112,[3, 4, 2, 0, 1, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySixWires4_10 : List (ℕ×MaskRewire 11) := [
  (1155,[0, 1, 2, 3, 4, 5, 10, 7, 8, 9, 6]),
  (1157,[1, 3, 0, 4, 2, 5, 9, 7, 10, 8, 6]),
  (1158,[3, 1, 0, 4, 2, 5, 9, 7, 10, 8, 6]),
  (1161,[1, 3, 4, 0, 2, 5, 9, 7, 10, 8, 6]),
  (1162,[3, 1, 4, 0, 2, 5, 9, 7, 10, 8, 6]),
  (1164,[3, 4, 1, 0, 2, 5, 10, 7, 8, 9, 6]),
  (1169,[0, 4, 2, 3, 1, 5, 10, 7, 8, 9, 6])]
def cardinalityElevenReplaySixWires4_11 : List (ℕ×MaskRewire 11) := [
  (1170,[3, 1, 4, 2, 0, 5, 10, 6, 8, 9, 7]),
  (1172,[3, 4, 1, 2, 0, 5, 10, 6, 8, 9, 7]),
  (1176,[3, 4, 2, 0, 1, 5, 10, 7, 8, 9, 6]),
  (1283,[0, 1, 3, 4, 2, 5, 9, 10, 7, 8, 6]),
  (1285,[1, 3, 0, 4, 2, 5, 9, 10, 7, 8, 6]),
  (1286,[3, 1, 0, 4, 2, 5, 9, 10, 7, 8, 6]),
  (1289,[1, 3, 4, 0, 2, 5, 9, 10, 7, 8, 6])]
def cardinalityElevenReplaySixWires4_12 : List (ℕ×MaskRewire 11) := [
  (1290,[3, 1, 4, 0, 2, 5, 9, 10, 7, 8, 6]),
  (1292,[3, 4, 1, 0, 2, 5, 8, 10, 6, 9, 7]),
  (1297,[0, 2, 4, 3, 1, 5, 9, 10, 7, 8, 6]),
  (1298,[3, 1, 4, 2, 0, 5, 8, 10, 6, 9, 7]),
  (1300,[3, 4, 1, 2, 0, 5, 8, 10, 6, 9, 7]),
  (1304,[3, 2, 4, 0, 1, 5, 9, 10, 7, 8, 6]),
  (1539,[0, 1, 4, 3, 2, 5, 9, 10, 8, 6, 7])]
def cardinalityElevenReplaySixWires4_13 : List (ℕ×MaskRewire 11) := [
  (1541,[1, 3, 0, 4, 2, 5, 9, 10, 8, 7, 6]),
  (1542,[3, 1, 0, 4, 2, 5, 9, 10, 8, 7, 6]),
  (1545,[1, 3, 4, 0, 2, 5, 9, 10, 8, 7, 6]),
  (1546,[3, 1, 4, 0, 2, 5, 9, 10, 8, 7, 6]),
  (1548,[3, 4, 1, 0, 2, 5, 9, 10, 8, 6, 7]),
  (1553,[0, 2, 4, 3, 1, 5, 9, 10, 8, 7, 6]),
  (1554,[3, 1, 4, 2, 0, 5, 9, 10, 8, 6, 7])]
def cardinalityElevenReplaySixWires4_14 : List (ℕ×MaskRewire 11) := [
  (1556,[3, 4, 1, 2, 0, 5, 9, 10, 8, 6, 7]),
  (1560,[3, 2, 4, 0, 1, 5, 9, 10, 8, 7, 6])]
def cardinalityElevenReplaySixWires4 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires4_0 ++ cardinalityElevenReplaySixWires4_1 ++ cardinalityElevenReplaySixWires4_2 ++ cardinalityElevenReplaySixWires4_3 ++ cardinalityElevenReplaySixWires4_4 ++ cardinalityElevenReplaySixWires4_5 ++ cardinalityElevenReplaySixWires4_6 ++ cardinalityElevenReplaySixWires4_7 ++ cardinalityElevenReplaySixWires4_8 ++ cardinalityElevenReplaySixWires4_9 ++ cardinalityElevenReplaySixWires4_10 ++ cardinalityElevenReplaySixWires4_11 ++ cardinalityElevenReplaySixWires4_12 ++ cardinalityElevenReplaySixWires4_13 ++ cardinalityElevenReplaySixWires4_14
def cardinalityElevenReplaySixFix5 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires4.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix4
def cardinalityElevenReplaySixWires5_0 : List (ℕ×MaskRewire 11) := [
  (199,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (203,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (205,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (206,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (211,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (213,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (214,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires5_1 : List (ℕ×MaskRewire 11) := [
  (217,[0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (218,[3, 1, 4, 0, 2, 5, 6, 7, 8, 9, 10]),
  (220,[4, 3, 0, 1, 2, 5, 6, 7, 8, 9, 10]),
  (327,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (331,[0, 2, 4, 1, 3, 5, 6, 10, 7, 9, 8]),
  (333,[0, 4, 2, 1, 3, 5, 6, 10, 7, 8, 9]),
  (334,[4, 2, 0, 1, 3, 5, 6, 10, 7, 9, 8])]
def cardinalityElevenReplaySixWires5_2 : List (ℕ×MaskRewire 11) := [
  (339,[0, 1, 4, 3, 2, 5, 6, 8, 7, 9, 10]),
  (341,[0, 4, 2, 3, 1, 5, 6, 10, 7, 8, 9]),
  (342,[4, 0, 2, 3, 1, 5, 6, 10, 7, 8, 9]),
  (345,[0, 3, 4, 1, 2, 5, 6, 8, 7, 9, 10]),
  (346,[4, 0, 3, 2, 1, 5, 6, 10, 7, 8, 9]),
  (348,[4, 3, 0, 1, 2, 5, 6, 8, 7, 9, 10]),
  (391,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplaySixWires5_3 : List (ℕ×MaskRewire 11) := [
  (395,[2, 1, 4, 0, 3, 5, 9, 6, 7, 8, 10]),
  (397,[2, 4, 1, 0, 3, 5, 9, 6, 7, 8, 10]),
  (398,[4, 2, 1, 0, 3, 5, 9, 6, 7, 8, 10]),
  (403,[0, 1, 4, 3, 2, 5, 8, 7, 6, 9, 10]),
  (405,[2, 4, 1, 3, 0, 5, 9, 6, 7, 8, 10]),
  (406,[4, 0, 2, 3, 1, 5, 10, 6, 7, 8, 9]),
  (409,[0, 3, 4, 1, 2, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplaySixWires5_4 : List (ℕ×MaskRewire 11) := [
  (410,[4, 0, 3, 2, 1, 5, 10, 6, 7, 8, 9]),
  (412,[4, 3, 0, 1, 2, 5, 8, 7, 6, 9, 10]),
  (583,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (587,[0, 2, 4, 1, 3, 5, 6, 10, 8, 7, 9]),
  (589,[0, 4, 2, 1, 3, 5, 6, 10, 8, 7, 9]),
  (590,[4, 2, 0, 1, 3, 5, 6, 10, 8, 7, 9]),
  (595,[0, 1, 4, 3, 2, 5, 6, 9, 8, 7, 10])]
def cardinalityElevenReplaySixWires5_5 : List (ℕ×MaskRewire 11) := [
  (597,[0, 4, 2, 3, 1, 5, 6, 10, 8, 7, 9]),
  (598,[4, 0, 2, 3, 1, 5, 6, 10, 8, 7, 9]),
  (601,[0, 3, 4, 1, 2, 5, 6, 9, 8, 7, 10]),
  (602,[3, 2, 4, 1, 0, 5, 6, 10, 8, 7, 9]),
  (604,[4, 3, 0, 1, 2, 5, 6, 9, 8, 7, 10]),
  (647,[0, 1, 2, 3, 4, 5, 9, 7, 8, 6, 10]),
  (651,[0, 2, 4, 1, 3, 5, 10, 6, 8, 7, 9])]
def cardinalityElevenReplaySixWires5_6 : List (ℕ×MaskRewire 11) := [
  (653,[0, 4, 2, 1, 3, 5, 10, 6, 8, 7, 9]),
  (654,[4, 2, 1, 0, 3, 5, 9, 6, 8, 7, 10]),
  (659,[0, 1, 4, 3, 2, 5, 9, 7, 8, 6, 10]),
  (661,[0, 4, 2, 3, 1, 5, 10, 6, 8, 7, 9]),
  (662,[4, 0, 2, 3, 1, 5, 10, 6, 8, 7, 9]),
  (665,[0, 3, 4, 1, 2, 5, 9, 7, 8, 6, 10]),
  (666,[4, 2, 3, 0, 1, 5, 9, 6, 8, 7, 10])]
def cardinalityElevenReplaySixWires5_7 : List (ℕ×MaskRewire 11) := [
  (668,[4, 3, 0, 1, 2, 5, 9, 7, 8, 6, 10]),
  (775,[2, 0, 1, 4, 3, 5, 9, 10, 7, 6, 8]),
  (779,[0, 2, 4, 1, 3, 5, 8, 10, 6, 7, 9]),
  (781,[0, 4, 2, 1, 3, 5, 8, 10, 6, 7, 9]),
  (782,[4, 2, 1, 0, 3, 5, 9, 8, 7, 6, 10]),
  (787,[2, 0, 3, 4, 1, 5, 9, 10, 7, 6, 8]),
  (789,[0, 4, 2, 3, 1, 5, 8, 10, 6, 7, 9])]
def cardinalityElevenReplaySixWires5_8 : List (ℕ×MaskRewire 11) := [
  (790,[4, 0, 2, 3, 1, 5, 8, 10, 6, 7, 9]),
  (793,[1, 3, 4, 0, 2, 5, 9, 8, 7, 6, 10]),
  (794,[4, 0, 3, 2, 1, 5, 8, 10, 7, 6, 9]),
  (796,[4, 3, 1, 0, 2, 5, 9, 8, 7, 6, 10]),
  (1095,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1099,[0, 2, 4, 1, 3, 5, 6, 10, 8, 9, 7]),
  (1101,[2, 3, 0, 1, 4, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySixWires5_9 : List (ℕ×MaskRewire 11) := [
  (1102,[4, 2, 0, 1, 3, 5, 6, 10, 8, 9, 7]),
  (1107,[0, 1, 4, 3, 2, 5, 6, 10, 8, 9, 7]),
  (1109,[1, 3, 0, 4, 2, 5, 6, 10, 8, 9, 7]),
  (1110,[4, 1, 0, 3, 2, 5, 6, 10, 8, 9, 7]),
  (1113,[0, 3, 4, 1, 2, 5, 6, 10, 8, 9, 7]),
  (1114,[4, 0, 3, 1, 2, 5, 6, 10, 8, 9, 7]),
  (1116,[4, 3, 0, 1, 2, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySixWires5_10 : List (ℕ×MaskRewire 11) := [
  (1159,[0, 1, 2, 3, 4, 5, 10, 7, 8, 9, 6]),
  (1163,[0, 2, 4, 1, 3, 5, 10, 6, 8, 9, 7]),
  (1165,[2, 4, 1, 0, 3, 5, 9, 7, 10, 8, 6]),
  (1166,[4, 2, 0, 1, 3, 5, 10, 6, 8, 9, 7]),
  (1171,[0, 1, 4, 3, 2, 5, 10, 7, 8, 9, 6]),
  (1173,[2, 4, 1, 3, 0, 5, 9, 6, 10, 8, 7]),
  (1174,[4, 2, 1, 3, 0, 5, 9, 6, 10, 8, 7])]
def cardinalityElevenReplaySixWires5_11 : List (ℕ×MaskRewire 11) := [
  (1177,[0, 3, 4, 1, 2, 5, 10, 7, 8, 9, 6]),
  (1178,[4, 0, 3, 2, 1, 5, 9, 7, 10, 8, 6]),
  (1180,[4, 3, 0, 1, 2, 5, 10, 7, 8, 9, 6]),
  (1287,[2, 0, 1, 4, 3, 5, 9, 10, 7, 8, 6]),
  (1291,[0, 2, 4, 1, 3, 5, 8, 10, 6, 9, 7]),
  (1293,[2, 4, 1, 0, 3, 5, 9, 10, 7, 8, 6]),
  (1294,[4, 2, 0, 1, 3, 5, 8, 10, 6, 9, 7])]
def cardinalityElevenReplaySixWires5_12 : List (ℕ×MaskRewire 11) := [
  (1299,[2, 0, 3, 4, 1, 5, 9, 10, 7, 8, 6]),
  (1301,[2, 3, 0, 4, 1, 5, 9, 10, 7, 8, 6]),
  (1302,[4, 0, 2, 3, 1, 5, 9, 10, 7, 8, 6]),
  (1305,[0, 4, 3, 2, 1, 5, 9, 10, 7, 8, 6]),
  (1306,[4, 0, 3, 2, 1, 5, 9, 10, 7, 8, 6]),
  (1308,[4, 3, 0, 1, 2, 5, 8, 10, 6, 9, 7]),
  (1543,[2, 0, 1, 4, 3, 5, 9, 10, 8, 7, 6])]
def cardinalityElevenReplaySixWires5_13 : List (ℕ×MaskRewire 11) := [
  (1547,[0, 2, 4, 1, 3, 5, 9, 10, 8, 6, 7]),
  (1549,[0, 4, 2, 1, 3, 5, 9, 10, 8, 7, 6]),
  (1550,[4, 2, 0, 1, 3, 5, 9, 10, 8, 6, 7]),
  (1555,[2, 0, 3, 4, 1, 5, 9, 10, 8, 7, 6]),
  (1557,[0, 4, 2, 3, 1, 5, 9, 10, 8, 7, 6]),
  (1558,[4, 0, 2, 3, 1, 5, 9, 10, 8, 7, 6]),
  (1561,[1, 3, 4, 0, 2, 5, 9, 8, 10, 6, 7])]
def cardinalityElevenReplaySixWires5_14 : List (ℕ×MaskRewire 11) := [
  (1562,[4, 0, 3, 2, 1, 5, 9, 10, 8, 7, 6]),
  (1564,[4, 3, 0, 1, 2, 5, 9, 10, 8, 6, 7])]
def cardinalityElevenReplaySixWires5 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires5_0 ++ cardinalityElevenReplaySixWires5_1 ++ cardinalityElevenReplaySixWires5_2 ++ cardinalityElevenReplaySixWires5_3 ++ cardinalityElevenReplaySixWires5_4 ++ cardinalityElevenReplaySixWires5_5 ++ cardinalityElevenReplaySixWires5_6 ++ cardinalityElevenReplaySixWires5_7 ++ cardinalityElevenReplaySixWires5_8 ++ cardinalityElevenReplaySixWires5_9 ++ cardinalityElevenReplaySixWires5_10 ++ cardinalityElevenReplaySixWires5_11 ++ cardinalityElevenReplaySixWires5_12 ++ cardinalityElevenReplaySixWires5_13 ++ cardinalityElevenReplaySixWires5_14
def cardinalityElevenReplaySixFix6 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires5.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix5
def cardinalityElevenReplaySixWires6_0 : List (ℕ×MaskRewire 11) := [
  (451,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (453,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (454,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (457,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (458,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (460,[3, 4, 1, 0, 2, 5, 6, 7, 8, 9, 10]),
  (465,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires6_1 : List (ℕ×MaskRewire 11) := [
  (466,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (468,[2, 4, 0, 3, 1, 5, 6, 7, 8, 9, 10]),
  (472,[3, 4, 2, 0, 1, 5, 6, 7, 8, 9, 10]),
  (707,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (709,[1, 3, 0, 4, 2, 5, 6, 7, 10, 8, 9]),
  (710,[3, 1, 0, 2, 4, 5, 6, 7, 10, 8, 9]),
  (713,[1, 3, 4, 0, 2, 5, 6, 7, 10, 8, 9])]
def cardinalityElevenReplaySixWires6_2 : List (ℕ×MaskRewire 11) := [
  (714,[3, 1, 4, 0, 2, 5, 6, 7, 10, 8, 9]),
  (716,[3, 4, 1, 0, 2, 5, 6, 7, 9, 8, 10]),
  (721,[0, 4, 2, 3, 1, 5, 6, 7, 9, 8, 10]),
  (722,[3, 1, 4, 2, 0, 5, 6, 7, 10, 8, 9]),
  (724,[3, 4, 1, 2, 0, 5, 6, 7, 10, 8, 9]),
  (728,[3, 4, 2, 0, 1, 5, 6, 7, 9, 8, 10]),
  (835,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10])]
def cardinalityElevenReplaySixWires6_3 : List (ℕ×MaskRewire 11) := [
  (837,[1, 3, 0, 4, 2, 5, 6, 10, 7, 8, 9]),
  (838,[4, 1, 0, 3, 2, 5, 7, 9, 6, 8, 10]),
  (841,[1, 3, 4, 0, 2, 5, 6, 10, 7, 8, 9]),
  (842,[3, 1, 4, 0, 2, 5, 6, 10, 7, 8, 9]),
  (844,[3, 4, 1, 0, 2, 5, 6, 9, 8, 7, 10]),
  (849,[0, 4, 2, 3, 1, 5, 6, 9, 8, 7, 10]),
  (850,[3, 1, 4, 2, 0, 5, 6, 10, 7, 8, 9])]
def cardinalityElevenReplaySixWires6_4 : List (ℕ×MaskRewire 11) := [
  (852,[4, 2, 0, 3, 1, 5, 7, 10, 6, 8, 9]),
  (856,[3, 4, 2, 0, 1, 5, 6, 9, 8, 7, 10]),
  (899,[0, 1, 2, 3, 4, 5, 9, 7, 8, 6, 10]),
  (901,[1, 3, 0, 4, 2, 5, 10, 7, 6, 8, 9]),
  (902,[4, 1, 0, 3, 2, 5, 10, 7, 6, 8, 9]),
  (905,[1, 3, 4, 0, 2, 5, 10, 7, 6, 8, 9]),
  (906,[3, 1, 4, 0, 2, 5, 10, 7, 6, 8, 9])]
def cardinalityElevenReplaySixWires6_5 : List (ℕ×MaskRewire 11) := [
  (908,[3, 4, 1, 0, 2, 5, 9, 7, 8, 6, 10]),
  (913,[0, 4, 2, 3, 1, 5, 9, 7, 8, 6, 10]),
  (914,[3, 1, 4, 2, 0, 5, 10, 7, 6, 8, 9]),
  (916,[4, 2, 0, 3, 1, 5, 10, 7, 6, 8, 9]),
  (920,[3, 4, 2, 0, 1, 5, 9, 7, 8, 6, 10]),
  (1219,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1221,[0, 4, 1, 3, 2, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires6_6 : List (ℕ×MaskRewire 11) := [
  (1222,[3, 0, 1, 4, 2, 5, 6, 7, 10, 9, 8]),
  (1225,[1, 4, 3, 0, 2, 5, 6, 7, 10, 9, 8]),
  (1226,[3, 1, 4, 0, 2, 5, 6, 7, 10, 9, 8]),
  (1228,[3, 4, 1, 0, 2, 5, 6, 7, 10, 9, 8]),
  (1233,[0, 4, 2, 3, 1, 5, 6, 7, 10, 9, 8]),
  (1234,[3, 1, 4, 2, 0, 5, 6, 7, 10, 9, 8]),
  (1236,[3, 4, 1, 2, 0, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires6_7 : List (ℕ×MaskRewire 11) := [
  (1240,[3, 4, 2, 0, 1, 5, 6, 7, 10, 9, 8]),
  (1347,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1349,[1, 3, 0, 4, 2, 5, 6, 9, 8, 10, 7]),
  (1350,[4, 1, 0, 3, 2, 5, 8, 9, 6, 10, 7]),
  (1353,[1, 4, 3, 0, 2, 5, 8, 10, 6, 9, 7]),
  (1354,[4, 1, 3, 0, 2, 5, 8, 10, 6, 9, 7]),
  (1356,[3, 4, 1, 0, 2, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySixWires6_8 : List (ℕ×MaskRewire 11) := [
  (1361,[0, 4, 2, 3, 1, 5, 6, 10, 8, 9, 7]),
  (1362,[3, 1, 4, 2, 0, 5, 6, 10, 7, 9, 8]),
  (1364,[3, 4, 1, 2, 0, 5, 6, 10, 7, 9, 8]),
  (1368,[3, 4, 2, 0, 1, 5, 6, 10, 8, 9, 7]),
  (1411,[0, 1, 2, 3, 4, 5, 10, 7, 8, 9, 6]),
  (1413,[1, 4, 0, 3, 2, 5, 10, 8, 6, 9, 7]),
  (1414,[4, 1, 0, 3, 2, 5, 10, 8, 6, 9, 7])]
def cardinalityElevenReplaySixWires6_9 : List (ℕ×MaskRewire 11) := [
  (1417,[1, 4, 3, 0, 2, 5, 10, 8, 6, 9, 7]),
  (1418,[4, 1, 3, 0, 2, 5, 10, 8, 6, 9, 7]),
  (1420,[3, 4, 1, 0, 2, 5, 10, 7, 8, 9, 6]),
  (1425,[0, 4, 2, 3, 1, 5, 10, 7, 8, 9, 6]),
  (1426,[3, 1, 4, 2, 0, 5, 10, 7, 6, 9, 8]),
  (1428,[3, 4, 1, 2, 0, 5, 10, 7, 6, 9, 8]),
  (1432,[3, 4, 2, 0, 1, 5, 10, 7, 8, 9, 6])]
def cardinalityElevenReplaySixWires6_10 : List (ℕ×MaskRewire 11) := [
  (1603,[1, 0, 3, 4, 2, 5, 6, 9, 10, 8, 7]),
  (1605,[1, 3, 0, 4, 2, 5, 6, 9, 10, 8, 7]),
  (1606,[3, 1, 0, 4, 2, 5, 6, 9, 10, 8, 7]),
  (1609,[1, 3, 4, 0, 2, 5, 6, 9, 10, 8, 7]),
  (1610,[3, 1, 4, 0, 2, 5, 6, 9, 10, 8, 7]),
  (1612,[3, 4, 1, 0, 2, 5, 6, 9, 10, 7, 8]),
  (1617,[1, 3, 2, 4, 0, 5, 6, 9, 10, 8, 7])]
def cardinalityElevenReplaySixWires6_11 : List (ℕ×MaskRewire 11) := [
  (1618,[3, 1, 4, 2, 0, 5, 6, 9, 10, 7, 8]),
  (1620,[3, 4, 1, 2, 0, 5, 6, 9, 10, 7, 8]),
  (1624,[4, 3, 2, 1, 0, 5, 6, 9, 10, 8, 7]),
  (1667,[0, 1, 4, 3, 2, 5, 10, 6, 9, 8, 7]),
  (1669,[1, 3, 0, 4, 2, 5, 9, 7, 10, 8, 6]),
  (1670,[4, 1, 0, 3, 2, 5, 10, 6, 9, 8, 7]),
  (1673,[1, 3, 4, 0, 2, 5, 9, 7, 10, 8, 6])]
def cardinalityElevenReplaySixWires6_12 : List (ℕ×MaskRewire 11) := [
  (1674,[3, 1, 4, 0, 2, 5, 9, 7, 10, 8, 6]),
  (1676,[3, 4, 1, 0, 2, 5, 9, 7, 10, 6, 8]),
  (1681,[1, 3, 2, 4, 0, 5, 9, 6, 10, 8, 7]),
  (1682,[3, 1, 4, 2, 0, 5, 9, 7, 10, 6, 8]),
  (1684,[3, 4, 1, 2, 0, 5, 9, 7, 10, 6, 8]),
  (1688,[4, 3, 2, 1, 0, 5, 9, 6, 10, 8, 7]),
  (1795,[0, 1, 4, 3, 2, 5, 10, 9, 6, 8, 7])]
def cardinalityElevenReplaySixWires6_13 : List (ℕ×MaskRewire 11) := [
  (1797,[1, 3, 0, 4, 2, 5, 10, 9, 6, 8, 7]),
  (1798,[4, 1, 0, 3, 2, 5, 10, 9, 6, 8, 7]),
  (1801,[0, 3, 2, 1, 4, 5, 10, 9, 6, 8, 7]),
  (1802,[4, 0, 2, 1, 3, 5, 10, 9, 6, 8, 7]),
  (1804,[4, 3, 0, 1, 2, 5, 10, 9, 6, 8, 7]),
  (1809,[1, 3, 2, 4, 0, 5, 10, 9, 6, 8, 7]),
  (1810,[4, 1, 2, 3, 0, 5, 10, 9, 6, 8, 7])]
def cardinalityElevenReplaySixWires6_14 : List (ℕ×MaskRewire 11) := [
  (1812,[4, 3, 1, 2, 0, 5, 10, 9, 6, 8, 7]),
  (1816,[4, 3, 2, 1, 0, 5, 10, 9, 6, 8, 7])]
def cardinalityElevenReplaySixWires6 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires6_0 ++ cardinalityElevenReplaySixWires6_1 ++ cardinalityElevenReplaySixWires6_2 ++ cardinalityElevenReplaySixWires6_3 ++ cardinalityElevenReplaySixWires6_4 ++ cardinalityElevenReplaySixWires6_5 ++ cardinalityElevenReplaySixWires6_6 ++ cardinalityElevenReplaySixWires6_7 ++ cardinalityElevenReplaySixWires6_8 ++ cardinalityElevenReplaySixWires6_9 ++ cardinalityElevenReplaySixWires6_10 ++ cardinalityElevenReplaySixWires6_11 ++ cardinalityElevenReplaySixWires6_12 ++ cardinalityElevenReplaySixWires6_13 ++ cardinalityElevenReplaySixWires6_14
def cardinalityElevenReplaySixFix7 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires6.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix6
def cardinalityElevenReplaySixWires7_0 : List (ℕ×MaskRewire 11) := [
  (71,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (75,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (77,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (78,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (83,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (85,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (86,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires7_1 : List (ℕ×MaskRewire 11) := [
  (89,[0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (90,[3, 1, 4, 0, 2, 5, 6, 7, 8, 9, 10]),
  (92,[4, 3, 0, 1, 2, 5, 6, 7, 8, 9, 10]),
  (135,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (139,[0, 2, 4, 1, 3, 5, 10, 6, 8, 9, 7]),
  (141,[0, 4, 2, 1, 3, 5, 10, 6, 8, 7, 9]),
  (142,[4, 2, 0, 1, 3, 5, 10, 6, 8, 9, 7])]
def cardinalityElevenReplaySixWires7_2 : List (ℕ×MaskRewire 11) := [
  (147,[0, 1, 4, 3, 2, 5, 7, 6, 8, 9, 10]),
  (149,[0, 4, 2, 3, 1, 5, 10, 6, 8, 7, 9]),
  (150,[4, 0, 2, 3, 1, 5, 10, 6, 8, 7, 9]),
  (153,[0, 3, 4, 1, 2, 5, 7, 6, 8, 9, 10]),
  (154,[4, 0, 3, 2, 1, 5, 10, 6, 7, 8, 9]),
  (156,[4, 3, 0, 1, 2, 5, 7, 6, 8, 9, 10]),
  (263,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplaySixWires7_3 : List (ℕ×MaskRewire 11) := [
  (267,[0, 2, 4, 1, 3, 5, 10, 7, 6, 9, 8]),
  (269,[0, 4, 2, 1, 3, 5, 10, 7, 6, 8, 9]),
  (270,[4, 2, 0, 1, 3, 5, 10, 7, 6, 9, 8]),
  (275,[0, 1, 4, 3, 2, 5, 8, 7, 6, 9, 10]),
  (277,[0, 4, 2, 3, 1, 5, 10, 7, 6, 8, 9]),
  (278,[4, 0, 2, 3, 1, 5, 10, 7, 6, 8, 9]),
  (281,[0, 3, 4, 1, 2, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplaySixWires7_4 : List (ℕ×MaskRewire 11) := [
  (282,[4, 0, 3, 2, 1, 5, 10, 7, 6, 8, 9]),
  (284,[4, 3, 0, 1, 2, 5, 8, 7, 6, 9, 10]),
  (519,[0, 1, 2, 3, 4, 5, 9, 7, 8, 6, 10]),
  (523,[0, 2, 4, 1, 3, 5, 10, 7, 8, 6, 9]),
  (525,[0, 4, 2, 1, 3, 5, 10, 7, 8, 6, 9]),
  (526,[4, 2, 0, 1, 3, 5, 10, 7, 8, 6, 9]),
  (531,[0, 1, 4, 3, 2, 5, 9, 7, 8, 6, 10])]
def cardinalityElevenReplaySixWires7_5 : List (ℕ×MaskRewire 11) := [
  (533,[0, 4, 2, 3, 1, 5, 10, 7, 8, 6, 9]),
  (534,[4, 0, 2, 3, 1, 5, 10, 7, 8, 6, 9]),
  (537,[0, 3, 4, 1, 2, 5, 9, 7, 8, 6, 10]),
  (538,[3, 2, 4, 1, 0, 5, 10, 7, 8, 6, 9]),
  (540,[4, 3, 0, 1, 2, 5, 9, 7, 8, 6, 10]),
  (1031,[0, 1, 2, 3, 4, 5, 10, 7, 8, 9, 6]),
  (1035,[0, 2, 4, 1, 3, 5, 10, 7, 8, 9, 6])]
def cardinalityElevenReplaySixWires7_6 : List (ℕ×MaskRewire 11) := [
  (1037,[2, 3, 0, 1, 4, 5, 10, 7, 8, 9, 6]),
  (1038,[4, 2, 0, 1, 3, 5, 10, 7, 8, 9, 6]),
  (1043,[0, 1, 4, 3, 2, 5, 10, 7, 8, 9, 6]),
  (1045,[1, 3, 0, 4, 2, 5, 10, 7, 8, 9, 6]),
  (1046,[4, 1, 0, 3, 2, 5, 10, 7, 8, 9, 6]),
  (1049,[0, 3, 4, 1, 2, 5, 10, 7, 8, 9, 6]),
  (1050,[4, 0, 3, 1, 2, 5, 10, 7, 8, 9, 6])]
def cardinalityElevenReplaySixWires7_7 : List (ℕ×MaskRewire 11) := [
  (1052,[4, 3, 0, 1, 2, 5, 10, 7, 8, 9, 6])]
def cardinalityElevenReplaySixWires7 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires7_0 ++ cardinalityElevenReplaySixWires7_1 ++ cardinalityElevenReplaySixWires7_2 ++ cardinalityElevenReplaySixWires7_3 ++ cardinalityElevenReplaySixWires7_4 ++ cardinalityElevenReplaySixWires7_5 ++ cardinalityElevenReplaySixWires7_6 ++ cardinalityElevenReplaySixWires7_7
def cardinalityElevenReplaySixFix8 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires7.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix7
def cardinalityElevenReplaySixFix9 : List (ℕ×Bool) := (71,true) :: cardinalityElevenReplaySixFix7
def cardinalityElevenReplaySixFix10 : List (ℕ×Bool) := (451,true) :: cardinalityElevenReplaySixFix6
def cardinalityElevenReplaySixFix11 : List (ℕ×Bool) := (199,true) :: cardinalityElevenReplaySixFix5
def cardinalityElevenReplaySixWires11_0 : List (ℕ×MaskRewire 11) := [
  (331,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (333,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (334,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (339,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (341,[0, 2, 1, 4, 3, 5, 6, 7, 8, 9, 10]),
  (342,[2, 1, 0, 4, 3, 5, 6, 7, 8, 9, 10]),
  (395,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10])]
def cardinalityElevenReplaySixWires11_1 : List (ℕ×MaskRewire 11) := [
  (397,[1, 2, 0, 3, 4, 5, 7, 6, 8, 10, 9]),
  (398,[2, 1, 0, 3, 4, 5, 7, 6, 8, 10, 9]),
  (403,[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10]),
  (405,[0, 2, 1, 4, 3, 5, 7, 6, 8, 9, 10]),
  (406,[2, 0, 1, 4, 3, 5, 7, 6, 8, 10, 9]),
  (587,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (589,[0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9])]
def cardinalityElevenReplaySixWires11_2 : List (ℕ×MaskRewire 11) := [
  (590,[2, 0, 1, 3, 4, 5, 6, 7, 10, 8, 9]),
  (595,[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10]),
  (597,[0, 2, 1, 4, 3, 5, 6, 7, 9, 8, 10]),
  (598,[2, 0, 1, 4, 3, 5, 6, 7, 10, 8, 9]),
  (651,[1, 0, 2, 3, 4, 5, 7, 6, 10, 8, 9]),
  (653,[1, 2, 0, 3, 4, 5, 7, 6, 10, 8, 9]),
  (654,[2, 0, 1, 3, 4, 5, 7, 6, 10, 8, 9])]
def cardinalityElevenReplaySixWires11_3 : List (ℕ×MaskRewire 11) := [
  (659,[1, 0, 2, 4, 3, 5, 7, 6, 10, 8, 9]),
  (661,[0, 2, 1, 4, 3, 5, 7, 6, 10, 8, 9]),
  (662,[2, 0, 1, 4, 3, 5, 7, 6, 10, 8, 9]),
  (1099,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1101,[0, 2, 1, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1102,[2, 0, 1, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1107,[0, 1, 2, 4, 3, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires11_4 : List (ℕ×MaskRewire 11) := [
  (1109,[0, 2, 1, 4, 3, 5, 6, 7, 10, 9, 8]),
  (1110,[2, 0, 1, 4, 3, 5, 6, 7, 10, 9, 8]),
  (1163,[1, 0, 2, 3, 4, 5, 7, 6, 10, 9, 8]),
  (1165,[0, 2, 1, 3, 4, 5, 7, 6, 10, 9, 8]),
  (1166,[2, 0, 1, 3, 4, 5, 7, 6, 10, 9, 8]),
  (1171,[1, 0, 2, 4, 3, 5, 7, 6, 10, 9, 8]),
  (1173,[0, 2, 1, 4, 3, 5, 7, 6, 10, 9, 8])]
def cardinalityElevenReplaySixWires11_5 : List (ℕ×MaskRewire 11) := [
  (1174,[2, 0, 1, 4, 3, 5, 7, 6, 10, 9, 8])]
def cardinalityElevenReplaySixWires11 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires11_0 ++ cardinalityElevenReplaySixWires11_1 ++ cardinalityElevenReplaySixWires11_2 ++ cardinalityElevenReplaySixWires11_3 ++ cardinalityElevenReplaySixWires11_4 ++ cardinalityElevenReplaySixWires11_5
def cardinalityElevenReplaySixFix12 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires11.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix11
def cardinalityElevenReplaySixWires12_0 : List (ℕ×MaskRewire 11) := [
  (841,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (842,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (844,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (849,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (850,[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (852,[2, 1, 0, 4, 3, 5, 6, 7, 8, 9, 10]),
  (905,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10])]
def cardinalityElevenReplaySixWires12_1 : List (ℕ×MaskRewire 11) := [
  (906,[2, 0, 1, 3, 4, 5, 7, 6, 9, 8, 10]),
  (908,[2, 1, 0, 3, 4, 5, 7, 6, 9, 8, 10]),
  (913,[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10]),
  (914,[2, 0, 1, 4, 3, 5, 7, 6, 9, 8, 10]),
  (916,[2, 1, 0, 4, 3, 5, 7, 6, 8, 9, 10]),
  (1353,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1354,[2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9])]
def cardinalityElevenReplaySixWires12_2 : List (ℕ×MaskRewire 11) := [
  (1356,[2, 1, 0, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1361,[0, 1, 2, 4, 3, 5, 6, 7, 8, 10, 9]),
  (1362,[2, 0, 1, 4, 3, 5, 6, 7, 8, 10, 9]),
  (1364,[2, 1, 0, 4, 3, 5, 6, 7, 8, 10, 9]),
  (1417,[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9]),
  (1418,[2, 0, 1, 3, 4, 5, 7, 6, 8, 10, 9]),
  (1420,[2, 1, 0, 3, 4, 5, 7, 6, 8, 10, 9])]
def cardinalityElevenReplaySixWires12_3 : List (ℕ×MaskRewire 11) := [
  (1425,[0, 1, 2, 4, 3, 5, 7, 6, 8, 10, 9]),
  (1426,[2, 0, 1, 4, 3, 5, 7, 6, 8, 10, 9]),
  (1428,[2, 1, 0, 4, 3, 5, 7, 6, 8, 10, 9]),
  (1609,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1610,[2, 0, 1, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1612,[2, 1, 0, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1617,[0, 1, 2, 4, 3, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires12_4 : List (ℕ×MaskRewire 11) := [
  (1618,[2, 0, 1, 4, 3, 5, 6, 7, 10, 8, 9]),
  (1620,[2, 1, 0, 4, 3, 5, 6, 7, 10, 9, 8]),
  (1673,[0, 1, 2, 3, 4, 5, 7, 6, 10, 8, 9]),
  (1674,[2, 0, 1, 3, 4, 5, 7, 6, 10, 8, 9]),
  (1676,[2, 1, 0, 3, 4, 5, 7, 6, 10, 8, 9]),
  (1681,[0, 2, 1, 4, 3, 5, 7, 6, 10, 8, 9]),
  (1682,[2, 0, 1, 4, 3, 5, 7, 6, 10, 8, 9])]
def cardinalityElevenReplaySixWires12_5 : List (ℕ×MaskRewire 11) := [
  (1684,[2, 1, 0, 4, 3, 5, 7, 6, 10, 8, 9])]
def cardinalityElevenReplaySixWires12 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires12_0 ++ cardinalityElevenReplaySixWires12_1 ++ cardinalityElevenReplaySixWires12_2 ++ cardinalityElevenReplaySixWires12_3 ++ cardinalityElevenReplaySixWires12_4 ++ cardinalityElevenReplaySixWires12_5
def cardinalityElevenReplaySixFix13 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires12.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix12
def cardinalityElevenReplaySixFix14 : List (ℕ×Bool) := (841,true) :: cardinalityElevenReplaySixFix12
def cardinalityElevenReplaySixFix15 : List (ℕ×Bool) := (331,true) :: cardinalityElevenReplaySixFix11
def cardinalityElevenReplaySixFix16 : List (ℕ×Bool) := (195,true) :: cardinalityElevenReplaySixFix4
def cardinalityElevenReplaySixWires16_0 : List (ℕ×MaskRewire 11) := [
  (325,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (326,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (329,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (330,[1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10]),
  (337,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (338,[1, 0, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (389,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10])]
def cardinalityElevenReplaySixWires16_1 : List (ℕ×MaskRewire 11) := [
  (390,[1, 0, 2, 4, 3, 5, 7, 6, 8, 10, 9]),
  (393,[0, 1, 3, 2, 4, 5, 7, 6, 8, 10, 9]),
  (394,[1, 0, 4, 2, 3, 5, 7, 6, 8, 9, 10]),
  (401,[0, 1, 4, 3, 2, 5, 7, 6, 8, 9, 10]),
  (402,[1, 0, 4, 3, 2, 5, 7, 6, 8, 9, 10]),
  (581,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (582,[1, 0, 2, 4, 3, 5, 6, 7, 10, 8, 9])]
def cardinalityElevenReplaySixWires16_2 : List (ℕ×MaskRewire 11) := [
  (585,[0, 1, 3, 2, 4, 5, 6, 7, 10, 8, 9]),
  (586,[1, 0, 4, 2, 3, 5, 6, 7, 9, 8, 10]),
  (593,[0, 1, 4, 3, 2, 5, 6, 7, 9, 8, 10]),
  (594,[1, 0, 4, 3, 2, 5, 6, 7, 9, 8, 10]),
  (645,[0, 1, 2, 4, 3, 5, 7, 6, 10, 8, 9]),
  (646,[1, 0, 2, 4, 3, 5, 7, 6, 10, 8, 9]),
  (649,[0, 1, 3, 2, 4, 5, 7, 6, 10, 8, 9])]
def cardinalityElevenReplaySixWires16_3 : List (ℕ×MaskRewire 11) := [
  (650,[1, 0, 4, 2, 3, 5, 7, 6, 10, 8, 9]),
  (657,[0, 1, 3, 4, 2, 5, 7, 6, 10, 8, 9]),
  (658,[1, 0, 3, 4, 2, 5, 7, 6, 10, 8, 9]),
  (1093,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1094,[1, 0, 2, 4, 3, 5, 6, 7, 10, 9, 8]),
  (1097,[0, 1, 4, 2, 3, 5, 6, 7, 10, 9, 8]),
  (1098,[1, 0, 4, 2, 3, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires16_4 : List (ℕ×MaskRewire 11) := [
  (1105,[0, 1, 4, 3, 2, 5, 6, 7, 10, 9, 8]),
  (1106,[1, 0, 4, 3, 2, 5, 6, 7, 10, 9, 8]),
  (1157,[0, 1, 2, 3, 4, 5, 7, 6, 10, 9, 8]),
  (1158,[1, 0, 2, 4, 3, 5, 7, 6, 10, 9, 8]),
  (1161,[0, 1, 3, 2, 4, 5, 7, 6, 10, 9, 8]),
  (1162,[1, 0, 4, 2, 3, 5, 7, 6, 10, 9, 8]),
  (1169,[0, 1, 3, 4, 2, 5, 7, 6, 10, 9, 8])]
def cardinalityElevenReplaySixWires16_5 : List (ℕ×MaskRewire 11) := [
  (1170,[1, 0, 3, 4, 2, 5, 7, 6, 10, 9, 8])]
def cardinalityElevenReplaySixWires16 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires16_0 ++ cardinalityElevenReplaySixWires16_1 ++ cardinalityElevenReplaySixWires16_2 ++ cardinalityElevenReplaySixWires16_3 ++ cardinalityElevenReplaySixWires16_4 ++ cardinalityElevenReplaySixWires16_5
def cardinalityElevenReplaySixFix17 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires16.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix16
def cardinalityElevenReplaySixWires17_0 : List (ℕ×MaskRewire 11) := [
  (333,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (334,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (341,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (342,[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (345,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (346,[1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10]),
  (397,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10])]
def cardinalityElevenReplaySixWires17_1 : List (ℕ×MaskRewire 11) := [
  (398,[1, 0, 3, 2, 4, 5, 7, 6, 8, 10, 9]),
  (405,[0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10]),
  (406,[1, 0, 2, 4, 3, 5, 7, 6, 8, 9, 10]),
  (409,[0, 1, 4, 3, 2, 5, 7, 6, 8, 10, 9]),
  (410,[1, 0, 4, 2, 3, 5, 7, 6, 8, 9, 10]),
  (589,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (590,[1, 0, 3, 2, 4, 5, 6, 7, 10, 8, 9])]
def cardinalityElevenReplaySixWires17_2 : List (ℕ×MaskRewire 11) := [
  (597,[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10]),
  (598,[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 10]),
  (601,[0, 1, 4, 3, 2, 5, 6, 7, 10, 8, 9]),
  (602,[1, 0, 4, 2, 3, 5, 6, 7, 9, 8, 10]),
  (653,[0, 1, 3, 2, 4, 5, 7, 6, 10, 8, 9]),
  (654,[1, 0, 3, 2, 4, 5, 7, 6, 10, 8, 9]),
  (661,[0, 1, 3, 4, 2, 5, 7, 6, 10, 8, 9])]
def cardinalityElevenReplaySixWires17_3 : List (ℕ×MaskRewire 11) := [
  (662,[1, 0, 3, 4, 2, 5, 7, 6, 10, 8, 9]),
  (665,[0, 1, 4, 3, 2, 5, 7, 6, 10, 8, 9]),
  (666,[1, 0, 4, 2, 3, 5, 7, 6, 10, 8, 9]),
  (1101,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1102,[1, 0, 3, 2, 4, 5, 6, 7, 10, 9, 8]),
  (1109,[0, 1, 2, 4, 3, 5, 6, 7, 10, 9, 8]),
  (1110,[1, 0, 2, 4, 3, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires17_4 : List (ℕ×MaskRewire 11) := [
  (1113,[0, 1, 4, 2, 3, 5, 6, 7, 10, 9, 8]),
  (1114,[1, 0, 4, 2, 3, 5, 6, 7, 10, 9, 8]),
  (1165,[0, 1, 2, 3, 4, 5, 7, 6, 10, 9, 8]),
  (1166,[1, 0, 3, 2, 4, 5, 7, 6, 10, 9, 8]),
  (1173,[0, 1, 3, 4, 2, 5, 7, 6, 10, 9, 8]),
  (1174,[1, 0, 3, 4, 2, 5, 7, 6, 10, 9, 8]),
  (1177,[0, 1, 4, 3, 2, 5, 7, 6, 10, 9, 8])]
def cardinalityElevenReplaySixWires17_5 : List (ℕ×MaskRewire 11) := [
  (1178,[1, 0, 4, 2, 3, 5, 7, 6, 10, 9, 8])]
def cardinalityElevenReplaySixWires17 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires17_0 ++ cardinalityElevenReplaySixWires17_1 ++ cardinalityElevenReplaySixWires17_2 ++ cardinalityElevenReplaySixWires17_3 ++ cardinalityElevenReplaySixWires17_4 ++ cardinalityElevenReplaySixWires17_5
def cardinalityElevenReplaySixFix18 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires17.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix17
def cardinalityElevenReplaySixWires18_0 : List (ℕ×MaskRewire 11) := [
  (837,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (838,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (841,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (842,[1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10]),
  (849,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (850,[1, 0, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (901,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10])]
def cardinalityElevenReplaySixWires18_1 : List (ℕ×MaskRewire 11) := [
  (902,[1, 0, 2, 4, 3, 5, 7, 6, 9, 8, 10]),
  (905,[0, 1, 3, 2, 4, 5, 7, 6, 9, 8, 10]),
  (906,[1, 0, 4, 2, 3, 5, 7, 6, 8, 9, 10]),
  (913,[0, 1, 4, 3, 2, 5, 7, 6, 8, 9, 10]),
  (914,[1, 0, 4, 3, 2, 5, 7, 6, 8, 9, 10]),
  (1349,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1350,[1, 0, 2, 4, 3, 5, 6, 7, 8, 10, 9])]
def cardinalityElevenReplaySixWires18_2 : List (ℕ×MaskRewire 11) := [
  (1353,[0, 1, 4, 2, 3, 5, 6, 7, 8, 10, 9]),
  (1354,[1, 0, 4, 2, 3, 5, 6, 7, 8, 10, 9]),
  (1361,[0, 1, 4, 3, 2, 5, 6, 7, 8, 10, 9]),
  (1362,[1, 0, 4, 3, 2, 5, 6, 7, 8, 10, 9]),
  (1413,[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9]),
  (1414,[1, 0, 2, 4, 3, 5, 7, 6, 8, 10, 9]),
  (1417,[0, 1, 3, 2, 4, 5, 7, 6, 8, 10, 9])]
def cardinalityElevenReplaySixWires18_3 : List (ℕ×MaskRewire 11) := [
  (1418,[1, 0, 4, 2, 3, 5, 7, 6, 8, 10, 9]),
  (1425,[0, 1, 3, 4, 2, 5, 7, 6, 8, 10, 9]),
  (1426,[1, 0, 3, 4, 2, 5, 7, 6, 8, 10, 9]),
  (1605,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1606,[1, 0, 2, 4, 3, 5, 6, 7, 10, 8, 9]),
  (1609,[0, 1, 3, 2, 4, 5, 6, 7, 10, 8, 9]),
  (1610,[1, 0, 4, 2, 3, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires18_4 : List (ℕ×MaskRewire 11) := [
  (1617,[0, 1, 4, 3, 2, 5, 6, 7, 10, 9, 8]),
  (1618,[1, 0, 4, 3, 2, 5, 6, 7, 10, 9, 8]),
  (1669,[0, 1, 2, 4, 3, 5, 7, 6, 10, 8, 9]),
  (1670,[1, 0, 2, 4, 3, 5, 7, 6, 10, 8, 9]),
  (1673,[0, 1, 3, 2, 4, 5, 7, 6, 10, 8, 9]),
  (1674,[1, 0, 4, 2, 3, 5, 7, 6, 10, 8, 9]),
  (1681,[0, 1, 3, 4, 2, 5, 7, 6, 10, 8, 9])]
def cardinalityElevenReplaySixWires18_5 : List (ℕ×MaskRewire 11) := [
  (1682,[1, 0, 3, 4, 2, 5, 7, 6, 10, 8, 9])]
def cardinalityElevenReplaySixWires18 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires18_0 ++ cardinalityElevenReplaySixWires18_1 ++ cardinalityElevenReplaySixWires18_2 ++ cardinalityElevenReplaySixWires18_3 ++ cardinalityElevenReplaySixWires18_4 ++ cardinalityElevenReplaySixWires18_5
def cardinalityElevenReplaySixFix19 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires18.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix18
def cardinalityElevenReplaySixWires19_0 : List (ℕ×MaskRewire 11) := [
  (269,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (270,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (277,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (278,[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (281,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (282,[1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10]),
  (525,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10])]
def cardinalityElevenReplaySixWires19_1 : List (ℕ×MaskRewire 11) := [
  (526,[1, 0, 3, 2, 4, 5, 6, 7, 10, 8, 9]),
  (533,[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10]),
  (534,[1, 0, 2, 4, 3, 5, 6, 7, 9, 8, 10]),
  (537,[0, 1, 4, 2, 3, 5, 6, 7, 10, 8, 9]),
  (538,[1, 0, 4, 2, 3, 5, 6, 7, 9, 8, 10]),
  (1037,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1038,[1, 0, 3, 2, 4, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires19_2 : List (ℕ×MaskRewire 11) := [
  (1045,[0, 1, 2, 4, 3, 5, 6, 7, 10, 9, 8]),
  (1046,[1, 0, 2, 4, 3, 5, 6, 7, 10, 9, 8]),
  (1049,[0, 1, 4, 2, 3, 5, 6, 7, 10, 9, 8]),
  (1050,[1, 0, 4, 2, 3, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires19 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires19_0 ++ cardinalityElevenReplaySixWires19_1 ++ cardinalityElevenReplaySixWires19_2
def cardinalityElevenReplaySixFix20 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires19.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix19
def cardinalityElevenReplaySixFix21 : List (ℕ×Bool) := (269,true) :: cardinalityElevenReplaySixFix19
def cardinalityElevenReplaySixFix22 : List (ℕ×Bool) := (837,true) :: cardinalityElevenReplaySixFix18
def cardinalityElevenReplaySixFix23 : List (ℕ×Bool) := (333,true) :: cardinalityElevenReplaySixFix17
def cardinalityElevenReplaySixFix24 : List (ℕ×Bool) := (325,true) :: cardinalityElevenReplaySixFix16
def cardinalityElevenReplaySixFix25 : List (ℕ×Bool) := (7,true) :: cardinalityElevenReplaySixFix3
def cardinalityElevenReplaySixWires25_0 : List (ℕ×MaskRewire 11) := [
  (11,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (13,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (19,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (21,[0, 2, 1, 4, 3, 5, 6, 7, 8, 9, 10]),
  (22,[2, 1, 0, 4, 3, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires25 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires25_0
def cardinalityElevenReplaySixFix26 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires25.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix25
def cardinalityElevenReplaySixWires26_0 : List (ℕ×MaskRewire 11) := [
  (25,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (26,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (28,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires26 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires26_0
def cardinalityElevenReplaySixFix27 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires26.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix26
def cardinalityElevenReplaySixWires27_0 : List (ℕ×MaskRewire 11) := [
  (201,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (202,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (204,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (209,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (210,[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (212,[2, 1, 0, 4, 3, 5, 6, 7, 8, 9, 10]),
  (329,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10])]
def cardinalityElevenReplaySixWires27_1 : List (ℕ×MaskRewire 11) := [
  (330,[2, 0, 1, 3, 4, 5, 6, 10, 7, 9, 8]),
  (332,[2, 1, 0, 3, 4, 5, 6, 10, 7, 9, 8]),
  (337,[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10]),
  (338,[2, 0, 1, 4, 3, 5, 6, 10, 7, 8, 9]),
  (340,[2, 1, 0, 4, 3, 5, 6, 8, 7, 9, 10]),
  (393,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10]),
  (394,[1, 0, 2, 3, 4, 5, 9, 6, 7, 10, 8])]
def cardinalityElevenReplaySixWires27_2 : List (ℕ×MaskRewire 11) := [
  (396,[1, 2, 0, 3, 4, 5, 9, 6, 7, 10, 8]),
  (401,[0, 1, 2, 4, 3, 5, 8, 7, 6, 9, 10]),
  (402,[2, 0, 1, 4, 3, 5, 10, 6, 7, 8, 9]),
  (404,[2, 1, 0, 4, 3, 5, 8, 7, 6, 9, 10]),
  (585,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (586,[2, 0, 1, 3, 4, 5, 6, 10, 8, 7, 9]),
  (588,[2, 1, 0, 3, 4, 5, 6, 10, 8, 7, 9])]
def cardinalityElevenReplaySixWires27_3 : List (ℕ×MaskRewire 11) := [
  (593,[0, 1, 2, 4, 3, 5, 6, 9, 8, 7, 10]),
  (594,[2, 0, 1, 4, 3, 5, 6, 10, 8, 7, 9]),
  (596,[2, 1, 0, 4, 3, 5, 6, 9, 8, 7, 10]),
  (649,[0, 1, 2, 3, 4, 5, 9, 7, 8, 6, 10]),
  (650,[2, 0, 1, 3, 4, 5, 10, 6, 8, 7, 9]),
  (652,[1, 2, 0, 3, 4, 5, 9, 7, 10, 6, 8]),
  (657,[0, 1, 2, 4, 3, 5, 9, 7, 8, 6, 10])]
def cardinalityElevenReplaySixWires27_4 : List (ℕ×MaskRewire 11) := [
  (658,[2, 0, 1, 4, 3, 5, 10, 6, 8, 7, 9]),
  (660,[2, 1, 0, 4, 3, 5, 9, 7, 8, 6, 10]),
  (777,[0, 2, 1, 3, 4, 5, 9, 10, 7, 6, 8]),
  (778,[2, 0, 1, 3, 4, 5, 8, 10, 6, 7, 9]),
  (780,[1, 2, 0, 3, 4, 5, 9, 10, 7, 6, 8]),
  (785,[0, 2, 1, 4, 3, 5, 9, 10, 7, 6, 8]),
  (786,[2, 0, 1, 4, 3, 5, 8, 10, 6, 7, 9])]
def cardinalityElevenReplaySixWires27_5 : List (ℕ×MaskRewire 11) := [
  (788,[1, 2, 0, 4, 3, 5, 9, 10, 7, 6, 8]),
  (1097,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1098,[2, 0, 1, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1100,[2, 1, 0, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1105,[0, 1, 2, 4, 3, 5, 6, 10, 8, 9, 7]),
  (1106,[2, 0, 1, 4, 3, 5, 6, 10, 8, 9, 7]),
  (1108,[2, 1, 0, 4, 3, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySixWires27_6 : List (ℕ×MaskRewire 11) := [
  (1161,[0, 1, 2, 3, 4, 5, 10, 7, 8, 9, 6]),
  (1162,[2, 0, 1, 3, 4, 5, 10, 6, 8, 9, 7]),
  (1164,[2, 1, 0, 3, 4, 5, 10, 6, 8, 9, 7]),
  (1169,[0, 1, 2, 4, 3, 5, 10, 7, 8, 9, 6]),
  (1170,[2, 0, 1, 4, 3, 5, 9, 7, 10, 8, 6]),
  (1172,[2, 1, 0, 4, 3, 5, 10, 7, 8, 9, 6]),
  (1289,[0, 2, 1, 3, 4, 5, 9, 10, 7, 8, 6])]
def cardinalityElevenReplaySixWires27_7 : List (ℕ×MaskRewire 11) := [
  (1290,[2, 0, 1, 3, 4, 5, 8, 10, 6, 9, 7]),
  (1292,[2, 1, 0, 3, 4, 5, 8, 10, 6, 9, 7]),
  (1297,[0, 2, 1, 4, 3, 5, 9, 10, 7, 8, 6]),
  (1298,[2, 0, 1, 4, 3, 5, 9, 10, 7, 8, 6]),
  (1300,[2, 1, 0, 4, 3, 5, 8, 10, 6, 9, 7]),
  (1545,[0, 2, 1, 3, 4, 5, 9, 10, 8, 7, 6]),
  (1546,[2, 0, 1, 3, 4, 5, 9, 10, 8, 6, 7])]
def cardinalityElevenReplaySixWires27_8 : List (ℕ×MaskRewire 11) := [
  (1548,[2, 1, 0, 3, 4, 5, 9, 10, 8, 6, 7]),
  (1553,[0, 2, 1, 4, 3, 5, 9, 10, 8, 7, 6]),
  (1554,[2, 0, 1, 4, 3, 5, 9, 10, 8, 7, 6]),
  (1556,[2, 1, 0, 4, 3, 5, 9, 10, 8, 6, 7])]
def cardinalityElevenReplaySixWires27 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires27_0 ++ cardinalityElevenReplaySixWires27_1 ++ cardinalityElevenReplaySixWires27_2 ++ cardinalityElevenReplaySixWires27_3 ++ cardinalityElevenReplaySixWires27_4 ++ cardinalityElevenReplaySixWires27_5 ++ cardinalityElevenReplaySixWires27_6 ++ cardinalityElevenReplaySixWires27_7 ++ cardinalityElevenReplaySixWires27_8
def cardinalityElevenReplaySixFix28 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires27.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix27
def cardinalityElevenReplaySixWires28_0 : List (ℕ×MaskRewire 11) := [
  (457,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (458,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (460,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (465,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (466,[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (468,[2, 1, 0, 4, 3, 5, 6, 7, 8, 9, 10]),
  (713,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10])]
def cardinalityElevenReplaySixWires28_1 : List (ℕ×MaskRewire 11) := [
  (714,[2, 0, 1, 3, 4, 5, 6, 7, 10, 8, 9]),
  (716,[2, 1, 0, 3, 4, 5, 6, 7, 10, 8, 9]),
  (721,[0, 1, 2, 4, 3, 5, 6, 7, 9, 8, 10]),
  (722,[2, 0, 1, 4, 3, 5, 6, 7, 10, 8, 9]),
  (724,[2, 1, 0, 4, 3, 5, 6, 7, 9, 8, 10]),
  (841,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (842,[2, 0, 1, 3, 4, 5, 6, 10, 7, 8, 9])]
def cardinalityElevenReplaySixWires28_2 : List (ℕ×MaskRewire 11) := [
  (844,[1, 2, 0, 3, 4, 5, 7, 9, 6, 8, 10]),
  (849,[0, 1, 2, 4, 3, 5, 6, 9, 8, 7, 10]),
  (850,[2, 0, 1, 4, 3, 5, 6, 10, 7, 8, 9]),
  (852,[2, 1, 0, 4, 3, 5, 6, 9, 8, 7, 10]),
  (905,[0, 1, 2, 3, 4, 5, 9, 7, 8, 6, 10]),
  (906,[2, 0, 1, 3, 4, 5, 10, 7, 6, 8, 9]),
  (908,[1, 2, 0, 3, 4, 5, 10, 7, 6, 8, 9])]
def cardinalityElevenReplaySixWires28_3 : List (ℕ×MaskRewire 11) := [
  (913,[0, 1, 2, 4, 3, 5, 9, 7, 8, 6, 10]),
  (914,[2, 0, 1, 4, 3, 5, 10, 7, 6, 8, 9]),
  (916,[2, 1, 0, 4, 3, 5, 9, 7, 8, 6, 10]),
  (1225,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1226,[2, 0, 1, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1228,[2, 1, 0, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1233,[0, 1, 2, 4, 3, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires28_4 : List (ℕ×MaskRewire 11) := [
  (1234,[2, 0, 1, 4, 3, 5, 6, 7, 10, 9, 8]),
  (1236,[2, 1, 0, 4, 3, 5, 6, 7, 10, 9, 8]),
  (1353,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1354,[2, 0, 1, 3, 4, 5, 6, 10, 7, 9, 8]),
  (1356,[2, 1, 0, 3, 4, 5, 6, 10, 7, 9, 8]),
  (1361,[0, 1, 2, 4, 3, 5, 6, 10, 8, 9, 7]),
  (1362,[2, 0, 1, 4, 3, 5, 6, 9, 8, 10, 7])]
def cardinalityElevenReplaySixWires28_5 : List (ℕ×MaskRewire 11) := [
  (1364,[2, 1, 0, 4, 3, 5, 6, 10, 8, 9, 7]),
  (1417,[0, 1, 2, 3, 4, 5, 10, 7, 8, 9, 6]),
  (1418,[2, 0, 1, 3, 4, 5, 10, 7, 6, 9, 8]),
  (1420,[2, 1, 0, 3, 4, 5, 10, 7, 6, 9, 8]),
  (1425,[0, 1, 2, 4, 3, 5, 10, 7, 8, 9, 6]),
  (1426,[2, 0, 1, 4, 3, 5, 9, 6, 8, 10, 7]),
  (1428,[2, 1, 0, 4, 3, 5, 10, 7, 8, 9, 6])]
def cardinalityElevenReplaySixWires28_6 : List (ℕ×MaskRewire 11) := [
  (1609,[0, 2, 1, 3, 4, 5, 6, 9, 10, 8, 7]),
  (1610,[2, 0, 1, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1612,[2, 1, 0, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1617,[0, 2, 1, 4, 3, 5, 6, 9, 10, 8, 7]),
  (1618,[2, 0, 1, 4, 3, 5, 6, 9, 10, 8, 7]),
  (1620,[2, 1, 0, 4, 3, 5, 6, 9, 10, 7, 8]),
  (1673,[0, 2, 1, 3, 4, 5, 9, 6, 10, 8, 7])]
def cardinalityElevenReplaySixWires28_7 : List (ℕ×MaskRewire 11) := [
  (1674,[2, 0, 1, 3, 4, 5, 9, 7, 10, 6, 8]),
  (1676,[2, 1, 0, 3, 4, 5, 9, 7, 10, 6, 8]),
  (1681,[0, 2, 1, 4, 3, 5, 9, 6, 10, 8, 7]),
  (1682,[2, 0, 1, 4, 3, 5, 9, 7, 10, 8, 6]),
  (1684,[2, 1, 0, 4, 3, 5, 9, 7, 10, 6, 8]),
  (1801,[0, 2, 1, 3, 4, 5, 10, 9, 6, 8, 7]),
  (1802,[2, 0, 1, 3, 4, 5, 10, 9, 6, 8, 7])]
def cardinalityElevenReplaySixWires28_8 : List (ℕ×MaskRewire 11) := [
  (1804,[1, 2, 0, 3, 4, 5, 10, 9, 6, 8, 7]),
  (1809,[0, 2, 1, 4, 3, 5, 10, 9, 6, 8, 7]),
  (1810,[2, 0, 1, 4, 3, 5, 10, 9, 6, 8, 7]),
  (1812,[1, 2, 0, 4, 3, 5, 10, 9, 6, 8, 7])]
def cardinalityElevenReplaySixWires28 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires28_0 ++ cardinalityElevenReplaySixWires28_1 ++ cardinalityElevenReplaySixWires28_2 ++ cardinalityElevenReplaySixWires28_3 ++ cardinalityElevenReplaySixWires28_4 ++ cardinalityElevenReplaySixWires28_5 ++ cardinalityElevenReplaySixWires28_6 ++ cardinalityElevenReplaySixWires28_7 ++ cardinalityElevenReplaySixWires28_8
def cardinalityElevenReplaySixFix29 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires28.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix28
def cardinalityElevenReplaySixFix30 : List (ℕ×Bool) := (457,true) :: cardinalityElevenReplaySixFix28
def cardinalityElevenReplaySixFix31 : List (ℕ×Bool) := (201,true) :: cardinalityElevenReplaySixFix27
def cardinalityElevenReplaySixFix32 : List (ℕ×Bool) := (25,true) :: cardinalityElevenReplaySixFix26
def cardinalityElevenReplaySixFix33 : List (ℕ×Bool) := (11,true) :: cardinalityElevenReplaySixFix25
def cardinalityElevenReplaySixFix34 : List (ℕ×Bool) := (448,true) :: cardinalityElevenReplaySixFix2
def cardinalityElevenReplaySixWires34_0 : List (ℕ×MaskRewire 11) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (14,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (21,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (22,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires34_1 : List (ℕ×MaskRewire 11) := [
  (25,[0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26,[3, 1, 4, 0, 2, 5, 6, 7, 8, 9, 10]),
  (28,[4, 3, 0, 1, 2, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires34 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires34_0 ++ cardinalityElevenReplaySixWires34_1
def cardinalityElevenReplaySixFix35 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires34.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix34
def cardinalityElevenReplaySixWires35_0 : List (ℕ×MaskRewire 11) := [
  (704,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (832,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (896,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10]),
  (1216,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1344,[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9]),
  (1408,[0, 1, 2, 3, 4, 5, 8, 7, 6, 10, 9])]
def cardinalityElevenReplaySixWires35 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires35_0
def cardinalityElevenReplaySixFix36 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires35.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix35
def cardinalityElevenReplaySixWires36_0 : List (ℕ×MaskRewire 11) := [
  (1600,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1664,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (1792,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplaySixWires36 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires36_0
def cardinalityElevenReplaySixFix37 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires36.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix36
def cardinalityElevenReplaySixWires37_0 : List (ℕ×MaskRewire 11) := [
  (579,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (581,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (582,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (585,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (586,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (588,[3, 4, 1, 0, 2, 5, 6, 7, 8, 9, 10]),
  (593,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires37_1 : List (ℕ×MaskRewire 11) := [
  (594,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (596,[2, 4, 0, 3, 1, 5, 6, 7, 8, 9, 10]),
  (600,[3, 4, 2, 0, 1, 5, 6, 7, 8, 9, 10]),
  (643,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (645,[1, 3, 0, 4, 2, 5, 8, 6, 7, 9, 10]),
  (646,[2, 1, 0, 4, 3, 5, 8, 6, 7, 9, 10]),
  (649,[1, 2, 4, 0, 3, 5, 8, 6, 7, 9, 10])]
def cardinalityElevenReplaySixWires37_2 : List (ℕ×MaskRewire 11) := [
  (650,[2, 1, 4, 0, 3, 5, 8, 6, 7, 9, 10]),
  (652,[3, 4, 1, 0, 2, 5, 7, 6, 8, 9, 10]),
  (657,[0, 4, 2, 3, 1, 5, 7, 6, 8, 9, 10]),
  (658,[2, 0, 3, 4, 1, 5, 8, 6, 7, 9, 10]),
  (660,[2, 3, 0, 4, 1, 5, 8, 6, 7, 9, 10]),
  (664,[3, 4, 2, 0, 1, 5, 7, 6, 8, 9, 10]),
  (771,[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplaySixWires37_3 : List (ℕ×MaskRewire 11) := [
  (773,[1, 3, 0, 4, 2, 5, 8, 7, 6, 9, 10]),
  (774,[3, 1, 0, 4, 2, 5, 8, 7, 6, 9, 10]),
  (777,[1, 3, 4, 0, 2, 5, 8, 7, 6, 9, 10]),
  (778,[3, 1, 4, 0, 2, 5, 8, 7, 6, 9, 10]),
  (780,[3, 4, 1, 0, 2, 5, 8, 7, 6, 9, 10]),
  (785,[0, 4, 2, 3, 1, 5, 8, 7, 6, 9, 10]),
  (786,[3, 1, 4, 2, 0, 5, 8, 7, 6, 9, 10])]
def cardinalityElevenReplaySixWires37_4 : List (ℕ×MaskRewire 11) := [
  (788,[2, 3, 0, 4, 1, 5, 8, 7, 6, 9, 10]),
  (792,[3, 4, 2, 0, 1, 5, 8, 7, 6, 9, 10]),
  (1091,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1093,[0, 4, 1, 3, 2, 5, 6, 7, 8, 10, 9]),
  (1094,[3, 0, 1, 4, 2, 5, 6, 7, 8, 10, 9]),
  (1097,[1, 4, 3, 0, 2, 5, 6, 7, 8, 10, 9]),
  (1098,[3, 1, 4, 0, 2, 5, 6, 7, 8, 10, 9])]
def cardinalityElevenReplaySixWires37_5 : List (ℕ×MaskRewire 11) := [
  (1100,[3, 4, 1, 0, 2, 5, 6, 7, 8, 10, 9]),
  (1105,[0, 4, 2, 3, 1, 5, 6, 7, 8, 10, 9]),
  (1106,[3, 1, 4, 2, 0, 5, 6, 7, 8, 10, 9]),
  (1108,[3, 4, 1, 2, 0, 5, 6, 7, 8, 10, 9]),
  (1112,[3, 4, 2, 0, 1, 5, 6, 7, 8, 10, 9]),
  (1155,[0, 1, 2, 4, 3, 5, 8, 6, 7, 10, 9]),
  (1157,[1, 3, 0, 4, 2, 5, 8, 6, 7, 10, 9])]
def cardinalityElevenReplaySixWires37_6 : List (ℕ×MaskRewire 11) := [
  (1158,[2, 1, 0, 4, 3, 5, 8, 6, 7, 10, 9]),
  (1161,[1, 3, 4, 0, 2, 5, 8, 6, 7, 10, 9]),
  (1162,[3, 1, 4, 0, 2, 5, 8, 6, 7, 10, 9]),
  (1164,[3, 4, 1, 0, 2, 5, 7, 6, 8, 10, 9]),
  (1169,[0, 3, 2, 4, 1, 5, 8, 6, 7, 10, 9]),
  (1170,[3, 1, 4, 2, 0, 5, 7, 6, 8, 10, 9]),
  (1172,[3, 4, 1, 2, 0, 5, 7, 6, 8, 10, 9])]
def cardinalityElevenReplaySixWires37_7 : List (ℕ×MaskRewire 11) := [
  (1176,[4, 3, 2, 0, 1, 5, 8, 6, 7, 10, 9]),
  (1283,[0, 1, 4, 2, 3, 5, 8, 7, 6, 10, 9]),
  (1285,[1, 3, 0, 4, 2, 5, 8, 7, 6, 10, 9]),
  (1286,[3, 1, 0, 2, 4, 5, 8, 7, 6, 10, 9]),
  (1289,[1, 3, 4, 0, 2, 5, 8, 7, 6, 10, 9]),
  (1290,[3, 1, 4, 0, 2, 5, 8, 7, 6, 10, 9]),
  (1292,[3, 4, 1, 0, 2, 5, 8, 7, 6, 10, 9])]
def cardinalityElevenReplaySixWires37_8 : List (ℕ×MaskRewire 11) := [
  (1297,[1, 3, 4, 2, 0, 5, 8, 7, 6, 10, 9]),
  (1298,[3, 1, 4, 2, 0, 5, 8, 7, 6, 10, 9]),
  (1300,[3, 4, 1, 2, 0, 5, 8, 7, 6, 10, 9]),
  (1304,[3, 2, 4, 1, 0, 5, 8, 7, 6, 10, 9])]
def cardinalityElevenReplaySixWires37 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires37_0 ++ cardinalityElevenReplaySixWires37_1 ++ cardinalityElevenReplaySixWires37_2 ++ cardinalityElevenReplaySixWires37_3 ++ cardinalityElevenReplaySixWires37_4 ++ cardinalityElevenReplaySixWires37_5 ++ cardinalityElevenReplaySixWires37_6 ++ cardinalityElevenReplaySixWires37_7 ++ cardinalityElevenReplaySixWires37_8
def cardinalityElevenReplaySixFix38 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires37.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix37
def cardinalityElevenReplaySixFix39 : List (ℕ×Bool) := (579,true) :: cardinalityElevenReplaySixFix37
def cardinalityElevenReplaySixFix40 : List (ℕ×Bool) := (1600,true) :: cardinalityElevenReplaySixFix36
def cardinalityElevenReplaySixFix41 : List (ℕ×Bool) := (704,true) :: cardinalityElevenReplaySixFix35
def cardinalityElevenReplaySixFix42 : List (ℕ×Bool) := (7,true) :: cardinalityElevenReplaySixFix34
def cardinalityElevenReplaySixFix43 : List (ℕ×Bool) := (193,true) :: cardinalityElevenReplaySixFix1
def cardinalityElevenReplaySixWires43_0 : List (ℕ×MaskRewire 11) := [
  (322,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (324,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (328,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (336,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (386,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (388,[0, 4, 1, 2, 3, 5, 7, 6, 8, 10, 9]),
  (392,[0, 4, 2, 1, 3, 5, 7, 6, 8, 10, 9])]
def cardinalityElevenReplaySixWires43_1 : List (ℕ×MaskRewire 11) := [
  (400,[0, 4, 2, 3, 1, 5, 7, 6, 8, 9, 10]),
  (578,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (580,[0, 4, 1, 2, 3, 5, 6, 7, 10, 8, 9]),
  (584,[0, 4, 2, 1, 3, 5, 6, 7, 10, 8, 9]),
  (592,[0, 4, 2, 3, 1, 5, 6, 7, 9, 8, 10]),
  (642,[0, 1, 4, 2, 3, 5, 7, 6, 10, 8, 9]),
  (644,[0, 4, 1, 2, 3, 5, 7, 6, 10, 8, 9])]
def cardinalityElevenReplaySixWires43_2 : List (ℕ×MaskRewire 11) := [
  (648,[0, 4, 2, 1, 3, 5, 7, 6, 10, 8, 9]),
  (656,[0, 4, 3, 2, 1, 5, 7, 6, 10, 8, 9]),
  (1090,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1092,[0, 4, 1, 3, 2, 5, 6, 7, 10, 9, 8]),
  (1096,[0, 4, 2, 1, 3, 5, 6, 7, 10, 9, 8]),
  (1104,[0, 4, 2, 3, 1, 5, 6, 7, 10, 9, 8]),
  (1154,[0, 1, 4, 2, 3, 5, 7, 6, 10, 9, 8])]
def cardinalityElevenReplaySixWires43_3 : List (ℕ×MaskRewire 11) := [
  (1156,[0, 4, 1, 2, 3, 5, 7, 6, 10, 9, 8]),
  (1160,[0, 4, 2, 1, 3, 5, 7, 6, 10, 9, 8]),
  (1168,[0, 4, 2, 3, 1, 5, 7, 6, 10, 9, 8])]
def cardinalityElevenReplaySixWires43 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires43_0 ++ cardinalityElevenReplaySixWires43_1 ++ cardinalityElevenReplaySixWires43_2 ++ cardinalityElevenReplaySixWires43_3
def cardinalityElevenReplaySixFix44 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires43.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix43
def cardinalityElevenReplaySixWires44_0 : List (ℕ×MaskRewire 11) := [
  (770,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (772,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (776,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (784,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (1282,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1284,[0, 4, 1, 3, 2, 5, 6, 7, 8, 10, 9]),
  (1288,[0, 4, 2, 1, 3, 5, 6, 7, 8, 10, 9])]
def cardinalityElevenReplaySixWires44_1 : List (ℕ×MaskRewire 11) := [
  (1296,[0, 4, 2, 3, 1, 5, 6, 7, 8, 10, 9]),
  (1538,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1540,[0, 4, 1, 2, 3, 5, 6, 7, 10, 8, 9]),
  (1544,[0, 4, 2, 1, 3, 5, 6, 7, 10, 8, 9]),
  (1552,[0, 4, 2, 3, 1, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires44 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires44_0 ++ cardinalityElevenReplaySixWires44_1
def cardinalityElevenReplaySixFix45 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires44.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix44
def cardinalityElevenReplaySixWires45_0 : List (ℕ×MaskRewire 11) := [
  (321,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (385,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (577,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (641,[0, 1, 2, 3, 4, 5, 7, 6, 10, 8, 9]),
  (1089,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1153,[0, 1, 2, 3, 4, 5, 7, 6, 10, 9, 8])]
def cardinalityElevenReplaySixWires45 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires45_0
def cardinalityElevenReplaySixFix46 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires45.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix45
def cardinalityElevenReplaySixWires46_0 : List (ℕ×MaskRewire 11) := [
  (832,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (896,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (1344,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1408,[0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9]),
  (1600,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1664,[0, 1, 2, 3, 4, 5, 7, 6, 10, 8, 9])]
def cardinalityElevenReplaySixWires46 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires46_0
def cardinalityElevenReplaySixFix47 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires46.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix46
def cardinalityElevenReplaySixWires47_0 : List (ℕ×MaskRewire 11) := [
  (14,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (22,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (26,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (28,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires47 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires47_0
def cardinalityElevenReplaySixFix48 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires47.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix47
def cardinalityElevenReplaySixWires48_0 : List (ℕ×MaskRewire 11) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (21,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (25,[0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires48 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires48_0
def cardinalityElevenReplaySixFix49 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires48.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix48
def cardinalityElevenReplaySixWires49_0 : List (ℕ×MaskRewire 11) := [
  (769,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1281,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1537,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires49 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires49_0
def cardinalityElevenReplaySixFix50 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires49.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix49
def cardinalityElevenReplaySixWires50_0 : List (ℕ×MaskRewire 11) := [
  (194,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (196,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (200,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (208,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires50 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires50_0
def cardinalityElevenReplaySixFix51 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires50.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix50
def cardinalityElevenReplaySixWires51_0 : List (ℕ×MaskRewire 11) := [
  (448,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (704,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1216,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires51 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires51_0
def cardinalityElevenReplaySixFix52 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires51.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix51
def cardinalityElevenReplaySixWires52_0 : List (ℕ×MaskRewire 11) := [
  (1792,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires52 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires52_0
def cardinalityElevenReplaySixFix53 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires52.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix52
def cardinalityElevenReplaySixWires53_0 : List (ℕ×MaskRewire 11) := [
  (326,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (330,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (332,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (338,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (340,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (344,[0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (390,[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10])]
def cardinalityElevenReplaySixWires53_1 : List (ℕ×MaskRewire 11) := [
  (394,[0, 1, 4, 2, 3, 5, 7, 6, 8, 10, 9]),
  (396,[0, 4, 1, 2, 3, 5, 7, 6, 8, 10, 9]),
  (402,[0, 1, 4, 3, 2, 5, 7, 6, 8, 9, 10]),
  (404,[0, 3, 2, 4, 1, 5, 7, 6, 8, 10, 9]),
  (408,[0, 3, 4, 1, 2, 5, 7, 6, 8, 9, 10]),
  (582,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (586,[0, 2, 3, 1, 4, 5, 6, 7, 10, 8, 9])]
def cardinalityElevenReplaySixWires53_2 : List (ℕ×MaskRewire 11) := [
  (588,[0, 3, 2, 1, 4, 5, 6, 7, 10, 8, 9]),
  (594,[0, 1, 4, 3, 2, 5, 6, 7, 9, 8, 10]),
  (596,[0, 3, 2, 4, 1, 5, 6, 7, 10, 8, 9]),
  (600,[0, 3, 4, 1, 2, 5, 6, 7, 9, 8, 10]),
  (646,[0, 1, 2, 4, 3, 5, 7, 6, 10, 8, 9]),
  (650,[0, 1, 4, 2, 3, 5, 7, 6, 10, 8, 9]),
  (652,[0, 3, 2, 1, 4, 5, 7, 6, 10, 8, 9])]
def cardinalityElevenReplaySixWires53_3 : List (ℕ×MaskRewire 11) := [
  (658,[0, 2, 3, 4, 1, 5, 7, 6, 10, 8, 9]),
  (660,[0, 3, 2, 4, 1, 5, 7, 6, 10, 8, 9]),
  (664,[0, 3, 4, 2, 1, 5, 7, 6, 10, 8, 9]),
  (1094,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1098,[0, 2, 4, 1, 3, 5, 6, 7, 10, 9, 8]),
  (1100,[0, 3, 2, 1, 4, 5, 6, 7, 10, 9, 8]),
  (1106,[0, 1, 4, 3, 2, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires53_4 : List (ℕ×MaskRewire 11) := [
  (1108,[0, 3, 1, 4, 2, 5, 6, 7, 10, 9, 8]),
  (1112,[0, 3, 4, 1, 2, 5, 6, 7, 10, 9, 8]),
  (1158,[0, 1, 2, 4, 3, 5, 7, 6, 10, 9, 8]),
  (1162,[0, 1, 4, 2, 3, 5, 7, 6, 10, 9, 8]),
  (1164,[0, 3, 2, 1, 4, 5, 7, 6, 10, 9, 8]),
  (1170,[0, 1, 4, 3, 2, 5, 7, 6, 10, 9, 8]),
  (1172,[0, 3, 2, 4, 1, 5, 7, 6, 10, 9, 8])]
def cardinalityElevenReplaySixWires53_5 : List (ℕ×MaskRewire 11) := [
  (1176,[0, 3, 4, 1, 2, 5, 7, 6, 10, 9, 8])]
def cardinalityElevenReplaySixWires53 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires53_0 ++ cardinalityElevenReplaySixWires53_1 ++ cardinalityElevenReplaySixWires53_2 ++ cardinalityElevenReplaySixWires53_3 ++ cardinalityElevenReplaySixWires53_4 ++ cardinalityElevenReplaySixWires53_5
def cardinalityElevenReplaySixFix54 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires53.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix53
def cardinalityElevenReplaySixFix55 : List (ℕ×Bool) := (326,true) :: cardinalityElevenReplaySixFix53
def cardinalityElevenReplaySixFix56 : List (ℕ×Bool) := (1792,true) :: cardinalityElevenReplaySixFix52
def cardinalityElevenReplaySixFix57 : List (ℕ×Bool) := (448,true) :: cardinalityElevenReplaySixFix51
def cardinalityElevenReplaySixFix58 : List (ℕ×Bool) := (194,true) :: cardinalityElevenReplaySixFix50
def cardinalityElevenReplaySixFix59 : List (ℕ×Bool) := (769,true) :: cardinalityElevenReplaySixFix49
def cardinalityElevenReplaySixFix60 : List (ℕ×Bool) := (7,true) :: cardinalityElevenReplaySixFix48
def cardinalityElevenReplaySixFix61 : List (ℕ×Bool) := (14,true) :: cardinalityElevenReplaySixFix47
def cardinalityElevenReplaySixFix62 : List (ℕ×Bool) := (832,true) :: cardinalityElevenReplaySixFix46
def cardinalityElevenReplaySixFix63 : List (ℕ×Bool) := (321,true) :: cardinalityElevenReplaySixFix45
def cardinalityElevenReplaySixFix64 : List (ℕ×Bool) := (770,true) :: cardinalityElevenReplaySixFix44
def cardinalityElevenReplaySixFix65 : List (ℕ×Bool) := (322,true) :: cardinalityElevenReplaySixFix43
def cardinalityElevenReplaySixFix66 : List (ℕ×Bool) := (67,true) :: cardinalityElevenReplaySixFix0
def cardinalityElevenReplaySixWires66_0 : List (ℕ×MaskRewire 11) := [
  (133,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (134,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (137,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (138,[1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10]),
  (145,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (146,[1, 0, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (261,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10])]
def cardinalityElevenReplaySixWires66_1 : List (ℕ×MaskRewire 11) := [
  (262,[1, 0, 2, 4, 3, 5, 6, 10, 7, 9, 8]),
  (265,[0, 1, 4, 2, 3, 5, 6, 10, 7, 9, 8]),
  (266,[1, 0, 4, 2, 3, 5, 6, 8, 7, 9, 10]),
  (273,[0, 1, 4, 3, 2, 5, 6, 8, 7, 9, 10]),
  (274,[1, 0, 4, 3, 2, 5, 6, 8, 7, 9, 10]),
  (517,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (518,[1, 0, 2, 4, 3, 5, 6, 10, 8, 7, 9])]
def cardinalityElevenReplaySixWires66_2 : List (ℕ×MaskRewire 11) := [
  (521,[0, 1, 4, 2, 3, 5, 6, 10, 8, 7, 9]),
  (522,[1, 0, 4, 2, 3, 5, 6, 9, 8, 7, 10]),
  (529,[0, 1, 4, 3, 2, 5, 6, 9, 8, 7, 10]),
  (530,[1, 0, 4, 3, 2, 5, 6, 9, 8, 7, 10]),
  (1029,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1030,[1, 0, 2, 4, 3, 5, 6, 10, 8, 9, 7]),
  (1033,[0, 1, 4, 2, 3, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySixWires66_3 : List (ℕ×MaskRewire 11) := [
  (1034,[1, 0, 4, 2, 3, 5, 6, 10, 8, 9, 7]),
  (1041,[0, 1, 4, 3, 2, 5, 6, 10, 8, 9, 7]),
  (1042,[1, 0, 4, 3, 2, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySixWires66 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires66_0 ++ cardinalityElevenReplaySixWires66_1 ++ cardinalityElevenReplaySixWires66_2 ++ cardinalityElevenReplaySixWires66_3
def cardinalityElevenReplaySixFix67 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires66.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix66
def cardinalityElevenReplaySixWires67_0 : List (ℕ×MaskRewire 11) := [
  (388,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (392,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (400,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (644,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (648,[0, 1, 4, 2, 3, 5, 6, 7, 10, 8, 9]),
  (656,[0, 1, 4, 3, 2, 5, 6, 7, 9, 8, 10]),
  (772,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10])]
def cardinalityElevenReplaySixWires67_1 : List (ℕ×MaskRewire 11) := [
  (776,[0, 1, 4, 2, 3, 5, 6, 10, 7, 8, 9]),
  (784,[0, 1, 4, 3, 2, 5, 6, 9, 8, 7, 10]),
  (1156,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1160,[0, 1, 4, 2, 3, 5, 6, 7, 10, 9, 8]),
  (1168,[0, 1, 4, 3, 2, 5, 6, 7, 10, 9, 8]),
  (1284,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1288,[0, 1, 4, 2, 3, 5, 6, 10, 7, 9, 8])]
def cardinalityElevenReplaySixWires67_2 : List (ℕ×MaskRewire 11) := [
  (1296,[0, 1, 4, 3, 2, 5, 6, 10, 8, 9, 7]),
  (1540,[0, 1, 2, 4, 3, 5, 6, 9, 10, 7, 8]),
  (1544,[0, 1, 4, 2, 3, 5, 6, 9, 10, 7, 8]),
  (1552,[0, 1, 4, 3, 2, 5, 6, 9, 10, 7, 8])]
def cardinalityElevenReplaySixWires67 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires67_0 ++ cardinalityElevenReplaySixWires67_1 ++ cardinalityElevenReplaySixWires67_2
def cardinalityElevenReplaySixFix68 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires67.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix67
def cardinalityElevenReplaySixWires68_0 : List (ℕ×MaskRewire 11) := [
  (140,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (148,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (152,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (268,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (276,[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10]),
  (280,[0, 1, 4, 2, 3, 5, 6, 10, 7, 9, 8]),
  (524,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10])]
def cardinalityElevenReplaySixWires68_1 : List (ℕ×MaskRewire 11) := [
  (532,[0, 1, 2, 4, 3, 5, 6, 9, 8, 7, 10]),
  (536,[0, 1, 4, 2, 3, 5, 6, 10, 8, 7, 9]),
  (1036,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1044,[0, 1, 2, 4, 3, 5, 6, 10, 8, 9, 7]),
  (1048,[0, 1, 4, 2, 3, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySixWires68 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires68_0 ++ cardinalityElevenReplaySixWires68_1
def cardinalityElevenReplaySixFix69 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires68.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix68
def cardinalityElevenReplaySixWires69_0 : List (ℕ×MaskRewire 11) := [
  (385,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (386,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (641,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (642,[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (769,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (770,[1, 0, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (1153,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires69_1 : List (ℕ×MaskRewire 11) := [
  (1154,[1, 0, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1281,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1282,[1, 0, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1537,[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1538,[1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8])]
def cardinalityElevenReplaySixWires69 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires69_0 ++ cardinalityElevenReplaySixWires69_1
def cardinalityElevenReplaySixFix70 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires69.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix69
def cardinalityElevenReplaySixWires70_0 : List (ℕ×MaskRewire 11) := [
  (193,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (321,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (322,[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (577,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (578,[1, 0, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (1089,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySixWires70_1 : List (ℕ×MaskRewire 11) := [
  (1090,[1, 0, 2, 3, 4, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySixWires70 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires70_0 ++ cardinalityElevenReplaySixWires70_1
def cardinalityElevenReplaySixFix71 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires70.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix70
def cardinalityElevenReplaySixWires71_0 : List (ℕ×MaskRewire 11) := [
  (13,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (21,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (22,[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (25,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (26,[1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires71 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires71_0
def cardinalityElevenReplaySixFix72 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires71.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix71
def cardinalityElevenReplaySixWires72_0 : List (ℕ×MaskRewire 11) := [
  (69,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (74,[1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10]),
  (81,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (82,[1, 0, 4, 3, 2, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires72 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires72_0
def cardinalityElevenReplaySixFix73 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires72.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix72
def cardinalityElevenReplaySixWires73_0 : List (ℕ×MaskRewire 11) := [
  (196,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (200,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (208,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (324,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (328,[0, 1, 4, 2, 3, 5, 6, 10, 7, 9, 8]),
  (336,[0, 1, 4, 3, 2, 5, 6, 8, 7, 9, 10]),
  (580,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10])]
def cardinalityElevenReplaySixWires73_1 : List (ℕ×MaskRewire 11) := [
  (584,[0, 1, 4, 2, 3, 5, 6, 10, 8, 7, 9]),
  (592,[0, 1, 4, 3, 2, 5, 6, 9, 8, 7, 10]),
  (1092,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1096,[0, 1, 4, 2, 3, 5, 6, 10, 8, 9, 7]),
  (1104,[0, 1, 4, 3, 2, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySixWires73 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires73_0 ++ cardinalityElevenReplaySixWires73_1
def cardinalityElevenReplaySixFix74 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires73.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix73
def cardinalityElevenReplaySixWires74_0 : List (ℕ×MaskRewire 11) := [
  (896,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1408,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1664,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1792,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySixWires74 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires74_0
def cardinalityElevenReplaySixFix75 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires74.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix74
def cardinalityElevenReplaySixWires75_0 : List (ℕ×MaskRewire 11) := [
  (448,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (704,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (832,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (1216,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1344,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1600,[0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8])]
def cardinalityElevenReplaySixWires75 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires75_0
def cardinalityElevenReplaySixFix76 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires75.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix75
def cardinalityElevenReplaySixWires76_0 : List (ℕ×MaskRewire 11) := [
  (76,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (84,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (88,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires76 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires76_0
def cardinalityElevenReplaySixFix77 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires76.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix76
def cardinalityElevenReplaySixWires77_0 : List (ℕ×MaskRewire 11) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires77 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires77_0
def cardinalityElevenReplaySixFix78 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires77.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix77
def cardinalityElevenReplaySixWires78_0 : List (ℕ×MaskRewire 11) := [
  (131,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (259,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (515,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (1027,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySixWires78 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires78_0
def cardinalityElevenReplaySixFix79 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires78.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix78
def cardinalityElevenReplaySixWires79_0 : List (ℕ×MaskRewire 11) := [
  (28,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires79 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires79_0
def cardinalityElevenReplaySixFix80 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires79.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix79
def cardinalityElevenReplaySixWires80_0 : List (ℕ×MaskRewire 11) := [
  (389,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (390,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (393,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (394,[1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10]),
  (401,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (402,[1, 0, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (645,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10])]
def cardinalityElevenReplaySixWires80_1 : List (ℕ×MaskRewire 11) := [
  (646,[1, 0, 2, 4, 3, 5, 6, 7, 10, 8, 9]),
  (649,[0, 1, 3, 2, 4, 5, 6, 8, 10, 7, 9]),
  (650,[1, 0, 4, 2, 3, 5, 6, 7, 9, 8, 10]),
  (657,[0, 1, 4, 3, 2, 5, 6, 7, 9, 8, 10]),
  (658,[1, 0, 4, 3, 2, 5, 6, 7, 9, 8, 10]),
  (773,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (774,[1, 0, 2, 4, 3, 5, 6, 10, 7, 8, 9])]
def cardinalityElevenReplaySixWires80_2 : List (ℕ×MaskRewire 11) := [
  (777,[0, 1, 3, 2, 4, 5, 6, 9, 8, 7, 10]),
  (778,[1, 0, 4, 2, 3, 5, 6, 9, 8, 7, 10]),
  (785,[0, 1, 4, 3, 2, 5, 6, 9, 8, 7, 10]),
  (786,[1, 0, 4, 3, 2, 5, 6, 9, 8, 7, 10]),
  (1157,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1158,[1, 0, 2, 4, 3, 5, 6, 7, 10, 9, 8]),
  (1161,[0, 1, 4, 2, 3, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires80_3 : List (ℕ×MaskRewire 11) := [
  (1162,[1, 0, 4, 2, 3, 5, 6, 7, 10, 9, 8]),
  (1169,[0, 1, 4, 3, 2, 5, 6, 7, 10, 9, 8]),
  (1170,[1, 0, 4, 3, 2, 5, 6, 7, 10, 9, 8]),
  (1285,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1286,[1, 0, 2, 4, 3, 5, 6, 10, 7, 9, 8]),
  (1289,[0, 1, 3, 2, 4, 5, 6, 9, 7, 10, 8]),
  (1290,[1, 0, 4, 2, 3, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySixWires80_4 : List (ℕ×MaskRewire 11) := [
  (1297,[0, 1, 4, 3, 2, 5, 6, 10, 8, 9, 7]),
  (1298,[1, 0, 4, 3, 2, 5, 6, 10, 8, 9, 7]),
  (1541,[0, 1, 2, 4, 3, 5, 6, 9, 10, 7, 8]),
  (1542,[1, 0, 2, 4, 3, 5, 6, 9, 10, 7, 8]),
  (1545,[0, 1, 3, 2, 4, 5, 6, 9, 10, 7, 8]),
  (1546,[1, 0, 4, 2, 3, 5, 6, 9, 10, 7, 8]),
  (1553,[0, 1, 3, 4, 2, 5, 6, 9, 10, 7, 8])]
def cardinalityElevenReplaySixWires80_5 : List (ℕ×MaskRewire 11) := [
  (1554,[1, 0, 3, 4, 2, 5, 6, 9, 10, 7, 8])]
def cardinalityElevenReplaySixWires80 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires80_0 ++ cardinalityElevenReplaySixWires80_1 ++ cardinalityElevenReplaySixWires80_2 ++ cardinalityElevenReplaySixWires80_3 ++ cardinalityElevenReplaySixWires80_4 ++ cardinalityElevenReplaySixWires80_5
def cardinalityElevenReplaySixFix81 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires80.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix80
def cardinalityElevenReplaySixFix82 : List (ℕ×Bool) := (389,true) :: cardinalityElevenReplaySixFix80
def cardinalityElevenReplaySixFix83 : List (ℕ×Bool) := (28,true) :: cardinalityElevenReplaySixFix79
def cardinalityElevenReplaySixFix84 : List (ℕ×Bool) := (131,true) :: cardinalityElevenReplaySixFix78
def cardinalityElevenReplaySixFix85 : List (ℕ×Bool) := (7,true) :: cardinalityElevenReplaySixFix77
def cardinalityElevenReplaySixFix86 : List (ℕ×Bool) := (76,true) :: cardinalityElevenReplaySixFix76
def cardinalityElevenReplaySixFix87 : List (ℕ×Bool) := (448,true) :: cardinalityElevenReplaySixFix75
def cardinalityElevenReplaySixFix88 : List (ℕ×Bool) := (896,true) :: cardinalityElevenReplaySixFix74
def cardinalityElevenReplaySixFix89 : List (ℕ×Bool) := (196,true) :: cardinalityElevenReplaySixFix73
def cardinalityElevenReplaySixFix90 : List (ℕ×Bool) := (69,true) :: cardinalityElevenReplaySixFix72
def cardinalityElevenReplaySixFix91 : List (ℕ×Bool) := (13,true) :: cardinalityElevenReplaySixFix71
def cardinalityElevenReplaySixFix92 : List (ℕ×Bool) := (193,true) :: cardinalityElevenReplaySixFix70
def cardinalityElevenReplaySixFix93 : List (ℕ×Bool) := (385,true) :: cardinalityElevenReplaySixFix69
def cardinalityElevenReplaySixFix94 : List (ℕ×Bool) := (140,true) :: cardinalityElevenReplaySixFix68
def cardinalityElevenReplaySixWires94_0 : List (ℕ×MaskRewire 11) := [
  (276,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (280,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (532,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (536,[0, 1, 3, 2, 4, 5, 6, 7, 9, 8, 10]),
  (1044,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1048,[0, 1, 3, 2, 4, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires94 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires94_0
def cardinalityElevenReplaySixFix95 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires94.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix94
def cardinalityElevenReplaySixWires95_0 : List (ℕ×MaskRewire 11) := [
  (324,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (328,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (580,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (584,[0, 1, 3, 2, 4, 5, 6, 7, 9, 8, 10]),
  (1092,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1096,[0, 1, 3, 2, 4, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires95 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires95_0
def cardinalityElevenReplaySixFix96 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires95.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix95
def cardinalityElevenReplaySixWires96_0 : List (ℕ×MaskRewire 11) := [
  (385,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (386,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (641,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (642,[1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1153,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1154,[1, 0, 2, 3, 4, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires96 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires96_0
def cardinalityElevenReplaySixFix97 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires96.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix96
def cardinalityElevenReplaySixWires97_0 : List (ℕ×MaskRewire 11) := [
  (769,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (770,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1281,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1282,[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1537,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1538,[1, 0, 2, 3, 4, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires97 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires97_0
def cardinalityElevenReplaySixFix98 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires97.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix97
def cardinalityElevenReplaySixFix99 : List (ℕ×Bool) := (769,true) :: cardinalityElevenReplaySixFix97
def cardinalityElevenReplaySixFix100 : List (ℕ×Bool) := (385,true) :: cardinalityElevenReplaySixFix96
def cardinalityElevenReplaySixFix101 : List (ℕ×Bool) := (324,true) :: cardinalityElevenReplaySixFix95
def cardinalityElevenReplaySixFix102 : List (ℕ×Bool) := (276,true) :: cardinalityElevenReplaySixFix94
def cardinalityElevenReplaySixFix103 : List (ℕ×Bool) := (388,true) :: cardinalityElevenReplaySixFix67
def cardinalityElevenReplaySixWires103_0 : List (ℕ×MaskRewire 11) := [
  (641,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (642,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (769,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (770,[1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (1153,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1154,[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1281,[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9])]
def cardinalityElevenReplaySixWires103_1 : List (ℕ×MaskRewire 11) := [
  (1282,[1, 0, 2, 3, 4, 5, 6, 8, 7, 10, 9])]
def cardinalityElevenReplaySixWires103 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires103_0 ++ cardinalityElevenReplaySixWires103_1
def cardinalityElevenReplaySixFix104 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires103.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix103
def cardinalityElevenReplaySixWires104_0 : List (ℕ×MaskRewire 11) := [
  (648,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (656,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (776,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (784,[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10]),
  (1160,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1168,[0, 1, 2, 4, 3, 5, 6, 7, 8, 10, 9]),
  (1288,[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9])]
def cardinalityElevenReplaySixWires104_1 : List (ℕ×MaskRewire 11) := [
  (1296,[0, 1, 2, 4, 3, 5, 6, 8, 7, 10, 9])]
def cardinalityElevenReplaySixWires104 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires104_0 ++ cardinalityElevenReplaySixWires104_1
def cardinalityElevenReplaySixFix105 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires104.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix104
def cardinalityElevenReplaySixWires105_0 : List (ℕ×MaskRewire 11) := [
  (200,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (208,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (328,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (336,[0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10])]
def cardinalityElevenReplaySixWires105 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires105_0
def cardinalityElevenReplaySixFix106 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires105.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix105
def cardinalityElevenReplaySixWires106_0 : List (ℕ×MaskRewire 11) := [
  (524,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (532,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (1036,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1044,[0, 1, 2, 4, 3, 5, 6, 7, 8, 10, 9])]
def cardinalityElevenReplaySixWires106 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires106_0
def cardinalityElevenReplaySixFix107 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires106.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix106
def cardinalityElevenReplaySixWires107_0 : List (ℕ×MaskRewire 11) := [
  (584,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (592,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (1096,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1104,[0, 1, 2, 4, 3, 5, 6, 7, 8, 10, 9])]
def cardinalityElevenReplaySixWires107 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires107_0
def cardinalityElevenReplaySixFix108 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires107.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix107
def cardinalityElevenReplaySixWires108_0 : List (ℕ×MaskRewire 11) := [
  (704,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (832,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (1216,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1344,[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9])]
def cardinalityElevenReplaySixWires108 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires108_0
def cardinalityElevenReplaySixFix109 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires108.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix108
def cardinalityElevenReplaySixWires109_0 : List (ℕ×MaskRewire 11) := [
  (13,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (21,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (22,[1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySixWires109 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires109_0
def cardinalityElevenReplaySixFix110 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires109.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix109
def cardinalityElevenReplaySixFix111 : List (ℕ×Bool) := (13,true) :: cardinalityElevenReplaySixFix109
def cardinalityElevenReplaySixFix112 : List (ℕ×Bool) := (704,true) :: cardinalityElevenReplaySixFix108
def cardinalityElevenReplaySixFix113 : List (ℕ×Bool) := (584,true) :: cardinalityElevenReplaySixFix107
def cardinalityElevenReplaySixFix114 : List (ℕ×Bool) := (524,true) :: cardinalityElevenReplaySixFix106
def cardinalityElevenReplaySixFix115 : List (ℕ×Bool) := (200,true) :: cardinalityElevenReplaySixFix105
def cardinalityElevenReplaySixFix116 : List (ℕ×Bool) := (648,true) :: cardinalityElevenReplaySixFix104
def cardinalityElevenReplaySixFix117 : List (ℕ×Bool) := (641,true) :: cardinalityElevenReplaySixFix103
def cardinalityElevenReplaySixFix118 : List (ℕ×Bool) := (133,true) :: cardinalityElevenReplaySixFix66
def cardinalityElevenReplaySixWires118_0 : List (ℕ×MaskRewire 11) := [
  (776,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (784,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (1288,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1296,[0, 1, 2, 4, 3, 5, 6, 7, 8, 10, 9]),
  (1544,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1552,[0, 1, 2, 4, 3, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySixWires118 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySixWires118_0
def cardinalityElevenReplaySixFix119 : List (ℕ×Bool) := (cardinalityElevenReplaySixWires118.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySixFix118
def cardinalityElevenReplaySixFix120 : List (ℕ×Bool) := (776,true) :: cardinalityElevenReplaySixFix118

end UnionClosedBoundary.FiniteMask
