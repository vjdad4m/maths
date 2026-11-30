import CardinalityOrbitSortedCheck
import CardinalityFiniteDenseProofTree
import CardinalityElevenDenseFast

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityElevenReplaySevenGuardShape : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 4)]
def cardinalityElevenReplaySevenGuardSlots : ℕ := 32317006071311007300714876688669951960349131524534694890730023959925192560470612538436111131828294819742745875729770474172716381855687942488926380541680633381330100564332798744527547365341665524103763470702845814958660785405425458250360090586654763734843646106362117585756613819848026103119674875065604263617749155708067423299900494790338162712808325248666392640227682299151670247044558433506960686437975617179647010777771654509166308016954228760083736799827799872253644735903965933649568060787844861883725302532621264534919525704901192140205897850958242837987627211303209742464971987749412279296606585525393527728257
theorem cardinalityElevenReplaySevenGuardSlots_ok : binaryLPSlots 11 cardinalityElevenReplaySevenGuardShape cardinalityElevenReplaySevenGuardSlots := by decide +kernel
def cardinalityElevenReplaySevenGuardFix0 : List (ℕ×Bool) := []
def cardinalityElevenReplaySevenGuardWires0_0 : List (ℕ×MaskRewire 11) := [
  (131,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (133,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (134,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (137,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (138,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (140,[4, 5, 0, 1, 2, 3, 6, 7, 8, 9, 10]),
  (145,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires0_1 : List (ℕ×MaskRewire 11) := [
  (146,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (148,[4, 5, 1, 3, 0, 2, 6, 7, 8, 9, 10]),
  (152,[4, 5, 2, 1, 0, 3, 6, 7, 8, 9, 10]),
  (161,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (162,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (164,[2, 5, 0, 3, 4, 1, 6, 7, 8, 9, 10]),
  (168,[3, 5, 2, 0, 4, 1, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires0_2 : List (ℕ×MaskRewire 11) := [
  (176,[4, 5, 2, 3, 0, 1, 6, 7, 8, 9, 10]),
  (259,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (261,[0, 2, 1, 5, 3, 4, 6, 10, 7, 8, 9]),
  (262,[2, 0, 1, 5, 3, 4, 6, 10, 7, 8, 9]),
  (265,[0, 4, 5, 1, 3, 2, 6, 10, 7, 8, 9]),
  (266,[2, 0, 5, 1, 3, 4, 6, 10, 7, 8, 9]),
  (268,[4, 5, 0, 1, 2, 3, 6, 8, 7, 9, 10])]
def cardinalityElevenReplaySevenGuardWires0_3 : List (ℕ×MaskRewire 11) := [
  (273,[0, 4, 5, 3, 1, 2, 6, 10, 7, 9, 8]),
  (274,[4, 0, 5, 3, 1, 2, 6, 10, 7, 9, 8]),
  (276,[2, 3, 1, 5, 0, 4, 6, 10, 7, 8, 9]),
  (280,[4, 5, 2, 1, 0, 3, 6, 8, 7, 9, 10]),
  (289,[0, 5, 2, 3, 4, 1, 6, 8, 7, 9, 10]),
  (290,[4, 0, 5, 3, 2, 1, 6, 10, 7, 9, 8]),
  (292,[4, 5, 0, 3, 2, 1, 6, 10, 7, 9, 8])]
def cardinalityElevenReplaySevenGuardWires0_4 : List (ℕ×MaskRewire 11) := [
  (296,[2, 4, 5, 1, 3, 0, 6, 10, 7, 8, 9]),
  (304,[4, 5, 2, 3, 0, 1, 6, 8, 7, 9, 10]),
  (515,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (517,[0, 4, 1, 3, 5, 2, 6, 10, 8, 7, 9]),
  (518,[2, 0, 1, 5, 3, 4, 6, 10, 8, 7, 9]),
  (521,[0, 4, 5, 1, 3, 2, 6, 10, 8, 7, 9]),
  (522,[4, 0, 5, 1, 3, 2, 6, 10, 8, 7, 9])]
def cardinalityElevenReplaySevenGuardWires0_5 : List (ℕ×MaskRewire 11) := [
  (524,[4, 5, 0, 1, 2, 3, 6, 9, 8, 7, 10]),
  (529,[0, 4, 5, 3, 1, 2, 6, 10, 8, 7, 9]),
  (530,[4, 0, 5, 3, 1, 2, 6, 10, 8, 7, 9]),
  (532,[5, 4, 0, 3, 1, 2, 6, 10, 8, 7, 9]),
  (536,[4, 5, 2, 1, 0, 3, 6, 9, 8, 7, 10]),
  (545,[0, 5, 2, 3, 4, 1, 6, 9, 8, 7, 10]),
  (546,[4, 0, 5, 3, 2, 1, 6, 10, 8, 7, 9])]
def cardinalityElevenReplaySevenGuardWires0_6 : List (ℕ×MaskRewire 11) := [
  (548,[4, 5, 0, 3, 2, 1, 6, 10, 8, 7, 9]),
  (552,[2, 4, 5, 1, 3, 0, 6, 10, 8, 7, 9]),
  (560,[4, 5, 2, 3, 0, 1, 6, 9, 8, 7, 10]),
  (1027,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1029,[1, 5, 0, 4, 2, 3, 6, 10, 8, 9, 7]),
  (1030,[4, 1, 0, 5, 2, 3, 6, 10, 8, 9, 7]),
  (1033,[0, 5, 4, 1, 2, 3, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySevenGuardWires0_7 : List (ℕ×MaskRewire 11) := [
  (1034,[4, 0, 5, 1, 2, 3, 6, 10, 8, 9, 7]),
  (1036,[4, 5, 0, 1, 2, 3, 6, 10, 8, 9, 7]),
  (1041,[0, 4, 5, 3, 1, 2, 6, 10, 8, 9, 7]),
  (1042,[4, 0, 5, 3, 1, 2, 6, 10, 8, 9, 7]),
  (1044,[4, 5, 0, 2, 1, 3, 6, 10, 8, 9, 7]),
  (1048,[4, 5, 2, 1, 0, 3, 6, 10, 8, 9, 7]),
  (1057,[0, 5, 2, 3, 4, 1, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySevenGuardWires0_8 : List (ℕ×MaskRewire 11) := [
  (1058,[4, 0, 5, 3, 2, 1, 6, 10, 8, 9, 7]),
  (1060,[4, 5, 0, 3, 2, 1, 6, 10, 8, 9, 7]),
  (1064,[4, 5, 3, 1, 2, 0, 6, 10, 8, 9, 7]),
  (1072,[4, 5, 2, 3, 0, 1, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySevenGuardWires0 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires0_0 ++ cardinalityElevenReplaySevenGuardWires0_1 ++ cardinalityElevenReplaySevenGuardWires0_2 ++ cardinalityElevenReplaySevenGuardWires0_3 ++ cardinalityElevenReplaySevenGuardWires0_4 ++ cardinalityElevenReplaySevenGuardWires0_5 ++ cardinalityElevenReplaySevenGuardWires0_6 ++ cardinalityElevenReplaySevenGuardWires0_7 ++ cardinalityElevenReplaySevenGuardWires0_8
def cardinalityElevenReplaySevenGuardFix1 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires0.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix0
def cardinalityElevenReplaySevenGuardWires1_0 : List (ℕ×MaskRewire 11) := [
  (385,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (386,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (388,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (392,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (400,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (416,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (641,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10])]
def cardinalityElevenReplaySevenGuardWires1_1 : List (ℕ×MaskRewire 11) := [
  (642,[5, 0, 2, 3, 1, 4, 6, 7, 10, 8, 9]),
  (644,[5, 1, 0, 3, 2, 4, 6, 7, 10, 8, 9]),
  (648,[5, 1, 2, 0, 3, 4, 6, 7, 10, 8, 9]),
  (656,[5, 1, 2, 3, 0, 4, 6, 7, 10, 8, 9]),
  (672,[5, 1, 2, 3, 4, 0, 6, 7, 9, 8, 10]),
  (769,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (770,[5, 0, 1, 2, 3, 4, 6, 9, 7, 8, 10])]
def cardinalityElevenReplaySevenGuardWires1_2 : List (ℕ×MaskRewire 11) := [
  (772,[5, 1, 0, 2, 3, 4, 6, 9, 7, 8, 10]),
  (776,[5, 1, 2, 0, 3, 4, 6, 10, 7, 8, 9]),
  (784,[5, 1, 2, 3, 0, 4, 6, 10, 7, 8, 9]),
  (800,[5, 1, 2, 3, 4, 0, 6, 9, 8, 7, 10]),
  (1153,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1154,[5, 0, 2, 3, 4, 1, 6, 7, 10, 9, 8]),
  (1156,[5, 1, 0, 3, 4, 2, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySevenGuardWires1_3 : List (ℕ×MaskRewire 11) := [
  (1160,[5, 1, 2, 0, 4, 3, 6, 7, 10, 9, 8]),
  (1168,[5, 1, 2, 3, 0, 4, 6, 7, 10, 9, 8]),
  (1184,[5, 1, 2, 3, 4, 0, 6, 7, 10, 9, 8]),
  (1281,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1282,[5, 0, 1, 2, 3, 4, 6, 9, 7, 10, 8]),
  (1284,[5, 1, 0, 2, 3, 4, 6, 9, 8, 10, 7]),
  (1288,[5, 1, 2, 0, 3, 4, 6, 9, 8, 10, 7])]
def cardinalityElevenReplaySevenGuardWires1_4 : List (ℕ×MaskRewire 11) := [
  (1296,[5, 1, 2, 3, 0, 4, 6, 10, 7, 9, 8]),
  (1312,[5, 1, 2, 3, 4, 0, 6, 10, 8, 9, 7]),
  (1537,[0, 1, 2, 5, 3, 4, 6, 9, 10, 8, 7]),
  (1538,[5, 0, 2, 1, 3, 4, 6, 9, 10, 8, 7]),
  (1540,[5, 1, 0, 2, 3, 4, 6, 9, 10, 8, 7]),
  (1544,[5, 1, 2, 0, 3, 4, 6, 9, 10, 8, 7]),
  (1552,[5, 1, 2, 3, 0, 4, 6, 9, 10, 7, 8])]
def cardinalityElevenReplaySevenGuardWires1_5 : List (ℕ×MaskRewire 11) := [
  (1568,[5, 1, 2, 3, 4, 0, 6, 9, 10, 7, 8])]
def cardinalityElevenReplaySevenGuardWires1 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires1_0 ++ cardinalityElevenReplaySevenGuardWires1_1 ++ cardinalityElevenReplaySevenGuardWires1_2 ++ cardinalityElevenReplaySevenGuardWires1_3 ++ cardinalityElevenReplaySevenGuardWires1_4 ++ cardinalityElevenReplaySevenGuardWires1_5
def cardinalityElevenReplaySevenGuardFix2 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires1.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix1
def cardinalityElevenReplaySevenGuardWires2_0 : List (ℕ×MaskRewire 11) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (14,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (21,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (22,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires2_1 : List (ℕ×MaskRewire 11) := [
  (25,[0, 4, 5, 2, 1, 3, 6, 7, 8, 9, 10]),
  (26,[4, 0, 5, 2, 1, 3, 6, 7, 8, 9, 10]),
  (28,[5, 4, 0, 2, 1, 3, 6, 7, 8, 9, 10]),
  (35,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10]),
  (37,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (38,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (41,[0, 3, 5, 1, 4, 2, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires2_2 : List (ℕ×MaskRewire 11) := [
  (42,[3, 1, 5, 0, 4, 2, 6, 7, 8, 9, 10]),
  (44,[5, 4, 0, 2, 3, 1, 6, 7, 8, 9, 10]),
  (49,[0, 4, 5, 3, 1, 2, 6, 7, 8, 9, 10]),
  (50,[4, 1, 5, 3, 0, 2, 6, 7, 8, 9, 10]),
  (52,[5, 4, 0, 3, 1, 2, 6, 7, 8, 9, 10]),
  (56,[3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires2 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires2_0 ++ cardinalityElevenReplaySevenGuardWires2_1 ++ cardinalityElevenReplaySevenGuardWires2_2
def cardinalityElevenReplaySevenGuardFix3 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires2.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix2
def cardinalityElevenReplaySevenGuardWires3_0 : List (ℕ×MaskRewire 11) := [
  (896,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1408,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1664,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1792,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySevenGuardWires3 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires3_0
def cardinalityElevenReplaySevenGuardFix4 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires3.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix3
def cardinalityElevenReplaySevenGuardWires4_0 : List (ℕ×MaskRewire 11) := [
  (387,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (389,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (390,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (393,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (394,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (396,[4, 5, 0, 1, 2, 3, 6, 7, 8, 9, 10]),
  (401,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires4_1 : List (ℕ×MaskRewire 11) := [
  (402,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10]),
  (404,[4, 5, 1, 3, 0, 2, 6, 7, 8, 9, 10]),
  (408,[4, 5, 2, 1, 0, 3, 6, 7, 8, 9, 10]),
  (417,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (418,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (420,[2, 5, 0, 3, 4, 1, 6, 7, 8, 9, 10]),
  (424,[3, 5, 2, 0, 4, 1, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires4_2 : List (ℕ×MaskRewire 11) := [
  (432,[4, 5, 2, 3, 0, 1, 6, 7, 8, 9, 10]),
  (643,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (645,[0, 4, 1, 3, 5, 2, 6, 7, 10, 8, 9]),
  (646,[2, 0, 1, 5, 4, 3, 6, 7, 10, 8, 9]),
  (649,[0, 4, 5, 1, 3, 2, 6, 7, 10, 8, 9]),
  (650,[4, 0, 5, 1, 3, 2, 6, 7, 10, 8, 9]),
  (652,[4, 5, 0, 1, 2, 3, 6, 7, 9, 8, 10])]
def cardinalityElevenReplaySevenGuardWires4_3 : List (ℕ×MaskRewire 11) := [
  (657,[0, 4, 5, 3, 1, 2, 6, 7, 10, 8, 9]),
  (658,[4, 0, 5, 3, 1, 2, 6, 7, 10, 8, 9]),
  (660,[5, 4, 0, 3, 1, 2, 6, 7, 10, 8, 9]),
  (664,[4, 5, 2, 1, 0, 3, 6, 7, 9, 8, 10]),
  (673,[0, 5, 2, 3, 4, 1, 6, 7, 9, 8, 10]),
  (674,[4, 0, 5, 3, 2, 1, 6, 7, 10, 8, 9]),
  (676,[4, 5, 0, 3, 2, 1, 6, 7, 10, 8, 9])]
def cardinalityElevenReplaySevenGuardWires4_4 : List (ℕ×MaskRewire 11) := [
  (680,[2, 4, 5, 1, 3, 0, 6, 7, 10, 8, 9]),
  (688,[4, 5, 2, 3, 0, 1, 6, 7, 9, 8, 10]),
  (771,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (773,[0, 2, 1, 5, 4, 3, 6, 9, 7, 8, 10]),
  (774,[2, 0, 1, 5, 4, 3, 6, 9, 7, 8, 10]),
  (777,[0, 4, 5, 1, 3, 2, 6, 10, 7, 8, 9]),
  (778,[2, 0, 5, 1, 4, 3, 6, 9, 7, 8, 10])]
def cardinalityElevenReplaySevenGuardWires4_5 : List (ℕ×MaskRewire 11) := [
  (780,[4, 5, 0, 1, 2, 3, 6, 9, 8, 7, 10]),
  (785,[0, 4, 5, 3, 1, 2, 6, 10, 7, 8, 9]),
  (786,[2, 0, 4, 5, 1, 3, 6, 9, 7, 8, 10]),
  (788,[2, 4, 1, 5, 0, 3, 6, 9, 7, 8, 10]),
  (792,[4, 5, 2, 1, 0, 3, 6, 9, 8, 7, 10]),
  (801,[0, 5, 2, 3, 4, 1, 6, 9, 8, 7, 10]),
  (802,[2, 0, 3, 5, 4, 1, 6, 9, 7, 8, 10])]
def cardinalityElevenReplaySevenGuardWires4_6 : List (ℕ×MaskRewire 11) := [
  (804,[2, 3, 1, 5, 4, 0, 6, 9, 7, 8, 10]),
  (808,[2, 4, 5, 1, 3, 0, 6, 10, 7, 8, 9]),
  (816,[4, 5, 2, 3, 0, 1, 6, 9, 8, 7, 10]),
  (1155,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1157,[1, 5, 0, 4, 2, 3, 6, 7, 10, 9, 8]),
  (1158,[4, 1, 0, 5, 2, 3, 6, 7, 10, 9, 8]),
  (1161,[0, 5, 4, 1, 2, 3, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySevenGuardWires4_7 : List (ℕ×MaskRewire 11) := [
  (1162,[4, 0, 5, 1, 2, 3, 6, 7, 10, 9, 8]),
  (1164,[4, 5, 0, 1, 2, 3, 6, 7, 10, 9, 8]),
  (1169,[0, 4, 5, 3, 1, 2, 6, 7, 10, 9, 8]),
  (1170,[4, 0, 5, 3, 1, 2, 6, 7, 10, 9, 8]),
  (1172,[4, 5, 0, 2, 1, 3, 6, 7, 10, 9, 8]),
  (1176,[4, 5, 2, 1, 0, 3, 6, 7, 10, 9, 8]),
  (1185,[0, 5, 2, 3, 4, 1, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySevenGuardWires4_8 : List (ℕ×MaskRewire 11) := [
  (1186,[4, 0, 5, 3, 2, 1, 6, 7, 10, 9, 8]),
  (1188,[4, 5, 0, 3, 2, 1, 6, 7, 10, 9, 8]),
  (1192,[4, 5, 3, 1, 2, 0, 6, 7, 10, 9, 8]),
  (1200,[4, 5, 2, 3, 0, 1, 6, 7, 10, 9, 8]),
  (1283,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1285,[0, 2, 1, 5, 4, 3, 6, 9, 7, 10, 8]),
  (1286,[2, 0, 1, 5, 4, 3, 6, 9, 8, 10, 7])]
def cardinalityElevenReplaySevenGuardWires4_9 : List (ℕ×MaskRewire 11) := [
  (1289,[0, 2, 5, 1, 4, 3, 6, 9, 7, 10, 8]),
  (1290,[2, 0, 5, 1, 4, 3, 6, 9, 7, 10, 8]),
  (1292,[4, 5, 0, 1, 2, 3, 6, 10, 8, 9, 7]),
  (1297,[0, 4, 5, 3, 1, 2, 6, 10, 7, 9, 8]),
  (1298,[4, 0, 5, 3, 1, 2, 6, 10, 7, 9, 8]),
  (1300,[2, 4, 1, 5, 0, 3, 6, 9, 8, 10, 7]),
  (1304,[4, 5, 2, 1, 0, 3, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySevenGuardWires4_10 : List (ℕ×MaskRewire 11) := [
  (1313,[0, 5, 2, 3, 4, 1, 6, 10, 8, 9, 7]),
  (1314,[4, 0, 5, 3, 2, 1, 6, 10, 7, 9, 8]),
  (1316,[4, 5, 0, 3, 2, 1, 6, 10, 7, 9, 8]),
  (1320,[2, 4, 5, 1, 3, 0, 6, 9, 8, 10, 7]),
  (1328,[4, 5, 2, 3, 0, 1, 6, 10, 8, 9, 7]),
  (1539,[1, 0, 2, 5, 4, 3, 6, 9, 10, 8, 7]),
  (1541,[0, 4, 1, 5, 2, 3, 6, 9, 10, 8, 7])]
def cardinalityElevenReplaySevenGuardWires4_11 : List (ℕ×MaskRewire 11) := [
  (1542,[2, 0, 1, 5, 4, 3, 6, 9, 10, 8, 7]),
  (1545,[0, 4, 5, 1, 3, 2, 6, 9, 10, 8, 7]),
  (1546,[2, 0, 5, 1, 3, 4, 6, 9, 10, 8, 7]),
  (1548,[4, 5, 0, 1, 2, 3, 6, 9, 10, 7, 8]),
  (1553,[0, 4, 5, 3, 1, 2, 6, 9, 10, 7, 8]),
  (1554,[4, 0, 5, 3, 1, 2, 6, 9, 10, 7, 8]),
  (1556,[2, 4, 1, 5, 0, 3, 6, 9, 10, 8, 7])]
def cardinalityElevenReplaySevenGuardWires4_12 : List (ℕ×MaskRewire 11) := [
  (1560,[2, 4, 5, 1, 0, 3, 6, 9, 10, 8, 7]),
  (1569,[1, 4, 5, 2, 3, 0, 6, 9, 10, 8, 7]),
  (1570,[4, 0, 5, 3, 2, 1, 6, 9, 10, 7, 8]),
  (1572,[4, 5, 0, 3, 2, 1, 6, 9, 10, 7, 8]),
  (1576,[2, 4, 5, 1, 3, 0, 6, 9, 10, 8, 7]),
  (1584,[2, 4, 5, 3, 1, 0, 6, 9, 10, 8, 7])]
def cardinalityElevenReplaySevenGuardWires4 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires4_0 ++ cardinalityElevenReplaySevenGuardWires4_1 ++ cardinalityElevenReplaySevenGuardWires4_2 ++ cardinalityElevenReplaySevenGuardWires4_3 ++ cardinalityElevenReplaySevenGuardWires4_4 ++ cardinalityElevenReplaySevenGuardWires4_5 ++ cardinalityElevenReplaySevenGuardWires4_6 ++ cardinalityElevenReplaySevenGuardWires4_7 ++ cardinalityElevenReplaySevenGuardWires4_8 ++ cardinalityElevenReplaySevenGuardWires4_9 ++ cardinalityElevenReplaySevenGuardWires4_10 ++ cardinalityElevenReplaySevenGuardWires4_11 ++ cardinalityElevenReplaySevenGuardWires4_12
def cardinalityElevenReplaySevenGuardFix5 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires4.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix4
def cardinalityElevenReplaySevenGuardWires5_0 : List (ℕ×MaskRewire 11) := [
  (135,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (139,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (141,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (142,[3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10]),
  (147,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (149,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (150,[4, 1, 2, 3, 0, 5, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires5_1 : List (ℕ×MaskRewire 11) := [
  (153,[0, 4, 5, 2, 1, 3, 6, 7, 8, 9, 10]),
  (154,[4, 0, 5, 2, 1, 3, 6, 7, 8, 9, 10]),
  (156,[5, 4, 0, 2, 1, 3, 6, 7, 8, 9, 10]),
  (163,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10]),
  (165,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (166,[5, 1, 2, 3, 4, 0, 6, 7, 8, 9, 10]),
  (169,[0, 3, 5, 1, 4, 2, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires5_2 : List (ℕ×MaskRewire 11) := [
  (170,[3, 1, 5, 0, 4, 2, 6, 7, 8, 9, 10]),
  (172,[5, 4, 0, 2, 3, 1, 6, 7, 8, 9, 10]),
  (177,[0, 4, 5, 3, 1, 2, 6, 7, 8, 9, 10]),
  (178,[4, 1, 5, 3, 0, 2, 6, 7, 8, 9, 10]),
  (180,[5, 4, 0, 3, 1, 2, 6, 7, 8, 9, 10]),
  (184,[3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10]),
  (263,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10])]
def cardinalityElevenReplaySevenGuardWires5_3 : List (ℕ×MaskRewire 11) := [
  (267,[2, 1, 3, 0, 5, 4, 6, 10, 7, 9, 8]),
  (269,[2, 3, 1, 0, 4, 5, 6, 10, 7, 8, 9]),
  (270,[3, 2, 1, 0, 4, 5, 6, 10, 7, 8, 9]),
  (275,[2, 1, 3, 5, 0, 4, 6, 10, 7, 8, 9]),
  (277,[2, 3, 1, 5, 0, 4, 6, 10, 7, 8, 9]),
  (278,[5, 1, 0, 3, 2, 4, 6, 10, 7, 9, 8]),
  (281,[0, 4, 5, 2, 1, 3, 6, 8, 7, 9, 10])]
def cardinalityElevenReplaySevenGuardWires5_4 : List (ℕ×MaskRewire 11) := [
  (282,[5, 1, 3, 0, 2, 4, 6, 10, 7, 9, 8]),
  (284,[5, 4, 0, 2, 1, 3, 6, 8, 7, 9, 10]),
  (291,[0, 1, 5, 3, 4, 2, 6, 8, 7, 9, 10]),
  (293,[2, 3, 1, 5, 4, 0, 6, 10, 7, 8, 9]),
  (294,[3, 2, 1, 5, 4, 0, 6, 10, 7, 8, 9]),
  (297,[2, 3, 5, 0, 4, 1, 6, 10, 7, 8, 9]),
  (298,[3, 2, 5, 1, 4, 0, 6, 10, 7, 8, 9])]
def cardinalityElevenReplaySevenGuardWires5_5 : List (ℕ×MaskRewire 11) := [
  (300,[5, 4, 0, 2, 3, 1, 6, 8, 7, 9, 10]),
  (305,[0, 4, 5, 3, 1, 2, 6, 8, 7, 9, 10]),
  (306,[3, 2, 4, 5, 1, 0, 6, 10, 7, 8, 9]),
  (308,[5, 4, 0, 3, 2, 1, 6, 10, 7, 9, 8]),
  (312,[4, 3, 5, 0, 2, 1, 6, 10, 7, 8, 9]),
  (519,[0, 1, 2, 3, 4, 5, 6, 9, 8, 7, 10]),
  (523,[2, 1, 3, 0, 5, 4, 6, 10, 8, 7, 9])]
def cardinalityElevenReplaySevenGuardWires5_6 : List (ℕ×MaskRewire 11) := [
  (525,[2, 3, 1, 0, 5, 4, 6, 10, 8, 7, 9]),
  (526,[3, 1, 2, 0, 5, 4, 6, 10, 8, 7, 9]),
  (531,[2, 1, 3, 5, 0, 4, 6, 10, 8, 7, 9]),
  (533,[2, 3, 1, 5, 0, 4, 6, 10, 8, 7, 9]),
  (534,[5, 1, 0, 3, 2, 4, 6, 10, 8, 7, 9]),
  (537,[0, 4, 5, 2, 1, 3, 6, 9, 8, 7, 10]),
  (538,[5, 1, 3, 0, 2, 4, 6, 10, 8, 7, 9])]
def cardinalityElevenReplaySevenGuardWires5_7 : List (ℕ×MaskRewire 11) := [
  (540,[5, 4, 0, 2, 1, 3, 6, 9, 8, 7, 10]),
  (547,[0, 1, 5, 3, 4, 2, 6, 9, 8, 7, 10]),
  (549,[2, 3, 1, 5, 4, 0, 6, 10, 8, 7, 9]),
  (550,[3, 2, 1, 5, 4, 0, 6, 10, 8, 7, 9]),
  (553,[2, 4, 3, 0, 5, 1, 6, 10, 8, 7, 9]),
  (554,[4, 1, 3, 0, 5, 2, 6, 10, 8, 7, 9]),
  (556,[5, 4, 0, 2, 3, 1, 6, 9, 8, 7, 10])]
def cardinalityElevenReplaySevenGuardWires5_8 : List (ℕ×MaskRewire 11) := [
  (561,[0, 4, 5, 3, 1, 2, 6, 9, 8, 7, 10]),
  (562,[4, 1, 3, 5, 0, 2, 6, 10, 8, 7, 9]),
  (564,[5, 4, 0, 3, 2, 1, 6, 10, 8, 7, 9]),
  (568,[4, 3, 5, 0, 2, 1, 6, 10, 8, 7, 9]),
  (1031,[0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7]),
  (1035,[2, 1, 3, 0, 5, 4, 6, 10, 8, 9, 7]),
  (1037,[1, 4, 0, 2, 3, 5, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySevenGuardWires5_9 : List (ℕ×MaskRewire 11) := [
  (1038,[5, 1, 0, 2, 3, 4, 6, 10, 8, 9, 7]),
  (1043,[0, 1, 5, 3, 2, 4, 6, 10, 8, 9, 7]),
  (1045,[1, 4, 0, 3, 2, 5, 6, 10, 8, 9, 7]),
  (1046,[5, 1, 0, 3, 2, 4, 6, 10, 8, 9, 7]),
  (1049,[0, 4, 5, 2, 1, 3, 6, 10, 8, 9, 7]),
  (1050,[5, 1, 3, 0, 2, 4, 6, 10, 8, 9, 7]),
  (1052,[5, 4, 0, 2, 1, 3, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySevenGuardWires5_10 : List (ℕ×MaskRewire 11) := [
  (1059,[0, 1, 5, 3, 4, 2, 6, 10, 8, 9, 7]),
  (1061,[2, 4, 0, 5, 3, 1, 6, 10, 8, 9, 7]),
  (1062,[5, 2, 0, 4, 3, 1, 6, 10, 8, 9, 7]),
  (1065,[0, 4, 5, 2, 3, 1, 6, 10, 8, 9, 7]),
  (1066,[5, 0, 4, 2, 3, 1, 6, 10, 8, 9, 7]),
  (1068,[5, 4, 0, 2, 3, 1, 6, 10, 8, 9, 7]),
  (1073,[0, 4, 5, 3, 1, 2, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySevenGuardWires5_11 : List (ℕ×MaskRewire 11) := [
  (1074,[5, 0, 4, 3, 2, 1, 6, 10, 8, 9, 7]),
  (1076,[5, 4, 0, 3, 2, 1, 6, 10, 8, 9, 7]),
  (1080,[5, 4, 3, 2, 0, 1, 6, 10, 8, 9, 7])]
def cardinalityElevenReplaySevenGuardWires5 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires5_0 ++ cardinalityElevenReplaySevenGuardWires5_1 ++ cardinalityElevenReplaySevenGuardWires5_2 ++ cardinalityElevenReplaySevenGuardWires5_3 ++ cardinalityElevenReplaySevenGuardWires5_4 ++ cardinalityElevenReplaySevenGuardWires5_5 ++ cardinalityElevenReplaySevenGuardWires5_6 ++ cardinalityElevenReplaySevenGuardWires5_7 ++ cardinalityElevenReplaySevenGuardWires5_8 ++ cardinalityElevenReplaySevenGuardWires5_9 ++ cardinalityElevenReplaySevenGuardWires5_10 ++ cardinalityElevenReplaySevenGuardWires5_11
def cardinalityElevenReplaySevenGuardFix6 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires5.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix5
def cardinalityElevenReplaySevenGuardFix7 : List (ℕ×Bool) := (135,true) :: cardinalityElevenReplaySevenGuardFix5
def cardinalityElevenReplaySevenGuardFix8 : List (ℕ×Bool) := (387,true) :: cardinalityElevenReplaySevenGuardFix4
def cardinalityElevenReplaySevenGuardWires8_0 : List (ℕ×MaskRewire 11) := [
  (653,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (654,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (661,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (662,[1, 0, 3, 5, 2, 4, 6, 7, 8, 9, 10]),
  (665,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (666,[1, 0, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (677,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires8_1 : List (ℕ×MaskRewire 11) := [
  (678,[1, 0, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (681,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10]),
  (682,[1, 0, 4, 2, 5, 3, 6, 7, 8, 9, 10]),
  (689,[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]),
  (690,[1, 0, 4, 5, 2, 3, 6, 7, 8, 9, 10]),
  (781,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (782,[1, 0, 3, 2, 4, 5, 6, 8, 7, 9, 10])]
def cardinalityElevenReplaySevenGuardWires8_2 : List (ℕ×MaskRewire 11) := [
  (789,[0, 1, 3, 4, 2, 5, 6, 8, 7, 9, 10]),
  (790,[1, 0, 3, 4, 2, 5, 6, 8, 7, 9, 10]),
  (793,[0, 1, 5, 2, 3, 4, 6, 8, 7, 9, 10]),
  (794,[1, 0, 4, 3, 2, 5, 6, 8, 7, 9, 10]),
  (805,[0, 1, 2, 5, 4, 3, 6, 8, 7, 9, 10]),
  (806,[1, 0, 3, 4, 5, 2, 6, 8, 7, 9, 10]),
  (809,[0, 1, 5, 2, 4, 3, 6, 8, 7, 9, 10])]
def cardinalityElevenReplaySevenGuardWires8_3 : List (ℕ×MaskRewire 11) := [
  (810,[1, 0, 5, 2, 4, 3, 6, 8, 7, 9, 10]),
  (817,[0, 1, 4, 5, 2, 3, 6, 8, 7, 9, 10]),
  (818,[1, 0, 4, 5, 2, 3, 6, 8, 7, 9, 10]),
  (1165,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1166,[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1173,[0, 1, 3, 4, 2, 5, 6, 7, 8, 10, 9]),
  (1174,[1, 0, 3, 4, 2, 5, 6, 7, 8, 10, 9])]
def cardinalityElevenReplaySevenGuardWires8_4 : List (ℕ×MaskRewire 11) := [
  (1177,[0, 1, 4, 3, 2, 5, 6, 7, 8, 10, 9]),
  (1178,[1, 0, 4, 3, 2, 5, 6, 7, 8, 10, 9]),
  (1189,[0, 1, 2, 5, 4, 3, 6, 7, 8, 10, 9]),
  (1190,[1, 0, 3, 4, 5, 2, 6, 7, 8, 10, 9]),
  (1193,[0, 1, 4, 3, 5, 2, 6, 7, 8, 10, 9]),
  (1194,[1, 0, 4, 3, 5, 2, 6, 7, 8, 10, 9]),
  (1201,[0, 1, 4, 5, 2, 3, 6, 7, 8, 10, 9])]
def cardinalityElevenReplaySevenGuardWires8_5 : List (ℕ×MaskRewire 11) := [
  (1202,[1, 0, 4, 5, 2, 3, 6, 7, 8, 10, 9]),
  (1293,[0, 1, 3, 2, 4, 5, 6, 8, 7, 10, 9]),
  (1294,[1, 0, 3, 2, 5, 4, 6, 8, 7, 10, 9]),
  (1301,[0, 1, 3, 4, 2, 5, 6, 8, 7, 10, 9]),
  (1302,[1, 0, 3, 4, 2, 5, 6, 8, 7, 10, 9]),
  (1305,[0, 1, 4, 3, 2, 5, 6, 8, 7, 10, 9]),
  (1306,[1, 0, 4, 3, 2, 5, 6, 8, 7, 10, 9])]
def cardinalityElevenReplaySevenGuardWires8_6 : List (ℕ×MaskRewire 11) := [
  (1317,[0, 1, 3, 4, 5, 2, 6, 8, 7, 10, 9]),
  (1318,[1, 0, 3, 4, 5, 2, 6, 8, 7, 10, 9]),
  (1321,[0, 1, 5, 2, 4, 3, 6, 8, 7, 10, 9]),
  (1322,[1, 0, 4, 3, 5, 2, 6, 8, 7, 10, 9]),
  (1329,[0, 1, 5, 4, 2, 3, 6, 8, 7, 10, 9]),
  (1330,[1, 0, 5, 4, 3, 2, 6, 8, 7, 10, 9])]
def cardinalityElevenReplaySevenGuardWires8 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires8_0 ++ cardinalityElevenReplaySevenGuardWires8_1 ++ cardinalityElevenReplaySevenGuardWires8_2 ++ cardinalityElevenReplaySevenGuardWires8_3 ++ cardinalityElevenReplaySevenGuardWires8_4 ++ cardinalityElevenReplaySevenGuardWires8_5 ++ cardinalityElevenReplaySevenGuardWires8_6
def cardinalityElevenReplaySevenGuardFix9 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires8.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix8
def cardinalityElevenReplaySevenGuardFix10 : List (ℕ×Bool) := (653,true) :: cardinalityElevenReplaySevenGuardFix8
def cardinalityElevenReplaySevenGuardFix11 : List (ℕ×Bool) := (896,true) :: cardinalityElevenReplaySevenGuardFix3
def cardinalityElevenReplaySevenGuardFix12 : List (ℕ×Bool) := (7,true) :: cardinalityElevenReplaySevenGuardFix2
def cardinalityElevenReplaySevenGuardWires12_0 : List (ℕ×MaskRewire 11) := [
  (25,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (26,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (28,[2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (41,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (42,[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (44,[2, 1, 0, 3, 5, 4, 6, 7, 8, 9, 10]),
  (49,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires12_1 : List (ℕ×MaskRewire 11) := [
  (50,[2, 0, 1, 5, 3, 4, 6, 7, 8, 9, 10]),
  (52,[2, 1, 0, 5, 3, 4, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires12 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires12_0 ++ cardinalityElevenReplaySevenGuardWires12_1
def cardinalityElevenReplaySevenGuardFix13 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires12.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix12
def cardinalityElevenReplaySevenGuardFix14 : List (ℕ×Bool) := (25,true) :: cardinalityElevenReplaySevenGuardFix12
def cardinalityElevenReplaySevenGuardFix15 : List (ℕ×Bool) := (385,true) :: cardinalityElevenReplaySevenGuardFix1
def cardinalityElevenReplaySevenGuardWires15_0 : List (ℕ×MaskRewire 11) := [
  (642,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (644,[0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (648,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (656,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (672,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (770,[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (772,[0, 5, 1, 2, 3, 4, 6, 8, 7, 9, 10])]
def cardinalityElevenReplaySevenGuardWires15_1 : List (ℕ×MaskRewire 11) := [
  (776,[0, 5, 2, 1, 3, 4, 6, 8, 7, 9, 10]),
  (784,[0, 5, 2, 3, 1, 4, 6, 8, 7, 9, 10]),
  (800,[0, 5, 2, 3, 4, 1, 6, 8, 7, 9, 10]),
  (1154,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1156,[0, 5, 1, 3, 4, 2, 6, 7, 8, 10, 9]),
  (1160,[0, 5, 2, 1, 4, 3, 6, 7, 8, 10, 9]),
  (1168,[0, 5, 2, 3, 1, 4, 6, 7, 8, 10, 9])]
def cardinalityElevenReplaySevenGuardWires15_2 : List (ℕ×MaskRewire 11) := [
  (1184,[0, 5, 2, 3, 4, 1, 6, 7, 8, 10, 9]),
  (1282,[0, 1, 2, 3, 5, 4, 6, 8, 7, 10, 9]),
  (1284,[0, 5, 1, 3, 2, 4, 6, 8, 7, 10, 9]),
  (1288,[0, 5, 2, 1, 3, 4, 6, 8, 7, 10, 9]),
  (1296,[0, 5, 2, 3, 1, 4, 6, 8, 7, 10, 9]),
  (1312,[0, 5, 2, 3, 4, 1, 6, 8, 7, 10, 9])]
def cardinalityElevenReplaySevenGuardWires15 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires15_0 ++ cardinalityElevenReplaySevenGuardWires15_1 ++ cardinalityElevenReplaySevenGuardWires15_2
def cardinalityElevenReplaySevenGuardFix16 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires15.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix15
def cardinalityElevenReplaySevenGuardWires16_0 : List (ℕ×MaskRewire 11) := [
  (7,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13,[0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10]),
  (19,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (21,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (25,[0, 4, 5, 2, 1, 3, 6, 7, 8, 9, 10]),
  (35,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires16_1 : List (ℕ×MaskRewire 11) := [
  (37,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10]),
  (41,[0, 3, 5, 1, 4, 2, 6, 7, 8, 9, 10]),
  (49,[0, 4, 5, 3, 1, 2, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires16 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires16_0 ++ cardinalityElevenReplaySevenGuardWires16_1
def cardinalityElevenReplaySevenGuardFix17 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires16.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix16
def cardinalityElevenReplaySevenGuardWires17_0 : List (ℕ×MaskRewire 11) := [
  (14,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (22,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (26,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (28,[0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10]),
  (38,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (42,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10]),
  (44,[0, 5, 2, 3, 4, 1, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires17_1 : List (ℕ×MaskRewire 11) := [
  (50,[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]),
  (52,[0, 4, 2, 5, 1, 3, 6, 7, 8, 9, 10]),
  (56,[0, 5, 4, 1, 2, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires17 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires17_0 ++ cardinalityElevenReplaySevenGuardWires17_1
def cardinalityElevenReplaySevenGuardFix18 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires17.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix17
def cardinalityElevenReplaySevenGuardFix19 : List (ℕ×Bool) := (14,true) :: cardinalityElevenReplaySevenGuardFix17
def cardinalityElevenReplaySevenGuardFix20 : List (ℕ×Bool) := (7,true) :: cardinalityElevenReplaySevenGuardFix16
def cardinalityElevenReplaySevenGuardFix21 : List (ℕ×Bool) := (642,true) :: cardinalityElevenReplaySevenGuardFix15
def cardinalityElevenReplaySevenGuardFix22 : List (ℕ×Bool) := (131,true) :: cardinalityElevenReplaySevenGuardFix0
def cardinalityElevenReplaySevenGuardWires22_0 : List (ℕ×MaskRewire 11) := [
  (261,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (262,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (265,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (266,[1, 0, 5, 2, 4, 3, 6, 7, 8, 9, 10]),
  (273,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (274,[1, 0, 5, 3, 2, 4, 6, 7, 8, 9, 10]),
  (289,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires22_1 : List (ℕ×MaskRewire 11) := [
  (290,[1, 0, 5, 3, 4, 2, 6, 7, 8, 9, 10]),
  (517,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (518,[1, 0, 2, 5, 3, 4, 6, 7, 10, 8, 9]),
  (521,[0, 1, 5, 2, 3, 4, 6, 7, 10, 8, 9]),
  (522,[1, 0, 5, 2, 3, 4, 6, 7, 10, 8, 9]),
  (529,[0, 1, 5, 3, 2, 4, 6, 7, 10, 8, 9]),
  (530,[1, 0, 5, 3, 2, 4, 6, 7, 9, 8, 10])]
def cardinalityElevenReplaySevenGuardWires22_2 : List (ℕ×MaskRewire 11) := [
  (545,[0, 1, 5, 3, 4, 2, 6, 7, 9, 8, 10]),
  (546,[1, 0, 5, 3, 4, 2, 6, 7, 9, 8, 10]),
  (1029,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1030,[1, 0, 2, 3, 5, 4, 6, 7, 10, 9, 8]),
  (1033,[0, 1, 5, 2, 3, 4, 6, 7, 10, 9, 8]),
  (1034,[1, 0, 5, 2, 3, 4, 6, 7, 10, 9, 8]),
  (1041,[0, 1, 5, 3, 2, 4, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySevenGuardWires22_3 : List (ℕ×MaskRewire 11) := [
  (1042,[1, 0, 5, 3, 2, 4, 6, 7, 10, 9, 8]),
  (1057,[0, 1, 5, 3, 4, 2, 6, 7, 10, 9, 8]),
  (1058,[1, 0, 5, 3, 4, 2, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySevenGuardWires22 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires22_0 ++ cardinalityElevenReplaySevenGuardWires22_1 ++ cardinalityElevenReplaySevenGuardWires22_2 ++ cardinalityElevenReplaySevenGuardWires22_3
def cardinalityElevenReplaySevenGuardFix23 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires22.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix22
def cardinalityElevenReplaySevenGuardWires23_0 : List (ℕ×MaskRewire 11) := [
  (268,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (276,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (280,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (292,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (296,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10]),
  (304,[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]),
  (524,[0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10])]
def cardinalityElevenReplaySevenGuardWires23_1 : List (ℕ×MaskRewire 11) := [
  (532,[0, 1, 3, 4, 2, 5, 6, 7, 10, 8, 9]),
  (536,[0, 1, 4, 3, 2, 5, 6, 7, 10, 8, 9]),
  (548,[0, 1, 2, 5, 4, 3, 6, 7, 9, 8, 10]),
  (552,[0, 1, 4, 3, 5, 2, 6, 7, 10, 8, 9]),
  (560,[0, 1, 4, 5, 2, 3, 6, 7, 9, 8, 10]),
  (1036,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1044,[0, 1, 3, 5, 2, 4, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySevenGuardWires23_2 : List (ℕ×MaskRewire 11) := [
  (1048,[0, 1, 4, 3, 2, 5, 6, 7, 10, 9, 8]),
  (1060,[0, 1, 2, 5, 4, 3, 6, 7, 10, 9, 8]),
  (1064,[0, 1, 4, 2, 5, 3, 6, 7, 10, 9, 8]),
  (1072,[0, 1, 4, 5, 2, 3, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySevenGuardWires23 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires23_0 ++ cardinalityElevenReplaySevenGuardWires23_1 ++ cardinalityElevenReplaySevenGuardWires23_2
def cardinalityElevenReplaySevenGuardFix24 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires23.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix23
def cardinalityElevenReplaySevenGuardWires24_0 : List (ℕ×MaskRewire 11) := [
  (13,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (21,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (22,[1, 0, 3, 5, 2, 4, 6, 7, 8, 9, 10]),
  (25,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (26,[1, 0, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (37,[0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires24_1 : List (ℕ×MaskRewire 11) := [
  (38,[1, 0, 2, 5, 4, 3, 6, 7, 8, 9, 10]),
  (41,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10]),
  (42,[1, 0, 4, 2, 5, 3, 6, 7, 8, 9, 10]),
  (49,[0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]),
  (50,[1, 0, 4, 5, 2, 3, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires24 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires24_0 ++ cardinalityElevenReplaySevenGuardWires24_1
def cardinalityElevenReplaySevenGuardFix25 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires24.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix24
def cardinalityElevenReplaySevenGuardWires25_0 : List (ℕ×MaskRewire 11) := [
  (772,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (776,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (784,[0, 1, 4, 3, 2, 5, 6, 7, 8, 9, 10]),
  (800,[0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10]),
  (1284,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1288,[0, 1, 5, 2, 4, 3, 6, 7, 8, 10, 9]),
  (1296,[0, 1, 5, 3, 2, 4, 6, 7, 8, 10, 9])]
def cardinalityElevenReplaySevenGuardWires25_1 : List (ℕ×MaskRewire 11) := [
  (1312,[0, 1, 5, 3, 4, 2, 6, 7, 8, 10, 9]),
  (1540,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1544,[0, 1, 5, 2, 3, 4, 6, 7, 10, 8, 9]),
  (1552,[0, 1, 5, 3, 2, 4, 6, 7, 10, 8, 9]),
  (1568,[0, 1, 5, 3, 4, 2, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySevenGuardWires25 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires25_0 ++ cardinalityElevenReplaySevenGuardWires25_1
def cardinalityElevenReplaySevenGuardFix26 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires25.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix25
def cardinalityElevenReplaySevenGuardWires26_0 : List (ℕ×MaskRewire 11) := [
  (769,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (770,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1281,[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1282,[1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1537,[0, 1, 2, 3, 4, 5, 6, 7, 10, 9, 8]),
  (1538,[1, 0, 2, 3, 4, 5, 6, 7, 10, 9, 8])]
def cardinalityElevenReplaySevenGuardWires26 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires26_0
def cardinalityElevenReplaySevenGuardFix27 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires26.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix26
def cardinalityElevenReplaySevenGuardFix28 : List (ℕ×Bool) := (769,true) :: cardinalityElevenReplaySevenGuardFix26
def cardinalityElevenReplaySevenGuardFix29 : List (ℕ×Bool) := (772,true) :: cardinalityElevenReplaySevenGuardFix25
def cardinalityElevenReplaySevenGuardFix30 : List (ℕ×Bool) := (13,true) :: cardinalityElevenReplaySevenGuardFix24
def cardinalityElevenReplaySevenGuardFix31 : List (ℕ×Bool) := (268,true) :: cardinalityElevenReplaySevenGuardFix23
def cardinalityElevenReplaySevenGuardWires31_0 : List (ℕ×MaskRewire 11) := [
  (21,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (22,[1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (25,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (26,[1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (37,[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (38,[1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (41,[0, 1, 3, 2, 5, 4, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires31_1 : List (ℕ×MaskRewire 11) := [
  (42,[1, 0, 3, 2, 5, 4, 6, 7, 8, 9, 10])]
def cardinalityElevenReplaySevenGuardWires31 : List (ℕ×MaskRewire 11) := cardinalityElevenReplaySevenGuardWires31_0 ++ cardinalityElevenReplaySevenGuardWires31_1
def cardinalityElevenReplaySevenGuardFix32 : List (ℕ×Bool) := (cardinalityElevenReplaySevenGuardWires31.map (fun p => (p.1,false))) ++ cardinalityElevenReplaySevenGuardFix31
def cardinalityElevenReplaySevenGuardFix33 : List (ℕ×Bool) := (21,true) :: cardinalityElevenReplaySevenGuardFix31
def cardinalityElevenReplaySevenGuardFix34 : List (ℕ×Bool) := (261,true) :: cardinalityElevenReplaySevenGuardFix22

end UnionClosedBoundary.FiniteMask
