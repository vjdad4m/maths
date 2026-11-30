import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree40Shape : OmissionShape := [(1,0), (1,0), (1,1), (1,1), (1,4)]

def fiveTree40Slots : ℕ := 32198655847027614518548906199609893261190045874176309313900910107764830792895945304279641146079184863620497023471346479842379260384196948794024354967602904241427750966741495900877317550797805208920065196634839720226246845140005363605786912275473869583971166854404787616844889656799788859857556021910768191428871201218697104800767510604731739880610176473652059101706973882878339138991406364824406546261760050340974217815392549533552947098625716070950080853851394236663398880949989653632520809115831278199645714171757397987104617267880134856538885721736710368596813769932990699722790314909781222364266231815228572624897
theorem fiveTree40Slots_ok : binaryLPSlots 11 fiveTree40Shape fiveTree40Slots := by decide +kernel

def fiveTree40Fix0 : List (ℕ × Bool) := []

def fiveTree40Wires0_0 : List (ℕ × MaskRewire 11) := [
  (137, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (138, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]),
  (162, [1, 0, 4, 5, 2, 3, 6, 7, 8, 9, 10]),
  (265, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (266, [1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (289, [0, 1, 4, 5, 2, 3, 6, 8, 7, 9, 10])]

def fiveTree40Wires0_1 : List (ℕ × MaskRewire 11) := [
  (290, [1, 0, 4, 5, 2, 3, 6, 8, 7, 9, 10]),
  (521, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (522, [1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (545, [0, 1, 4, 5, 2, 3, 6, 8, 9, 7, 10]),
  (546, [1, 0, 4, 5, 2, 3, 6, 8, 9, 7, 10]),
  (1033, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1034, [1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveTree40Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1057, [0, 1, 4, 5, 2, 3, 6, 8, 9, 10, 7]),
  (1058, [1, 0, 4, 5, 2, 3, 6, 8, 9, 10, 7])]

def fiveTree40Wires0 : List (ℕ × MaskRewire 11) := fiveTree40Wires0_0 ++ fiveTree40Wires0_1 ++ fiveTree40Wires0_2

def fiveTree40Fix1 : List (ℕ × Bool) := (fiveTree40Wires0.map (fun q => (q.1,false))) ++ fiveTree40Fix0

def fiveTree40Wires1_0 : List (ℕ × MaskRewire 11) := [
  (385, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (386, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (641, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (642, [1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (769, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (770, [1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (1153, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveTree40Wires1_1 : List (ℕ × MaskRewire 11) := [
  (1154, [1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1281, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1282, [1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1537, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1538, [1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8])]

def fiveTree40Wires1 : List (ℕ × MaskRewire 11) := fiveTree40Wires1_0 ++ fiveTree40Wires1_1

def fiveTree40Fix2 : List (ℕ × Bool) := (fiveTree40Wires1.map (fun q => (q.1,false))) ++ fiveTree40Fix1

def fiveTree40Wires2_0 : List (ℕ × MaskRewire 11) := [
  (392, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (416, [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]),
  (648, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (672, [0, 1, 4, 5, 2, 3, 6, 7, 9, 8, 10]),
  (776, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (800, [0, 1, 4, 5, 2, 3, 6, 9, 7, 8, 10]),
  (1160, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveTree40Wires2_1 : List (ℕ × MaskRewire 11) := [
  (1184, [0, 1, 4, 5, 2, 3, 6, 7, 9, 10, 8]),
  (1288, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1312, [0, 1, 4, 5, 2, 3, 6, 9, 7, 10, 8]),
  (1544, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1568, [0, 1, 4, 5, 2, 3, 6, 9, 10, 7, 8])]

def fiveTree40Wires2 : List (ℕ × MaskRewire 11) := fiveTree40Wires2_0 ++ fiveTree40Wires2_1

def fiveTree40Fix3 : List (ℕ × Bool) := (fiveTree40Wires2.map (fun q => (q.1,false))) ++ fiveTree40Fix2

def fiveTree40Wires3_0 : List (ℕ × MaskRewire 11) := [
  (140, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (176, [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]),
  (268, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (304, [0, 1, 4, 5, 2, 3, 6, 8, 7, 9, 10]),
  (524, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (560, [0, 1, 4, 5, 2, 3, 6, 8, 9, 7, 10]),
  (1036, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveTree40Wires3_1 : List (ℕ × MaskRewire 11) := [
  (1072, [0, 1, 4, 5, 2, 3, 6, 8, 9, 10, 7])]

def fiveTree40Wires3 : List (ℕ × MaskRewire 11) := fiveTree40Wires3_0 ++ fiveTree40Wires3_1

def fiveTree40Fix4 : List (ℕ × Bool) := (fiveTree40Wires3.map (fun q => (q.1,false))) ++ fiveTree40Fix3

def fiveTree40Wires4_0 : List (ℕ × MaskRewire 11) := [
  (13, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (49, [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]),
  (50, [1, 0, 4, 5, 2, 3, 6, 7, 8, 9, 10])]

def fiveTree40Wires4 : List (ℕ × MaskRewire 11) := fiveTree40Wires4_0

def fiveTree40Fix5 : List (ℕ × Bool) := (fiveTree40Wires4.map (fun q => (q.1,false))) ++ fiveTree40Fix4

def fiveTree40Wires5_0 : List (ℕ × MaskRewire 11) := [
  (131, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveTree40Wires5 : List (ℕ × MaskRewire 11) := fiveTree40Wires5_0

def fiveTree40Fix6 : List (ℕ × Bool) := (fiveTree40Wires5.map (fun q => (q.1,false))) ++ fiveTree40Fix5

def fiveTree40Wires6_0 : List (ℕ × MaskRewire 11) := [
  (168, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (296, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (552, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1064, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveTree40Wires6 : List (ℕ × MaskRewire 11) := fiveTree40Wires6_0

def fiveTree40Fix7 : List (ℕ × Bool) := (fiveTree40Wires6.map (fun q => (q.1,false))) ++ fiveTree40Fix6

def fiveTree40Wires7_0 : List (ℕ × MaskRewire 11) := [
  (896, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1408, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1664, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1792, [0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9])]

def fiveTree40Wires7 : List (ℕ × MaskRewire 11) := fiveTree40Wires7_0

def fiveTree40Fix8 : List (ℕ × Bool) := (fiveTree40Wires7.map (fun q => (q.1,false))) ++ fiveTree40Fix7

def fiveTree40Wires8_0 : List (ℕ × MaskRewire 11) := [
  (11, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (35, [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10])]

def fiveTree40Wires8 : List (ℕ × MaskRewire 11) := fiveTree40Wires8_0

def fiveTree40Fix9 : List (ℕ × Bool) := (fiveTree40Wires8.map (fun q => (q.1,false))) ++ fiveTree40Fix8

def fiveTree40Wires9_0 : List (ℕ × MaskRewire 11) := [
  (41, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (42, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveTree40Wires9 : List (ℕ × MaskRewire 11) := fiveTree40Wires9_0

def fiveTree40Fix10 : List (ℕ × Bool) := (fiveTree40Wires9.map (fun q => (q.1,false))) ++ fiveTree40Fix9

def fiveTree40Wires10_0 : List (ℕ × MaskRewire 11) := [
  (44, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (56, [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10])]

def fiveTree40Wires10 : List (ℕ × MaskRewire 11) := fiveTree40Wires10_0

def fiveTree40Fix11 : List (ℕ × Bool) := (fiveTree40Wires10.map (fun q => (q.1,false))) ++ fiveTree40Fix10

def fiveTree40Fix12 : List (ℕ × Bool) := (44,true) :: fiveTree40Fix10

def fiveTree40Fix13 : List (ℕ × Bool) := (41,true) :: fiveTree40Fix9

def fiveTree40Fix14 : List (ℕ × Bool) := (11,true) :: fiveTree40Fix8

def fiveTree40Fix15 : List (ℕ × Bool) := (896,true) :: fiveTree40Fix7

def fiveTree40Fix16 : List (ℕ × Bool) := (168,true) :: fiveTree40Fix6

def fiveTree40Fix17 : List (ℕ × Bool) := (131,true) :: fiveTree40Fix5

def fiveTree40Fix18 : List (ℕ × Bool) := (13,true) :: fiveTree40Fix4

def fiveTree40Fix19 : List (ℕ × Bool) := (140,true) :: fiveTree40Fix3

def fiveTree40Fix20 : List (ℕ × Bool) := (392,true) :: fiveTree40Fix2

def fiveTree40Fix21 : List (ℕ × Bool) := (385,true) :: fiveTree40Fix1

def fiveTree40Fix22 : List (ℕ × Bool) := (137,true) :: fiveTree40Fix0

end UnionClosedBoundary.FiniteMask
