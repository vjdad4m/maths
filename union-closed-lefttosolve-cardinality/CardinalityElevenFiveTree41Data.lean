import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree41Shape : OmissionShape := [(1,0), (1,0), (1,1), (1,2), (1,3)]

def fiveTree41Slots : ℕ := 32198655847027614516803440202284346939830610727893999168700920272057350096395865769915545910329341023908879795479738912753169428202488490916671154663219970839256166161453059207375982659585260385520315298335071681682287733535590461827441817181077260485882939737670705776920185743445554345197467725717350298973161929061950595810417816509970426495746129490801120683719698668583915713623258512220634762523628013253107368114205758293092197841189400957248890563768101069429365421349423911053669741048215559706455702338806647730824831551511168778550143831604624509651994731946620117491751498472145690539765925542275391219713
theorem fiveTree41Slots_ok : binaryLPSlots 11 fiveTree41Shape fiveTree41Slots := by decide +kernel

def fiveTree41Fix0 : List (ℕ × Bool) := []

def fiveTree41Wires0_0 : List (ℕ × MaskRewire 11) := [
  (289, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (290, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (321, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (322, [1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (545, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (546, [1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (577, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10])]

def fiveTree41Wires0_1 : List (ℕ × MaskRewire 11) := [
  (578, [1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1058, [1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1089, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1090, [1, 0, 2, 3, 4, 6, 5, 7, 9, 10, 8])]

def fiveTree41Wires0 : List (ℕ × MaskRewire 11) := fiveTree41Wires0_0 ++ fiveTree41Wires0_1

def fiveTree41Fix1 : List (ℕ × Bool) := (fiveTree41Wires0.map (fun q => (q.1,false))) ++ fiveTree41Fix0

def fiveTree41Wires1_0 : List (ℕ × MaskRewire 11) := [
  (265, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (266, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (521, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (522, [1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1033, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1034, [1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveTree41Wires1 : List (ℕ × MaskRewire 11) := fiveTree41Wires1_0

def fiveTree41Fix2 : List (ℕ × Bool) := (fiveTree41Wires1.map (fun q => (q.1,false))) ++ fiveTree41Fix1

def fiveTree41Wires2_0 : List (ℕ × MaskRewire 11) := [
  (296, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (328, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (552, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (584, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (1064, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1096, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8])]

def fiveTree41Wires2 : List (ℕ × MaskRewire 11) := fiveTree41Wires2_0

def fiveTree41Fix3 : List (ℕ × Bool) := (fiveTree41Wires2.map (fun q => (q.1,false))) ++ fiveTree41Fix2

def fiveTree41Wires3_0 : List (ℕ × MaskRewire 11) := [
  (769, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (770, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1281, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1282, [1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1537, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1538, [1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9])]

def fiveTree41Wires3 : List (ℕ × MaskRewire 11) := fiveTree41Wires3_0

def fiveTree41Fix4 : List (ℕ × Bool) := (fiveTree41Wires3.map (fun q => (q.1,false))) ++ fiveTree41Fix3

def fiveTree41Wires4_0 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1600, [0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9])]

def fiveTree41Wires4 : List (ℕ × MaskRewire 11) := fiveTree41Wires4_0

def fiveTree41Fix5 : List (ℕ × Bool) := (fiveTree41Wires4.map (fun q => (q.1,false))) ++ fiveTree41Fix4

def fiveTree41Wires5_0 : List (ℕ × MaskRewire 11) := [
  (41, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (42, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (74, [1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10])]

def fiveTree41Wires5 : List (ℕ × MaskRewire 11) := fiveTree41Wires5_0

def fiveTree41Fix6 : List (ℕ × Bool) := (fiveTree41Wires5.map (fun q => (q.1,false))) ++ fiveTree41Fix5

def fiveTree41Wires6_0 : List (ℕ × MaskRewire 11) := [
  (259, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveTree41Wires6 : List (ℕ × MaskRewire 11) := fiveTree41Wires6_0

def fiveTree41Fix7 : List (ℕ × Bool) := (fiveTree41Wires6.map (fun q => (q.1,false))) ++ fiveTree41Fix6

def fiveTree41Wires7_0 : List (ℕ × MaskRewire 11) := [
  (776, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1288, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1544, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9])]

def fiveTree41Wires7 : List (ℕ × MaskRewire 11) := fiveTree41Wires7_0

def fiveTree41Fix8 : List (ℕ × Bool) := (fiveTree41Wires7.map (fun q => (q.1,false))) ++ fiveTree41Fix7

def fiveTree41Wires8_0 : List (ℕ × MaskRewire 11) := [
  (268, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (524, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1036, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveTree41Wires8 : List (ℕ × MaskRewire 11) := fiveTree41Wires8_0

def fiveTree41Fix9 : List (ℕ × Bool) := (fiveTree41Wires8.map (fun q => (q.1,false))) ++ fiveTree41Fix8

def fiveTree41Fix10 : List (ℕ × Bool) := (268,true) :: fiveTree41Fix8

def fiveTree41Fix11 : List (ℕ × Bool) := (776,true) :: fiveTree41Fix7

def fiveTree41Fix12 : List (ℕ × Bool) := (259,true) :: fiveTree41Fix6

def fiveTree41Fix13 : List (ℕ × Bool) := (41,true) :: fiveTree41Fix5

def fiveTree41Fix14 : List (ℕ × Bool) := (800,true) :: fiveTree41Fix4

def fiveTree41Fix15 : List (ℕ × Bool) := (769,true) :: fiveTree41Fix3

def fiveTree41Fix16 : List (ℕ × Bool) := (296,true) :: fiveTree41Fix2

def fiveTree41Fix17 : List (ℕ × Bool) := (265,true) :: fiveTree41Fix1

def fiveTree41Fix18 : List (ℕ × Bool) := (289,true) :: fiveTree41Fix0

end UnionClosedBoundary.FiniteMask
