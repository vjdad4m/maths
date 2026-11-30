import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree20Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (1,1), (1,3)]

def sixTree20Slots : ℕ := 32316514879175786352523496892932805130914599090797562075889310151961476325210891932870594870847469001902348705448182609892951618323659474906092404410151508402346821096706090604282850379689484165133930004601533731436103842459664316288409519506159660932829608121205843723867494331896476292901703718252222896581854096492043043642921771399004596070331263305029030095545272996635183791974786345218750282060365382866734040877735300346951009818342502678569302299550206118231314920667876110310905933362910296326930238897482459543427313384648437201337332343555814786578231054465441087302283620279389465575443603952174702788737
theorem sixTree20Slots_ok : binaryLPSlots 11 sixTree20Shape sixTree20Slots := by decide +kernel

def sixTree20Fix0 : List (ℕ × Bool) := []

def sixTree20Wires0_0 : List (ℕ × MaskRewire 11) := [
  (273, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (274, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (276, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (321, [0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10]),
  (322, [1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10]),
  (324, [1, 2, 0, 5, 6, 3, 4, 7, 8, 9, 10]),
  (529, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10])]

def sixTree20Wires0_1 : List (ℕ × MaskRewire 11) := [
  (530, [1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (532, [1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10]),
  (577, [0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 10]),
  (578, [1, 0, 2, 5, 6, 3, 4, 7, 9, 8, 10]),
  (580, [1, 2, 0, 5, 6, 3, 4, 7, 9, 8, 10]),
  (1041, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1042, [1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def sixTree20Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1044, [1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1089, [0, 1, 2, 5, 6, 3, 4, 7, 9, 10, 8]),
  (1090, [1, 0, 2, 5, 6, 3, 4, 7, 9, 10, 8]),
  (1092, [1, 2, 0, 5, 6, 3, 4, 7, 9, 10, 8])]

def sixTree20Wires0 : List (ℕ × MaskRewire 11) := sixTree20Wires0_0 ++ sixTree20Wires0_1 ++ sixTree20Wires0_2

def sixTree20Fix1 : List (ℕ × Bool) := (sixTree20Wires0.map (fun q => (q.1,false))) ++ sixTree20Fix0

def sixTree20Wires1_0 : List (ℕ × MaskRewire 11) := [
  (259, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (261, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (262, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (517, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (518, [2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def sixTree20Wires1_1 : List (ℕ × MaskRewire 11) := [
  (1029, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1030, [2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8])]

def sixTree20Wires1 : List (ℕ × MaskRewire 11) := sixTree20Wires1_0 ++ sixTree20Wires1_1

def sixTree20Fix2 : List (ℕ × Bool) := (sixTree20Wires1.map (fun q => (q.1,false))) ++ sixTree20Fix1

def sixTree20Wires2_0 : List (ℕ × MaskRewire 11) := [
  (769, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (770, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (772, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1281, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1282, [1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1284, [1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1537, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9])]

def sixTree20Wires2_1 : List (ℕ × MaskRewire 11) := [
  (1538, [1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1540, [1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9])]

def sixTree20Wires2 : List (ℕ × MaskRewire 11) := sixTree20Wires2_0 ++ sixTree20Wires2_1

def sixTree20Fix3 : List (ℕ × Bool) := (sixTree20Wires2.map (fun q => (q.1,false))) ++ sixTree20Fix2

def sixTree20Wires3_0 : List (ℕ × MaskRewire 11) := [
  (19, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (21, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (22, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10]),
  (69, [0, 2, 1, 5, 6, 3, 4, 7, 8, 9, 10]),
  (70, [2, 0, 1, 5, 6, 3, 4, 7, 8, 9, 10])]

def sixTree20Wires3 : List (ℕ × MaskRewire 11) := sixTree20Wires3_0

def sixTree20Fix4 : List (ℕ × Bool) := (sixTree20Wires3.map (fun q => (q.1,false))) ++ sixTree20Fix3

def sixTree20Wires4_0 : List (ℕ × MaskRewire 11) := [
  (25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (26, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (28, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (97, [0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10]),
  (98, [1, 0, 2, 5, 6, 3, 4, 7, 8, 9, 10]),
  (100, [1, 2, 0, 5, 6, 3, 4, 7, 8, 9, 10])]

def sixTree20Wires4 : List (ℕ × MaskRewire 11) := sixTree20Wires4_0

def sixTree20Fix5 : List (ℕ × Bool) := (sixTree20Wires4.map (fun q => (q.1,false))) ++ sixTree20Fix4

def sixTree20Wires5_0 : List (ℕ × MaskRewire 11) := [
  (280, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (352, [0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10]),
  (536, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (608, [0, 1, 2, 5, 6, 3, 4, 7, 9, 8, 10]),
  (1048, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1120, [0, 1, 2, 5, 6, 3, 4, 7, 9, 10, 8])]

def sixTree20Wires5 : List (ℕ × MaskRewire 11) := sixTree20Wires5_0

def sixTree20Fix6 : List (ℕ × Bool) := (sixTree20Wires5.map (fun q => (q.1,false))) ++ sixTree20Fix5

def sixTree20Wires6_0 : List (ℕ × MaskRewire 11) := [
  (784, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (832, [0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10]),
  (1296, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1344, [0, 1, 2, 5, 6, 3, 4, 7, 8, 10, 9]),
  (1552, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1600, [0, 1, 2, 5, 6, 3, 4, 7, 10, 8, 9])]

def sixTree20Wires6 : List (ℕ × MaskRewire 11) := sixTree20Wires6_0

def sixTree20Fix7 : List (ℕ × Bool) := (sixTree20Wires6.map (fun q => (q.1,false))) ++ sixTree20Fix6

def sixTree20Fix8 : List (ℕ × Bool) := (784,true) :: sixTree20Fix6

def sixTree20Fix9 : List (ℕ × Bool) := (280,true) :: sixTree20Fix5

def sixTree20Fix10 : List (ℕ × Bool) := (25,true) :: sixTree20Fix4

def sixTree20Fix11 : List (ℕ × Bool) := (19,true) :: sixTree20Fix3

def sixTree20Fix12 : List (ℕ × Bool) := (769,true) :: sixTree20Fix2

def sixTree20Fix13 : List (ℕ × Bool) := (259,true) :: sixTree20Fix1

def sixTree20Fix14 : List (ℕ × Bool) := (273,true) :: sixTree20Fix0

end UnionClosedBoundary.FiniteMask
