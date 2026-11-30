import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree12Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (1,1), (1,1), (1,1)]

def sevenTree12Slots : ℕ := 32316514879175786352523496892932805130914599090797562075889310151961476325210891932870594870847469001902348705448182609892951618323659474906092404410151510812622613234649043208820142056661919737813013621296551094874235774383687275438049284467507862598874343497965274068012208123305556255594584118935559582536185539022589595190255578439864685424039484724333302408665501074019811766490735678409454574471282119935137832731587960297759324653924020729345169987555001404559190913982260815941974982950851775126385273836067666716988796827442222578999324638146982504919018771760130393522797019794672189713356249530495203278977
theorem sevenTree12Slots_ok : binaryLPSlots 11 sevenTree12Shape sevenTree12Slots := by decide +kernel

def sevenTree12Fix0 : List (ℕ × Bool) := []

def sevenTree12Wires0_0 : List (ℕ × MaskRewire 11) := [
  (81, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (82, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (84, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (273, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (274, [1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (276, [1, 2, 0, 3, 4, 7, 8, 5, 6, 9, 10]),
  (321, [0, 1, 2, 7, 8, 3, 4, 5, 6, 9, 10])]

def sevenTree12Wires0_1 : List (ℕ × MaskRewire 11) := [
  (322, [1, 0, 2, 7, 8, 3, 4, 5, 6, 9, 10]),
  (324, [1, 2, 0, 7, 8, 3, 4, 5, 6, 9, 10]),
  (1041, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1042, [1, 0, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1044, [1, 2, 0, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1089, [0, 1, 2, 7, 8, 3, 4, 9, 10, 5, 6]),
  (1090, [1, 0, 2, 7, 8, 3, 4, 9, 10, 5, 6])]

def sevenTree12Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1092, [1, 2, 0, 7, 8, 3, 4, 9, 10, 5, 6]),
  (1281, [0, 1, 2, 7, 8, 9, 10, 3, 4, 5, 6]),
  (1282, [1, 0, 2, 7, 8, 9, 10, 3, 4, 5, 6]),
  (1284, [1, 2, 0, 7, 8, 9, 10, 3, 4, 5, 6])]

def sevenTree12Wires0 : List (ℕ × MaskRewire 11) := sevenTree12Wires0_0 ++ sevenTree12Wires0_1 ++ sevenTree12Wires0_2

def sevenTree12Fix1 : List (ℕ × Bool) := (sevenTree12Wires0.map (fun q => (q.1,false))) ++ sevenTree12Fix0

def sevenTree12Wires1_0 : List (ℕ × MaskRewire 11) := [
  (19, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (21, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (22, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10]),
  (69, [0, 2, 1, 5, 6, 3, 4, 7, 8, 9, 10]),
  (70, [2, 0, 1, 5, 6, 3, 4, 7, 8, 9, 10]),
  (259, [0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10])]

def sevenTree12Wires1_1 : List (ℕ × MaskRewire 11) := [
  (261, [0, 2, 1, 5, 6, 7, 8, 3, 4, 9, 10]),
  (262, [2, 0, 1, 5, 6, 7, 8, 3, 4, 9, 10]),
  (1027, [0, 1, 2, 5, 6, 7, 8, 9, 10, 3, 4]),
  (1029, [0, 2, 1, 5, 6, 7, 8, 9, 10, 3, 4]),
  (1030, [2, 0, 1, 5, 6, 7, 8, 9, 10, 3, 4])]

def sevenTree12Wires1 : List (ℕ × MaskRewire 11) := sevenTree12Wires1_0 ++ sevenTree12Wires1_1

def sevenTree12Fix2 : List (ℕ × Bool) := (sevenTree12Wires1.map (fun q => (q.1,false))) ++ sevenTree12Fix1

def sevenTree12Fix3 : List (ℕ × Bool) := (19,true) :: sevenTree12Fix1

def sevenTree12Fix4 : List (ℕ × Bool) := (81,true) :: sevenTree12Fix0

end UnionClosedBoundary.FiniteMask
