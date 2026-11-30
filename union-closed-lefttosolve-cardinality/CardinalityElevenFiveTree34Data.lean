import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree34Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,2), (1,2), (2,0)]

def fiveTree34Slots : ℕ := 32316514871680789175525045139884799439465280668443092999949242366389634487330855883846586030030398401960792486018714473454285413723248079938391396845022528058005743807716484937394567939002866854928705171087218769733975159511825343993577584979664565531241048551588434649128913833392938390417157377086682042911350059026309907998765557537818084368470745072140463922424045702944942402267371817800990970267155146784305555987416215227754393770332687378269474287697141626023256455835544111377734626912892692317610233207581973130577093668391782697056686849045583099312338183981868731303072261053763363210469262675843459055745
theorem fiveTree34Slots_ok : binaryLPSlots 11 fiveTree34Shape fiveTree34Slots := by decide +kernel

def fiveTree34Fix0 : List (ℕ × Bool) := []

def fiveTree34Wires0_0 : List (ℕ × MaskRewire 11) := [
  (19, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (21, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (22, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (35, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10]),
  (38, [2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 10]),
  (131, [0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10])]

def fiveTree34Wires0_1 : List (ℕ × MaskRewire 11) := [
  (133, [0, 2, 1, 6, 7, 8, 3, 4, 5, 9, 10]),
  (134, [2, 0, 1, 6, 7, 8, 3, 4, 5, 9, 10]),
  (259, [0, 1, 2, 6, 7, 8, 3, 5, 4, 9, 10]),
  (261, [0, 2, 1, 6, 7, 8, 3, 5, 4, 9, 10]),
  (262, [2, 0, 1, 6, 7, 8, 3, 5, 4, 9, 10])]

def fiveTree34Wires0 : List (ℕ × MaskRewire 11) := fiveTree34Wires0_0 ++ fiveTree34Wires0_1

def fiveTree34Fix1 : List (ℕ × Bool) := (fiveTree34Wires0.map (fun q => (q.1,false))) ++ fiveTree34Fix0

def fiveTree34Wires1_0 : List (ℕ × MaskRewire 11) := [
  (145, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (146, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (148, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (162, [1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (164, [1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10]),
  (273, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10])]

def fiveTree34Wires1_1 : List (ℕ × MaskRewire 11) := [
  (274, [1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (276, [1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 10]),
  (289, [0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10]),
  (290, [1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10]),
  (292, [1, 2, 0, 3, 5, 4, 6, 8, 7, 9, 10])]

def fiveTree34Wires1 : List (ℕ × MaskRewire 11) := fiveTree34Wires1_0 ++ fiveTree34Wires1_1

def fiveTree34Fix2 : List (ℕ × Bool) := (fiveTree34Wires1.map (fun q => (q.1,false))) ++ fiveTree34Fix1

def fiveTree34Wires2_0 : List (ℕ × MaskRewire 11) := [
  (49, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (50, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (52, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (385, [0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10]),
  (386, [1, 0, 2, 6, 7, 8, 3, 4, 5, 9, 10]),
  (388, [1, 2, 0, 6, 7, 8, 3, 4, 5, 9, 10])]

def fiveTree34Wires2 : List (ℕ × MaskRewire 11) := fiveTree34Wires2_0

def fiveTree34Fix3 : List (ℕ × Bool) := (fiveTree34Wires2.map (fun q => (q.1,false))) ++ fiveTree34Fix2

def fiveTree34Fix4 : List (ℕ × Bool) := (49,true) :: fiveTree34Fix2

def fiveTree34Fix5 : List (ℕ × Bool) := (145,true) :: fiveTree34Fix1

def fiveTree34Fix6 : List (ℕ × Bool) := (19,true) :: fiveTree34Fix0

end UnionClosedBoundary.FiniteMask
