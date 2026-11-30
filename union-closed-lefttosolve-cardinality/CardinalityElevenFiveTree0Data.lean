import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree0Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (2,0), (2,0), (2,0)]

def fiveTree0Slots : ℕ := 32317006063786617976165522239065554255726232243854446138403806333866456314585269591569750356766496351578358529484162837406830740697013793870063938655134322689208758871279927248421330785688011367435291405799302846542409247354647314453780122631176591593103486963956144014453773924180496964609386256590654661772769011328253303742734380115500555426461987721754358270524734619382910233951777209907346229963443643673737528833480930146099380817770862230216099688577713312423365123974781702954604715645598994474660453676081285899515482934539720082701874973358988542887190992666354798826277106878078594408686105566799494441089
theorem fiveTree0Slots_ok : binaryLPSlots 11 fiveTree0Shape fiveTree0Slots := by decide +kernel

def fiveTree0Fix0 : List (ℕ × Bool) := []

def fiveTree0Wires0_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (98, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (100, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (104, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (112, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]),
  (385, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (386, [1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10])]

def fiveTree0Wires0_1 : List (ℕ × MaskRewire 11) := [
  (388, [1, 2, 0, 3, 4, 7, 8, 5, 6, 9, 10]),
  (392, [1, 2, 3, 0, 4, 7, 8, 5, 6, 9, 10]),
  (400, [1, 2, 3, 4, 0, 7, 8, 5, 6, 9, 10]),
  (1537, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1538, [1, 0, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1540, [1, 2, 0, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1544, [1, 2, 3, 0, 4, 7, 8, 9, 10, 5, 6])]

def fiveTree0Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1552, [1, 2, 3, 4, 0, 7, 8, 9, 10, 5, 6])]

def fiveTree0Wires0 : List (ℕ × MaskRewire 11) := fiveTree0Wires0_0 ++ fiveTree0Wires0_1 ++ fiveTree0Wires0_2

def fiveTree0Fix1 : List (ℕ × Bool) := (fiveTree0Wires0.map (fun q => (q.1,false))) ++ fiveTree0Fix0

def fiveTree0Wires1_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (21, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (22, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def fiveTree0Wires1_1 : List (ℕ × MaskRewire 11) := [
  (25, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (28, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10])]

def fiveTree0Wires1 : List (ℕ × MaskRewire 11) := fiveTree0Wires1_0 ++ fiveTree0Wires1_1

def fiveTree0Fix2 : List (ℕ × Bool) := (fiveTree0Wires1.map (fun q => (q.1,false))) ++ fiveTree0Fix1

def fiveTree0Wires2_0 : List (ℕ × MaskRewire 11) := [
  (99, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (101, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (102, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (105, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (106, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (108, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (113, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def fiveTree0Wires2_1 : List (ℕ × MaskRewire 11) := [
  (114, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (116, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (120, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (387, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (389, [0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (390, [2, 0, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (393, [0, 2, 3, 1, 4, 7, 8, 5, 6, 9, 10])]

def fiveTree0Wires2_2 : List (ℕ × MaskRewire 11) := [
  (394, [2, 0, 3, 1, 4, 7, 8, 5, 6, 9, 10]),
  (396, [2, 3, 0, 1, 4, 7, 8, 5, 6, 9, 10]),
  (401, [0, 2, 3, 4, 1, 7, 8, 5, 6, 9, 10]),
  (402, [2, 0, 3, 4, 1, 7, 8, 5, 6, 9, 10]),
  (404, [2, 3, 0, 4, 1, 7, 8, 5, 6, 9, 10]),
  (408, [2, 3, 4, 0, 1, 7, 8, 5, 6, 9, 10]),
  (1539, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveTree0Wires2_3 : List (ℕ × MaskRewire 11) := [
  (1541, [0, 2, 1, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1542, [2, 0, 1, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1545, [0, 2, 3, 1, 4, 7, 8, 9, 10, 5, 6]),
  (1546, [2, 0, 3, 1, 4, 7, 8, 9, 10, 5, 6]),
  (1548, [2, 3, 0, 1, 4, 7, 8, 9, 10, 5, 6]),
  (1553, [0, 2, 3, 4, 1, 7, 8, 9, 10, 5, 6]),
  (1554, [2, 0, 3, 4, 1, 7, 8, 9, 10, 5, 6])]

def fiveTree0Wires2_4 : List (ℕ × MaskRewire 11) := [
  (1556, [2, 3, 0, 4, 1, 7, 8, 9, 10, 5, 6]),
  (1560, [2, 3, 4, 0, 1, 7, 8, 9, 10, 5, 6])]

def fiveTree0Wires2 : List (ℕ × MaskRewire 11) := fiveTree0Wires2_0 ++ fiveTree0Wires2_1 ++ fiveTree0Wires2_2 ++ fiveTree0Wires2_3 ++ fiveTree0Wires2_4

def fiveTree0Fix3 : List (ℕ × Bool) := (fiveTree0Wires2.map (fun q => (q.1,false))) ++ fiveTree0Fix2

def fiveTree0Fix4 : List (ℕ × Bool) := (99,true) :: fiveTree0Fix2

def fiveTree0Fix5 : List (ℕ × Bool) := (7,true) :: fiveTree0Fix1

def fiveTree0Fix6 : List (ℕ × Bool) := (97,true) :: fiveTree0Fix0

end UnionClosedBoundary.FiniteMask
