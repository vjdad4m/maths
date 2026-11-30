import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree42Shape : OmissionShape := [(1,0), (1,0), (1,2), (1,2), (1,2)]

def fiveTree42Slots : ℕ := 32198193556044125942006567768164112572418074352731828592187072171306365462010327479964149188991428744387826296014271205165798259108332349215112103700350335140489610164410637987543676155003922714206097978702731739885665398459263462465718735680860761660072878688061625261801699378754492466369832546558455806844362466363541230705020180573956122766969904959490810469440150824212341881317898929042163683659458219388346347423950844182725606003143866531410077912155061182899006663258815974613558362885841326166831105967787766098329940645315048630480918884306466521528768367096752584678886345769028160398159515710646074738689
theorem fiveTree42Slots_ok : binaryLPSlots 11 fiveTree42Shape fiveTree42Slots := by decide +kernel

def fiveTree42Fix0 : List (ℕ × Bool) := []

def fiveTree42Wires0_0 : List (ℕ × MaskRewire 11) := [
  (73, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (74, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (81, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (82, [1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (137, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (138, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (145, [0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10])]

def fiveTree42Wires0_1 : List (ℕ × MaskRewire 11) := [
  (146, [1, 0, 2, 4, 3, 5, 7, 6, 8, 9, 10]),
  (521, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7]),
  (522, [1, 0, 2, 3, 4, 8, 9, 10, 5, 6, 7]),
  (529, [0, 1, 2, 4, 3, 8, 9, 10, 5, 6, 7]),
  (530, [1, 0, 2, 4, 3, 8, 9, 10, 5, 6, 7]),
  (577, [0, 1, 8, 9, 10, 2, 3, 4, 5, 6, 7]),
  (578, [1, 0, 8, 9, 10, 2, 3, 4, 5, 6, 7])]

def fiveTree42Wires0_2 : List (ℕ × MaskRewire 11) := [
  (641, [0, 1, 8, 9, 10, 2, 4, 3, 5, 6, 7]),
  (642, [1, 0, 8, 9, 10, 2, 4, 3, 5, 6, 7]),
  (1033, [0, 1, 2, 3, 4, 8, 9, 10, 5, 7, 6]),
  (1034, [1, 0, 2, 3, 4, 8, 9, 10, 5, 7, 6]),
  (1041, [0, 1, 2, 4, 3, 8, 9, 10, 5, 7, 6]),
  (1042, [1, 0, 2, 4, 3, 8, 9, 10, 5, 7, 6]),
  (1089, [0, 1, 8, 9, 10, 2, 3, 4, 5, 7, 6])]

def fiveTree42Wires0_3 : List (ℕ × MaskRewire 11) := [
  (1090, [1, 0, 8, 9, 10, 2, 3, 4, 5, 7, 6]),
  (1153, [0, 1, 8, 9, 10, 2, 4, 3, 5, 7, 6]),
  (1154, [1, 0, 8, 9, 10, 2, 4, 3, 5, 7, 6])]

def fiveTree42Wires0 : List (ℕ × MaskRewire 11) := fiveTree42Wires0_0 ++ fiveTree42Wires0_1 ++ fiveTree42Wires0_2 ++ fiveTree42Wires0_3

def fiveTree42Fix1 : List (ℕ × Bool) := (fiveTree42Wires0.map (fun q => (q.1,false))) ++ fiveTree42Fix0

def fiveTree42Wires1_0 : List (ℕ × MaskRewire 11) := [
  (88, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (152, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (200, [0, 1, 5, 6, 7, 2, 3, 4, 8, 9, 10]),
  (208, [0, 1, 5, 7, 6, 2, 3, 4, 8, 9, 10]),
  (536, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7]),
  (704, [0, 1, 8, 9, 10, 2, 3, 4, 5, 6, 7]),
  (1048, [0, 1, 2, 3, 4, 8, 9, 10, 5, 7, 6])]

def fiveTree42Wires1_1 : List (ℕ × MaskRewire 11) := [
  (1216, [0, 1, 8, 9, 10, 2, 3, 4, 5, 7, 6]),
  (1544, [0, 1, 5, 6, 7, 8, 9, 10, 2, 3, 4]),
  (1552, [0, 1, 5, 7, 6, 8, 9, 10, 2, 3, 4]),
  (1600, [0, 1, 8, 9, 10, 5, 6, 7, 2, 3, 4]),
  (1664, [0, 1, 8, 9, 10, 5, 7, 6, 2, 3, 4])]

def fiveTree42Wires1 : List (ℕ × MaskRewire 11) := fiveTree42Wires1_0 ++ fiveTree42Wires1_1

def fiveTree42Fix2 : List (ℕ × Bool) := (fiveTree42Wires1.map (fun q => (q.1,false))) ++ fiveTree42Fix1

def fiveTree42Fix3 : List (ℕ × Bool) := (88,true) :: fiveTree42Fix1

def fiveTree42Fix4 : List (ℕ × Bool) := (73,true) :: fiveTree42Fix0

end UnionClosedBoundary.FiniteMask
