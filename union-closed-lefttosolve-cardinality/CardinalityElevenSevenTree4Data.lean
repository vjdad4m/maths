import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree4Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,1), (2,1)]

def sevenTree4Slots : ℕ := 32317006071311007300714876688669951960349131524534694890730023959925192560470612538436111131828279689966428025633951201848144684229184925787588455350159838427327111951476375267513965316714128196280779388206907519829868544813203593681562656791115270932202423766355832706387580450347048512560786492111241701036336642953901211630452539188143687963393224670371614641530920635349900627617992107254809979109867859610878855449327815038262929049483749710529982490997875105002652338092928656758645941844203574499123814946048494349353429786998792558730351554409575207833002590820583860258005841673958115914531883418183107405953
theorem sevenTree4Slots_ok : binaryLPSlots 11 sevenTree4Shape sevenTree4Slots := by decide +kernel

def sevenTree4Fix0 : List (ℕ × Bool) := []

def sevenTree4Wires0_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (21, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (22, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def sevenTree4Wires0_1 : List (ℕ × MaskRewire 11) := [
  (25, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (28, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10]),
  (35, [0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 10]),
  (37, [0, 3, 1, 4, 5, 2, 6, 7, 8, 9, 10]),
  (38, [3, 0, 1, 4, 5, 2, 6, 7, 8, 9, 10]),
  (41, [0, 3, 4, 1, 5, 2, 6, 7, 8, 9, 10])]

def sevenTree4Wires0_2 : List (ℕ × MaskRewire 11) := [
  (42, [3, 0, 4, 1, 5, 2, 6, 7, 8, 9, 10]),
  (44, [3, 4, 0, 1, 5, 2, 6, 7, 8, 9, 10]),
  (49, [0, 3, 4, 5, 1, 2, 6, 7, 8, 9, 10]),
  (50, [3, 0, 4, 5, 1, 2, 6, 7, 8, 9, 10]),
  (52, [3, 4, 0, 5, 1, 2, 6, 7, 8, 9, 10]),
  (56, [3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10])]

def sevenTree4Wires0 : List (ℕ × MaskRewire 11) := sevenTree4Wires0_0 ++ sevenTree4Wires0_1 ++ sevenTree4Wires0_2

def sevenTree4Fix1 : List (ℕ × Bool) := (sevenTree4Wires0.map (fun q => (q.1,false))) ++ sevenTree4Fix0

def sevenTree4Wires1_0 : List (ℕ × MaskRewire 11) := [
  (131, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (134, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (137, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (138, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (140, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (145, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sevenTree4Wires1_1 : List (ℕ × MaskRewire 11) := [
  (146, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (148, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (152, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (161, [0, 2, 3, 4, 5, 1, 6, 7, 8, 9, 10]),
  (162, [2, 0, 3, 4, 5, 1, 6, 7, 8, 9, 10]),
  (164, [2, 3, 0, 4, 5, 1, 6, 7, 8, 9, 10]),
  (168, [2, 3, 4, 0, 5, 1, 6, 7, 8, 9, 10])]

def sevenTree4Wires1_2 : List (ℕ × MaskRewire 11) := [
  (176, [2, 3, 4, 5, 0, 1, 6, 7, 8, 9, 10])]

def sevenTree4Wires1 : List (ℕ × MaskRewire 11) := sevenTree4Wires1_0 ++ sevenTree4Wires1_1 ++ sevenTree4Wires1_2

def sevenTree4Fix2 : List (ℕ × Bool) := (sevenTree4Wires1.map (fun q => (q.1,false))) ++ sevenTree4Fix1

def sevenTree4Wires2_0 : List (ℕ × MaskRewire 11) := [
  (1027, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1029, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1030, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1033, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (1034, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (1036, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (1041, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sevenTree4Wires2_1 : List (ℕ × MaskRewire 11) := [
  (1042, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (1044, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (1048, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (1057, [0, 2, 3, 4, 5, 1, 6, 7, 8, 9, 10]),
  (1058, [2, 0, 3, 4, 5, 1, 6, 7, 8, 9, 10]),
  (1060, [2, 3, 0, 4, 5, 1, 6, 7, 8, 9, 10]),
  (1064, [2, 3, 4, 0, 5, 1, 6, 7, 8, 9, 10])]

def sevenTree4Wires2_2 : List (ℕ × MaskRewire 11) := [
  (1072, [2, 3, 4, 5, 0, 1, 6, 7, 8, 9, 10])]

def sevenTree4Wires2 : List (ℕ × MaskRewire 11) := sevenTree4Wires2_0 ++ sevenTree4Wires2_1 ++ sevenTree4Wires2_2

def sevenTree4Fix3 : List (ℕ × Bool) := (sevenTree4Wires2.map (fun q => (q.1,false))) ++ sevenTree4Fix2

def sevenTree4Wires3_0 : List (ℕ × MaskRewire 11) := [
  (193, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (196, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (200, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (208, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]),
  (224, [1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10])]

def sevenTree4Wires3 : List (ℕ × MaskRewire 11) := sevenTree4Wires3_0

def sevenTree4Fix4 : List (ℕ × Bool) := (sevenTree4Wires3.map (fun q => (q.1,false))) ++ sevenTree4Fix3

def sevenTree4Fix5 : List (ℕ × Bool) := (193,true) :: sevenTree4Fix3

def sevenTree4Fix6 : List (ℕ × Bool) := (1027,true) :: sevenTree4Fix2

def sevenTree4Fix7 : List (ℕ × Bool) := (131,true) :: sevenTree4Fix1

def sevenTree4Fix8 : List (ℕ × Bool) := (7,true) :: sevenTree4Fix0

end UnionClosedBoundary.FiniteMask
