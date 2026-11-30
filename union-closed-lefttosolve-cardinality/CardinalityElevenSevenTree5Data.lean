import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree5Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,1), (3,0)]

def sevenTree5Slots : ℕ := 32317006071311007300714876688669951960349131524534694890730023959925192560470612538436111131828279689966428025633951201848144684229184925787588455350159838427327111951476375267513965316714128196280779388206907519829868544813203593660746792401786472768351943111627661629279400610799333040863310420225022173290745263494131355360214262359111770248156747228011697174107207777652885411848896987109165360081576443452227188325974485994388630729006295344568717809055282404616613720461275163041758784431171334006754787809578040482050716365516274610739449600749418466569200304400666466378633675107231375540468044682187397195905
theorem sevenTree5Slots_ok : binaryLPSlots 11 sevenTree5Shape sevenTree5Slots := by decide +kernel

def sevenTree5Fix0 : List (ℕ × Bool) := []

def sevenTree5Wires0_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (21, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (22, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def sevenTree5Wires0_1 : List (ℕ × MaskRewire 11) := [
  (25, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (28, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10]),
  (35, [0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 10]),
  (37, [0, 3, 1, 4, 5, 2, 6, 7, 8, 9, 10]),
  (38, [3, 0, 1, 4, 5, 2, 6, 7, 8, 9, 10]),
  (41, [0, 3, 4, 1, 5, 2, 6, 7, 8, 9, 10])]

def sevenTree5Wires0_2 : List (ℕ × MaskRewire 11) := [
  (42, [3, 0, 4, 1, 5, 2, 6, 7, 8, 9, 10]),
  (44, [3, 4, 0, 1, 5, 2, 6, 7, 8, 9, 10]),
  (49, [0, 3, 4, 5, 1, 2, 6, 7, 8, 9, 10]),
  (50, [3, 0, 4, 5, 1, 2, 6, 7, 8, 9, 10]),
  (52, [3, 4, 0, 5, 1, 2, 6, 7, 8, 9, 10]),
  (56, [3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10])]

def sevenTree5Wires0 : List (ℕ × MaskRewire 11) := sevenTree5Wires0_0 ++ sevenTree5Wires0_1 ++ sevenTree5Wires0_2

def sevenTree5Fix1 : List (ℕ × Bool) := (sevenTree5Wires0.map (fun q => (q.1,false))) ++ sevenTree5Fix0

def sevenTree5Wires1_0 : List (ℕ × MaskRewire 11) := [
  (131, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (134, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (137, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (138, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (140, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (145, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sevenTree5Wires1_1 : List (ℕ × MaskRewire 11) := [
  (146, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (148, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (152, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (161, [0, 2, 3, 4, 5, 1, 6, 7, 8, 9, 10]),
  (162, [2, 0, 3, 4, 5, 1, 6, 7, 8, 9, 10]),
  (164, [2, 3, 0, 4, 5, 1, 6, 7, 8, 9, 10]),
  (168, [2, 3, 4, 0, 5, 1, 6, 7, 8, 9, 10])]

def sevenTree5Wires1_2 : List (ℕ × MaskRewire 11) := [
  (176, [2, 3, 4, 5, 0, 1, 6, 7, 8, 9, 10])]

def sevenTree5Wires1 : List (ℕ × MaskRewire 11) := sevenTree5Wires1_0 ++ sevenTree5Wires1_1 ++ sevenTree5Wires1_2

def sevenTree5Fix2 : List (ℕ × Bool) := (sevenTree5Wires1.map (fun q => (q.1,false))) ++ sevenTree5Fix1

def sevenTree5Fix3 : List (ℕ × Bool) := (131,true) :: sevenTree5Fix1

def sevenTree5Fix4 : List (ℕ × Bool) := (7,true) :: sevenTree5Fix0

end UnionClosedBoundary.FiniteMask
