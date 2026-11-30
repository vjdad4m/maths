import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree1Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (2,0), (2,2)]

def fiveTree1Slots : ℕ := 32317006063786617976165522239065554255726232243854446138403806333866456314585269591569750356766496351578358529484162837406830740697013793870063938655134322689208758871279927248421330785688011367435291405799302846542409247354647314453780122631176591593103486963956144014514946251659101241697453762147713999559022959874118144782855914426066461118655356761447530821283691385418709963895307331457266327964019676009276225335728065648593854083771762663077410878966024460520371976243185104721378970620015417813236740024634066651482291686537748571874671695846605545968956243847418114761412752203364993457362655613510962702465
theorem fiveTree1Slots_ok : binaryLPSlots 11 fiveTree1Shape fiveTree1Slots := by decide +kernel

def fiveTree1Fix0 : List (ℕ × Bool) := []

def fiveTree1Wires0_0 : List (ℕ × MaskRewire 11) := [
  (515, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (517, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (518, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (521, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (522, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (524, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (529, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def fiveTree1Wires0_1 : List (ℕ × MaskRewire 11) := [
  (530, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (532, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (536, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1029, [0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1030, [2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1033, [0, 2, 3, 1, 4, 5, 6, 7, 8, 10, 9])]

def fiveTree1Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1034, [2, 0, 3, 1, 4, 5, 6, 7, 8, 10, 9]),
  (1036, [2, 3, 0, 1, 4, 5, 6, 7, 8, 10, 9]),
  (1041, [0, 2, 3, 4, 1, 5, 6, 7, 8, 10, 9]),
  (1042, [2, 0, 3, 4, 1, 5, 6, 7, 8, 10, 9]),
  (1044, [2, 3, 0, 4, 1, 5, 6, 7, 8, 10, 9]),
  (1048, [2, 3, 4, 0, 1, 5, 6, 7, 8, 10, 9])]

def fiveTree1Wires0 : List (ℕ × MaskRewire 11) := fiveTree1Wires0_0 ++ fiveTree1Wires0_1 ++ fiveTree1Wires0_2

def fiveTree1Fix1 : List (ℕ × Bool) := (fiveTree1Wires0.map (fun q => (q.1,false))) ++ fiveTree1Fix0

def fiveTree1Wires1_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (21, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (22, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def fiveTree1Wires1_1 : List (ℕ × MaskRewire 11) := [
  (25, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (28, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10])]

def fiveTree1Wires1 : List (ℕ × MaskRewire 11) := fiveTree1Wires1_0 ++ fiveTree1Wires1_1

def fiveTree1Fix2 : List (ℕ × Bool) := (fiveTree1Wires1.map (fun q => (q.1,false))) ++ fiveTree1Fix1

def fiveTree1Fix3 : List (ℕ × Bool) := (7,true) :: fiveTree1Fix1

def fiveTree1Fix4 : List (ℕ × Bool) := (515,true) :: fiveTree1Fix0

end UnionClosedBoundary.FiniteMask
