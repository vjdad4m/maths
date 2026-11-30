import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree44Shape : OmissionShape := [(1,0), (1,1), (1,1), (1,1), (1,3)]

def fiveTree44Slots : ℕ := 30795737708391043465345920568559496654165676780642382684082754380104465674612732312500213935748764578283414648721209310603871542167251970204629232437909084364104032954694858642664052431077550185029121630470216785972050058567096979436060058189429657806112913898867006279674421075950741483560453386619723419139758592365547456623705411201935326093018562151611676072766193942746809696734177174223163788314686026895779813016225990825594175929989341406158202672592478339600671918932154031417915537556489896543785574138971045347579874546992446156286885024031635530456021172293639543083066172290737406266012565474509594820737
theorem fiveTree44Slots_ok : binaryLPSlots 11 fiveTree44Shape fiveTree44Slots := by decide +kernel

def fiveTree44Fix0 : List (ℕ × Bool) := []

def fiveTree44Wires0_0 : List (ℕ × MaskRewire 11) := [
  (261, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (273, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (321, [0, 3, 4, 5, 6, 1, 2, 7, 8, 9, 10]),
  (517, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (529, [0, 3, 4, 1, 2, 5, 6, 7, 9, 8, 10]),
  (577, [0, 3, 4, 5, 6, 1, 2, 7, 9, 8, 10]),
  (1029, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveTree44Wires0_1 : List (ℕ × MaskRewire 11) := [
  (1041, [0, 3, 4, 1, 2, 5, 6, 7, 9, 10, 8]),
  (1089, [0, 3, 4, 5, 6, 1, 2, 7, 9, 10, 8])]

def fiveTree44Wires0 : List (ℕ × MaskRewire 11) := fiveTree44Wires0_0 ++ fiveTree44Wires0_1

def fiveTree44Fix1 : List (ℕ × Bool) := (fiveTree44Wires0.map (fun q => (q.1,false))) ++ fiveTree44Fix0

def fiveTree44Fix2 : List (ℕ × Bool) := (261,true) :: fiveTree44Fix0

end UnionClosedBoundary.FiniteMask
