import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree14Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,1), (2,3)]

def fiveTree14Slots : ℕ := 32317006063786732787483141254572948039305654142073537373806925716436535595593057978553486436879942482341802529342915335569898071137265322460794071961355074331956735215605920333180267203034836815179211324475210041634484024847636574224214000495036573691902810403205027453491944645812559987532717933921869625330692975361828601535404259004338806964753547610268408610653711236929613296211707086207070348881458042955630673906477011865444637679638632417521355069322836577221372177435157033899608975367264177286632382101624745482103666074732901568040383391870332792102632713496521521692525471961792738971206453480152369260673
theorem fiveTree14Slots_ok : binaryLPSlots 11 fiveTree14Shape fiveTree14Slots := by decide +kernel

def fiveTree14Fix0 : List (ℕ × Bool) := []

def fiveTree14Wires0_0 : List (ℕ × MaskRewire 11) := [
  (259, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (261, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (262, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (265, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (266, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (268, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10])]

def fiveTree14Wires0_1 : List (ℕ × MaskRewire 11) := [
  (517, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (518, [2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (521, [0, 2, 3, 1, 4, 5, 6, 7, 9, 8, 10]),
  (522, [2, 0, 3, 1, 4, 5, 6, 7, 9, 8, 10]),
  (524, [2, 3, 0, 1, 4, 5, 6, 7, 9, 8, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1029, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveTree14Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1030, [2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1033, [0, 2, 3, 1, 4, 5, 6, 7, 9, 10, 8]),
  (1034, [2, 0, 3, 1, 4, 5, 6, 7, 9, 10, 8]),
  (1036, [2, 3, 0, 1, 4, 5, 6, 7, 9, 10, 8])]

def fiveTree14Wires0 : List (ℕ × MaskRewire 11) := fiveTree14Wires0_0 ++ fiveTree14Wires0_1 ++ fiveTree14Wires0_2

def fiveTree14Fix1 : List (ℕ × Bool) := (fiveTree14Wires0.map (fun q => (q.1,false))) ++ fiveTree14Fix0

def fiveTree14Wires1_0 : List (ℕ × MaskRewire 11) := [
  (289, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (290, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (292, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (296, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (545, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (546, [1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (548, [1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10])]

def fiveTree14Wires1_1 : List (ℕ × MaskRewire 11) := [
  (552, [1, 2, 3, 0, 4, 5, 6, 7, 9, 8, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1058, [1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1060, [1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1064, [1, 2, 3, 0, 4, 5, 6, 7, 9, 10, 8])]

def fiveTree14Wires1 : List (ℕ × MaskRewire 11) := fiveTree14Wires1_0 ++ fiveTree14Wires1_1

def fiveTree14Fix2 : List (ℕ × Bool) := (fiveTree14Wires1.map (fun q => (q.1,false))) ++ fiveTree14Fix1

def fiveTree14Wires2_0 : List (ℕ × MaskRewire 11) := [
  (769, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (770, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (772, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (776, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (1281, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1282, [1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1284, [1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9])]

def fiveTree14Wires2_1 : List (ℕ × MaskRewire 11) := [
  (1288, [1, 2, 3, 0, 4, 5, 6, 7, 8, 10, 9]),
  (1537, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1538, [1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1540, [1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1544, [1, 2, 3, 0, 4, 5, 6, 7, 10, 8, 9])]

def fiveTree14Wires2 : List (ℕ × MaskRewire 11) := fiveTree14Wires2_0 ++ fiveTree14Wires2_1

def fiveTree14Fix3 : List (ℕ × Bool) := (fiveTree14Wires2.map (fun q => (q.1,false))) ++ fiveTree14Fix2

def fiveTree14Fix4 : List (ℕ × Bool) := (769,true) :: fiveTree14Fix2

def fiveTree14Fix5 : List (ℕ × Bool) := (289,true) :: fiveTree14Fix1

def fiveTree14Fix6 : List (ℕ × Bool) := (259,true) :: fiveTree14Fix0

end UnionClosedBoundary.FiniteMask
