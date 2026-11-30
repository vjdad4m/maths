import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree22Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,3), (2,1)]

def fiveTree22Slots : ℕ := 32317006063786732787483167986165934247577885408528293491530658567638424255796342080142943453096174538172169029082899080991437177255415834835076980890332456935229270253699714868199977933192069713668117908925774206538053943015061460031794062486458824432659169599659411861776845728091299770048700340808036539240490661266957683388447465690366889195293404949669202076543180757240767727478351616107288777407903516826730222514842347990930734861379482699017560805461890692858604571703555870456954777825325265785456965806509180069485644052017074098773816052359766952991508315133157825104885775504041803702156082721690094725249
theorem fiveTree22Slots_ok : binaryLPSlots 11 fiveTree22Shape fiveTree22Slots := by decide +kernel

def fiveTree22Fix0 : List (ℕ × Bool) := []

def fiveTree22Wires0_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (38, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (41, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (42, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (44, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10])]

def fiveTree22Wires0_1 : List (ℕ × MaskRewire 11) := [
  (69, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (73, [0, 2, 3, 1, 4, 6, 5, 7, 8, 9, 10]),
  (74, [2, 0, 3, 1, 4, 6, 5, 7, 8, 9, 10]),
  (76, [2, 3, 0, 1, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveTree22Wires0_2 : List (ℕ × MaskRewire 11) := [
  (134, [2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10]),
  (137, [0, 2, 3, 1, 4, 6, 7, 5, 8, 9, 10]),
  (138, [2, 0, 3, 1, 4, 6, 7, 5, 8, 9, 10]),
  (140, [2, 3, 0, 1, 4, 6, 7, 5, 8, 9, 10])]

def fiveTree22Wires0 : List (ℕ × MaskRewire 11) := fiveTree22Wires0_0 ++ fiveTree22Wires0_1 ++ fiveTree22Wires0_2

def fiveTree22Fix1 : List (ℕ × Bool) := (fiveTree22Wires0.map (fun q => (q.1,false))) ++ fiveTree22Fix0

def fiveTree22Wires1_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (98, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (100, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (104, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (162, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (164, [1, 2, 0, 3, 4, 5, 7, 6, 8, 9, 10])]

def fiveTree22Wires1_1 : List (ℕ × MaskRewire 11) := [
  (168, [1, 2, 3, 0, 4, 5, 7, 6, 8, 9, 10]),
  (193, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (194, [1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (196, [1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10]),
  (200, [1, 2, 3, 0, 4, 7, 5, 6, 8, 9, 10])]

def fiveTree22Wires1 : List (ℕ × MaskRewire 11) := fiveTree22Wires1_0 ++ fiveTree22Wires1_1

def fiveTree22Fix2 : List (ℕ × Bool) := (fiveTree22Wires1.map (fun q => (q.1,false))) ++ fiveTree22Fix1

def fiveTree22Wires2_0 : List (ℕ × MaskRewire 11) := [
  (1057, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1058, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1060, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1064, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (1089, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (1090, [1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (1092, [1, 2, 0, 3, 4, 6, 5, 7, 8, 9, 10])]

def fiveTree22Wires2_1 : List (ℕ × MaskRewire 11) := [
  (1096, [1, 2, 3, 0, 4, 6, 5, 7, 8, 9, 10]),
  (1153, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (1154, [1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (1156, [1, 2, 0, 3, 4, 6, 7, 5, 8, 9, 10]),
  (1160, [1, 2, 3, 0, 4, 6, 7, 5, 8, 9, 10])]

def fiveTree22Wires2 : List (ℕ × MaskRewire 11) := fiveTree22Wires2_0 ++ fiveTree22Wires2_1

def fiveTree22Fix3 : List (ℕ × Bool) := (fiveTree22Wires2.map (fun q => (q.1,false))) ++ fiveTree22Fix2

def fiveTree22Fix4 : List (ℕ × Bool) := (1057,true) :: fiveTree22Fix2

def fiveTree22Fix5 : List (ℕ × Bool) := (97,true) :: fiveTree22Fix1

def fiveTree22Fix6 : List (ℕ × Bool) := (35,true) :: fiveTree22Fix0

end UnionClosedBoundary.FiniteMask
