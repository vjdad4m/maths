import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree23Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,3), (3,0)]

def fiveTree23Slots : ℕ := 32317006063786732787483167986165934247577885408528293491530658567638424255796342080142943453096174538172169029082899080991437177255415834835076980890332456935229270253699714868199977933192069713668117908925774206538053943015061460010978198101976523421110037910230717371874748024084961711976669540784675855579925451422921624580510605715490724325026312543134581668857870640716739665501912244721559784052598360880047869118169621936335036156509601538160966282391130612140067707666465561452301437373302586286051983375660337855459101473470082965482429709121325312027306557289417197543913622092598222992460658802035618015361
theorem fiveTree23Slots_ok : binaryLPSlots 11 fiveTree23Shape fiveTree23Slots := by decide +kernel

def fiveTree23Fix0 : List (ℕ × Bool) := []

def fiveTree23Wires0_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (38, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (41, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (42, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (44, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10])]

def fiveTree23Wires0_1 : List (ℕ × MaskRewire 11) := [
  (69, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (73, [0, 2, 3, 1, 4, 6, 5, 7, 8, 9, 10]),
  (74, [2, 0, 3, 1, 4, 6, 5, 7, 8, 9, 10]),
  (76, [2, 3, 0, 1, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveTree23Wires0_2 : List (ℕ × MaskRewire 11) := [
  (134, [2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10]),
  (137, [0, 2, 3, 1, 4, 6, 7, 5, 8, 9, 10]),
  (138, [2, 0, 3, 1, 4, 6, 7, 5, 8, 9, 10]),
  (140, [2, 3, 0, 1, 4, 6, 7, 5, 8, 9, 10])]

def fiveTree23Wires0 : List (ℕ × MaskRewire 11) := fiveTree23Wires0_0 ++ fiveTree23Wires0_1 ++ fiveTree23Wires0_2

def fiveTree23Fix1 : List (ℕ × Bool) := (fiveTree23Wires0.map (fun q => (q.1,false))) ++ fiveTree23Fix0

def fiveTree23Wires1_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (98, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (100, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (104, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (162, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (164, [1, 2, 0, 3, 4, 5, 7, 6, 8, 9, 10])]

def fiveTree23Wires1_1 : List (ℕ × MaskRewire 11) := [
  (168, [1, 2, 3, 0, 4, 5, 7, 6, 8, 9, 10]),
  (193, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (194, [1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (196, [1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10]),
  (200, [1, 2, 3, 0, 4, 7, 5, 6, 8, 9, 10])]

def fiveTree23Wires1 : List (ℕ × MaskRewire 11) := fiveTree23Wires1_0 ++ fiveTree23Wires1_1

def fiveTree23Fix2 : List (ℕ × Bool) := (fiveTree23Wires1.map (fun q => (q.1,false))) ++ fiveTree23Fix1

def fiveTree23Fix3 : List (ℕ × Bool) := (97,true) :: fiveTree23Fix1

def fiveTree23Fix4 : List (ℕ × Bool) := (35,true) :: fiveTree23Fix0

end UnionClosedBoundary.FiniteMask
