import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree11Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,2), (3,0)]

def sixTree11Slots : ℕ := 32317006071311007298962968279540718385743779249013532025977814927265418155473863564923083270834154235339368451963861928629227145560266116111042419769686021174748687631372145451854790223576757003413732071327152971914080091449259812183437091669417270154366674202627075166290290889659260068632264955508550894927104288969240113001867549766022567370950037772497499079579431447445428243666044039587788909706406324532181765647009321589914555470043391207583321105894972855947819925419404519441212573438683467145749701875814546039748055773340432830403172555084223927789525390207690703798316768537766599363185531940668369856641
theorem sixTree11Slots_ok : binaryLPSlots 11 sixTree11Shape sixTree11Slots := by decide +kernel

def sixTree11Fix0 : List (ℕ × Bool) := []

def sixTree11Wires0_0 : List (ℕ × MaskRewire 11) := [
  (67, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (74, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (76, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (81, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sixTree11Wires0_1 : List (ℕ × MaskRewire 11) := [
  (82, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (84, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (88, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (134, [2, 0, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (137, [0, 2, 3, 1, 4, 5, 7, 6, 8, 9, 10])]

def sixTree11Wires0_2 : List (ℕ × MaskRewire 11) := [
  (138, [2, 0, 3, 1, 4, 5, 7, 6, 8, 9, 10]),
  (140, [2, 3, 0, 1, 4, 5, 7, 6, 8, 9, 10]),
  (145, [0, 2, 3, 4, 1, 5, 7, 6, 8, 9, 10]),
  (146, [2, 0, 3, 4, 1, 5, 7, 6, 8, 9, 10]),
  (148, [2, 3, 0, 4, 1, 5, 7, 6, 8, 9, 10]),
  (152, [2, 3, 4, 0, 1, 5, 7, 6, 8, 9, 10])]

def sixTree11Wires0 : List (ℕ × MaskRewire 11) := sixTree11Wires0_0 ++ sixTree11Wires0_1 ++ sixTree11Wires0_2

def sixTree11Fix1 : List (ℕ × Bool) := (sixTree11Wires0.map (fun q => (q.1,false))) ++ sixTree11Fix0

def sixTree11Fix2 : List (ℕ × Bool) := (67,true) :: sixTree11Fix0

end UnionClosedBoundary.FiniteMask
