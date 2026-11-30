import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree10Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,2), (2,1)]

def sixTree10Slots : ℕ := 32317006071311007298962968279540718385743779249013532025977814927265418155473863564923083270834154235339368451963861928629227145560266116111042419769686021174748687631372145451854790223576757003413732071327152971914080091449259812204252956058746068317088724587964282836894786901844531931328447895628095589657077913653852854355056309972727964841568933445006463740835515186270918691212777407168108660578228513234353918308900252276243394110669429426563679362810616631332938549866722343276628795383704185271505902644186119413780761482780297348672343985766481946178045841261055501835277583963066434170995089478273666181249
theorem sixTree10Slots_ok : binaryLPSlots 11 sixTree10Shape sixTree10Slots := by decide +kernel

def sixTree10Fix0 : List (ℕ × Bool) := []

def sixTree10Wires0_0 : List (ℕ × MaskRewire 11) := [
  (67, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (74, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (76, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (81, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sixTree10Wires0_1 : List (ℕ × MaskRewire 11) := [
  (82, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (84, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (88, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (134, [2, 0, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (137, [0, 2, 3, 1, 4, 5, 7, 6, 8, 9, 10])]

def sixTree10Wires0_2 : List (ℕ × MaskRewire 11) := [
  (138, [2, 0, 3, 1, 4, 5, 7, 6, 8, 9, 10]),
  (140, [2, 3, 0, 1, 4, 5, 7, 6, 8, 9, 10]),
  (145, [0, 2, 3, 4, 1, 5, 7, 6, 8, 9, 10]),
  (146, [2, 0, 3, 4, 1, 5, 7, 6, 8, 9, 10]),
  (148, [2, 3, 0, 4, 1, 5, 7, 6, 8, 9, 10]),
  (152, [2, 3, 4, 0, 1, 5, 7, 6, 8, 9, 10])]

def sixTree10Wires0 : List (ℕ × MaskRewire 11) := sixTree10Wires0_0 ++ sixTree10Wires0_1 ++ sixTree10Wires0_2

def sixTree10Fix1 : List (ℕ × Bool) := (sixTree10Wires0.map (fun q => (q.1,false))) ++ sixTree10Fix0

def sixTree10Wires1_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (21, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (22, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def sixTree10Wires1_1 : List (ℕ × MaskRewire 11) := [
  (25, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (28, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10])]

def sixTree10Wires1 : List (ℕ × MaskRewire 11) := sixTree10Wires1_0 ++ sixTree10Wires1_1

def sixTree10Fix2 : List (ℕ × Bool) := (sixTree10Wires1.map (fun q => (q.1,false))) ++ sixTree10Fix1

def sixTree10Fix3 : List (ℕ × Bool) := (7,true) :: sixTree10Fix1

def sixTree10Fix4 : List (ℕ × Bool) := (67,true) :: sixTree10Fix0

end UnionClosedBoundary.FiniteMask
