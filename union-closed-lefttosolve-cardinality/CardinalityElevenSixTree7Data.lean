import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree7Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,1), (2,2)]

def sixTree7Slots : ℕ := 32317006071311007298962968279540718385743779248991419833121975088863624181652161385384831625905958344499645223762372882800473562470637092675804258895870712492900096840088559829100970077503531142260474004471692058619708305035441927758312109611244748215688648737948179514684540071101267290206846673834201261750353986629865340918433383070695506631302310136190026932211701072779541723664955809208337887666034055345324892749002527074361280307755209114921197738187688051568189652640521284970337998798341456362690227117331170644611673310329360809862442765410189878182331391560954466141455711782672698627815368770012446255233
theorem sixTree7Slots_ok : binaryLPSlots 11 sixTree7Shape sixTree7Slots := by decide +kernel

def sixTree7Fix0 : List (ℕ × Bool) := []

def sixTree7Wires0_0 : List (ℕ × MaskRewire 11) := [
  (515, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (517, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (518, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (521, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (522, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (524, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (529, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sixTree7Wires0_1 : List (ℕ × MaskRewire 11) := [
  (530, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (532, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (536, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1029, [0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1030, [2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1033, [0, 2, 3, 1, 4, 5, 6, 7, 8, 10, 9])]

def sixTree7Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1034, [2, 0, 3, 1, 4, 5, 6, 7, 8, 10, 9]),
  (1036, [2, 3, 0, 1, 4, 5, 6, 7, 8, 10, 9]),
  (1041, [0, 2, 3, 4, 1, 5, 6, 7, 8, 10, 9]),
  (1042, [2, 0, 3, 4, 1, 5, 6, 7, 8, 10, 9]),
  (1044, [2, 3, 0, 4, 1, 5, 6, 7, 8, 10, 9]),
  (1048, [2, 3, 4, 0, 1, 5, 6, 7, 8, 10, 9])]

def sixTree7Wires0 : List (ℕ × MaskRewire 11) := sixTree7Wires0_0 ++ sixTree7Wires0_1 ++ sixTree7Wires0_2

def sixTree7Fix1 : List (ℕ × Bool) := (sixTree7Wires0.map (fun q => (q.1,false))) ++ sixTree7Fix0

def sixTree7Wires1_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (21, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (22, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def sixTree7Wires1_1 : List (ℕ × MaskRewire 11) := [
  (25, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (28, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10])]

def sixTree7Wires1 : List (ℕ × MaskRewire 11) := sixTree7Wires1_0 ++ sixTree7Wires1_1

def sixTree7Fix2 : List (ℕ × Bool) := (sixTree7Wires1.map (fun q => (q.1,false))) ++ sixTree7Fix1

def sixTree7Fix3 : List (ℕ × Bool) := (7,true) :: sixTree7Fix1

def sixTree7Fix4 : List (ℕ × Bool) := (515,true) :: sixTree7Fix0

end UnionClosedBoundary.FiniteMask
