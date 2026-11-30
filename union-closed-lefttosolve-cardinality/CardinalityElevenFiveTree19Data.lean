import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree19Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,2), (2,2)]

def fiveTree19Slots : ℕ := 32317006063786732787483167986165934247577883959405734009266572547987483628593845926620879228959208146772903626835296047017308305936585547022633646442353118255112608666124023031540432914821998105197198304021989898391284599655998505448357447378294534405188259797157294534426538204078652313528205990432710204093742654730092868947071357766437725418714208021001794602823948416914281255407999037271334321481237268595255751104402346066350795684411542155948754481521857061786045474011017263787239654898482043281743129032490869434775061561839880286620670397358654225724026443909655806344499855175955473098851017145748425861249
theorem fiveTree19Slots_ok : binaryLPSlots 11 fiveTree19Shape fiveTree19Slots := by decide +kernel

def fiveTree19Fix0 : List (ℕ × Bool) := []

def fiveTree19Wires0_0 : List (ℕ × MaskRewire 11) := [
  (545, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (546, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (548, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (552, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (577, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (578, [1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (580, [1, 2, 0, 3, 4, 6, 5, 7, 8, 9, 10])]

def fiveTree19Wires0_1 : List (ℕ × MaskRewire 11) := [
  (584, [1, 2, 3, 0, 4, 6, 5, 7, 8, 9, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1058, [1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1060, [1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1064, [1, 2, 3, 0, 4, 5, 6, 7, 8, 10, 9]),
  (1089, [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1090, [1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9])]

def fiveTree19Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1092, [1, 2, 0, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1096, [1, 2, 3, 0, 4, 6, 5, 7, 8, 10, 9])]

def fiveTree19Wires0 : List (ℕ × MaskRewire 11) := fiveTree19Wires0_0 ++ fiveTree19Wires0_1 ++ fiveTree19Wires0_2

def fiveTree19Fix1 : List (ℕ × Bool) := (fiveTree19Wires0.map (fun q => (q.1,false))) ++ fiveTree19Fix0

def fiveTree19Wires1_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (38, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (41, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (42, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (44, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10])]

def fiveTree19Wires1_1 : List (ℕ × MaskRewire 11) := [
  (69, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (73, [0, 2, 3, 1, 4, 6, 5, 7, 8, 9, 10]),
  (74, [2, 0, 3, 1, 4, 6, 5, 7, 8, 9, 10]),
  (76, [2, 3, 0, 1, 4, 6, 5, 7, 8, 9, 10])]

def fiveTree19Wires1 : List (ℕ × MaskRewire 11) := fiveTree19Wires1_0 ++ fiveTree19Wires1_1

def fiveTree19Fix2 : List (ℕ × Bool) := (fiveTree19Wires1.map (fun q => (q.1,false))) ++ fiveTree19Fix1

def fiveTree19Fix3 : List (ℕ × Bool) := (35,true) :: fiveTree19Fix1

def fiveTree19Fix4 : List (ℕ × Bool) := (545,true) :: fiveTree19Fix0

end UnionClosedBoundary.FiniteMask
