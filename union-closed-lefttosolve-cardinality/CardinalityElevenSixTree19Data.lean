import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree19Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (1,1), (1,1), (2,0)]

def sixTree19Slots : ℕ := 32316514879175786352523496892932805130914599090797562075889310151961476325210891932870594870847469001902348705448182609892951618323659474906092404410151508402346821096706090604282850379689484158050766060646868641327521577553906043943461485971098905100878044330792046016547360330693218871394528576505061146075450865857815115928478830128483613547680197818204252238054224117860702463734238131021348246548818490431358344863253237151719449051428183782689203971378454802948903122307097877892090810348271590133478781473960752370762060591594403273539876199018053882286510906463293631689105491575855549260362324327992840945793
theorem sixTree19Slots_ok : binaryLPSlots 11 sixTree19Shape sixTree19Slots := by decide +kernel

def sixTree19Fix0 : List (ℕ × Bool) := []

def sixTree19Wires0_0 : List (ℕ × MaskRewire 11) := [
  (19, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (21, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (22, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10]),
  (69, [0, 2, 1, 5, 6, 3, 4, 7, 8, 9, 10]),
  (70, [2, 0, 1, 5, 6, 3, 4, 7, 8, 9, 10]),
  (259, [0, 1, 2, 5, 6, 7, 8, 3, 4, 9, 10])]

def sixTree19Wires0_1 : List (ℕ × MaskRewire 11) := [
  (261, [0, 2, 1, 5, 6, 7, 8, 3, 4, 9, 10]),
  (262, [2, 0, 1, 5, 6, 7, 8, 3, 4, 9, 10])]

def sixTree19Wires0 : List (ℕ × MaskRewire 11) := sixTree19Wires0_0 ++ sixTree19Wires0_1

def sixTree19Fix1 : List (ℕ × Bool) := (sixTree19Wires0.map (fun q => (q.1,false))) ++ sixTree19Fix0

def sixTree19Fix2 : List (ℕ × Bool) := (19,true) :: sixTree19Fix0

end UnionClosedBoundary.FiniteMask
