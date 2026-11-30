import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree26Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (1,1), (2,0), (2,0)]

def fiveTree26Slots : ℕ := 32316514879175786352523496892932805130819629389100723235888233824127450907162401096512774470507167550922547930210057903484248241850551187414118237954465447976149246537385352402566153187036804602075290077251844279359180482760526859709544353964296732880244500663936000402098813917873651421285956242575527617931424665734527487587197834195299604260046111291992887504214220632757383476601133560402621029154483147480891437679900597076412364071255240564300835043161323078931715732297888085143328920724339587832124110073936930539579711140345241721858786532937384565464244327870073329744807200147758262535159771731385947521153
theorem fiveTree26Slots_ok : binaryLPSlots 11 fiveTree26Shape fiveTree26Slots := by decide +kernel

def fiveTree26Fix0 : List (ℕ × Bool) := []

def fiveTree26Wires0_0 : List (ℕ × MaskRewire 11) := [
  (19, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (21, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (22, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10]),
  (69, [0, 2, 1, 5, 6, 3, 4, 7, 8, 9, 10]),
  (70, [2, 0, 1, 5, 6, 3, 4, 7, 8, 9, 10])]

def fiveTree26Wires0 : List (ℕ × MaskRewire 11) := fiveTree26Wires0_0

def fiveTree26Fix1 : List (ℕ × Bool) := (fiveTree26Wires0.map (fun q => (q.1,false))) ++ fiveTree26Fix0

def fiveTree26Fix2 : List (ℕ × Bool) := (19,true) :: fiveTree26Fix0

end UnionClosedBoundary.FiniteMask
