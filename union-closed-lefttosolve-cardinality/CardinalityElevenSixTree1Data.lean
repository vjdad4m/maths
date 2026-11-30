import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree1Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,0), (3,0)]

def sixTree1Slots : ℕ := 32317006071311007298962968279132820423223593024363796434445189712767965957466855032224839428819539029694444395661329807258824866414441664999551322776332462901558759337389282031540163198559812785136319415061696454799546589806749578913110489996917367415002813756643485306602177792005502395785772482303434586064869464684382747906424762571938264802338354668663984734898698153992469470095161064611723504795980871367863673840326887881760295142511125478826600010601151571343600469317091119128182462686048800620679124695105554294084776412018060877006170039488298632258261899574626019541944087581404868939635358823575068403841
theorem sixTree1Slots_ok : binaryLPSlots 11 sixTree1Shape sixTree1Slots := by decide +kernel

def sixTree1Fix0 : List (ℕ × Bool) := []

def sixTree1Wires0_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (21, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (22, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def sixTree1Wires0_1 : List (ℕ × MaskRewire 11) := [
  (25, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (28, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10]),
  (35, [0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 10]),
  (37, [0, 3, 1, 4, 5, 2, 6, 7, 8, 9, 10]),
  (38, [3, 0, 1, 4, 5, 2, 6, 7, 8, 9, 10]),
  (41, [0, 3, 4, 1, 5, 2, 6, 7, 8, 9, 10])]

def sixTree1Wires0_2 : List (ℕ × MaskRewire 11) := [
  (42, [3, 0, 4, 1, 5, 2, 6, 7, 8, 9, 10]),
  (44, [3, 4, 0, 1, 5, 2, 6, 7, 8, 9, 10]),
  (49, [0, 3, 4, 5, 1, 2, 6, 7, 8, 9, 10]),
  (50, [3, 0, 4, 5, 1, 2, 6, 7, 8, 9, 10]),
  (52, [3, 4, 0, 5, 1, 2, 6, 7, 8, 9, 10]),
  (56, [3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10])]

def sixTree1Wires0 : List (ℕ × MaskRewire 11) := sixTree1Wires0_0 ++ sixTree1Wires0_1 ++ sixTree1Wires0_2

def sixTree1Fix1 : List (ℕ × Bool) := (sixTree1Wires0.map (fun q => (q.1,false))) ++ sixTree1Fix0

def sixTree1Fix2 : List (ℕ × Bool) := (7,true) :: sixTree1Fix0

end UnionClosedBoundary.FiniteMask
