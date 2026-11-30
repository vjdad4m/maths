import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree22Shape : OmissionShape := [(1,0), (1,0), (1,1), (1,1), (1,1), (1,2)]

def sixTree22Slots : ℕ := 32198655847027614518548906199609893261190045874176309313900910107764830792896223377298783553843880959370958565900172757743368602116531501215941225004617990693684054802086055685217397242935066151000785540102335120394257923098603095677149698985761866704279149922032006319108672455058706164673056600943545539590755295883510939295024655843143310743311782917486186821784494878827542604013685653292227456476247746602639006506624386074434310311947873214205683517672986498496857054949828480295768272192934985309334601168801059040275657965488438254806236833664903837018828214410173624268346992226806002180689869619791354980353
theorem sixTree22Slots_ok : binaryLPSlots 11 sixTree22Shape sixTree22Slots := by decide +kernel

def sixTree22Fix0 : List (ℕ × Bool) := []

def sixTree22Wires0_0 : List (ℕ × MaskRewire 11) := [
  (521, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (522, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (545, [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]),
  (546, [1, 0, 4, 5, 2, 3, 6, 7, 8, 9, 10]),
  (641, [0, 1, 4, 5, 6, 7, 2, 3, 8, 9, 10]),
  (642, [1, 0, 4, 5, 6, 7, 2, 3, 8, 9, 10]),
  (1033, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9])]

def sixTree22Wires0_1 : List (ℕ × MaskRewire 11) := [
  (1034, [1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1057, [0, 1, 4, 5, 2, 3, 6, 7, 8, 10, 9]),
  (1058, [1, 0, 4, 5, 2, 3, 6, 7, 8, 10, 9]),
  (1153, [0, 1, 4, 5, 6, 7, 2, 3, 8, 10, 9]),
  (1154, [1, 0, 4, 5, 6, 7, 2, 3, 8, 10, 9])]

def sixTree22Wires0 : List (ℕ × MaskRewire 11) := sixTree22Wires0_0 ++ sixTree22Wires0_1

def sixTree22Fix1 : List (ℕ × Bool) := (sixTree22Wires0.map (fun q => (q.1,false))) ++ sixTree22Fix0

def sixTree22Fix2 : List (ℕ × Bool) := (521,true) :: sixTree22Fix0

end UnionClosedBoundary.FiniteMask
