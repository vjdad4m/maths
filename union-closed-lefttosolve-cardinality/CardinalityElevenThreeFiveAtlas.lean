import CardinalityElevenThreeFiveCert0
import CardinalityElevenThreeFiveCert1
import CardinalityElevenThreeFiveCert2
import CardinalityElevenThreeFiveCert3
import CardinalityElevenThreeFiveCert4
import CardinalityElevenThreeFiveCert5
import CardinalityElevenThreeFiveCert6
import CardinalityElevenThreeFiveCert7
import CardinalityElevenThreeFiveCert8
import CardinalityElevenThreeFiveCert9
import CardinalityElevenThreeFiveCert10
import CardinalityElevenThreeFiveCert11
import CardinalityElevenThreeFiveCert12
import CardinalityElevenThreeFiveCert13
import CardinalityElevenThreeFiveCert14
import CardinalityElevenThreeFiveCert15
import CardinalityElevenThreeFiveCert16
import CardinalityElevenThreeFiveCert17
import CardinalityElevenThreeFiveCert18
import CardinalityElevenThreeFiveCert19
import CardinalityElevenThreeFiveCert20
import CardinalityElevenThreeFiveCert21
import CardinalityElevenThreeFiveCert22
import CardinalityElevenThreeFiveCert23
import CardinalityElevenThreeFiveCert24
import CardinalityElevenThreeFiveCert25
import CardinalityElevenThreeFiveCert26
import CardinalityElevenThreeFiveCert27
import CardinalityElevenThreeFiveCert28
import CardinalityElevenThreeFiveCert29
import CardinalityElevenThreeFiveCert30
import CardinalityElevenThreeFiveCert31
import CardinalityElevenThreeFiveCert32
import CardinalityElevenThreeFiveCert33
import CardinalityElevenThreeFiveCert34

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 42000
set_option maxHeartbeats 14000000
def triFiveCerts : List (Σ p : TriFiveProfile, TriFiveCertified p) := [
  ⟨triFiveKey0,triFiveCert0⟩,
  ⟨triFiveKey1,triFiveCert1⟩,
  ⟨triFiveKey2,triFiveCert2⟩,
  ⟨triFiveKey3,triFiveCert3⟩,
  ⟨triFiveKey4,triFiveCert4⟩,
  ⟨triFiveKey5,triFiveCert5⟩,
  ⟨triFiveKey6,triFiveCert6⟩,
  ⟨triFiveKey7,triFiveCert7⟩,
  ⟨triFiveKey8,triFiveCert8⟩,
  ⟨triFiveKey9,triFiveCert9⟩,
  ⟨triFiveKey10,triFiveCert10⟩,
  ⟨triFiveKey11,triFiveCert11⟩,
  ⟨triFiveKey12,triFiveCert12⟩,
  ⟨triFiveKey13,triFiveCert13⟩,
  ⟨triFiveKey14,triFiveCert14⟩,
  ⟨triFiveKey15,triFiveCert15⟩,
  ⟨triFiveKey16,triFiveCert16⟩,
  ⟨triFiveKey17,triFiveCert17⟩,
  ⟨triFiveKey18,triFiveCert18⟩,
  ⟨triFiveKey19,triFiveCert19⟩,
  ⟨triFiveKey20,triFiveCert20⟩,
  ⟨triFiveKey21,triFiveCert21⟩,
  ⟨triFiveKey22,triFiveCert22⟩,
  ⟨triFiveKey23,triFiveCert23⟩,
  ⟨triFiveKey24,triFiveCert24⟩,
  ⟨triFiveKey25,triFiveCert25⟩,
  ⟨triFiveKey26,triFiveCert26⟩,
  ⟨triFiveKey27,triFiveCert27⟩,
  ⟨triFiveKey28,triFiveCert28⟩,
  ⟨triFiveKey29,triFiveCert29⟩,
  ⟨triFiveKey30,triFiveCert30⟩,
  ⟨triFiveKey31,triFiveCert31⟩,
  ⟨triFiveKey32,triFiveCert32⟩,
  ⟨triFiveKey33,triFiveCert33⟩,
  ⟨triFiveKey34,triFiveCert34⟩
]
theorem triFiveAtlas_covered :
    ∀ a∈List.range 5, ∀ b∈List.range 5, ∀ c∈List.range 5, ∀ d∈List.range 5,
      (⟨a,b,c,d⟩ : TriFiveProfile).valid →
      (⟨a,b,c,d⟩ : TriFiveProfile)∈triFiveCerts.map Sigma.fst := by decide +kernel

theorem triFiveAtlas_cert (p : TriFiveProfile) (valid : p.valid) : Nonempty (TriFiveCertified p) := by
  have a := valid.1
  have b := valid.2.1
  have c := valid.2.2.1
  obtain ⟨A,qa,e⟩ := List.mem_map.mp (triFiveAtlas_covered
    p.ab (List.mem_range.mpr (by omega)) p.ac (List.mem_range.mpr (by omega))
    p.bc (List.mem_range.mpr (by omega)) p.abc (List.mem_range.mpr (by omega)) valid)
  have e' : A.1=p := e
  exact ⟨e' ▸ A.2⟩

#print axioms triFiveAtlas_cert
end UnionClosedBoundary.FiniteMask
