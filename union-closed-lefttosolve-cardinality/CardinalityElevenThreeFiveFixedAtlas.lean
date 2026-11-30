import CardinalityElevenThreeFiveFixed0
import CardinalityElevenThreeFiveFixed1
import CardinalityElevenThreeFiveFixed2
import CardinalityElevenThreeFiveFixed3
import CardinalityElevenThreeFiveFixed4
import CardinalityElevenThreeFiveFixed5
import CardinalityElevenThreeFiveFixed6
import CardinalityElevenThreeFiveFixed7
import CardinalityElevenThreeFiveFixed8
import CardinalityElevenThreeFiveFixed9
import CardinalityElevenThreeFiveFixed10
import CardinalityElevenThreeFiveFixed11
import CardinalityElevenThreeFiveFixed12
import CardinalityElevenThreeFiveFixed13
import CardinalityElevenThreeFiveFixed14
import CardinalityElevenThreeFiveFixed15
import CardinalityElevenThreeFiveFixed16
import CardinalityElevenThreeFiveFixed17
import CardinalityElevenThreeFiveFixed18
import CardinalityElevenThreeFiveFixed19
import CardinalityElevenThreeFiveFixed20
import CardinalityElevenThreeFiveFixed21
import CardinalityElevenThreeFiveFixed22
import CardinalityElevenThreeFiveFixed23
import CardinalityElevenThreeFiveFixed24
import CardinalityElevenThreeFiveFixed25
import CardinalityElevenThreeFiveFixed26
import CardinalityElevenThreeFiveFixed27
import CardinalityElevenThreeFiveFixed28
import CardinalityElevenThreeFiveFixed29
import CardinalityElevenThreeFiveFixed30
import CardinalityElevenThreeFiveFixed31
import CardinalityElevenThreeFiveFixed32
import CardinalityElevenThreeFiveFixed33
import CardinalityElevenThreeFiveFixed34

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 42000
set_option maxHeartbeats 14000000
def triExactCerts : List (Σ p : TriFiveProfile, TriFixedProof p.masks []) := [
  ⟨triFixedKey0,triExactCert0⟩,
  ⟨triFixedKey1,triExactCert1⟩,
  ⟨triFixedKey2,triExactCert2⟩,
  ⟨triFixedKey3,triExactCert3⟩,
  ⟨triFixedKey4,triExactCert4⟩,
  ⟨triFixedKey5,triExactCert5⟩,
  ⟨triFixedKey6,triExactCert6⟩,
  ⟨triFixedKey7,triExactCert7⟩,
  ⟨triFixedKey8,triExactCert8⟩,
  ⟨triFixedKey9,triExactCert9⟩,
  ⟨triFixedKey10,triExactCert10⟩,
  ⟨triFixedKey11,triExactCert11⟩,
  ⟨triFixedKey12,triExactCert12⟩,
  ⟨triFixedKey13,triExactCert13⟩,
  ⟨triFixedKey14,triExactCert14⟩,
  ⟨triFixedKey15,triExactCert15⟩,
  ⟨triFixedKey16,triExactCert16⟩,
  ⟨triFixedKey17,triExactCert17⟩,
  ⟨triFixedKey18,triExactCert18⟩,
  ⟨triFixedKey19,triExactCert19⟩,
  ⟨triFixedKey20,triExactCert20⟩,
  ⟨triFixedKey21,triExactCert21⟩,
  ⟨triFixedKey22,triExactCert22⟩,
  ⟨triFixedKey23,triExactCert23⟩,
  ⟨triFixedKey24,triExactCert24⟩,
  ⟨triFixedKey25,triExactCert25⟩,
  ⟨triFixedKey26,triExactCert26⟩,
  ⟨triFixedKey27,triExactCert27⟩,
  ⟨triFixedKey28,triExactCert28⟩,
  ⟨triFixedKey29,triExactCert29⟩,
  ⟨triFixedKey30,triExactCert30⟩,
  ⟨triFixedKey31,triExactCert31⟩,
  ⟨triFixedKey32,triExactCert32⟩,
  ⟨triFixedKey33,triExactCert33⟩,
  ⟨triFixedKey34,triExactCert34⟩
]
theorem triExactAtlas_cover :
  ∀ a∈List.range 5, ∀ b∈List.range 5, ∀ c∈List.range 5, ∀ d∈List.range 5,
    (⟨a,b,c,d⟩ : TriFiveProfile).valid →
    (⟨a,b,c,d⟩ : TriFiveProfile)∈triExactCerts.map Sigma.fst := by decide +kernel

theorem triExactAtlas_cert (p : TriFiveProfile) (valid : p.valid) :
    Nonempty (TriFixedProof p.masks []) := by
  have a := valid.1
  have b := valid.2.1
  have c := valid.2.2.1
  obtain ⟨A,_,e⟩ := List.mem_map.mp (triExactAtlas_cover
    p.ab (List.mem_range.mpr (by omega)) p.ac (List.mem_range.mpr (by omega))
    p.bc (List.mem_range.mpr (by omega)) p.abc (List.mem_range.mpr (by omega)) valid)
  have e' : A.1=p := e
  exact ⟨e' ▸ A.2⟩

#print axioms triExactAtlas_cert
end UnionClosedBoundary.FiniteMask
