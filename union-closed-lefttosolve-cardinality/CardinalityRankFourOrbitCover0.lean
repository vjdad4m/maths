import CardinalityRankFourOrbitData

namespace UnionClosedBoundary
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 70000

def rankFourCoverChunk0 : List ℕ := [
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0
  ]

theorem rankFourCoverChecked0 :
    ∀ t∈range 128,(decodeSubset 15 (0+t)).card=8 →
      RankFourCoverMatch (0+t) (rankFourCoverChunk0.getD t 0) := by decide
def rankFourCoverChunk1 : List ℕ := [
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,181896
  ]

theorem rankFourCoverChecked1 :
    ∀ t∈range 128,(decodeSubset 15 (128+t)).card=8 →
      RankFourCoverMatch (128+t) (rankFourCoverChunk1.getD t 0) := by decide
def rankFourCoverChunk2 : List ℕ := [
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,153224
  ]

theorem rankFourCoverChecked2 :
    ∀ t∈range 128,(decodeSubset 15 (256+t)).card=8 →
      RankFourCoverMatch (256+t) (rankFourCoverChunk2.getD t 0) := by decide
def rankFourCoverChunk3 : List ℕ := [
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,120968,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,88264,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,181889,
  0,0,0,0,0,0,0,153217,
  0,0,0,120961,0,88257,444040,0
  ]

theorem rankFourCoverChecked3 :
    ∀ t∈range 128,(decodeSubset 15 (384+t)).card=8 →
      RankFourCoverMatch (384+t) (rankFourCoverChunk3.getD t 0) := by decide
def rankFourCoverChunk4 : List ℕ := [
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,706184
  ]

theorem rankFourCoverChecked4 :
    ∀ t∈range 128,(decodeSubset 15 (512+t)).card=8 →
      RankFourCoverMatch (512+t) (rankFourCoverChunk4.getD t 0) := by decide
def rankFourCoverChunk5 : List ℕ := [
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,968328,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,967880,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,1230472,
  0,0,0,0,0,0,0,1492616,
  0,0,0,1754760,0,1754312,2016904,0
  ]

theorem rankFourCoverChecked5 :
    ∀ t∈range 128,(decodeSubset 15 (640+t)).card=8 →
      RankFourCoverMatch (640+t) (rankFourCoverChunk5.getD t 0) := by decide
def rankFourCoverChunk6 : List ℕ := [
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,939656,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,939208,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,1463944,
  0,0,0,0,0,0,0,1201800,
  0,0,0,1726088,0,1725640,1988232,0
  ]

theorem rankFourCoverChecked6 :
    ∀ t∈range 128,(decodeSubset 15 (768+t)).card=8 →
      RankFourCoverMatch (768+t) (rankFourCoverChunk6.getD t 0) := by decide
def rankFourCoverChunk7 : List ℕ := [
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,2279048,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,1754753,
  0,0,0,0,0,0,0,1726081,
  0,0,0,2541192,0,2803336,3065480,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,1754305,
  0,0,0,0,0,0,0,1725633,
  0,0,0,2802888,0,2540744,3065032,0,
  0,0,0,0,0,0,0,706177,
  0,0,0,968321,0,967873,2016897,0,
  0,0,0,939649,0,939201,1988225,0,
  0,2279041,3065473,0,3065025,0,0,0
  ]

theorem rankFourCoverChecked7 :
    ∀ t∈range 128,(decodeSubset 15 (896+t)).card=8 →
      RankFourCoverMatch (896+t) (rankFourCoverChunk7.getD t 0) := by decide
def rankFourCoverChunk8 : List ℕ := [
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,964744
  ]

theorem rankFourCoverChecked8 :
    ∀ t∈range 128,(decodeSubset 15 (1024+t)).card=8 →
      RankFourCoverMatch (1024+t) (rankFourCoverChunk8.getD t 0) := by decide
def rankFourCoverChunk9 : List ℕ := [
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,702600,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,963848,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,1226888,
  0,0,0,0,0,0,0,1751176,
  0,0,0,1489032,0,1750280,2013320,0
  ]

theorem rankFourCoverChecked9 :
    ∀ t∈range 128,(decodeSubset 15 (1152+t)).card=8 →
      RankFourCoverMatch (1152+t) (rankFourCoverChunk9.getD t 0) := by decide
def rankFourCoverChunk10 : List ℕ := [
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,907400,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,2275464,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,1751169,
  0,0,0,0,0,0,0,2537608,
  0,0,0,1693825,0,2799752,3061896,0
  ]

theorem rankFourCoverChecked10 :
    ∀ t∈range 128,(decodeSubset 15 (1280+t)).card=8 →
      RankFourCoverMatch (1280+t) (rankFourCoverChunk10.getD t 0) := by decide
def rankFourCoverChunk11 : List ℕ := [
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,906504,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,1431688,
  0,0,0,0,0,0,0,1693832,
  0,0,0,1169544,0,1692936,1955976,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,1750273,
  0,0,0,0,0,0,0,2798856,
  0,0,0,1692929,0,2536712,3061000,0,
  0,0,0,0,0,0,0,964737,
  0,0,0,702593,0,963841,2013313,0,
  0,0,0,907393,0,2275457,3061889,0,
  0,906497,1955969,0,3060993,0,0,0
  ]

theorem rankFourCoverChecked11 :
    ∀ t∈range 128,(decodeSubset 15 (1408+t)).card=8 →
      RankFourCoverMatch (1408+t) (rankFourCoverChunk11.getD t 0) := by decide
def rankFourCoverChunk12 : List ℕ := [
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,181840,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,967376,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,1230416,
  0,0,0,0,0,0,0,1492560,
  0,0,0,1754704,0,2016848,1753808,0
  ]

theorem rankFourCoverChecked12 :
    ∀ t∈range 128,(decodeSubset 15 (1536+t)).card=8 →
      RankFourCoverMatch (1536+t) (rankFourCoverChunk12.getD t 0) := by decide
def rankFourCoverChunk13 : List ℕ := [
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,963344,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,1226832,
  0,0,0,0,0,0,0,1751120,
  0,0,0,1488976,0,2013264,1749776,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,3327624,
  0,0,0,0,0,0,0,3589768,
  0,0,0,3586184,0,3580696,3577112,0,
  0,0,0,0,0,0,0,1230353,
  0,0,0,1226769,0,3327617,3327554,0,
  0,0,0,2505233,0,3851912,3851856,0,
  0,3848328,3848272,0,4114056,0,0,0
  ]

theorem rankFourCoverChecked13 :
    ∀ t∈range 128,(decodeSubset 15 (1664+t)).card=8 →
      RankFourCoverMatch (1664+t) (rankFourCoverChunk13.getD t 0) := by decide
def rankFourCoverChunk14 : List ℕ := [
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,2243152,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,2505296,
  0,0,0,0,0,0,0,1718850,
  0,0,0,1690178,0,3029584,2767440,0,
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,3851905,
  0,0,0,0,0,0,0,3823170,
  0,0,0,4376200,0,4638344,4609616,0,
  0,0,0,0,0,0,0,1492497,
  0,0,0,1751057,0,3589761,3851793,0,
  0,0,0,1718794,0,3823114,3561026,0,
  0,4372609,4340290,0,4900488,0,0,0
  ]

theorem rankFourCoverChecked14 :
    ∀ t∈range 128,(decodeSubset 15 (1792+t)).card=8 →
      RankFourCoverMatch (1792+t) (rankFourCoverChunk14.getD t 0) := by decide
def rankFourCoverChunk15 : List ℕ := [
  0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,3848321,
  0,0,0,0,0,0,0,4372616,
  0,0,0,3790914,0,4634760,4577360,0,
  0,0,0,0,0,0,0,1754641,
  0,0,0,1488913,0,3586177,3848209,0,
  0,0,0,1690122,0,4376193,4311618,0,
  0,3790858,3528770,0,4896904,0,0,0,
  0,0,0,0,0,0,0,2016785,
  0,0,0,2013201,0,3580185,4114049,0,
  0,0,0,3029521,0,4638337,4900481,0,
  0,4634753,4896897,0,5162632,0,0,0,
  0,0,0,181777,0,966865,1753297,0,
  0,962833,1749265,0,3573017,0,0,0,
  0,2243089,2767377,0,4609553,0,0,0,
  4577297,0,0,0,0,0,0,0
  ]

theorem rankFourCoverChecked15 :
    ∀ t∈range 128,(decodeSubset 15 (1920+t)).card=8 →
      RankFourCoverMatch (1920+t) (rankFourCoverChunk15.getD t 0) := by decide

theorem rankFourCoveredGroup0 (b t : ℕ) (lo : 0≤b) (hi : b<16) (tr : t∈range 128)
    (h : (decodeSubset 15 (128*b+t)).card=8) : ∃ c,RankFourCoverMatch (128*b+t) c := by
  have cases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,rankFourCoverChecked0 t tr h⟩
  · exact ⟨_,rankFourCoverChecked1 t tr h⟩
  · exact ⟨_,rankFourCoverChecked2 t tr h⟩
  · exact ⟨_,rankFourCoverChecked3 t tr h⟩
  · exact ⟨_,rankFourCoverChecked4 t tr h⟩
  · exact ⟨_,rankFourCoverChecked5 t tr h⟩
  · exact ⟨_,rankFourCoverChecked6 t tr h⟩
  · exact ⟨_,rankFourCoverChecked7 t tr h⟩
  · exact ⟨_,rankFourCoverChecked8 t tr h⟩
  · exact ⟨_,rankFourCoverChecked9 t tr h⟩
  · exact ⟨_,rankFourCoverChecked10 t tr h⟩
  · exact ⟨_,rankFourCoverChecked11 t tr h⟩
  · exact ⟨_,rankFourCoverChecked12 t tr h⟩
  · exact ⟨_,rankFourCoverChecked13 t tr h⟩
  · exact ⟨_,rankFourCoverChecked14 t tr h⟩
  · exact ⟨_,rankFourCoverChecked15 t tr h⟩

#print axioms rankFourCoveredGroup0
end UnionClosedBoundary
