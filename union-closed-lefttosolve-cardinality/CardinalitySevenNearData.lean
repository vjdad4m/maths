import CardinalitySevenIndividualDeficit
import CardinalitySevenLargeQuotient
import CardinalityFixedUpperTransport
import CardinalityElevenLPFast

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 46000
set_option maxHeartbeats 19000000
set_option synthInstance.maxSize 256

abbrev SevenNearRoute := ℕ × (Fin 4 × MaskRewire 11)

def sevenNearBits : Array ℕ := #[16753531355601502207,16753531355601567742,16753531355601567743,16753531905357381631]
def sevenNearNatural (b : ℕ) : Finset ℕ := (range 64).filter (fun a => b.testBit a=true)
def sevenNearUpper (b : ℕ) : Finset ℕ := (sevenNearNatural b).image (fun a => 1984+a)

def sevenNearFixed (b : ℕ) : List (ℕ×Bool) :=
  ((List.range 64).filter (fun a => !(shapeKnown 11 sevenLargeShape).contains (1984+a))).map
    (fun a => (1984+a,b.testBit a))

def sevenNearSlotMask : ℕ := 32317006071311007300714876688669951960349131524534694890730023959925192560470612538436111131828294819742745875729770474172716381855687942488926380541680633381330100564332798744527547365341665524103763470702845814958660785405425458250360090586654763734843646106362117585756613819848026103119674875065604263617749155708067423299900494790338162712808325248666392640227682299151670247044558433506960686437975617179647010777771654509166308016954228760083736799827799872253644735903965933649568060787844861883725302532621264534919525704901192140205897850958242837987627211303209742464971987749412279296606585525393527728257
theorem sevenNearSlotMask_ok : binaryLPSlots 11 sevenLargeShape sevenNearSlotMask := by decide +kernel

theorem sevenNearFixed_values (b : ℕ) :
    ∀ q∈sevenNearFixed b, q.1.testBit 6=true ∧ (q.1∈sevenNearUpper b ↔ q.2=true) := by
  intro q hq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
  have al := List.mem_range.mp (List.mem_filter.mp ha).1
  have bit : ∀ a : Fin 64, (1984+a.val).testBit 6=true := by decide +kernel
  refine ⟨bit ⟨a,al⟩,?_⟩
  simp only [sevenNearUpper,sevenNearNatural, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨t,⟨_,hb⟩,eq⟩
    obtain rfl : t=a := by omega
    exact hb
  · exact fun hb => ⟨a,⟨al,hb⟩,rfl⟩

def sevenNearEligible (S : Finset ℕ) : Prop :=
  (∑ a∈S,sevenUpperScore 5 a)≤ -200 ∧
    (∀ a∈sevenUpperKnown,a∈S) ∧ (∀ a∈S,∀ b∈S,a|||b∈S)

instance (S : Finset ℕ) : Decidable (sevenNearEligible S) := by
  unfold sevenNearEligible
  infer_instance

def sevenNearRoutes : List SevenNearRoute := [
  (16753531355601567742,(1,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (16753531355601567741,(0,[4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10])),
  (16753531355601567739,(0,[0, 4, 1, 2, 3, 5, 6, 7, 8, 9, 10])),
  (16753531355601567727,(0,[0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10])),
  (16753531355601567487,(0,[0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10])),
  (16753531355601502207,(0,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (16753531905357381631,(3,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])),
  (16753540151694589951,(3,[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10])),
  (16753566539973656575,(3,[0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10])),
  (16753601724345745407,(3,[3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10])),
  (16755783155415252991,(3,[0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10])),
  (16762538554856308735,(3,[0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10])),
  (16771545754111049727,(3,[3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])),
  (16897646543677423615,(3,[0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10])),
  (17041761731753279487,(3,[3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10])),
  (17906452860208414719,(3,[3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10])),
  (16753531355601567743,(2,[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]))]

def sevenNearHasRoute (a : Fin 65) : Prop :=
  sevenNearEligible (sevenDeepToggle 5 a) →
  ∃ r∈sevenNearRoutes, sevenDeepToggle 5 a=sevenNearNatural r.1

instance (a : Fin 65) : Decidable (sevenNearHasRoute a) := by
  unfold sevenNearHasRoute
  infer_instance

theorem sevenNear_route_sound : ∀ r∈sevenNearRoutes,
    shapeOrbitValid sevenLargeShape r.2.2 ∧ rewireFn r.2.2 (6 : Fin 11)=6 ∧
    (sevenNearUpper r.1).image (rewireMask r.2.2)=
       sevenNearUpper sevenNearBits[r.2.1.val] := by decide +kernel

#print axioms sevenNear_route_sound

end UnionClosedBoundary.FiniteMask
