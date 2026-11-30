import CardinalityStableBoardTransport

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pairedPetalSeeds : Finset (Finset (Fin 5)) :=
  {{0,1,2},{0,3,4}}

private def pairedPetalBoard : Finset ℕ :=
  {0,2,4,6,7,8,10,12,14,15,16,18,20,22,23,24,25,26,27,28,29,30,31}
private def pairedPetalMoves : Finset ℕ := {0,7,25,31}

def pairedPetalWeights (i : Fin 5) : ℕ := if i=0 then 0 else 1

/-- A missing pair or empty trace pays into the full trace; the
four singleton traces pay into their distinct opposite-pair
extensions. This small deterministic table expresses that charge. -/
private def pairedPetalOrdinaryCredits : Finset (LocalCreditEdge ℕ) :=
  {⟨0,31,4⟩,⟨2,27,2⟩,⟨4,29,2⟩,⟨8,15,2⟩,⟨16,23,2⟩}
private def pairedPetalWeightedCredits : Finset (LocalCreditEdge ℕ) :=
  {⟨0,31,4⟩,⟨2,27,5⟩,⟨4,29,5⟩,⟨8,15,5⟩,⟨16,23,5⟩,
   ⟨6,31,2⟩,⟨10,31,2⟩,⟨12,31,2⟩,⟨18,31,2⟩,⟨20,31,2⟩,⟨24,31,2⟩,
   ⟨7,31,2⟩,⟨25,31,2⟩}

private theorem paired_petals_moves :
    generatedFamily pairedPetalSeeds=pairedPetalMoves.image (decodeSubset 5) := by decide

private theorem paired_petals_allowed :
    ∀ A : Finset (Fin 5), (0∈A → ({1,2}:Finset (Fin 5))⊆A ∨ ({3,4}:Finset (Fin 5))⊆A) →
      A∈pairedPetalBoard.image (decodeSubset 5) := by decide

private theorem paired_petals_score_law
    (J : Finset (Finset (Fin 5))) (sub : J⊆pairedPetalBoard.image (decodeSubset 5))
    (one : ∀ A∈J,∀ C∈pairedPetalSeeds,A∪C∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic pairedPetalWeights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary pairedPetalWeights A) := by
  have st : ∀ A∈J,∀ b∈pairedPetalMoves,A∪decodeSubset 5 b∈J := by
    intro A a b bm
    apply stable_trace_generated J pairedPetalSeeds one A a
    rw [paired_petals_moves]
    exact mem_image_of_mem _ bm
  exact ⟨stable_board_sparse_budget 5 pairedPetalBoard pairedPetalMoves
    (maskWeightedIntrinsic pairedPetalWeights) (by decide) pairedPetalWeightedCredits
    (by decide) (by decide) (by decide) (by decide) J sub st,
    stable_board_sparse_budget 5 pairedPetalBoard pairedPetalMoves
    (maskWeightedOrdinary pairedPetalWeights) (by decide) pairedPetalOrdinaryCredits
    (by decide) (by decide) (by decide) (by decide) J sub st⟩

variable {V : Type*} [DecidableEq V]

/-- One nonempty private core and two disjoint two-block petals
force a weighted witness. The two blocks of either petal may occur
separately outside the core. All five blocks may have any size. -/
theorem cardinalityWeighted_private_core_two_paired_petals
    (F : Finset (Finset V)) (B : Fin 5→Finset V) (rep : Fin 5→V)
    (repIn : ∀ i,rep i∈B i)
    (dis : (Set.univ : Set (Fin 5)).PairwiseDisjoint B)
    (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (tied : ∀ A∈F,∀ i,(rep i∈A→B i⊆A) ∧ (rep i∉A→Disjoint A (B i)))
    (forced : ∀ I∈pairedPetalSeeds,I.biUnion B∈F)
    (guard : ∀ A∈F,rep 0∈A →
      (rep 1∈A ∧ rep 2∈A) ∨ (rep 3∈A ∧ rep 4∈A)) :
    ∃ i : Fin 5,0≤score F (rep i) := by
  apply weighted_witness_from_forced_tied_blocks_of_board F B rep repIn dis
    pairedPetalSeeds (pairedPetalBoard.image (decodeSubset 5)) pairedPetalWeights 1 (by decide)
    cl tied forced
  · intro A a
    apply paired_petals_allowed
    intro h
    have r := guard A a ((mem_filter.mp h).2)
    rcases r with ⟨r1,r2⟩|⟨r3,r4⟩
    · exact Or.inl (insert_subset (mem_filter.mpr ⟨mem_univ _,r1⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,r2⟩)))
    · exact Or.inr (insert_subset (mem_filter.mpr ⟨mem_univ _,r3⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,r4⟩)))
  · intro J s _ one
    exact paired_petals_score_law J s one

#print axioms cardinalityWeighted_private_core_two_paired_petals
end UnionClosedBoundary
