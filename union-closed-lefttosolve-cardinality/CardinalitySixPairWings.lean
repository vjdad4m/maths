import CardinalitySixPairDeficit

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def sixPairWing (right : Bool) : Finset ℕ :=
  sixPairOptional.filter (fun a => a.testBit (if right then 4 else 3)=true)

def sixPairWingUp (W T : Finset ℕ) : Prop :=
  ∀ a∈T, ∀ b∈W, a|||b=b → b∈T

instance (W T : Finset ℕ) : Decidable (sixPairWingUp W T) := by
  unfold sixPairWingUp
  infer_instance

def sixPairWingChoices (right : Bool) : List (Finset ℕ) :=
  if right then [∅, {19}, {21}, {22}, {19, 21}, {19, 22}, {21, 22}, {17, 19, 21}, {18, 19, 22}, {19, 21, 22}, {20, 21, 22}, {17, 19, 21, 22}, {18, 19, 21, 22}, {19, 20, 21, 22}, {17, 18, 19, 21, 22}, {17, 19, 20, 21, 22}, {18, 19, 20, 21, 22}, {17, 18, 19, 20, 21, 22}, {16, 17, 18, 19, 20, 21, 22}] else [∅, {11}, {13}, {14}, {11, 13}, {11, 14}, {13, 14}, {9, 11, 13}, {10, 11, 14}, {11, 13, 14}, {12, 13, 14}, {9, 11, 13, 14}, {10, 11, 13, 14}, {11, 12, 13, 14}, {9, 10, 11, 13, 14}, {9, 11, 12, 13, 14}, {10, 11, 12, 13, 14}, {9, 10, 11, 12, 13, 14}, {8, 9, 10, 11, 12, 13, 14}]

private theorem sixPairWingCover : ∀ right : Bool, ∀ T∈(sixPairWing right).powerset,
    sixPairWingUp (sixPairWing right) T → T∈sixPairWingChoices right := by
  decide +kernel

private theorem sixPairWing_low_union : ∀ right : Bool, ∀ a∈sixPairWing right,
    ∀ b∈sixPairWing right, a|||b=b → b%8∈sixPairBase ∧ a|||(b%8)=b := by
  decide +kernel

private theorem sixPairWing_partition : ∀ a∈sixPairOptional,
    a∈sixPairWing false ∨ a∈sixPairWing true := by decide +kernel

/-- The strong pair reduction leaves two small upward-closed wings. -/
theorem sixPair_wing_cover (S : Finset ℕ)
    (hu : ∀ a∈S, ∀ b∈S,a|||b∈S)
    (base : sixPairBase⊆S) (dom : S⊆sixPairDomain) :
    ∃ L∈sixPairWingChoices false, ∃ R∈sixPairWingChoices true,
      S=sixPairBase ∪ L ∪ R := by
  let W (right : Bool) := S ∩ sixPairWing right
  have allowed (r : Bool) : W r∈sixPairWingChoices r := by
    refine sixPairWingCover _ _ (mem_powerset.mpr inter_subset_right) ?_
    intro a am b bw le
    obtain ⟨aS,aw⟩ := mem_inter.mp am
    obtain ⟨bl,e⟩ := sixPairWing_low_union r a aw b bw le
    exact mem_inter.mpr ⟨e ▸ hu a aS _ (base bl),bw⟩
  refine ⟨W false,allowed false,W true,allowed true,?_⟩
  ext a
  constructor
  · intro aS
    rcases mem_union.mp (dom aS) with b|p
    · exact mem_union_left _ (mem_union_left _ b)
    rcases sixPairWing_partition a p with l|r
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨aS,l⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨aS,r⟩)
  · intro aS
    rcases mem_union.mp aS with l|r
    · exact (mem_union.mp l).elim (fun h => base h) (fun w => (mem_inter.mp w).1)
    · exact (mem_inter.mp r).1

#print axioms sixPair_wing_cover
end UnionClosedBoundary.FiniteMask
