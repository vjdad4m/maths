import CardinalityThreeGeneratorProfiles
import CardinalityMaskTransport
import Mathlib.Data.Fintype.Pi

namespace UnionClosedBoundary
open Finset

/-- The five possible simple graphs formed by deleting a common point
from three distinct generating triples. -/
def commonShapeOrder : Fin 5→ℕ
  | 0 => 4  -- three pairwise intersecting pairs with no common point
  | 1 => 5  -- path of three pairs
  | 2 => 5  -- star of three pairs
  | 3 => 6  -- two intersecting pairs and one disjoint pair
  | _ => 7  -- three pairwise disjoint pairs

def commonShapeGateCount : Fin 5→ℕ
  | 0 => 3
  | 1 => 4
  | 2 => 3
  | 3 => 5
  | _ => 6

def commonShapeMask : Fin 5→Fin 3→ℕ
  | 0,0 => 11 | 0,1 => 13 | 0,_ => 14
  | 1,0 => 26 | 1,1 => 19 | 1,_ => 28
  | 2,0 => 25 | 2,1 => 26 | 2,_ => 28
  | 3,0 => 37 | 3,1 => 38 | 3,_ => 56
  | _,0 => 67 | _,1 => 76 | _,_ => 112

def commonShapePermutation (p : Fin 6) (i : Fin 3) : Fin 3 :=
  ⟨(if p.val<3 then p.val+i.val else p.val+3-i.val)%3,Nat.mod_lt _ (by decide)⟩

def commonShapeRoots (m : Fin 5) (p : Fin 6) (i : Fin 3) : Finset (Fin (commonShapeOrder m)) :=
  decodeSubset (commonShapeOrder m) (commonShapeMask m (commonShapePermutation p i))

def commonShapeGates (m : Fin 5) : Finset (Fin (commonShapeOrder m)) :=
  decodeSubset (commonShapeOrder m) (2^(commonShapeGateCount m)-1)

theorem common_shape_permutation_surjective :
    ∀ q : Fin 6,∀ i : Fin 3,∃ k : Fin 3,commonShapePermutation q k=i := by decide

theorem common_shape_ordered_image (m : Fin 5) (q : Fin 6) :
    (univ:Finset (Fin 3)).image (commonShapeRoots m q) =
      (univ:Finset (Fin 3)).image (fun i => decodeSubset (commonShapeOrder m) (commonShapeMask m i)) := by
  ext A
  constructor
  · intro a
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact mem_image.mpr ⟨commonShapePermutation q i,mem_univ _,rfl⟩
  · intro a
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    obtain ⟨k,eq⟩ := common_shape_permutation_surjective q i
    exact mem_image.mpr ⟨k,mem_univ _,by rw [commonShapeRoots,eq]⟩

abbrev ThreeCountsAdmissible (c : Fin 7→Fin 3) : Prop :=
  0<(c 6).val ∧
  (∀ i : Fin 3, (∑ j∈(univ:Finset (Fin 7)).filter (fun j => (j.val+1).testBit i.val),(c j).val)=3) ∧
  (∀ i j : Fin 3,i≠j → ∃ k : Fin 7,
    (k.val+1).testBit i.val ≠ (k.val+1).testBit j.val ∧ 0<(c k).val)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- There are only seven membership patterns for three generators.
The finite check classifies their integer counts, not ambient sets. -/
theorem classify_three_common_count_patterns :
    ∀ c : Fin 7→Fin 3,ThreeCountsAdmissible c →
      ∃ m : Fin 5,∃ p : Fin 6,∀ j : Fin 7,
        (c j).val=threeRegionCount (commonShapeRoots m p) j := by
  decide

theorem common_shape_uses_all_points (m : Fin 5) :
    ∀ p : Fin 6,∀ x : Fin (commonShapeOrder m),x∈threeSupport (commonShapeRoots m p) := by
  fin_cases m <;> decide

theorem common_shape_private_points (m : Fin 5) :
    ∀ p : Fin 6,∀ x : Fin (commonShapeOrder m),x∉commonShapeGates m →
      ∀ i : Fin 3,x∈commonShapeRoots m p i := by
  fin_cases m <;> decide

theorem admissible_count_of_common_triples
    {V : Type*} [DecidableEq V] (T : Fin 3→Finset V)
    (rank : ∀ i,(T i).card=3) (distinct : Function.Injective T)
    (p : V) (common : ∀ i,p∈T i) :
    ∃ c : Fin 7→Fin 3,ThreeCountsAdmissible c ∧
      ∀ j,(c j).val=threeRegionCount T j := by
  classical
  have pUse : p∈threeSupport T := mem_biUnion.mpr ⟨0,mem_univ _,common 0⟩
  have pCount : threeIncidence T p=7 := by simp [threeIncidence,common]
  have low (j : Fin 7) : threeRegionCount T j<3 := by
    by_contra! big
    obtain ⟨x,xj⟩ : (threeRegion T j).Nonempty := card_pos.mp (by
      change 0<threeRegionCount T j
      omega)
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp (mem_filter.mp xj).1
    have sb : threeRegion T j⊆T i := by
      intro y yj
      exact (threeRegion_member_bit T j i yj).mpr ((threeRegion_member_bit T j i xj).mp xi)
    have full : threeRegion T j=T i := eq_of_subset_of_card_le sb (by rw [rank]; exact big)
    have pj : p∈threeRegion T j := full.symm ▸ common i
    have pv := (mem_filter.mp pj).2
    have eq : j=6 := Fin.ext (by omega)
    subst j
    have fully (k : Fin 3) : threeRegion T 6=T k := by
      apply eq_of_subset_of_card_le _ (by rw [rank]; exact big)
      intro y yj
      refine (threeRegion_member_bit T 6 k yj).mpr ?_
      fin_cases k <;> decide
    exact (by decide : (0:Fin 3)≠1) (distinct ((fully 0).symm.trans (fully 1)))
  let c (j : Fin 7) : Fin 3 := ⟨threeRegionCount T j,low j⟩
  refine ⟨c,⟨?_,?_,?_⟩,fun _ => rfl⟩
  · exact card_pos.mpr (show (threeRegion T 6).Nonempty from ⟨p,mem_filter.mpr ⟨pUse,pCount⟩⟩)
  · intro i
    exact (threeRegion_root_card T i).symm.trans (rank i)
  · intro i j ij
    have differs : ∃ x : V, ¬(x∈T i ↔ x∈T j) := by
      by_contra! same
      exact ij (distinct (Finset.ext same))
    obtain ⟨x,xe⟩ := differs
    have used : x∈threeSupport T := by
      by_cases xi : x∈T i
      · exact mem_biUnion.mpr ⟨i,mem_univ _,xi⟩
      · by_cases xj : x∈T j
        · exact mem_biUnion.mpr ⟨j,mem_univ _,xj⟩
        · exact False.elim (xe (iff_of_false xi xj))
    obtain ⟨k,xk⟩ := threeRegion_exists T x used
    refine ⟨k,?_,card_pos.mpr ⟨x,xk⟩⟩
    intro same
    have left := threeRegion_member_bit T k i xk
    have right := threeRegion_member_bit T k j xk
    rw [same] at left
    exact xe (left.trans right.symm)

#print axioms classify_three_common_count_patterns
#print axioms admissible_count_of_common_triples
end UnionClosedBoundary
