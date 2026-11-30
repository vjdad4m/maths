import CardinalityGeneratedFamilies
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

theorem generatedFamily_common_point
    (H : Finset (Finset V)) (x : V) (h : ∀ A∈H,x∈A)
    (A : Finset V) (a : A∈generatedFamily H) (hn : A.Nonempty) : x∈A := by
  obtain ⟨S,sH,rfl⟩ := mem_generatedFamily.mp a
  obtain ⟨y,hy⟩ := hn
  obtain ⟨B,bS,_⟩ := mem_biUnion.mp hy
  exact mem_biUnion.mpr ⟨B,bS,h B (sH bS)⟩

private def degThree (G : Finset (Finset V)) (x : V) : ℕ :=
  (G.filter (fun A => x∈A)).card

private theorem incidence_count_three (G : Finset (Finset V)) (U : Finset V)
    (g3 : ∀ A∈G,A.card=3) (sub : ∀ A∈G,A⊆U) :
    (∑ x∈U,degThree G x)=3*G.card := by
  classical
  calc
    _ = ∑ x∈U,∑ A∈G,if x∈A then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro x _
      simp [degThree]
    _ = ∑ A∈G,∑ x∈U,if x∈A then (1:ℕ) else 0 := sum_comm
    _ = ∑ _∈G,(3:ℕ) := by
      apply sum_congr rfl
      intro A a
      have e : U.filter (fun x => x∈A)=A := by
        ext x
        simp only [mem_filter]
        exact ⟨And.right,fun h => ⟨sub A a h,h⟩⟩
      rw [sum_boole,e,g3 A a]; rfl
    _ = _ := by simp [mul_comm]

private theorem score_threeLayer (G : Finset (Finset V)) (x : V)
    (g3 : ∀ A∈G,A.card=3) : score G x=7*(degThree G x:ℤ)-4*(G.card:ℤ) := by
  classical
  unfold score
  calc
    _ = ∑ A∈G, (7*(if x∈A then (1:ℤ) else 0)-4) := by
      apply sum_congr rfl
      intro A a
      by_cases mem : x∈A <;> simp [contribution,mem,g3 A a]
    _ = _ := by
      rw [sum_sub_distrib,←mul_sum]
      simp [degThree,mul_comm]

private theorem balance_threeLayer (G : Finset (Finset V)) (x : V) :
    (∑ A∈G,if x∈A then (1:ℤ) else -1)=2*(degThree G x:ℤ)-(G.card:ℤ) := by
  classical
  calc
    _ = ∑ A∈G, (2*(if x∈A then (1:ℤ) else 0)-1) := by
      apply sum_congr rfl
      intro A _
      by_cases mem : x∈A <;> simp [mem]
    _ = _ := by
      rw [sum_sub_distrib,←mul_sum]
      simp [degThree]

private theorem shapes_of_generated_three_in_four
    (G : Finset (Finset V)) (U : Finset V) (u4 : U.card=4)
    (g3 : ∀ A∈G,A.card=3) (sub : ∀ A∈G,A⊆U)
    (A : Finset V) (a : A∈generatedFamily G) :
    A=∅ ∨ A∈G ∨ A=U := by
  classical
  by_cases e : A=∅
  · exact Or.inl e
  have aU : A⊆U := by
    intro x xA
    obtain ⟨B,b,xB⟩ := mem_biUnion.mp (generatedFamily_support a xA)
    exact sub B b xB
  obtain ⟨S,sG,hA⟩ := mem_generatedFamily.mp a
  obtain ⟨x,xA⟩ := nonempty_iff_ne_empty.mpr e
  obtain ⟨B,b,_⟩ := mem_biUnion.mp (hA.symm ▸ xA)
  have bA : B⊆A := fun y yB => hA ▸ mem_biUnion.mpr ⟨B,b,yB⟩
  have lower := card_le_card bA
  have upper := card_le_card aU
  rw [g3 B (sG b)] at lower
  rw [u4] at upper
  rcases (show A.card=3 ∨ A.card=4 by omega) with a3|a4
  · have q : B=A := eq_of_subset_of_card_le bA (by simp [g3 B (sG b),a3])
    exact Or.inr (Or.inl (q ▸ sG b))
  · exact Or.inr (Or.inr (eq_of_subset_of_card_le aU (by simp [u4,a4])))

/-- On a four-point support, a nonempty collection of triples has a
point which simultaneously witnesses ordinary and weighted balance in
the union-closed family it generates. -/
theorem generated_three_in_four_has_double_witness
    (G : Finset (Finset V)) (U : Finset V) (u4 : U.card=4)
    (g3 : ∀ A∈G,A.card=3) (sub : ∀ A∈G,A⊆U) (ne : G.Nonempty) :
    ∃ x∈U, 0≤score (generatedFamily G) x ∧
      0≤∑ A∈generatedFamily G,if x∈A then (1:ℤ) else -1 := by
  classical
  obtain ⟨x,xU,max⟩ := exists_max_image U (degThree G) (card_pos.mp (by omega))
  have sat := incidence_count_three G U g3 sub
  have bound : (∑ y∈U,degThree G y)≤∑ _∈U,degThree G x :=
    sum_le_sum (fun y yU => max y yU)
  rw [sat,sum_const,u4,nsmul_eq_mul] at bound
  have gc := card_pos.mpr ne
  have weightedG : 1≤score G x := by rw [score_threeLayer _ _ g3]; omega
  have ordinaryG : (1:ℤ)≤∑ A∈G,if x∈A then 1 else -1 := by
    rw [balance_threeLayer]
    omega
  let F := generatedFamily G
  have emptyNot : (∅ : Finset V)∉G := fun m => by simpa using g3 ∅ m
  have fullNot : U∉G := fun m => by have h := g3 U m; omega
  have unequal : (∅ : Finset V)≠U := fun h => by rw [←h] at u4; simp at u4
  have zeroW : contribution x (∅ : Finset V) = -1 := by simp [contribution]
  have fullW : contribution x U=4 := by simp [contribution,xU,u4]
  by_cases full : U∈F
  · have form : F=insert ∅ (insert U G) := by
      ext A
      constructor
      · intro a
        rcases shapes_of_generated_three_in_four G U u4 g3 sub A a with rfl|a|rfl
        · exact mem_insert_self ..
        · exact mem_insert_of_mem (mem_insert_of_mem a)
        · exact mem_insert_of_mem (mem_insert_self ..)
      · simp only [mem_insert]
        rintro (rfl|rfl|h)
        · exact empty_mem_generatedFamily G
        · exact full
        · exact generatedFamily_contains h
    have rootEmpty : (∅ : Finset V)∉insert U G := by simp [unequal,emptyNot]
    refine ⟨x,xU,?_,?_⟩
    · change 0≤score F x
      unfold score
      rw [form,sum_insert rootEmpty,sum_insert fullNot]
      change 0≤contribution x ∅+(contribution x U+score G x)
      rw [zeroW,fullW]
      omega
    · change (0:ℤ)≤∑ A∈F,if x∈A then 1 else -1
      rw [form,sum_insert rootEmpty,sum_insert fullNot]
      simp only [notMem_empty,if_false,if_pos xU]
      omega
  have form : F=insert ∅ G := by
    ext A
    constructor
    · intro a
      rcases shapes_of_generated_three_in_four G U u4 g3 sub A a with rfl|a|rfl
      · exact mem_insert_self ..
      · exact mem_insert_of_mem a
      · exact False.elim (full a)
    · simp only [mem_insert]
      rintro (rfl|a)
      · exact empty_mem_generatedFamily G
      · exact generatedFamily_contains a
  refine ⟨x,xU,?_,?_⟩
  · change 0≤score F x
    unfold score
    rw [form,sum_insert emptyNot]
    change 0≤contribution x ∅+score G x
    rw [zeroW]
    omega
  · change (0:ℤ)≤∑ A∈F,if x∈A then 1 else -1
    rw [form,sum_insert emptyNot]
    simp only [notMem_empty,if_false]
    omega

#print axioms generated_three_in_four_has_double_witness
end UnionClosedBoundary
