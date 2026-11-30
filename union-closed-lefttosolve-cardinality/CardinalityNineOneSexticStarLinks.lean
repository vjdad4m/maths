import CardinalityNineOneSexticRanks
import CardinalityNineNoSexticTripleCore

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 600000 in
/-- A large triple star with a unique six-set has no quartic missing its
center, and at most one pentic can miss it: the sextic minus its center. -/
theorem nine_one_sextic_star_links
    (F : Finset (Finset V)) (U S : Finset V) (x : V) (hU : U.card = 9) (xu : x ∈ U)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (s6 : S.card = 6) (uniq : ∀ A ∈ F, A.card = 6 → A = S)
    (star : ∀ A ∈ F, A.card = 3 → x ∈ A)
    (many : 21 ≤ (F.filter (fun A => A.card = 3)).card)
    (B : Finset V) (hB : B ∈ F)
    (r : B.card = 4 ∨ (B.card = 5 ∧ B ≠ S.erase x)) : x ∈ B := by
  classical
  by_contra! xb
  let W := U.erase x
  let T := F.filter (fun A => A.card = 3)
  let P := T.image (fun A => A.erase x)
  have w8 : W.card = 8 := by rw [card_erase_of_mem xu,hU]
  have bW : B ⊆ W := fun u ub => mem_erase.mpr ⟨fun e => xb (e ▸ ub),hsub _ hB ub⟩
  have pc : P.card = T.card := by
    apply card_image_of_injOn
    intro A ha C hc eq
    obtain ⟨hA,a3⟩ := mem_filter.mp ha
    obtain ⟨hC,c3⟩ := mem_filter.mp hc
    have e : A.erase x = C.erase x := eq
    have isA := insert_erase (star _ hA a3)
    rw [e,insert_erase (star _ hC c3)] at isA
    exact isA.symm
  have p21 : 21 ≤ P.card := by rwa [pc]
  have ends (A : Finset V) (hA : A ∈ T) :
      A.erase x ⊆ W ∧ (A.erase x).card = 2 := by
    obtain ⟨aF,a3⟩ := mem_filter.mp hA
    exact ⟨fun y hy => mem_erase.mpr ⟨(mem_erase.mp hy).1,hsub _ aF (mem_erase.mp hy).2⟩,
      by rw [card_erase_of_mem (star _ aF a3),a3]⟩
  have intEq (A : Finset V) : A.erase x ∩ B = A ∩ B := by
    ext y
    simp only [mem_inter,mem_erase]
    constructor
    · rintro ⟨⟨_,hA⟩,hB⟩
      exact ⟨hA,hB⟩
    · rintro ⟨hA,hB⟩
      exact ⟨⟨fun e => xb (e ▸ hB),hA⟩,hB⟩
  rcases r with b4|⟨b5,diff⟩
  · let Q := B.powersetCard 2 ∪ (W \ B).powersetCard 2
    have q12 : Q.card ≤ 12 := by
      have q := card_union_le (B.powersetCard 2) ((W \ B).powersetCard 2)
      rw [card_powersetCard,card_powersetCard,b4,card_sdiff_of_subset bW,w8,b4] at q
      exact q
    have cross (C : Finset V) (cF : C ∈ F) (c3 : C.card = 3)
        (c1 : (C.erase x ∩ B).card = 1) : C ∪ B = S := by
      rw [intEq] at c1
      have n := card_union_add_card_inter C B
      exact uniq _ (hu _ cF _ hB) (by omega)
    have small (C : Finset V) (hC : C ∈ T) (n1 : (C.erase x ∩ B).card ≠ 1) :
        C.erase x ∈ Q := by
      obtain ⟨cu,c2⟩ := ends _ hC
      have card := card_le_card (inter_subset_left : C.erase x ∩ B ⊆ C.erase x)
      rcases (show (C.erase x ∩ B).card = 0 ∨ (C.erase x ∩ B).card = 2 by omega) with h|h
      · have co : C.erase x ⊆ W \ B := by
          intro y hy
          refine mem_sdiff.mpr ⟨cu hy,?_⟩
          intro hb
          have m : y ∈ C.erase x ∩ B := mem_inter.mpr ⟨hy,hb⟩
          rw [card_eq_zero.mp h] at m
          exact notMem_empty _ m
        exact mem_union_right _ (mem_powersetCard.mpr ⟨co,c2⟩)
      · have e : C.erase x ∩ B = C.erase x :=
          eq_of_subset_of_card_le inter_subset_left (by omega)
        exact mem_union_left _ (mem_powersetCard.mpr ⟨e ▸ inter_subset_right,c2⟩)
    by_cases some : ∃ C ∈ T, (C.erase x ∩ B).card = 1
    swap
    · have h : P ⊆ Q := by
        intro A aP
        obtain ⟨C,cT,rfl⟩ := mem_image.mp aP
        exact small C cT (fun e => some ⟨C,cT,e⟩)
      exact (by have := card_le_card h; omega)
    obtain ⟨D,dT,di⟩ := some
    obtain ⟨dF,d3⟩ := mem_filter.mp dT
    have dS := cross _ dF d3 di
    have Sx : insert x B ⊆ S := by
      rw [← dS]
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact mem_union_left _ (star _ dF d3)
      · exact mem_union_right _ ha
    have h1 : (S \ insert x B).card = 1 := by
      rw [card_sdiff_of_subset Sx,s6,card_insert_of_notMem xb,b4]
    obtain ⟨y,yE⟩ := card_eq_one.mp h1
    let R := Q ∪ B.image (fun z => ({z,y} : Finset V))
    have R16 : R.card ≤ 16 := by
      have e := card_union_le Q (B.image (fun z => ({z,y} : Finset V)))
      have b := card_image_le (s := B) (f := fun z => ({z,y} : Finset V))
      change R.card ≤ 16
      change R.card ≤ Q.card + (B.image (fun z => ({z,y} : Finset V))).card at e
      omega
    have Psub : P ⊆ R := by
      intro A aP
      obtain ⟨C,cT,rfl⟩ := mem_image.mp aP
      by_cases c1 : (C.erase x ∩ B).card = 1
      swap
      · exact mem_union_left _ (small _ cT c1)
      obtain ⟨cF,c3⟩ := mem_filter.mp cT
      have cS := cross _ cF c3 c1
      obtain ⟨z,zI⟩ := card_eq_one.mp c1
      have zi : z ∈ C.erase x ∩ B := zI.symm ▸ mem_singleton_self _
      have ys : y ∈ S \ insert x B := yE.symm ▸ mem_singleton_self _
      obtain ⟨yS,yn⟩ := mem_sdiff.mp ys
      have ynx : y ≠ x := fun h => yn (h ▸ mem_insert_self _ _)
      have ynB : y ∉ B := fun h => yn (mem_insert_of_mem h)
      have yC : y ∈ C := (mem_union.mp (cS.symm ▸ yS)).resolve_right ynB
      have zi' := (mem_inter.mp zi)
      have e : ({z,y} : Finset V) ⊆ C.erase x := by
        intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact zi'.1
        · rw [mem_singleton.mp ha]
          exact mem_erase.mpr ⟨ynx,yC⟩
      have f : ({z,y} : Finset V) = C.erase x := eq_of_subset_of_card_le e (by
        have zn : z ≠ y := fun eq => ynB (eq ▸ zi'.2)
        rw [(ends _ cT).2,card_insert_of_notMem (by simp [zn]),card_singleton])
      exact mem_union_right _ (mem_image.mpr ⟨z,zi'.2,f⟩)
    have p := card_le_card Psub
    omega
  · have s : P ⊆ W.powersetCard 2 \ B.powersetCard 2 := by
      intro A hA
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hA
      obtain ⟨cF,c3⟩ := mem_filter.mp hC
      obtain ⟨cu,c2⟩ := ends _ hC
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨cu,c2⟩,?_⟩
      intro hh
      have cc := (mem_powersetCard.mp hh).1
      have d : (C.erase x ∩ B).card = 2 := by rw [inter_eq_left.mpr cc,c2]
      rw [intEq] at d
      have n := card_union_add_card_inter C B
      have e := uniq _ (hu _ cF _ hB) (by omega)
      have e' : insert x B = S := by
        rw [← e,← insert_erase (star _ cF c3),insert_union,union_eq_right.mpr cc]
      have final : S.erase x = B := by rw [← e',erase_insert xb]
      exact diff final.symm
    have bs : B.powersetCard 2 ⊆ W.powersetCard 2 := by
      intro D hD
      obtain ⟨dd,s⟩ := mem_powersetCard.mp hD
      exact mem_powersetCard.mpr ⟨dd.trans bW,s⟩
    have q := card_le_card s
    rw [card_sdiff_of_subset bs,card_powersetCard,card_powersetCard,w8,b5] at q
    change P.card ≤ 18 at q
    omega

#print axioms nine_one_sextic_star_links
end UnionClosedBoundary
