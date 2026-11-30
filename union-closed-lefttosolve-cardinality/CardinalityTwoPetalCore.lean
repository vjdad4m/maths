import CardinalityEvenHubBudget
import CardinalityGeneratedFamilies
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 1200000 in
/-- Two one-point petals on a private nonempty core force a witness
among the petals, even with arbitrary exterior overlap at both petals. -/
theorem cardinalityWeighted_two_petal_private_core
    (F : Finset (Finset V)) (K : Finset V) (x y : V) (xy : x≠y)
    (xK : x∉K) (yK : y∉K) (kN : K.Nonempty)
    (left : insert x K∈F) (right : insert y K∈F)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (privateCore : ∀ A∈F, (A∩K).Nonempty → K⊆A ∧ (x∈A ∨ y∈A)) :
    ∃ z∈({x,y}:Finset V),0≤score F z := by
  classical
  let G : Finset V := {x,y}
  let T := K∪G
  have gc : G.card=2 := by simp [G,xy,card_insert_of_notMem]
  have sep : Disjoint K G := by
    apply disjoint_left.mpr
    intro v vk vg
    simp only [G,mem_insert,mem_singleton] at vg
    rcases vg with rfl|rfl
    · exact xK vk
    · exact yK vk
  have tF : T∈F := by
    have e : insert x K∪insert y K=T := by
      ext v
      simp only [mem_union,mem_insert,mem_singleton,G,T]
      tauto
    exact e ▸ cl _ left _ right
  have tc : 3≤T.card := by
    change 3≤(K∪G).card
    rw [card_union_of_disjoint sep,gc]
    have h := card_pos.mpr kN
    omega
  apply cardinalityWeighted_even_hub_budget F T G 1 (by decide) (by simpa using gc)
    subset_union_right tF cl
  · intro A a ht
    have hit : (A∩G).Nonempty := by
      obtain ⟨v,h⟩ := ht
      obtain ⟨va,vt⟩ := mem_inter.mp h
      rcases mem_union.mp vt with vk|vg
      · rcases (privateCore A a ⟨v,mem_inter.mpr ⟨va,vk⟩⟩).2 with hx|hy
        · exact ⟨x,mem_inter.mpr ⟨hx,by simp [G]⟩⟩
        · exact ⟨y,mem_inter.mpr ⟨hy,by simp [G]⟩⟩
      · exact ⟨v,mem_inter.mpr ⟨va,vg⟩⟩
    exact card_pos.mpr hit
  · intro B _
    let L := (completionFiber F T B).filter (fun A => (A∩G).card=1)
    let box := G.powersetCard 1 ×ˢ (univ:Finset Bool)
    let code (A : Finset V) : Finset V × Bool := (A∩G,decide (K⊆A))
    have path : ∀ A∈L,code A∈box := by
      intro A a
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,(mem_filter.mp a).2⟩,mem_univ _⟩
    have coreTrace (A : Finset V) (a : A∈F) :
        A∩K=if K⊆A then K else ∅ := by
      by_cases sub : K⊆A
      · simp [inter_eq_right.mpr sub,sub]
      · rw [if_neg sub]
        apply eq_empty_iff_forall_notMem.mpr
        intro v h
        exact sub (privateCore A a ⟨v,h⟩).1
    have inj : Set.InjOn code (↑L : Set (Finset V)) := by
      intro A a C c e
      obtain ⟨af,ab⟩ := mem_filter.mp (mem_filter.mp a).1
      obtain ⟨cf,cb⟩ := mem_filter.mp (mem_filter.mp c).1
      have gates : A∩G=C∩G := congrArg Prod.fst e
      have bits : decide (K⊆A)=decide (K⊆C) := congrArg Prod.snd e
      have iffSub : K⊆A ↔ K⊆C := by
        by_cases ka : K⊆A <;> by_cases kc : K⊆C <;> simp_all
      have cores : A∩K=C∩K := by
        rw [coreTrace A af,coreTrace C cf]
        by_cases ka : K⊆A
        · simp [ka,iffSub.mp ka]
        · have kc : ¬K⊆C := fun h => ka (iffSub.mpr h)
          rw [if_neg ka,if_neg kc]
      have sameOut : A\T=C\T := by
        ext v
        have m : v∈A∪T ↔ v∈C∪T := by rw [ab,cb]
        simp only [mem_sdiff,mem_union] at m ⊢
        tauto
      have sameIn : A∩T=C∩T := by
        ext v
        have k : v∈A∩K ↔ v∈C∩K := by rw [cores]
        have g : v∈A∩G ↔ v∈C∩G := by rw [gates]
        simp only [T,mem_union,mem_inter] at k g ⊢
        tauto
      calc
        A = (A\T)∪(A∩T) := (sdiff_union_inter A T).symm
        _ = (C\T)∪(C∩T) := by rw [sameOut,sameIn]
        _ = C := sdiff_union_inter C T
    have count : L.card≤box.card := card_le_card_of_injOn code path inj
    have bc : box.card=4 := by
      unfold box
      rw [card_product,card_powersetCard,gc]
      decide
    rw [bc] at count
    change L.card+2≤2*T.card
    omega

/-- In a generating system only the two petals may meet the private
core. There is no condition on how the other generators use the gates. -/
theorem generated_two_petal_private_core
    (H : Finset (Finset V)) (K : Finset V) (x y : V) (xy : x≠y)
    (xK : x∉K) (yK : y∉K) (kN : K.Nonempty)
    (left : insert x K∈H) (right : insert y K∈H)
    (others : ∀ A∈H,A≠insert x K → A≠insert y K → Disjoint A K) :
    ∃ z∈({x,y}:Finset V),0≤score (generatedFamily H) z := by
  apply cardinalityWeighted_two_petal_private_core (generatedFamily H) K x y xy xK yK kN
    (generatedFamily_contains left) (generatedFamily_contains right) (generatedFamily_closed H)
  intro A a p
  obtain ⟨S,sH,rfl⟩ := mem_generatedFamily.mp a
  obtain ⟨v,h⟩ := p
  obtain ⟨vs,vk⟩ := mem_inter.mp h
  obtain ⟨P,pS,vP⟩ := mem_biUnion.mp vs
  by_cases l : P=insert x K
  · subst P
    exact ⟨fun z zk => mem_biUnion.mpr ⟨_,pS,mem_insert_of_mem zk⟩,
      Or.inl (mem_biUnion.mpr ⟨_,pS,mem_insert_self _ _⟩)⟩
  by_cases r : P=insert y K
  · subst P
    exact ⟨fun z zk => mem_biUnion.mpr ⟨_,pS,mem_insert_of_mem zk⟩,
      Or.inr (mem_biUnion.mpr ⟨_,pS,mem_insert_self _ _⟩)⟩
  exact False.elim (disjoint_left.mp (others P (sH pS) l r) vP vk)

#print axioms cardinalityWeighted_two_petal_private_core
#print axioms generated_two_petal_private_core
end UnionClosedBoundary
