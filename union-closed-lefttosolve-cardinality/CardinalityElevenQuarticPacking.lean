import CardinalityQuarticsTriplesQuintics

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A packing of four-sets with intersections of size at most two
uses disjoint collections of contained triples. -/
theorem quartic_packing_credit (Q : Finset (Finset V)) (U : Finset V)
    (sup : ∀ A∈Q, A⊆U) (size : ∀ A∈Q, A.card=4)
    (sep : ∀ A∈Q, ∀ B∈Q, A≠B → (A∩B).card≤2) :
    4*Q.card≤U.card.choose 3 := by
  classical
  have dis : (↑Q : Set (Finset V)).PairwiseDisjoint (fun A => A.powersetCard 3) := by
    intro A hA B hB ne
    apply disjoint_left.mpr
    intro T pA pB
    have sA := mem_powersetCard.mp pA
    have sB := mem_powersetCard.mp pB
    have h := card_le_card (subset_inter sA.1 sB.1)
    have k := sep A hA B hB ne
    omega
  have inc : Q.biUnion (fun A => A.powersetCard 3) ⊆ U.powersetCard 3 := by
    intro T t
    obtain ⟨A,aQ,p⟩ := mem_biUnion.mp t
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp p
    exact mem_powersetCard.mpr ⟨sub.trans (sup A aQ),sz⟩
  have h := card_le_card inc
  rw [card_biUnion dis,card_powersetCard] at h
  have e : (∑ A∈Q, (A.powersetCard 3).card) = ∑ _∈Q, (4:ℕ) := by
    apply sum_congr rfl
    intro A aQ
    rw [card_powersetCard,size A aQ]
    decide
  rw [e] at h
  simpa [Nat.mul_comm] using h

/-- On eleven points there are at most four packed quartics containing
any designated pair. The two-point remainders are disjoint. -/
theorem quartic_extensions_of_pair_le_four
    (Q : Finset (Finset V)) (U P : Finset V) (u11 : U.card=11)
    (pU : P⊆U) (p2 : P.card=2)
    (sup : ∀ A∈Q, A⊆U) (size : ∀ A∈Q, A.card=4)
    (sep : ∀ A∈Q, ∀ B∈Q, A≠B → (A∩B).card≤2) :
    (Q.filter (fun A => P⊆A)).card≤4 := by
  classical
  let H := Q.filter fun A => P⊆A
  have dis : (↑H : Set (Finset V)).PairwiseDisjoint (fun A => A\P) := by
    intro A aH B bH ne
    obtain ⟨aQ,pa⟩ := mem_filter.mp (show A∈H from aH)
    obtain ⟨bQ,pb⟩ := mem_filter.mp (show B∈H from bH)
    apply disjoint_left.mpr
    intro x xA xB
    have aa := mem_sdiff.mp xA
    have bb := mem_sdiff.mp xB
    have i : insert x P ⊆ A∩B :=
      insert_subset_iff.mpr ⟨mem_inter.mpr ⟨aa.1,bb.1⟩,subset_inter pa pb⟩
    have h := card_le_card i
    rw [card_insert_of_notMem aa.2,p2] at h
    have k := sep A aQ B bQ ne
    omega
  have inc : H.biUnion (fun A => A\P) ⊆ U\P := by
    intro x hx
    obtain ⟨A,aH,xA⟩ := mem_biUnion.mp hx
    obtain ⟨aQ,_⟩ := mem_filter.mp aH
    obtain ⟨p,q⟩ := mem_sdiff.mp xA
    exact mem_sdiff.mpr ⟨sup A aQ p,q⟩
  have h := card_le_card inc
  rw [card_biUnion dis,card_sdiff_of_subset pU,u11,p2] at h
  have e : (∑ A∈H, (A\P).card) = ∑ _∈H, (2:ℕ) := by
    apply sum_congr rfl
    intro A aH
    obtain ⟨aQ,pa⟩ := mem_filter.mp aH
    rw [card_sdiff_of_subset pa,size A aQ,p2]
  rw [e] at h
  simp at h
  change H.card≤4
  omega

/-- Each quartic has at most eighteen other quartics meeting it in a pair. -/
theorem quartic_two_intersection_degree_le_eighteen
    (Q : Finset (Finset V)) (U A : Finset V) (u11 : U.card=11) (aQ : A∈Q)
    (sup : ∀ B∈Q, B⊆U) (size : ∀ B∈Q, B.card=4)
    (sep : ∀ B∈Q, ∀ C∈Q, B≠C → (B∩C).card≤2) :
    ((Q.erase A).filter (fun B => (A∩B).card=2)).card≤18 := by
  classical
  let K (P : Finset V) := (Q.filter (fun B => P⊆B)).erase A
  have inc : (Q.erase A).filter (fun B => (A∩B).card=2) ⊆
      (A.powersetCard 2).biUnion K := by
    intro B h
    obtain ⟨bq,sz⟩ := mem_filter.mp h
    obtain ⟨ne,bQ⟩ := mem_erase.mp bq
    exact mem_biUnion.mpr ⟨A∩B,mem_powersetCard.mpr ⟨inter_subset_left,sz⟩,
      mem_erase.mpr ⟨ne,mem_filter.mpr ⟨bQ,inter_subset_right⟩⟩⟩
  have localBound (P : Finset V) (m : P∈A.powersetCard 2) : (K P).card≤3 := by
    obtain ⟨pa,p2⟩ := mem_powersetCard.mp m
    have h := quartic_extensions_of_pair_le_four Q U P u11
      (pa.trans (sup A aQ)) p2 sup size sep
    have e : A∈Q.filter (fun B => P⊆B) := mem_filter.mpr ⟨aQ,pa⟩
    unfold K
    rw [card_erase_of_mem e]
    omega
  calc
    ((Q.erase A).filter (fun B => (A∩B).card=2)).card
        ≤ ((A.powersetCard 2).biUnion K).card := card_le_card inc
    _ ≤ ∑ P∈A.powersetCard 2, (K P).card := card_biUnion_le
    _ ≤ ∑ _P∈A.powersetCard 2, (3:ℕ) := sum_le_sum localBound
    _ = 18 := by rw [sum_const,nsmul_eq_mul,card_powersetCard,size A aQ]; decide

#print axioms quartic_packing_credit
#print axioms quartic_two_intersection_degree_le_eighteen
end UnionClosedBoundary
