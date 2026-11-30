import CardinalityElevenQuarticPacking

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- On eleven points, fewer than nineteen four-sets can have constant
pairwise intersection of size two. Opposite pair classes in a fixed
quartic cannot both have several members. -/
theorem card_of_four_two_intersections_le_eighteen
    (Q : Finset (Finset V)) (U : Finset V) (u11 : U.card=11)
    (sub : ∀ A∈Q, A⊆U) (size : ∀ A∈Q, A.card=4)
    (inter : ∀ A∈Q, ∀ B∈Q, A≠B → (A∩B).card=2) : Q.card≤18 := by
  classical
  by_cases emp : Q.Nonempty
  · obtain ⟨A,aQ⟩ := emp
    let K (P : Finset V) := (Q.filter (fun B => P⊆B)).erase A
    let L := A.powersetCard 2
    have l6 : L.card=6 := by rw [card_powersetCard,size A aQ]; decide
    have inc : Q.erase A⊆L.biUnion K := by
      intro B p
      obtain ⟨ne,bQ⟩ := mem_erase.mp p
      have sz := inter A aQ B bQ ne.symm
      exact mem_biUnion.mpr ⟨A∩B,mem_powersetCard.mpr ⟨inter_subset_left,sz⟩,
        mem_erase.mpr ⟨ne,mem_filter.mpr ⟨bQ,inter_subset_right⟩⟩⟩
    have bound (P : Finset V) (pL : P∈L) : (K P).card≤3 := by
      obtain ⟨pa,p2⟩ := mem_powersetCard.mp pL
      have h := quartic_extensions_of_pair_le_four Q U P u11 (pa.trans (sub A aQ)) p2 sub size
        (fun B bQ C cQ ne => (inter B bQ C cQ ne).le)
      have e : A∈Q.filter (fun B => P⊆B) := mem_filter.mpr ⟨aQ,pa⟩
      unfold K
      rw [card_erase_of_mem e]
      omega
    have lne : L.Nonempty := card_pos.mp (by omega)
    obtain ⟨P,pL⟩ := lne
    obtain ⟨pa,p2⟩ := mem_powersetCard.mp pL
    let R := A \ P
    have ra : R⊆A := sdiff_subset
    have r2 : R.card=2 := by rw [card_sdiff_of_subset pa,size A aQ,p2]
    have rL : R∈L := mem_powersetCard.mpr ⟨ra,r2⟩
    have data {T B : Finset V} (ta : T⊆A) (t2 : T.card=2) (bK : B∈K T) :
        B∈Q ∧ A∩B=T ∧ (B\A).card=2 := by
      obtain ⟨ne,bh⟩ := mem_erase.mp bK
      obtain ⟨bQ,tb⟩ := mem_filter.mp bh
      have ai := inter A aQ B bQ ne.symm
      have eq := eq_of_subset_of_card_le (subset_inter ta tb) (by omega)
      refine ⟨bQ,eq.symm,?_⟩
      have k : B\A=B\(A∩B) := by
        ext x
        simp only [mem_sdiff,mem_inter]
        tauto
      rw [k,card_sdiff_of_subset inter_subset_right,size B bQ,ai]
    have thin : ∃ T∈L, (K T).card≤1 := by
      by_cases h : (K R).Nonempty
      · obtain ⟨D,dK⟩ := h
        obtain ⟨dQ,dr,d2⟩ := data ra r2 dK
        refine ⟨P,pL,card_le_one.mpr ?_⟩
        have reconstruct (B : Finset V) (bK : B∈K P) : B=P∪(D\A) := by
          obtain ⟨bQ,bp,b2⟩ := data pa p2 bK
          have ne : B≠D := by
            intro e
            have pd : P=R := bp.symm.trans ((congrArg (fun X => A∩X) e).trans dr)
            have pos : P.Nonempty := card_pos.mp (by omega)
            obtain ⟨x,xp⟩ := pos
            exact (mem_sdiff.mp (pd ▸ xp : x∈R)).2 xp
          have eqInt : (B∩D).card=2 := inter B bQ D dQ ne
          have outside : B∩D⊆(B\A)∩(D\A) := by
            intro x hx
            obtain ⟨xb,xd⟩ := mem_inter.mp hx
            have na : x∉A := by
              intro a
              have p : x∈P := bp ▸ mem_inter.mpr ⟨a,xb⟩
              have r : x∈R := dr ▸ mem_inter.mpr ⟨a,xd⟩
              exact (mem_sdiff.mp r).2 p
            exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨xb,na⟩,mem_sdiff.mpr ⟨xd,na⟩⟩
          have b := eq_of_subset_of_card_le
            (outside.trans (inter_subset_left : (B\A)∩(D\A)⊆B\A)) (by omega)
          have d := eq_of_subset_of_card_le
            (outside.trans (inter_subset_right : (B\A)∩(D\A)⊆D\A)) (by omega)
          rw [←d, b, ←bp]
          ext x
          simp only [mem_union,mem_inter,mem_sdiff]
          tauto
        intro B bK C cK
        exact (reconstruct B bK).trans (reconstruct C cK).symm
      · exact ⟨R,rL,by rw [not_nonempty_iff_eq_empty.mp h,card_empty]; decide⟩
    obtain ⟨T,tL,small⟩ := thin
    have k := calc
      (Q.erase A).card ≤ (L.biUnion K).card := card_le_card inc
      _ ≤ ∑ X∈L, (K X).card := card_biUnion_le
    rw [card_erase_of_mem aQ,←sum_erase_add L (fun X => (K X).card) tL] at k
    have er := card_erase_of_mem tL
    have other : (∑ X∈L.erase T, (K X).card) ≤ 3*(L.erase T).card := by
      calc
        _ ≤ ∑ _∈L.erase T, (3:ℕ) := sum_le_sum (fun X xX => bound X (mem_of_mem_erase xX))
        _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.mul_comm]; rfl
    omega
  · rw [not_nonempty_iff_eq_empty.mp emp,card_empty]
    decide

#print axioms card_of_four_two_intersections_le_eighteen
end UnionClosedBoundary
