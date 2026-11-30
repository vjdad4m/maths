import CardinalityEightSexticCoverage

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- If a triple is not contained in any six-set of an eight-point union-closed
family, there are at most thirteen triples. Relative to that triple, at most
two singleton traces and two disjoint two-point traces are possible. -/
theorem eight_uncovered_triple_cap
    (F : Finset (Finset V)) (U P : Finset V) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hP : P ∈ F) (hP3 : P.card = 3) (hPD : ∀ D ∈ F, D.card = 6 → ¬ P ⊆ D) :
    (F.filter (fun A => A.card = 3)).card ≤ 13 := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let tr (A : Finset V) := A \ P
  let R (i : ℕ) := T.filter (fun A => (tr A).card = i)
  let C (i : ℕ) := (R i).image tr
  have trump (A : Finset V) (hA : A ∈ F) : (tr A).card ≠ 3 := by
    intro h
    have h1 := card_sdiff_add_card_inter A P
    have h2 := card_union_add_card_inter A P
    exact hPD _ (hu P hP A hA) (by rw [union_comm]; change (A \ P).card = 3 at h; omega) subset_union_left
  have join (A B : Finset V) : tr (A ∪ B) = tr A ∪ tr B := by ext x; simp [tr]; tauto
  have memR (i : ℕ) (A : Finset V) (ha : A ∈ R i) :
      A ∈ F ∧ A.card = 3 ∧ (tr A).card = i := by
    obtain ⟨ht,hi⟩ := mem_filter.mp ha
    exact ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2,hi⟩
  have memC (i : ℕ) (X : Finset V) (hx : X ∈ C i) :
      X ⊆ U \ P ∧ X.card = i ∧ ∃ A ∈ F, tr A = X := by
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨haF,_,hi⟩ := memR i A ha
    exact ⟨sdiff_subset_sdiff_left _ (hsub _ haF),hi,A,haF,rfl⟩
  have hC1 : (C 1).card ≤ 2 := by
    by_contra! hh
    obtain ⟨X,hX,Y,hY,Z,hZ,hxy,hxz,hyz⟩ := two_lt_card.mp hh
    obtain ⟨_,cX,A,haF,hAX⟩ := memC _ _ hX
    obtain ⟨_,cY,B,hbF,hBY⟩ := memC _ _ hY
    obtain ⟨_,cZ,D,hdF,hDZ⟩ := memC _ _ hZ
    obtain ⟨x,rfl⟩ := card_eq_one.mp cX
    obtain ⟨y,rfl⟩ := card_eq_one.mp cY
    obtain ⟨z,rfl⟩ := card_eq_one.mp cZ
    have e1 : x ≠ y := fun h => hxy (by rw [h])
    have e2 : x ≠ z := fun h => hxz (by rw [h])
    have e3 : y ≠ z := fun h => hyz (by rw [h])
    have hF := hu _ (hu _ haF _ hbF) _ hdF
    apply trump _ hF
    rw [join,join,hAX,hBY,hDZ,singleton_union,union_comm _ {z},singleton_union,
      card_insert_of_notMem (by simp [e2.symm,e3.symm]),card_insert_of_notMem (by simp [e1]),
      card_singleton]
  have hC2 : (C 2).card ≤ 2 := by
    have hdis : ((C 2 : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
      intro X hX Y hY hn
      obtain ⟨_,cX,A,haF,hAX⟩ := memC _ _ hX
      obtain ⟨_,cY,B,hbF,hBY⟩ := memC _ _ hY
      apply disjoint_iff_inter_eq_empty.mpr
      apply card_eq_zero.mp
      have hc := card_union_add_card_inter X Y
      have hbound := card_le_card (inter_subset_left : X ∩ Y ⊆ X)
      have hne : (X ∩ Y).card ≠ 2 := fun hh =>
        hn ((eq_of_subset_of_card_le inter_subset_left (by omega : X.card ≤ (X ∩ Y).card)).symm.trans
          (eq_of_subset_of_card_le inter_subset_right (by omega : Y.card ≤ (X ∩ Y).card)))
      have hnot := trump _ (hu _ haF _ hbF)
      rw [join,hAX,hBY] at hnot
      change (X ∩ Y).card = 0
      omega
    have cov : (C 2).biUnion id ⊆ U \ P := fun z hz => by
      obtain ⟨X,hX,hzX⟩ := mem_biUnion.mp hz
      exact (memC _ _ hX).1 hzX
    have hc := card_le_card cov
    rw [card_biUnion hdis,card_sdiff_of_subset (hsub _ hP),hU,hP3] at hc
    have e : (∑ A ∈ C 2, (id A).card) = (C 2).card * 2 :=
      sum_const_nat (fun A ha => (memC _ _ ha).2.1)
    omega
  have injcap (i : ℕ) : (R i).card ≤ (C i).card * (P.powersetCard (3-i)).card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun A => (tr A, A ∩ P))
    · intro A ha
      obtain ⟨_,ha3,htr⟩ := memR _ _ ha
      have hs := card_sdiff_add_card_inter A P
      have eq : (A ∩ P).card = 3-i := by change (tr A).card + (A ∩ P).card = A.card at hs; omega
      exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_powersetCard.mpr ⟨inter_subset_right,eq⟩⟩
    · intro A _ B _ hh
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      change tr A = tr B at h1
      change A ∩ P = B ∩ P at h2
      have eq (X : Finset V) : tr X ∪ (X ∩ P) = X := sdiff_union_inter _ _
      rw [← eq A,← eq B,h1,h2]
  have cap1 : (R 1).card ≤ 6 := by
    have h := injcap 1
    rw [card_powersetCard,hP3] at h
    change (R 1).card ≤ (C 1).card * 3 at h
    omega
  have cap2 : (R 2).card ≤ 6 := by
    have h := injcap 2
    rw [card_powersetCard,hP3] at h
    change (R 2).card ≤ (C 2).card * 3 at h
    omega
  have cap0 : (R 0).card ≤ 1 := by
    have hh : R 0 ⊆ {P} := by
      intro A ha
      obtain ⟨_,ha3,ha0⟩ := memR _ _ ha
      have hs : A ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp ha0)
      exact mem_singleton.mpr (eq_of_subset_of_card_le hs (by omega))
    exact (card_le_card hh).trans_eq (card_singleton _)
  have cover : T ⊆ R 0 ∪ R 1 ∪ R 2 := by
    intro A ha
    obtain ⟨haF,ha3⟩ := mem_filter.mp ha
    have hNot := trump _ haF
    have hcap := card_le_card (sdiff_subset : tr A ⊆ A)
    change (tr A).card ≤ A.card at hcap
    rcases (show (tr A).card = 0 ∨ (tr A).card = 1 ∨ (tr A).card = 2 by omega) with e|e|e
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,e⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,e⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,e⟩)
  have h := card_le_card cover
  have h1 := card_union_le (R 0 ∪ R 1) (R 2)
  have h2 := card_union_le (R 0) (R 1)
  change T.card ≤ 13
  omega

theorem eight_all_triples_covered_at_fourteen (F : Finset (Finset V)) (U : Finset V)
    (hU : U.card = 8) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (ht : 14 ≤ (F.filter (fun A => A.card = 3)).card) :
    ∀ A ∈ F, A.card = 3 → ∃ D ∈ F, D.card = 6 ∧ A ⊆ D := by
  intro A ha h3
  by_contra! h
  have cap := eight_uncovered_triple_cap F U A hU hsub hu ha h3 h
  omega

#print axioms eight_all_triples_covered_at_fourteen
end UnionClosedBoundary
