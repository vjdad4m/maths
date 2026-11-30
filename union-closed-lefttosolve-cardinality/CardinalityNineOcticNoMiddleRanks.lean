import CardinalityNineDirectCredit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A family of pairwise two-intersecting triples has a common pair, or
all its members are contained in a single four-set. -/
theorem pairwise_two_intersecting_triple_family_shape
    (T : Finset (Finset V))
    (ht : 2 ≤ T.card) (h3 : ∀ A ∈ T, A.card = 3)
    (hip : ∀ A ∈ T, ∀ B ∈ T, 2 ≤ (A ∩ B).card) :
    (∃ P : Finset V, P.card = 2 ∧ ∀ A ∈ T, P ⊆ A) ∨
      ∃ P : Finset V, P.card = 4 ∧ ∀ A ∈ T, A ⊆ P := by
  classical
  obtain ⟨A,hA,B,hB,hne⟩ := one_lt_card.mp (by omega : 1 < T.card)
  let W := A ∪ B
  let K := A ∩ B
  have a3 := h3 _ hA
  have b3 := h3 _ hB
  have k2 : K.card = 2 := by
    have k := card_le_card (inter_subset_left : K ⊆ A)
    have hi := hip _ hA _ hB
    change 2 ≤ K.card at hi
    by_contra! h
    have eA : K = A := eq_of_subset_of_card_le inter_subset_left (by omega)
    have eB : K = B := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (eA.symm.trans eB)
  have w4 : W.card = 4 := by
    have h := card_union_add_card_inter A B
    change W.card + K.card = A.card + B.card at h
    omega
  by_cases all : ∀ C ∈ T, K ⊆ C
  · exact Or.inl ⟨K,k2,all⟩
  right
  push Not at all
  obtain ⟨C,hC,hCK⟩ := all
  have nonContaining (D : Finset V) (hD : D ∈ T) (hKD : ¬ K ⊆ D) : D ⊆ W := by
    intro z hz
    by_contra! hn
    have znA : z ∉ A := fun h => hn (mem_union_left _ h)
    have znB : z ∉ B := fun h => hn (mem_union_right _ h)
    have dcard : (D.erase z).card = 2 := by rw [card_erase_of_mem hz,h3 _ hD]
    have suA : D ∩ A ⊆ D.erase z := by
      intro x hx
      obtain ⟨hd,xa⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun h => znA (h ▸ xa),hd⟩
    have suB : D ∩ B ⊆ D.erase z := by
      intro x hx
      obtain ⟨hd,xb⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun h => znB (h ▸ xb),hd⟩
    have iA := hip _ hD _ hA
    have iB := hip _ hD _ hB
    have eqA : D ∩ A = D.erase z := eq_of_subset_of_card_le suA (by omega)
    have eqB : D ∩ B = D.erase z := eq_of_subset_of_card_le suB (by omega)
    have ss : D.erase z ⊆ K := subset_inter (eqA ▸ inter_subset_right) (eqB ▸ inter_subset_right)
    have eK : D.erase z = K := eq_of_subset_of_card_le ss (by omega)
    exact hKD (eK ▸ erase_subset _ _)
  have cw := nonContaining _ hC hCK
  refine ⟨W,w4,?_⟩
  intro D hD
  by_cases hKD : K ⊆ D
  swap
  · exact nonContaining _ hD hKD
  intro z hz
  by_contra! zn
  have zk : z ∉ K := by
    intro h
    exact zn (mem_union_left _ (mem_inter.mp h).1)
  have ed : D = insert z K := by
    have lo : insert z K ⊆ D := insert_subset hz hKD
    have ci : (insert z K).card = 3 := by rw [card_insert_of_notMem zk,k2]
    exact (eq_of_subset_of_card_le lo (by rw [ci,h3 _ hD])).symm
  have hDC : D ∩ C ⊆ K := by
    intro y hy
    obtain ⟨hD',hC'⟩ := mem_inter.mp hy
    rw [ed,mem_insert] at hD'
    exact hD'.resolve_left (fun e => zn (e ▸ cw hC'))
  have h := hip _ hD _ hC
  have e : D ∩ C = K := eq_of_subset_of_card_le hDC (by omega)
  exact hCK (e ▸ inter_subset_right)

theorem pairwise_two_intersecting_triple_count_nine
    (U : Finset V) (T : Finset (Finset V)) (hU : U.card = 9)
    (h3 : ∀ A ∈ T, A.card = 3) (hsub : ∀ A ∈ T, A ⊆ U)
    (hip : ∀ A ∈ T, ∀ B ∈ T, 2 ≤ (A ∩ B).card) : T.card ≤ 7 := by
  classical
  by_cases hT : 2 ≤ T.card
  swap
  · omega
  rcases pairwise_two_intersecting_triple_family_shape T hT h3 hip with ⟨P,p2,h⟩|⟨P,p4,h⟩
  · have pu : P ⊆ U := by
      obtain ⟨A,hA⟩ := card_pos.mp (by omega : 0 < T.card)
      exact (h _ hA).trans (hsub _ hA)
    have c : (U \ P).card = 7 := by rw [card_sdiff_of_subset pu,hU,p2]
    have q : (T.image (· \ P)).card = T.card := by
      apply card_image_of_injOn
      intro A ha B hb e
      have fa := sdiff_union_of_subset (h _ ha)
      have fb := sdiff_union_of_subset (h _ hb)
      change A \ P = B \ P at e
      rw [e,fb] at fa
      exact fa.symm
    have r : T.image (· \ P) ⊆ (U \ P).powersetCard 1 := by
      intro a ha
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left _ (hsub _ hA),?_⟩
      rw [card_sdiff_of_subset (h _ hA),h3 _ hA,p2]
    have v := card_le_card r
    rw [q,card_powersetCard,c] at v
    exact v
  · have hT' : T ⊆ P.powersetCard 3 := fun A ha => mem_powersetCard.mpr ⟨h _ ha,h3 _ ha⟩
    have h := card_le_card hT'
    rw [card_powersetCard,p4] at h
    exact h.trans (by decide)

/-- At least one octic and no five-, six- or seven-element member. The
largest lower ranks are forced into two-intersecting triples and disjoint
quartics, so their total debit is below the octic and top credit. -/
theorem cardinalityWeighted_nine_octic_no_five_six_seven
    (F : Finset (Finset V)) (U O : Finset V) (htop : U ∈ F) (hU : U.card = 9)
    (hO : O ∈ F) (o8 : O.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (noMid : ∀ A ∈ F, A.card ≤ 4 ∨ 8 ≤ A.card) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  have t7 : T.card ≤ 7 := by
    apply pairwise_two_intersecting_triple_count_nine U T hU
      (fun A ha => (mem_filter.mp ha).2) (fun A ha => hsub _ (mem_filter.mp ha).1)
    intro A ha B hb
    obtain ⟨ha,a3⟩ := mem_filter.mp ha
    obtain ⟨hb,b3⟩ := mem_filter.mp hb
    have := noMid _ (hu _ ha _ hb)
    have := card_union_le A B
    have := card_union_add_card_inter A B
    omega
  have q2 : Q.card ≤ 2 := by
    have dj (A : Finset V) (ha : A ∈ Q) (B : Finset V) (hb : B ∈ Q) (ne : A ≠ B) :
        Disjoint A B := by
      obtain ⟨ha,a4⟩ := mem_filter.mp ha
      obtain ⟨hb,b4⟩ := mem_filter.mp hb
      have h4 : ¬ (A ∪ B).card ≤ 4 := by
        intro h
        have eqA : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
        have eqB : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
        exact ne (eqA.trans eqB.symm)
      have _ := noMid _ (hu _ ha _ hb)
      have v := card_union_add_card_inter A B
      have z : (A ∩ B).card = 0 := by omega
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp z)
    have up : Q.biUnion id ⊆ U := by
      intro a ha
      obtain ⟨A,hA,ha⟩ := mem_biUnion.mp ha
      exact hsub _ (mem_filter.mp hA).1 ha
    have cq := card_le_card up
    have dis : ((↑Q : Set (Finset V))).PairwiseDisjoint (id : Finset V → Finset V) :=
      fun A ha B hb ne => dj A ha B hb ne
    rw [hU,card_biUnion dis] at cq
    have v : (∑ A ∈ Q, (id A).card) = Q.card * 4 := by
      rw [show (∑ A ∈ Q, (id A).card) = ∑ _ ∈ Q, (4 : ℕ) from
        sum_congr rfl (fun A ha => (mem_filter.mp ha).2)]
      simp
    rw [v] at cq
    omega
  have h8 : 1 ≤ (F.filter (fun A => A.card = 8)).card :=
    card_pos.mpr ⟨O,mem_filter.mpr ⟨hO,o8⟩⟩
  apply cardinalityWeighted_nine_direct_rank_credit F U htop hU hsub hmin
  change 15*T.card+9*Q.card ≤ 80+_+15*_+33*_+55*_
  omega

#print axioms pairwise_two_intersecting_triple_family_shape
#print axioms cardinalityWeighted_nine_octic_no_five_six_seven
end UnionClosedBoundary
