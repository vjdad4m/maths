import CardinalityNineOcticNoMiddleRanks

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem overlapping_triples_trans
    (A B C : Finset V) (b3 : B.card = 3)
    (i : 2 ≤ (A ∩ B).card) (j : 2 ≤ (B ∩ C).card) :
    (A ∩ C).Nonempty := by
  have hc := card_union_add_card_inter (A ∩ B) (B ∩ C)
  have hu : ((A ∩ B) ∪ (B ∩ C)).card ≤ B.card :=
    card_le_card (union_subset inter_subset_right inter_subset_left)
  have ne : ((A ∩ B) ∩ (B ∩ C)).Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨ha,hc⟩ := mem_inter.mp hx
  exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp ha).1,(mem_inter.mp hc).2⟩⟩

private theorem overlapping_triple_class_count
    (T : Finset (Finset V)) (h3 : ∀ A ∈ T, A.card = 3)
    (hip : ∀ A ∈ T, ∀ B ∈ T, 2 ≤ (A ∩ B).card) :
    T.card ≤ (T.biUnion id).card := by
  classical
  let U := T.biUnion id
  by_cases hT : T.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hT]
  obtain ⟨A,hA⟩ := hT
  have aS := subset_biUnion_of_mem id hA
  have cU := card_le_card aS
  change A.card ≤ U.card at cU
  rw [h3 _ hA] at cU
  by_cases ht : 2 ≤ T.card
  swap
  · exact Nat.le_trans (by omega : T.card ≤ 3) cU
  rcases pairwise_two_intersecting_triple_family_shape T ht h3 hip with ⟨P,p2,ps⟩|⟨P,p4,ps⟩
  · have pu := (ps _ hA).trans aS
    have cardP : (U \ P).card = U.card-2 := by rw [card_sdiff_of_subset pu,p2]
    have c : (T.image (· \ P)).card = T.card := by
      apply card_image_of_injOn
      intro A ha B hb e
      change A \ P = B \ P at e
      have fa := sdiff_union_of_subset (ps _ ha)
      rw [e,sdiff_union_of_subset (ps _ hb)] at fa
      exact fa.symm
    have inc : T.image (· \ P) ⊆ (U \ P).powersetCard 1 := by
      intro S hs
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hs
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left _ (subset_biUnion_of_mem id ha),?_⟩
      rw [card_sdiff_of_subset (ps _ ha),h3 _ ha,p2]
    have n := card_le_card inc
    rw [c,card_powersetCard,cardP,Nat.choose_one_right] at n
    exact n.trans (Nat.sub_le ..)
  · have ubP : U ⊆ P := by
      intro x hx
      obtain ⟨B,hB,bx⟩ := mem_biUnion.mp hx
      exact ps _ hB bx
    have cu := card_le_card ubP
    rw [p4] at cu
    have tt : T ⊆ U.powersetCard 3 := fun B hB =>
      mem_powersetCard.mpr ⟨subset_biUnion_of_mem id hB,h3 _ hB⟩
    have b := card_le_card tt
    rcases (show U.card = 3 ∨ U.card = 4 by change 3 ≤ U.card at cU; omega) with j|j
    · rw [card_powersetCard,j] at b
      exact b.trans (by rw [j]; decide)
    · rw [card_powersetCard,j] at b
      exact b.trans (by rw [j]; decide)

/-- A family of triples with no one-point intersections has at most as many
members as used points. Non-disjointness is an equivalence relation, and
each equivalence class is a common-pair family or a four-point family. -/
theorem triple_count_le_used_points_without_single_intersection
    (T : Finset (Finset V))
    (h3 : ∀ A ∈ T, A.card = 3)
    (hNo : ∀ A ∈ T, ∀ B ∈ T, (A ∩ B).card ≠ 1) :
    T.card ≤ (T.biUnion id).card := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hn : T.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp hn]
    obtain ⟨A,hA⟩ := hn
    let C := T.filter (fun B => (A ∩ B).Nonempty)
    let R := T \ C
    have Csub : C ⊆ T := filter_subset _ _
    have Rsub : R ⊆ T := sdiff_subset
    have ca : A ∈ C := by
      obtain ⟨a,ha⟩ := card_pos.mp (by have := h3 _ hA; omega : 0 < A.card)
      exact mem_filter.mpr ⟨hA,⟨a,mem_inter.mpr ⟨ha,ha⟩⟩⟩
    have notR : A ∉ R := fun r => (mem_sdiff.mp r).2 ca
    have Rlt : R ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨Rsub,fun e => notR (e.symm ▸ hA)⟩
    have ip (B : Finset V) (hB : B ∈ C) : 2 ≤ (A ∩ B).card := by
      have pos := card_pos.mpr (mem_filter.mp hB).2
      have ne := hNo _ hA _ (Csub hB)
      omega
    have hC (B : Finset V) (hB : B ∈ C) (D : Finset V) (hD : D ∈ C) :
        2 ≤ (B ∩ D).card := by
      have i := ip _ hB
      rw [inter_comm] at i
      have n := overlapping_triples_trans B A D (h3 _ hA) i (ip _ hD)
      have p := card_pos.mpr n
      have e := hNo _ (Csub hB) _ (Csub hD)
      omega
    have bc := overlapping_triple_class_count C (fun B hB => h3 _ (Csub hB)) hC
    have br := ih R Rlt (fun B hB => h3 _ (Rsub hB))
      (fun B hB D hD => hNo _ (Rsub hB) _ (Rsub hD))
    have d : Disjoint (C.biUnion id) (R.biUnion id) := by
      apply Finset.disjoint_left.mpr
      intro x hxC hxR
      obtain ⟨B,hB,bx⟩ := mem_biUnion.mp hxC
      obtain ⟨D,hD,dx⟩ := mem_biUnion.mp hxR
      have p : 0 < (B ∩ D).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨bx,dx⟩⟩
      have q := hNo _ (Csub hB) _ (Rsub hD)
      have z := overlapping_triples_trans A B D (h3 _ (Csub hB)) (ip _ hB) (by omega)
      exact (mem_sdiff.mp hD).2 (mem_filter.mpr ⟨Rsub hD,z⟩)
    have u : (C.biUnion id) ∪ (R.biUnion id) = T.biUnion id := by
      ext x
      constructor
      · intro hx
        rcases mem_union.mp hx with hx|hx
        · obtain ⟨B,hB,bx⟩ := mem_biUnion.mp hx
          exact mem_biUnion.mpr ⟨B,Csub hB,bx⟩
        · obtain ⟨B,hB,bx⟩ := mem_biUnion.mp hx
          exact mem_biUnion.mpr ⟨B,Rsub hB,bx⟩
      · intro hx
        obtain ⟨B,hB,bx⟩ := mem_biUnion.mp hx
        by_cases j : B ∈ C
        · exact mem_union_left _ (mem_biUnion.mpr ⟨B,j,bx⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨B,mem_sdiff.mpr ⟨hB,j⟩,bx⟩)
    have bcR : C.card + R.card = T.card := by
      have k := card_sdiff_add_card_eq_card Csub
      change R.card + C.card = T.card at k
      omega
    have hD := card_union_of_disjoint d
    rw [u] at hD
    omega

#print axioms triple_count_le_used_points_without_single_intersection
end UnionClosedBoundary
