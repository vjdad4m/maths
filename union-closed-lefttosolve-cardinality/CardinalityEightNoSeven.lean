import CardinalityEightLinkedPairs

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Three disjoint inseparable pairs leave only two free points for triples. -/
theorem linkedPair_triple_count (T K : Finset (Finset V)) (U : Finset V)
    (hU : U.card = 8) (hK : K.card = 3)
    (hf : ∀ A ∈ T, A ⊆ U ∧ A.card = 3)
    (hB : ∀ B ∈ K, B ⊆ U ∧ B.card = 2)
    (hd : (↑K : Set (Finset V)).PairwiseDisjoint id)
    (hlink : ∀ A ∈ T, ∀ B ∈ K, Disjoint A B ∨ B ⊆ A) : T.card ≤ 6 := by
  classical
  let B := K.biUnion id
  have hBU : B ⊆ U := by
    intro x hx
    obtain ⟨C,hC,hx⟩ := mem_biUnion.mp hx
    exact (hB C hC).1 hx
  have hB6 : B.card = 6 := by
    rw [show B = K.biUnion id by rfl,card_biUnion hd]
    have hcc (Y : Finset V) (hy : Y ∈ K) : (id Y).card = 2 := (hB Y hy).2
    rw [sum_congr rfl hcc]
    simp [hK]
  let W := U \ B
  have hw : W.card = 2 := by rw [card_sdiff_of_subset hBU,hU,hB6]
  let J := (K ×ˢ W).image (fun p : Finset V × V => insert p.2 p.1)
  have hJ : J.card ≤ 6 := by
    calc
      J.card ≤ (K ×ˢ W).card := card_image_le
      _ = 6 := by rw [card_product,hK,hw]
  have cov : T ⊆ J := by
    intro A ha
    obtain ⟨haU,ha3⟩ := hf A ha
    have existsP : ∃ C ∈ K, C ⊆ A := by
      by_contra hn
      have hW : A ⊆ W := by
        intro x hx
        refine mem_sdiff.mpr ⟨haU hx,fun hxb => ?_⟩
        obtain ⟨C,hC,hxc⟩ := mem_biUnion.mp hxb
        have dh := (hlink A ha C hC).resolve_right (fun h => hn ⟨C,hC,h⟩)
        exact disjoint_left.mp dh hx hxc
      have := card_le_card hW
      omega
    obtain ⟨C,hC,hca⟩ := existsP
    have h2 := (hB C hC).2
    have hcard : (A \ C).card = 1 := by rw [card_sdiff_of_subset hca,ha3,h2]
    obtain ⟨x,hx⟩ := card_eq_one.mp hcard
    have hmem : x ∈ A \ C := by simp [hx]
    obtain ⟨hxa,hxc⟩ := mem_sdiff.mp hmem
    have hxw : x ∈ W := by
      refine mem_sdiff.mpr ⟨haU hxa,fun hf' => ?_⟩
      obtain ⟨D,hD,hxd⟩ := mem_biUnion.mp hf'
      have hne : C ≠ D := fun he => hxc (he.symm ▸ hxd)
      have hDA := (hlink A ha D hD).resolve_left (fun he => disjoint_left.mp he hxa hxd)
      have hdis : Disjoint C D := hd (mem_coe.mpr hC) (mem_coe.mpr hD) hne
      have hle := card_le_card (union_subset hca hDA)
      rw [card_union_of_disjoint hdis,h2,(hB D hD).2,ha3] at hle
      omega
    have eq : insert x C = A := by
      rw [← singleton_union,← hx,sdiff_union_of_subset hca]
    exact mem_image.mpr ⟨(C,x),mem_product.mpr ⟨hC,hxw⟩,eq⟩
  exact (card_le_card cov).trans hJ

/-- An eight-element family with no seven-set has at most six triples
if at least three different six-sets exist. -/
theorem eight_no_seven_three_sixes_triple_bound
    (F : Finset (Finset V)) (U C D E : Finset V)
    (hU : U.card = 8) (c6 : C.card = 6) (d6 : D.card = 6) (e6 : E.card = 6)
    (hc : C ∈ F) (hd : D ∈ F) (he : E ∈ F)
    (hCD : C ≠ D) (hCE : C ≠ E) (hDE : D ≠ E)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (h7 : ∀ A ∈ F, A.card ≠ 7) :
    (F.filter (fun A => A.card = 3)).card ≤ 6 := by
  classical
  let S : Finset (Finset V) := {C,D,E}
  let K := S.image (fun A => U \ A)
  have sf (X : Finset V) (hx : X ∈ S) : X ∈ F ∧ X.card = 6 := by
    simp only [S,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨hc,c6⟩
    · exact ⟨hd,d6⟩
    · exact ⟨he,e6⟩
  have sk : S.card = 3 := by
    simp [S,hCD,hCE,hDE]
  have kinj : Set.InjOn (fun X => U \ X) S := by
    intro X hx Y hy h
    have eq := congrArg (fun Z => U \ Z) h
    change U \ (U \ X) = U \ (U \ Y) at eq
    rw [Finset.sdiff_sdiff_eq_self (hsub X (sf X (mem_coe.mp hx)).1),
      Finset.sdiff_sdiff_eq_self (hsub Y (sf Y (mem_coe.mp hy)).1)] at eq
    exact eq
  have hk : K.card = 3 := (card_image_of_injOn kinj).trans sk
  have hp (X : Finset V) (hx : X ∈ K) : X ⊆ U ∧ X.card = 2 := by
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    exact ⟨sdiff_subset,by rw [card_sdiff_of_subset (hsub Y (sf Y hy).1),hU,(sf Y hy).2]⟩
  have hdis : (↑K : Set (Finset V)).PairwiseDisjoint id := by
    intro X hx Y hy hne
    obtain ⟨A,ha,rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨B,hb,rfl⟩ := mem_image.mp (mem_coe.mp hy)
    have hAB : A ≠ B := fun h => hne (h ▸ rfl)
    have hcU := six_pair_union F U A B hU (sf A ha).2 (sf B hb).2
      (sf A ha).1 (sf B hb).1 hAB hsub hu h7
    apply disjoint_left.mpr
    intro x hx' hy'
    obtain ⟨hxU,hnA⟩ := mem_sdiff.mp hx'
    rw [← hcU] at hxU
    exact (mem_union.mp hxU).elim hnA (mem_sdiff.mp hy').2
  apply linkedPair_triple_count _ K U hU hk (fun A ha =>
    ⟨hsub A (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩) hp hdis
  intro A ha B hb
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hb
  rcases six_missing_pair F U X hU (sf X hX).2 (sf X hX).1 hsub hu h7 A (mem_filter.mp ha).1 with h|h
  · exact Or.inl (disjoint_left.mpr (fun x hx hsd => (mem_sdiff.mp hsd).2 (h hx)))
  · exact Or.inr h

/-- The cardinality-weighted conjecture holds on an eight-element support
whenever there is no seven-element member. -/
theorem cardinalityWeighted_eight_no_seven
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (h7 : ∀ A ∈ F, A.card ≠ 7) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let S := F.filter (fun A => A.card = 6)
  let T := F.filter (fun A => A.card = 3)
  by_cases hs1 : S.card ≤ 1
  · exact cardinalityWeighted_eight_at_most_one_six_no_seven F U htop hU hsub hu hshort hs1 h7
  obtain ⟨C,hC⟩ := card_pos.mp (show 0 < S.card by omega)
  have hSC : (S.erase C).card = S.card - 1 := card_erase_of_mem hC
  obtain ⟨D,hD⟩ := card_pos.mp (show 0 < (S.erase C).card by omega)
  obtain ⟨hDC,hDS⟩ := mem_erase.mp hD
  obtain ⟨hc,c6⟩ := mem_filter.mp hC
  obtain ⟨hd,d6⟩ := mem_filter.mp hDS
  by_cases hs2 : S.card ≤ 2
  · have hSD : (S.erase C).card ≤ 1 := by omega
    have h6 (A : Finset V) (hA : A ∈ F) (ha6 : A.card = 6) : A = C ∨ A = D := by
      by_cases he : A = C
      · exact Or.inl he
      · exact Or.inr (card_le_one.mp hSD _ (mem_erase.mpr ⟨he,mem_filter.mpr ⟨hA,ha6⟩⟩) _ hD)
    let L := T.filter (fun A => ¬ A ⊆ C)
    let R := T.filter (fun A => ¬ A ⊆ D)
    let I := T.filter (fun A => A ⊆ C ∧ A ⊆ D)
    have attempt (X Y : Finset V) (hx : X ∈ F) (hy : Y ∈ F)
        (x6 : X.card = 6) (y6 : Y.card = 6) (hXY : X ≠ Y)
        (hsix : ∀ A ∈ F, A.card = 6 → A = X ∨ A = Y)
        (n1 : 1 < (T.filter (fun A => ¬ A ⊆ X)).card) :
        ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
          ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
      let W := T.filter (fun A => ¬ A ⊆ X)
      have hw : 1 < W.card := n1
      obtain ⟨A,hA⟩ := card_pos.mp (show 0 < W.card by omega)
      have hp : 0 < (W.erase A).card := by rw [card_erase_of_mem hA]; omega
      obtain ⟨B,hB⟩ := card_pos.mp hp
      obtain ⟨hne,hB⟩ := mem_erase.mp hB
      obtain ⟨haT,ha⟩ := mem_filter.mp hA
      obtain ⟨hbT,hb⟩ := mem_filter.mp hB
      obtain ⟨haF,ha3⟩ := mem_filter.mp haT
      obtain ⟨hbF,hb3⟩ := mem_filter.mp hbT
      exact cardinalityWeighted_eight_two_sixes_linked_triples F U X Y A B hU x6 y6 hx hy htop hXY
        hsub hu hshort h7 hsix haF hbF ha3 hb3 ha hb hne.symm
    by_cases hl : 1 < L.card
    · exact attempt C D hc hd c6 d6 hDC.symm h6 hl
    by_cases hr : 1 < R.card
    · exact attempt D C hd hc d6 c6 hDC (fun A ha h => (h6 A ha h).symm) hr
    have hunion := six_pair_union F U C D hU c6 d6 hc hd hDC.symm hsub hu h7
    have hint : (C ∩ D).card = 4 := by
      have h := card_union_add_card_inter C D
      rw [hunion,hU,c6,d6] at h
      omega
    have hi : I.card ≤ 4 := by
      calc
        I.card ≤ ((C ∩ D).powersetCard 3).card := card_le_card (fun A ha => by
          obtain ⟨haT,haC,haD⟩ := mem_filter.mp ha
          exact mem_powersetCard.mpr ⟨subset_inter haC haD,(mem_filter.mp haT).2⟩)
        _ = 4 := by rw [card_powersetCard,hint]; decide
    have hcov : T ⊆ L ∪ R ∪ I := by
      intro A ha
      by_cases hxc : A ⊆ C <;> by_cases hxd : A ⊆ D <;> simp [L,R,I,ha,hxc,hxd]
    have hb := card_le_card hcov
    have hLR := card_union_le L R
    have hLRI := card_union_le (L ∪ R) I
    exact cardinalityWeighted_eight_at_most_six_triples F U htop hU hsub hu hshort
      (show T.card ≤ 6 by omega)
  · have hSCD : ((S.erase C).erase D).card = (S.erase C).card - 1 := card_erase_of_mem hD
    obtain ⟨E,hE⟩ := card_pos.mp (show 0 < ((S.erase C).erase D).card by omega)
    obtain ⟨hED,hE1⟩ := mem_erase.mp hE
    obtain ⟨hEC,hES⟩ := mem_erase.mp hE1
    obtain ⟨he,e6⟩ := mem_filter.mp hES
    exact cardinalityWeighted_eight_at_most_six_triples F U htop hU hsub hu hshort
      (eight_no_seven_three_sixes_triple_bound F U C D E hU c6 d6 e6 hc hd he
        hDC.symm hEC.symm hED.symm hsub hu h7)

#print axioms linkedPair_triple_count
#print axioms eight_no_seven_three_sixes_triple_bound
#print axioms cardinalityWeighted_eight_no_seven
end UnionClosedBoundary
