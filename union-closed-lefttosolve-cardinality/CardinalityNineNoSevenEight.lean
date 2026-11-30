import CardinalityNineDirectCredit
import CardinalityNineOneSixNoSevenEight

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Two sextics and no seven- or eight-sets leave three blocks of three.
A lower set either contains or avoids each complementary triple. -/
theorem nine_two_sixes_no_seven_eight_low_ranks
    (F : Finset (Finset V)) (U D E : Finset V)
    (hU : U.card = 9) (hD : D ∈ F) (hE : E ∈ F)
    (hd : D.card = 6) (he : E.card = 6) (hne : D ≠ E)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hsmall : ∀ A ∈ F, A ≠ U → A.card ≤ 6) :
    (F.filter (fun A => A.card = 3)).card ≤ 3 ∧
      (F.filter (fun A => A.card = 4)).card ≤ 6 := by
  classical
  let X := U \ D
  let Y := U \ E
  let W := U \ (X ∪ Y)
  have dx := hsub _ hD
  have dy := hsub _ hE
  have x3 : X.card = 3 := by rw [card_sdiff_of_subset dx,hU,hd]
  have y3 : Y.card = 3 := by rw [card_sdiff_of_subset dy,hU,he]
  have eq : D ∪ E = U := by
    by_contra h
    have hc := hsmall _ (hu _ hD _ hE) h
    have uD : D = D ∪ E := eq_of_subset_of_card_le subset_union_left (by omega)
    have uE : E = D ∪ E := eq_of_subset_of_card_le subset_union_right (by omega)
    exact hne (uD.trans uE.symm)
  have dis : Disjoint X Y := Finset.disjoint_left.mpr (fun a ha hb => by
    have ap : a ∈ D ∪ E := eq.symm ▸ (mem_sdiff.mp ha).1
    exact (mem_union.mp ap).elim (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2)
  have w3 : W.card = 3 := by
    rw [card_sdiff_of_subset (union_subset (sdiff_subset : X ⊆ U) (sdiff_subset : Y ⊆ U)),
      hU,card_union_of_disjoint dis,x3,y3]
  have block (B : Finset V) (hB : B ∈ F) (hB6 : B.card = 6)
      (A : Finset V) (hA : A ∈ F) :
      U \ B ⊆ A ∨ Disjoint A (U \ B) := by
    by_cases h : A ⊆ B
    · exact Or.inr (Finset.disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 (h ha)))
    have e : A ∪ B = U := by
      by_contra hn
      have hu' := hsmall _ (hu _ hA _ hB) hn
      have e' : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
      exact h (e' ▸ subset_union_left)
    exact Or.inl (fun x hx => (mem_union.mp (e.symm ▸ (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2)
  have sideX (A : Finset V) (hA : A ∈ F) : X ⊆ A ∨ Disjoint A X := block D hD hd A hA
  have sideY (A : Finset V) (hA : A ∈ F) : Y ⊆ A ∨ Disjoint A Y := block E hE he A hA
  have Wsub (A : Finset V) (hA : A ∈ F) (hx : Disjoint A X) (hy : Disjoint A Y) : A ⊆ W :=
    fun x hxA => mem_sdiff.mpr ⟨hsub _ hA hxA,fun he => (mem_union.mp he).elim
      (Finset.disjoint_left.mp hx hxA) (Finset.disjoint_left.mp hy hxA)⟩
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  have t3 : T.card ≤ 3 := by
    have hc : T ⊆ {X,Y,W} := by
      intro A ha
      obtain ⟨ha,a3⟩ := mem_filter.mp ha
      rcases sideX A ha with h|h
      · exact mem_insert.mpr (Or.inl (eq_of_subset_of_card_le h (by omega)).symm)
      rcases sideY A ha with j|j
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr
          (Or.inl (eq_of_subset_of_card_le j (by omega)).symm)))
      exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_singleton.mpr
        (eq_of_subset_of_card_le (Wsub _ ha h j) (by omega))))))
    have h := card_le_card hc
    have p : ({X,Y,W} : Finset (Finset V)).card ≤ ({Y,W} : Finset (Finset V)).card+1 := card_insert_le .. 
    have q : ({Y,W} : Finset (Finset V)).card ≤ 2 := card_insert_le .. 
    omega
  let QX := Q.filter (fun A => X ⊆ A)
  let QY := Q.filter (fun A => Y ⊆ A)
  have cover : Q ⊆ QX ∪ QY := by
    intro A ha
    obtain ⟨haF,ha4⟩ := mem_filter.mp ha
    rcases sideX A haF with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    rcases sideY A haF with h'|h'
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,h'⟩)
    have c := card_le_card (Wsub _ haF h h')
    omega
  have cap (P R : Finset V) (p3 : P.card = 3) (r3 : R.card = 3)
      (pr : Disjoint P R) (pW : U \ (P ∪ R) = W)
      (hs : ∀ A ∈ F, R ⊆ A ∨ Disjoint A R) :
      (Q.filter (fun A => P ⊆ A)).card ≤ 3 := by
    have c := card_le_card_of_injOn (fun A => A \ P)
      (s := Q.filter (fun A => P ⊆ A)) (t := W.powersetCard 1)
      (fun A ha => by
        obtain ⟨haQ,haP⟩ := mem_filter.mp ha
        obtain ⟨haF,ha4⟩ := mem_filter.mp haQ
        have dR : Disjoint A R := by
          rcases hs A haF with h|h
          · have w := card_le_card (union_subset haP h)
            rw [card_union_of_disjoint pr,p3,r3] at w
            omega
          · exact h
        refine mem_powersetCard.mpr ⟨?_,by rw [card_sdiff_of_subset haP,ha4,p3]⟩
        intro x hx
        rw [← pW]
        obtain ⟨hxA,hxP⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨hsub _ haF hxA,fun he => (mem_union.mp he).elim hxP
          (Finset.disjoint_left.mp dR hxA)⟩)
      (fun A ha B hb eq => by
        change A \ P = B \ P at eq
        have hh := congrArg (fun X => X ∪ P) eq
        rwa [sdiff_union_of_subset (mem_filter.mp ha).2,sdiff_union_of_subset (mem_filter.mp hb).2] at hh)
    rwa [card_powersetCard,w3] at c
  have qx : QX.card ≤ 3 := cap X Y x3 y3 dis rfl sideY
  have qy : QY.card ≤ 3 := cap Y X y3 x3 dis.symm (by rw [union_comm]) sideX
  have c := card_le_card cover
  have c' := card_union_le QX QY
  exact ⟨t3,by change Q.card ≤ 6; omega⟩

/-- Every family on nine points with no proper member of size seven
or eight satisfies the cardinality-weighted inequality. -/
theorem cardinalityWeighted_nine_no_seven_eight
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hsmall : ∀ A ∈ F, A ≠ U → A.card ≤ 6) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let S := F.filter (fun A => A.card = 6)
  by_cases h0 : S.card = 0
  · apply cardinalityWeighted_large_top_small_proper F U htop (by omega) hsub hu hmin
    intro A ha hn
    have h6 := hsmall A ha hn
    have ne : A.card ≠ 6 := fun he =>
      notMem_empty A (card_eq_zero.mp h0 ▸ mem_filter.mpr ⟨ha,he⟩)
    omega
  by_cases h1 : S.card = 1
  · obtain ⟨D,hD⟩ := card_eq_one.mp h1
    obtain ⟨hDF,hD6⟩ := mem_filter.mp (show D ∈ S from hD.symm ▸ mem_singleton_self _)
    exact cardinalityWeighted_nine_one_six_no_seven_eight F U D htop hU hDF hD6 hsub hu hmin hsmall
      (fun A ha hA => mem_singleton.mp (hD ▸ (mem_filter.mpr ⟨ha,hA⟩ : A ∈ S)))
  obtain ⟨D,hD,E,hE,hDE⟩ := one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨hDF,hD6⟩ := mem_filter.mp hD
  obtain ⟨hEF,hE6⟩ := mem_filter.mp hE
  obtain ⟨t,q⟩ := nine_two_sixes_no_seven_eight_low_ranks F U D E hU hDF hEF hD6 hE6 hDE hsub hu hsmall
  apply cardinalityWeighted_nine_direct_rank_credit F U htop hU hsub hmin
  have hs : 2 ≤ (F.filter (fun A => A.card = 6)).card := show 2 ≤ S.card by omega
  omega

#print axioms cardinalityWeighted_nine_no_seven_eight
end UnionClosedBoundary
