import CardinalitySevenSeventeenResidual

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Rank-four neighbors of a fixed triple share either the inside pair
or the outside singleton when no two triples can union to five points. -/
theorem fourUnion_neighbors_le_four (T : Finset (Finset V)) (U A : Finset V)
    (hU : U.card = 7) (ha : A ∈ T)
    (ht : ∀ X ∈ T, X ⊆ U ∧ X.card = 3)
    (hf : ∀ X ∈ T, ∀ Y ∈ T, (X ∪ Y).card ≠ 5) :
    (T.filter (fun X => (A ∪ X).card = 4)).card ≤ 4 := by
  classical
  let G := T.filter (fun X => (A ∪ X).card = 4)
  change G.card ≤ 4
  have ha3 := (ht A ha).2
  have hSize (X : Finset V) (hx : X ∈ G) : (A ∩ X).card = 2 ∧ (X \ A).card = 1 := by
    obtain ⟨hx,h4⟩ := mem_filter.mp hx
    have hc := (ht X hx).2
    have hj := card_union_add_card_inter A X
    have hk := card_sdiff_add_card_inter X A
    rw [inter_comm X A] at hk
    omega
  have recover (X Y : Finset V) (hi : A ∩ X = A ∩ Y) (ho : X \ A = Y \ A) : X = Y := by
    ext x
    by_cases hx : x ∈ A
    · have e := congrArg (fun S : Finset V => x ∈ S) hi
      simpa [mem_inter,hx] using iff_of_eq e
    · have e := congrArg (fun S : Finset V => x ∈ S) ho
      simpa [mem_sdiff,hx] using iff_of_eq e
  have same (X : Finset V) (hx : X ∈ G) (Y : Finset V) (hy : Y ∈ G) :
      A ∩ X = A ∩ Y ∨ X \ A = Y \ A := by
    by_contra no
    have ii : A ∩ X ≠ A ∩ Y := fun h => no (Or.inl h)
    have oo : X \ A ≠ Y \ A := fun h => no (Or.inr h)
    obtain ⟨hx2,hx1⟩ := hSize X hx
    obtain ⟨hy2,hy1⟩ := hSize Y hy
    have hxT := (mem_filter.mp hx).1
    have hyT := (mem_filter.mp hy).1
    have part := card_union_add_card_inter (A ∩ X) (A ∩ Y)
    have sub : (A ∩ X) ∪ (A ∩ Y) ⊆ A :=
      union_subset inter_subset_left inter_subset_left
    have sb := card_le_card sub
    have j0 : 1 ≤ ((A ∩ X) ∩ (A ∩ Y)).card := by omega
    have j1 : ((A ∩ X) ∩ (A ∩ Y)).card ≤ 1 := by
      by_contra h
      have ex : (A ∩ X) ∩ (A ∩ Y) = A ∩ X :=
        eq_of_subset_of_card_le inter_subset_left (by omega)
      have ey : (A ∩ X) ∩ (A ∩ Y) = A ∩ Y :=
        eq_of_subset_of_card_le inter_subset_right (by omega)
      exact ii (ex.symm.trans ey)
    have outer : (X ∩ Y) \ A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx'
      obtain ⟨hxy,hxa⟩ := mem_sdiff.mp hx'
      obtain ⟨hxx,hxy⟩ := mem_inter.mp hxy
      have xe : ({x} : Finset V) = X \ A := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hxx,hxa⟩)) (by rw [hx1,card_singleton])
      have ye : ({x} : Finset V) = Y \ A := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hxy,hxa⟩)) (by rw [hy1,card_singleton])
      exact oo (xe.symm.trans ye)
    have eqInt : (X ∩ Y) ∩ A = (A ∩ X) ∩ (A ∩ Y) := by
      ext x
      simp only [mem_inter]
      tauto
    have hh := card_sdiff_add_card_inter (X ∩ Y) A
    rw [outer,card_empty,eqInt] at hh
    have hxy := card_union_add_card_inter X Y
    have hx3 := (ht X hxT).2
    have hy3 := (ht Y hyT).2
    exact hf X hxT Y hyT (by omega)
  by_cases all : ∀ X ∈ G, ∀ Y ∈ G, A ∩ X = A ∩ Y
  · have hcap : G.card ≤ ((U \ A).powersetCard 1).card := by
      apply card_le_card_of_injOn (fun X => X \ A)
      · intro X hx
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left A (ht X (mem_filter.mp hx).1).1,
          (hSize X hx).2⟩
      · intro X hx Y hy h
        exact recover X Y (all X hx Y hy) h
    rw [card_powersetCard,card_sdiff_of_subset (ht A ha).1,hU,ha3] at hcap
    exact hcap.trans (by decide)
  push Not at all
  obtain ⟨X,hx,Y,hy,hne⟩ := all
  have hxy := (same X hx Y hy).resolve_left hne
  have allOut (Z : Finset V) (hz : Z ∈ G) : Z \ A = X \ A := by
    by_contra h
    have zx := (same Z hz X hx).resolve_right h
    have zy := (same Z hz Y hy).resolve_right (fun eq => h (eq.trans hxy.symm))
    exact hne (zx.symm.trans zy)
  have hcap : G.card ≤ (A.powersetCard 2).card := by
    apply card_le_card_of_injOn (fun X => A ∩ X)
    · intro Z hz
      exact mem_powersetCard.mpr ⟨inter_subset_left,(hSize Z hz).1⟩
    · intro Z hz W hw h
      exact recover Z W h ((allOut Z hz).trans (allOut W hw).symm)
  rw [card_powersetCard,ha3] at hcap
  exact hcap.trans (by decide)

/-- Finite order-seven theorem through seventeen triples, using the
negative score budget and the geometry of the last rank profile. -/
theorem cardinalityWeighted_seven_at_most_seventeen_triples
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 17) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  apply cardinalityWeighted_seven_seventeen_residual F U htop hU hsub hu hshort hT
  intro s1 r0 t13
  let T := F.filter (fun A => A.card = 3)
  let R := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  change 13 ≤ T.card at t13
  have tf (A : Finset V) (ha : A ∈ T) : A ∈ F ∧ A.card = 3 := mem_filter.mp ha
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨C,hs⟩ := card_eq_one.mp s1
  change S = {C} at hs
  have hcS : C ∈ S := by simp [hs]
  have hc6 := (mem_filter.mp hcS).2
  let G := T.filter (fun X => (A ∪ X).card = 4)
  have no5 (X : Finset V) (hx : X ∈ F) : X.card ≠ 5 := by
    intro hh
    have hp : X ∈ R := mem_filter.mpr ⟨hx,hh⟩
    have he : R = ∅ := card_eq_zero.mp r0
    simp [he] at hp
  have hG : G.card ≤ 4 :=
    fourUnion_neighbors_le_four T U A hU ha (fun X hx => ⟨hsub X (tf X hx).1,(tf X hx).2⟩)
      (fun X hx Y hy => no5 _ (hu X (tf X hx).1 Y (tf Y hy).1))
  have cov : T ⊆ insert A (insert (C \ A) G) := by
    intro X hx
    by_cases he : X = A
    · exact mem_insert.mpr (Or.inl he)
    have hf := hu A (tf A ha).1 X (tf X hx).1
    have ha3 := (tf A ha).2
    have hx3 := (tf X hx).2
    have hj := card_union_add_card_inter A X
    have hh := card_union_gt_of_same_card A X (ha3.trans hx3.symm) (fun e => he e.symm)
    have no := no5 _ hf
    rcases (show (A ∪ X).card = 4 ∨ (A ∪ X).card = 6 by omega) with j|j
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hx,j⟩))))
    · have hm : A ∪ X ∈ S := mem_filter.mpr ⟨hf,j⟩
      rw [hs,mem_singleton] at hm
      have hnil : A ∩ X = ∅ := card_eq_zero.mp (by omega)
      have hAC : A ⊆ C := hm ▸ subset_union_left
      have hxC : X ⊆ C := hm ▸ subset_union_right
      have eq : X = C \ A := by
        apply eq_of_subset_of_card_le
        · intro x hX
          refine mem_sdiff.mpr ⟨hxC hX,fun hA => ?_⟩
          have h : x ∈ A ∩ X := mem_inter.mpr ⟨hA,hX⟩
          simp [hnil] at h
        · rw [card_sdiff_of_subset hAC,hc6,ha3,hx3]
      exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl eq)))
  have hc := card_le_card cov
  have h₁ := card_insert_le (s := G) (C \ A)
  have h₂ := card_insert_le (s := insert (C \ A) G) A
  omega

#print axioms fourUnion_neighbors_le_four
#print axioms cardinalityWeighted_seven_at_most_seventeen_triples
end UnionClosedBoundary
