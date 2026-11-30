import CardinalityNineSingleOuterNormalized

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

/-- Exactly one nine-point eight-set, and exactly one seven-set containing
its omitted point. Normalize the latter's omitted pair and the remaining
large-set omissions before applying the checked weighted certificates. -/
theorem cardinalityWeighted_nine_unique_octic_single_outer_seven
    (F : Finset (Finset V)) (U O D : Finset V) (x : V)
    (htop : U ∈ F) (hU : U.card = 9) (hO : O ∈ F) (ho : O.card = 8)
    (hx : U \ O = {x}) (hD : D ∈ F) (d7 : D.card = 7) (xD : x ∈ D)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (unique : ∀ A ∈ F, A.card = 8 → A = O)
    (uniqueD : ∀ A ∈ F, A.card = 7 → x ∈ A → A = D) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  have hxO : x ∉ O := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self _)).2
  have hOU := hsub _ hO
  have hDU := hsub _ hD
  have unionO : O ∪ D = U := by
    apply Subset.antisymm (union_subset hOU hDU)
    intro z hz
    by_cases hn : z ∈ O
    · exact mem_union_left _ hn
    · have e := mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨hz,hn⟩)
      exact mem_union_right _ (e.symm ▸ xD)
  let W := O ∩ D
  have w6 : W.card = 6 := by
    have q := card_union_add_card_inter O D
    rw [unionO,hU,ho,d7] at q
    change (O ∩ D).card = 6
    omega
  let I := W.filter (fun z => O \ {z} ∈ F)
  let J := W.filter (fun z => D \ {z} ∈ F)
  let m := I.card
  let l := if m = 0 then J.card else 0
  let Z := if m = 0 then J else I
  have hI : I ⊆ W := filter_subset _ _
  have hJ : J ⊆ W := filter_subset _ _
  have hm : m ≤ 6 := (card_le_card hI).trans_eq w6
  have hl : l ≤ 6 := by
    dsimp only [l]
    split
    · exact (card_le_card hJ).trans_eq w6
    · decide
  have zsub : Z ⊆ W := by unfold Z; split <;> assumption
  have zs : Z.card ≤ 6 := (card_le_card zsub).trans_eq w6
  obtain ⟨enc,lim,rank,surj,join,inj,bitx,eO,eD,forward,back⟩ :=
    encode_nine_single_outer_with_marks U O D Z x hU hOU hDU d7 xD hx zsub zs
  have eU : enc U = 511 := widthTop _ (lim _) ((rank _ Subset.rfl).trans hU)
  have inOctic (A : Finset V) (hA : A ∈ F) (ha : x ∉ A) : A ⊆ O := by
    intro z hz
    by_contra! h
    have e := mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨hsub _ hA hz,h⟩)
    exact ha (e ▸ hz)
  have innerShape (A : Finset V) (hA : A ∈ F) (a7 : A.card = 7) (ha : x ∉ A) :
      ∃ z ∈ I, A = O \ {z} := by
    have hAO := inOctic _ hA ha
    have c := card_sdiff_of_subset hAO
    rw [ho,a7] at c
    obtain ⟨z,hz⟩ := card_eq_one.mp c
    have zm : z ∈ O \ A := hz.symm ▸ mem_singleton_self _
    have hzo := (mem_sdiff.mp zm).1
    have zz : z ∈ D := by
      by_contra! h
      have t : A ∪ D = U := by
        have f := hu _ hA _ hD
        have ub := union_subset (hAO.trans hOU) hDU
        have hh := card_le_card ub
        rw [hU] at hh
        have h7 : 7 < (A ∪ D).card := by
          by_contra! he
          have eq : A = A ∪ D := eq_of_subset_of_card_le subset_union_left (by omega)
          exact ha (eq ▸ mem_union_right _ xD)
        have h8 : (A ∪ D).card ≠ 8 := fun e => hxO (unique _ f e ▸ mem_union_right _ xD)
        exact eq_of_subset_of_card_le ub (by omega)
      have mem : z ∈ A ∪ D := t.symm ▸ (hOU hzo)
      exact (mem_union.mp mem).elim (mem_sdiff.mp zm).2 h
    have Aeq : A = O \ {z} := by rw [← hz,Finset.sdiff_sdiff_eq_self hAO]
    exact ⟨z,mem_filter.mpr ⟨mem_inter.mpr ⟨hzo,zz⟩,Aeq ▸ hA⟩,Aeq⟩
  apply cardinalityWeighted_nine_single_outer_normalized F U enc x m l hU hsub hu hmin
    lim rank surj join inj bitx _ _ _ hm hl _ _ _
  · intro A hA r xA
    rw [uniqueD _ hA r xA,eD]
  · intro A hA a7 xA
    obtain ⟨z,hz,eq⟩ := innerShape A hA a7 xA
    have m0 : m ≠ 0 := by
      intro h
      have k : I.card = 0 := h
      rw [card_eq_zero.mp k] at hz
      exact notMem_empty _ hz
    have r : Z = I := if_neg m0
    obtain ⟨i,hi,hmask,_⟩ := forward z (r.symm ▸ hz)
    rw [r] at hi
    rw [eq,hmask]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  · intro A hA r
    rw [unique _ hA r,eO]
  · by_cases h : m = 0
    · exact Or.inl h
    · exact Or.inr (if_neg h)
  · intro a ha
    simp only [oneOuterHigh,List.append_nil,List.mem_append] at ha
    rcases ha with (hb|hb)|hb
    · have mm : a = 255 ∨ a = 511 ∨ a = 508 := by
        simpa [outerSevenBase,sevens,nineSeven] using hb
      rcases mm with e|e|e
      · rw [e,← eO]
        exact mem_image_of_mem _ hO
      · rw [e,← eU]
        exact mem_image_of_mem _ htop
      · rw [e,← eD]
        exact mem_image_of_mem _ hD
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      have hi' := List.mem_range.mp hi
      have nz : m ≠ 0 := by omega
      have ze : Z = I := if_neg nz
      have il : i < Z.card := by rw [ze]; exact hi'
      obtain ⟨z,hz,v,_⟩ := back i il
      rw [← v]
      have zz : z ∈ I := ze ▸ hz
      have hj : O \ {z} ∈ F := (mem_filter.mp zz).2
      exact mem_image_of_mem enc hj
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      have hi' := List.mem_range.mp hi
      have mz : m = 0 := by
        by_contra! n
        have k : l = 0 := if_neg n
        omega
      have zl : Z = J := if_pos mz
      have il : i < Z.card := by rw [zl,← (show l = J.card from if_pos mz)]; exact hi'
      obtain ⟨z,hz,_,v⟩ := back i il
      rw [← v]
      have zz : z ∈ J := zl ▸ hz
      have hj : D \ {z} ∈ F := (mem_filter.mp zz).2
      exact mem_image_of_mem enc hj
  · intro m0 A hA hcode
    have ct : ∀ a ∈ outerSixCodes 6, a ||| 508 = 508 ∧ (a.testBit 8) = true ∧ width a = 6 :=
      by decide +kernel
    obtain ⟨j,b,r⟩ := ct _ hcode
    have e : enc (A ∪ D) = enc D := by rw [join,eD,j]
    have eq : A ∪ D = D := inj _ (union_subset (hsub _ hA) hDU) _ hDU e
    have ad : A ⊆ D := eq ▸ subset_union_left
    have xa : x ∈ A := (bitx _).mp b
    have a6 : A.card = 6 := r.symm.trans (rank _ (hsub _ hA)) |>.symm
    have hn := card_sdiff_of_subset ad
    rw [d7,a6] at hn
    obtain ⟨z,hz⟩ := card_eq_one.mp hn
    have zz : z ∈ D \ A := hz.symm ▸ mem_singleton_self _
    have zo : z ∈ O := by
      by_contra! t
      have q := mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨hDU (mem_sdiff.mp zz).1,t⟩)
      exact (mem_sdiff.mp zz).2 (q.symm ▸ xa)
    have ae : A = D \ {z} := by rw [← hz,Finset.sdiff_sdiff_eq_self ad]
    have zj : z ∈ J := mem_filter.mpr ⟨mem_inter.mpr ⟨zo,(mem_sdiff.mp zz).1⟩,ae ▸ hA⟩
    have zl : Z = J := if_pos m0
    obtain ⟨i,hi,_,p⟩ := forward z (zl.symm ▸ zj)
    have li : l = J.card := if_pos m0
    rw [zl,← li] at hi
    rw [ae,p]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

#print axioms cardinalityWeighted_nine_unique_octic_single_outer_seven
end UnionClosedBoundary
