import CardinalityNineNoSexticClique
import CardinalityNineOcticNoMiddleRanks

namespace UnionClosedBoundary.NineMask

def nonStarTripleBoard (c : ℕ) : List ℕ :=
  (List.range 512).filter (fun a => width a == 3 && a != 7 && a != 25 && a != c &&
    noSixTripleOk 7 a && noSixTripleOk 25 a && noSixTripleOk c a)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
theorem nonStarTripleBoards : ∀ c ∈ [14,26,42],
    (nonStarTripleBoard c).length ≤ 36 ∧
    searchPairedClique noSixTripleOk 36 17 (nonStarTripleBoard c) = false := by decide +kernel

private theorem tripleAnchorShape :
    ∀ v w z : Fin 4, 1 ≤ v.val → 1 ≤ w.val →
      width (rankAnchorMask 3 1 2 0 v.val w.val z.val) = 3 →
      rankAnchorMask 3 1 2 0 v.val w.val z.val ∈ [14,26,42] := by decide +kernel

end UnionClosedBoundary.NineMask

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

set_option maxRecDepth 7500 in
/-- The nine-point, triple-specific non-star intersection bound.
A family with at least twenty pairwise intersecting triples has a point
common to every triple. -/
theorem intersecting_triples_nine_twenty_common
    (U : Finset V) (T : Finset (Finset V)) (hU : U.card = 9)
    (hr : ∀ A ∈ T, A.card = 3) (hsub : ∀ A ∈ T, A ⊆ U)
    (hi : ∀ A ∈ T, ∀ B ∈ T, (A ∩ B).Nonempty) (t20 : 20 ≤ T.card) :
    ∃ x : V, ∀ A ∈ T, x ∈ A := by
  classical
  by_contra! bad
  by_cases h₂ : ∀ A ∈ T, ∀ B ∈ T, 2 ≤ (A ∩ B).card
  · have c := pairwise_two_intersecting_triple_count_nine U T hU hr hsub h₂
    omega
  push Not at h₂
  obtain ⟨A,hA,B,hB,lo⟩ := h₂
  have c : (A ∩ B).card = 1 := by
    have p := card_pos.mpr (hi _ hA _ hB)
    omega
  obtain ⟨k,hk⟩ := card_eq_one.mp c
  have x : k ∈ A ∩ B := hk.symm ▸ mem_singleton_self _
  obtain ⟨C,hC,kC⟩ := bad k
  have ar := hr _ hA
  have br := hr _ hB
  have cr := hr _ hC
  have au := hsub _ hA
  have bu := hsub _ hB
  have cu := hsub _ hC
  have eAB : A ≠ B := by
    intro e
    subst B
    have p := inter_eq_left.mpr (show A ⊆ A from Subset.rfl)
    rw [p,ar] at c
    omega
  have eAC : A ≠ C := fun e => kC (e ▸ (mem_inter.mp x).1)
  have eBC : B ≠ C := fun e => kC (e ▸ (mem_inter.mp x).2)
  obtain ⟨f,lim,rank,_,_,inj,inter,eA,eB,eC⟩ :=
    encode_nine_rank_and_marker_anchor U A B C hU au bu cu
  have na : f A = 7 := by rw [eA,ar]; rfl
  have j2 : ((U \ A) ∩ B).card = 2 := by
    have eq : (U \ A) ∩ B = B \ A := by
      ext v
      simp only [mem_inter,mem_sdiff]
      tauto
    have d : B \ A = B \ (A ∩ B) := by ext z; simp
    rw [eq,d,card_sdiff_of_subset inter_subset_right,br,c]
  have nb : f B = 25 := by rw [eB,ar,c,j2]; rfl
  let v := ((A \ B) ∩ C).card
  let w := (((U \ A) ∩ B) ∩ C).card
  let z := (((U \ A) \ B) ∩ C).card
  have k0 : ((A ∩ B) ∩ C).card = 0 := by
    rw [hk]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y h
    exact kC (mem_singleton.mp (mem_inter.mp h).1 ▸ (mem_inter.mp h).2)
  have vpos : 1 ≤ v := by
    obtain ⟨y,hy⟩ := hi _ hA _ hC
    obtain ⟨ya,yc⟩ := mem_inter.mp hy
    have yb : y ∉ B := by
      intro hb
      have e : y ∈ A ∩ B := mem_inter.mpr ⟨ya,hb⟩
      rw [hk] at e
      exact kC (mem_singleton.mp e ▸ yc)
    exact card_pos.mpr ⟨y,mem_inter.mpr ⟨mem_sdiff.mpr ⟨ya,yb⟩,yc⟩⟩
  have wpos : 1 ≤ w := by
    obtain ⟨y,hy⟩ := hi _ hB _ hC
    obtain ⟨yb,yc⟩ := mem_inter.mp hy
    have ya : y ∉ A := by
      intro ha
      have e : y ∈ A ∩ B := mem_inter.mpr ⟨ha,yb⟩
      rw [hk] at e
      exact kC (mem_singleton.mp e ▸ yc)
    exact card_pos.mpr ⟨y,mem_inter.mpr ⟨mem_inter.mpr ⟨mem_sdiff.mpr ⟨bu yb,ya⟩,yb⟩,yc⟩⟩
  have v3 : v ≤ 3 := (card_le_card inter_subset_right).trans_eq cr
  have w3 : w ≤ 3 := (card_le_card inter_subset_right).trans_eq cr
  have z3 : z ≤ 3 := (card_le_card inter_subset_right).trans_eq cr
  have e : f C = rankAnchorMask 3 1 2 0 v w z := by
    rw [ar,c,j2,k0] at eC
    exact eC
  have nc : f C ∈ [14,26,42] := by
    rw [e]
    have q := (rank _ cu).trans cr
    rw [e] at q
    exact NineMask.tripleAnchorShape ⟨v,by omega⟩ ⟨w,by omega⟩ ⟨z,by omega⟩ vpos wpos q
  let H := T \ {A,B,C}
  let K := H.image f
  have hkT : ({A,B,C} : Finset (Finset V)) ⊆ T := by
    intro R hR
    simp only [mem_insert,mem_singleton] at hR
    rcases hR with rfl|rfl|rfl <;> assumption
  have low : 17 ≤ K.card := by
    have eq : K.card = H.card := card_image_of_injOn
      (fun D hD E hE m => inj _ (hsub _ (mem_sdiff.mp hD).1) _ (hsub _ (mem_sdiff.mp hE).1) m)
    have sz : ({A,B,C} : Finset (Finset V)).card = 3 := by
      rw [card_insert_of_notMem (by simp [eAB,eAC]),
        card_insert_of_notMem (by simp [eBC]),card_singleton]
    rw [eq]
    change 17 ≤ (T \ {A,B,C}).card
    rw [card_sdiff_of_subset hkT,sz]
    omega
  have fit (D E : Finset V) (hd : D ∈ T) (he : E ∈ T) : noSixTripleOk (f D) (f E) = true := by
    have h := card_pos.mpr (hi _ hd _ he)
    unfold noSixTripleOk
    rw [← inter,rank _ (inter_subset_left.trans (hsub _ hd))]
    simp [show (D ∩ E).card ≠ 0 by omega]
  have on (v : ℕ) (hv : v ∈ K) : v ∈ nonStarTripleBoard (f C) := by
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hv
    obtain ⟨hT,avoid⟩ := mem_sdiff.mp hD
    have ma : f D ≠ 7 := fun t => avoid (by
      rw [inj _ (hsub _ hT) _ au (t.trans na.symm)]
      simp)
    have mb : f D ≠ 25 := fun t => avoid (by
      rw [inj _ (hsub _ hT) _ bu (t.trans nb.symm)]
      simp)
    have mc : f D ≠ f C := fun t => avoid (by
      rw [inj _ (hsub _ hT) _ cu t]
      simp)
    have a := fit _ _ hA hT
    have b := fit _ _ hB hT
    rw [na] at a
    rw [nb] at b
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (lim _),by
      simp [rank _ (hsub _ hT),hr _ hT,ma,mb,mc,a,b,fit _ _ hC hT]⟩
  have c := nonStarTripleBoards (f C) nc
  have t := searchPairedClique_complete noSixTripleOk 36 17 _ c.1 K on low
    (fun a ha b hb _ => by
      obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
      exact fit _ _ (mem_sdiff.mp hA).1 (mem_sdiff.mp hB).1)
  exact Bool.noConfusion (c.2.symm.trans t)

#print axioms intersecting_triples_nine_twenty_common
end UnionClosedBoundary
