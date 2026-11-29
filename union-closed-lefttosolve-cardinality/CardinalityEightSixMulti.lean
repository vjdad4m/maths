import CardinalityEightSixNoLarge

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem fullPartner (U A B : Finset V)
    (hu : U.card = 8) (ha : A.card = 4) (hb : B.card = 4)
    (h : A ∪ B = U) : B = U \ A := by
  have hj := card_union_add_card_inter A B
  rw [h,hu,ha,hb] at hj
  have he : A ∩ B = ∅ := card_eq_zero.mp (by omega)
  ext x
  rw [mem_sdiff,← h,mem_union]
  constructor
  · intro hx
    refine ⟨Or.inr hx,fun hx' => ?_⟩
    have : x ∈ A ∩ B := mem_inter.mpr ⟨hx',hx⟩
    simp [he] at this
  · rintro ⟨hx,hna⟩
    exact hx.resolve_left hna

/-- With at most three six-sets and three five-sets, no seven-set, and all
six-set pairs covering the universe, a four-uniform layer has at most
ten members. Count across six-set containers using an exclusive four-set. -/
theorem fourFamily_small_six_layer (D R S : Finset (Finset V)) (U : Finset V)
    (hU : U.card = 8) (hs : S.card ≤ 3) (hr : R.card ≤ 3)
    (hD : ∀ A ∈ D, A.card = 4)
    (hR : ∀ A ∈ R, A.card = 5)
    (hS : ∀ A ∈ S, A.card = 6)
    (hDD : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → A ∪ B = U ∨ A ∪ B ∈ R ∨ A ∪ B ∈ S)
    (hRR : ∀ A ∈ R, ∀ B ∈ R, A ≠ B → A ∪ B = U ∨ A ∪ B ∈ S)
    (hSS : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∪ B = U) :
    D.card ≤ 10 := by
  classical
  by_contra hn
  have carry (A B E : Finset V) (ha : A ∈ D) (hb : B ∈ R) (he : E ∈ R)
      (hab : A ⊆ B) (hae : A ⊆ E) (hne : B ≠ E) : B ∪ E ∈ S := by
    rcases hRR B hb E he hne with h|h
    · have hInt := card_le_card (subset_inter hab hae)
      have hEq := card_union_add_card_inter B E
      rw [h,hU,hR B hb,hR E he] at hEq
      rw [hD A ha] at hInt
      omega
    · exact h
  have cover (A : Finset V) (ha : A ∈ D) : ∃ C ∈ S, A ⊆ C := by
    by_contra hout
    let P := R.filter (fun B => A ⊆ B)
    have hP : P.card ≤ 1 := by
      apply card_le_one.mpr
      intro B hb E he
      obtain ⟨hbR,hab⟩ := mem_filter.mp hb
      obtain ⟨heR,hae⟩ := mem_filter.mp he
      by_contra hne
      exact hout ⟨B ∪ E,carry A B E ha hbR heR hab hae hne,hab.trans subset_union_left⟩
    let W := P.biUnion (fun B => B.powersetCard 4)
    have hW : W.card ≤ P.card * 5 := by
      have h := card_biUnion_le (s := P) (t := fun B => B.powersetCard 4)
      have hf : ∀ B ∈ P, (B.powersetCard 4).card = 5 := fun B hb => by
        rw [card_powersetCard,hR B (mem_filter.mp hb).1]
        decide
      rw [sum_congr rfl hf] at h
      simpa using h
    have hcov : D ⊆ insert A (insert (U \ A) W) := by
      intro B hb
      by_cases haB : A = B
      · exact mem_insert.mpr (Or.inl haB.symm)
      · rcases hDD A ha B hb haB with h|h|h
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (fullPartner U A B hU (hD A ha) (hD B hb) h))))
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
            (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨h,subset_union_left⟩,
              mem_powersetCard.mpr ⟨subset_union_right,hD B hb⟩⟩))))
        · exact (hout ⟨_,h,subset_union_left⟩).elim
    have hl := card_le_card hcov
    have h2 := card_insert_le (s := W) (U \ A)
    have h1 := card_insert_le (s := insert (U \ A) W) A
    omega
  have excl : ∃ (A C : Finset V), A ∈ D ∧ C ∈ S ∧ A ⊆ C ∧
      ∀ E ∈ S, A ⊆ E → E = C := by
    by_contra h
    let P := (S ×ˢ S).image (fun p => p.1 ∩ p.2)
    have hP : P.card ≤ 9 := by
      calc
        P.card ≤ (S ×ˢ S).card := card_image_le
        _ = S.card*S.card := card_product S S
        _ ≤ 9 := (Nat.mul_le_mul hs hs).trans (by decide)
    have cv : D ⊆ P := by
      intro A ha
      obtain ⟨C,hc,haC⟩ := cover A ha
      have existsE : ∃ E ∈ S, A ⊆ E ∧ E ≠ C := by
        by_contra hnE
        exact h ⟨A,C,ha,hc,haC,fun E he haE => by
          by_contra hne
          exact hnE ⟨E,he,haE,hne⟩⟩
      obtain ⟨E,he,haE,hne⟩ := existsE
      have hCard : (C ∩ E).card = 4 := by
        have heq := card_union_add_card_inter C E
        rw [hSS C hc E he hne.symm,hU,hS C hc,hS E he] at heq
        omega
      exact mem_image.mpr ⟨(C,E),mem_product.mpr ⟨hc,he⟩,
        (eq_of_subset_of_card_le (subset_inter haC haE) (by rw [hCard,hD A ha])).symm⟩
    have := card_le_card cv
    omega
  obtain ⟨A,C,ha,hc,haC,unique⟩ := excl
  let I := D.filter (fun B => B ⊆ C)
  let O := D.filter (fun B => ¬ B ⊆ C)
  have inside : I.card ≤ 6 := fourFamily_inside_six I R C (hS C hc) hr
    (fun B hb => ⟨(mem_filter.mp hb).2,hD B (mem_filter.mp hb).1⟩) (by
      intro X hx Y hy h5
      have hxD := (mem_filter.mp hx).1
      have hyD := (mem_filter.mp hy).1
      have hne : X ≠ Y := by rintro rfl; simp [hD X hxD] at h5
      rcases hDD X hxD Y hyD hne with h|h|h
      · rw [h,hU] at h5
        contradiction
      · exact h
      · rw [hS _ h] at h5
        contradiction)
  let P := R.filter (fun B => A ⊆ B ∧ ¬ B ⊆ C)
  have hP : P.card ≤ 1 := by
    apply card_le_one.mpr
    intro B hb E he
    obtain ⟨hbR,hab,hbc⟩ := mem_filter.mp hb
    obtain ⟨heR,hae,_⟩ := mem_filter.mp he
    by_contra hne
    have hu := carry A B E ha hbR heR hab hae hne
    have eq := unique _ hu (hab.trans subset_union_left)
    exact hbc (eq ▸ subset_union_left)
  let B := if h : P.Nonempty then Classical.choose h else ∅
  have eqB (X : Finset V) (hx : X ∈ P) : X = B := by
    have hn : P.Nonempty := ⟨X,hx⟩
    rw [show B = Classical.choose hn by simp [B,hn]]
    exact card_le_one.mp hP _ hx _ (Classical.choose_spec hn)
  let L := (S.erase C).image (fun E => B ∩ E)
  have hL : L.card ≤ 2 := by
    have hi : L.card ≤ (S.erase C).card := card_image_le
    rw [card_erase_of_mem hc] at hi
    omega
  have ho : O ⊆ insert (U \ A) L := by
    intro X hx
    obtain ⟨hxD,hxc⟩ := mem_filter.mp hx
    have hne : A ≠ X := fun eq => hxc (eq ▸ haC)
    rcases hDD A ha X hxD hne with h|h|h
    · exact mem_insert.mpr (Or.inl (fullPartner U A X hU (hD A ha) (hD X hxD) h))
    · have hu : A ∪ X ∈ P := mem_filter.mpr ⟨h,subset_union_left,
        fun hsub => hxc (subset_union_right.trans hsub)⟩
      have eq := eqB _ hu
      obtain ⟨E,he,hxE⟩ := cover X hxD
      have hEC : E ≠ C := fun hh => hxc (hh ▸ hxE)
      have haE : ¬ A ⊆ E := fun hh => hEC (unique E he hh)
      have nm : ∃ a ∈ A, a ∉ E := by
        by_contra hnone
        apply haE
        intro a ha'
        by_contra hnE
        exact hnone ⟨a,ha',hnE⟩
      obtain ⟨a,haA,haNot⟩ := nm
      have hab : a ∈ B := eq ▸ mem_union_left X haA
      have hcap : (B ∩ E).card ≤ 4 := by
        have hie : B ∩ E ⊆ B.erase a := by
          intro x hx
          obtain ⟨hxB,hxE⟩ := mem_inter.mp hx
          exact mem_erase.mpr ⟨fun e => haNot (e ▸ hxE),hxB⟩
        have hcB : B.card = 5 := eq ▸ hR _ h
        have h := card_le_card hie
        rw [card_erase_of_mem hab,hcB] at h
        exact h
      have heq : X = B ∩ E := eq_of_subset_of_card_le
        (subset_inter (eq ▸ subset_union_right) hxE) (by rwa [hD X hxD])
      exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨E,mem_erase.mpr ⟨hEC,he⟩,heq.symm⟩))
    · have eq := unique _ h subset_union_left
      exact (hxc (eq ▸ subset_union_right)).elim
  have hO := card_le_card ho
  have hI := card_insert_le (s := L) (U \ A)
  have hcount := card_filter_add_card_filter_not (s := D) (fun B => B ⊆ C)
  change I.card + O.card = D.card at hcount
  omega

#print axioms fourFamily_small_six_layer

end UnionClosedBoundary
