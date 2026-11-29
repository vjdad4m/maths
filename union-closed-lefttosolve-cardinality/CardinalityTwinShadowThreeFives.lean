import CardinalityIntersectingFourPairs

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem singleton_generated (Q : Finset (Finset V))
    (hu : ∀ A ∈ Q, ∀ B ∈ Q, A ∪ B ∈ Q)
    (S : Finset V) (hn : S.Nonempty) (hs : ∀ v ∈ S, ({v} : Finset V) ∈ Q) : S ∈ Q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hn
  | @insert v S hv ih =>
    have hh : ({v} : Finset V) ∈ Q := hs _ (mem_insert_self _ _)
    by_cases he : S = ∅
    · simpa [he] using hh
    · have hS := ih (nonempty_iff_ne_empty.mpr he)
          (fun y hy => hs _ (mem_insert_of_mem hy))
      simpa only [singleton_union] using hu _ hh _ hS

theorem twin_shadow_at_most_three_triples_singletons (Q : Finset (Finset V)) (D : Finset V)
    (hsub : ∀ A ∈ Q, A ⊆ D)
    (hu : ∀ A ∈ Q, ∀ B ∈ Q, A ∪ B ∈ Q)
    (ht : (Q.filter (fun A => A.card = 3)).card ≤ 3) :
    (Q.filter (fun A => A.card = 1)).card ≤ 3 := by
  classical
  let E := D.filter (fun v => ({v} : Finset V) ∈ Q)
  let S := Q.filter (fun A => A.card = 1)
  let T := Q.filter (fun A => A.card = 3)
  have hE : E.image (fun v => ({v} : Finset V)) = S := by
    ext A
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hv).2,card_singleton _⟩
    · intro h
      obtain ⟨ha,h1⟩ := mem_filter.mp h
      obtain ⟨v,rfl⟩ := card_eq_one.mp h1
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hsub _ ha (mem_singleton_self _),ha⟩,rfl⟩
  have hES : S.card = E.card := by
    rw [← hE,card_image_of_injective _]
    intro u v h
    simpa using h
  have hS : S.card ≤ 3 := by
    rw [hES]
    by_contra! h
    obtain ⟨A,hAE,hAc⟩ := exists_subset_card_eq (show 4 ≤ E.card by omega)
    have hI : A.powersetCard 3 ⊆ T := by
      intro R hR
      obtain ⟨hr,h3⟩ := mem_powersetCard.mp hR
      have hne := card_pos.mp (show 0 < R.card by omega)
      exact mem_filter.mpr ⟨singleton_generated Q hu R hne (fun y hy =>
        (mem_filter.mp (hAE (hr hy))).2),h3⟩
    have hc := card_le_card hI
    rw [card_powersetCard,hAc] at hc
    change 4 ≤ T.card at hc
    change T.card ≤ 3 at ht
    omega
  exact hS

/-- If a union-closed shadow has at most three triples and at most one
quartic, it has at most four pairs. -/
theorem twin_shadow_three_triples_one_quartic_pairs
    (Q : Finset (Finset V))
    (hu : ∀ A ∈ Q, ∀ B ∈ Q, A ∪ B ∈ Q)
    (ht : (Q.filter (fun A => A.card = 3)).card ≤ 3)
    (hq : (Q.filter (fun A => A.card = 4)).card ≤ 1) :
    (Q.filter (fun A => A.card = 2)).card ≤ 4 := by
  classical
  let P := Q.filter (fun A => A.card = 2)
  let T := Q.filter (fun A => A.card = 3)
  let R := Q.filter (fun A => A.card = 4)
  change P.card ≤ 4
  by_contra! hP
  have fp (A : Finset V) (hA : A ∈ P) : A ∈ Q ∧ A.card = 2 := mem_filter.mp hA
  by_cases hI : ∀ A ∈ P, ∀ B ∈ P, ¬ Disjoint A B
  · obtain ⟨x,hx⟩ := intersecting_four_pairs_common P (by omega)
      (fun A hA => (fp A hA).2) hI
    obtain ⟨A,hA⟩ := card_pos.mp (show 0 < P.card by omega)
    have haveint (B : Finset V) (hB : B ∈ P.erase A) : A ∩ B = {x} := by
      obtain ⟨hBA,hBP⟩ := mem_erase.mp hB
      have b2 := (fp B hBP).2
      have a2 := (fp A hA).2
      have hsub : ({x} : Finset V) ⊆ A ∩ B := singleton_subset_iff.mpr
        (mem_inter.mpr ⟨hx A hA,hx B hBP⟩)
      have hlt : (A ∩ B).card < 2 := by
        by_contra! he
        have eA : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
        have eB : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact hBA (eB.symm.trans eA)
      apply Eq.symm
      exact eq_of_subset_of_card_le hsub (by rw [card_singleton]; omega)
    have hb : (P.erase A).card ≤ T.card := by
      apply card_le_card_of_injOn (fun B => A ∪ B)
      · intro B hB
        have hs := card_union_add_card_inter A B
        rw [haveint B hB,card_singleton,(fp A hA).2,(fp B (mem_erase.mp hB).2).2] at hs
        exact mem_filter.mpr ⟨hu _ (fp A hA).1 _ (fp B (mem_erase.mp hB).2).1,show (A ∪ B).card = 3 by omega⟩
      · intro B hB C hC he
        have recover (S : Finset V) (hS : S ∈ P.erase A) : (A ∪ S) \ A ∪ {x} = S := by
          rw [← haveint S hS]
          ext v
          simp only [mem_union,mem_sdiff,mem_inter]
          tauto
        change A ∪ B = A ∪ C at he
        exact (recover B hB).symm.trans (he.symm ▸ recover C hC)
    rw [card_erase_of_mem hA] at hb
    change T.card ≤ 3 at ht
    omega
  push Not at hI
  obtain ⟨A,hA,B,hB,hdis⟩ := hI
  let W := A ∪ B
  have hW4 : W.card = 4 := by rw [card_union_of_disjoint hdis,(fp A hA).2,(fp B hB).2]
  have hWR : W ∈ R := mem_filter.mpr ⟨hu _ (fp A hA).1 _ (fp B hB).1,hW4⟩
  have cover : P ⊆ W.powersetCard 2 := by
    intro X hX
    refine mem_powersetCard.mpr ⟨?_,(fp X hX).2⟩
    by_contra hx
    obtain ⟨v,hvX,hvW⟩ := not_subset.mp hx
    have hEither : Disjoint X A ∨ Disjoint X B := by
      by_contra! hn
      obtain ⟨a,hax,haa⟩ := Finset.not_disjoint_iff.mp hn.1
      obtain ⟨b,hbx,hbb⟩ := Finset.not_disjoint_iff.mp hn.2
      have hnab : a ≠ b := fun e => disjoint_left.mp hdis haa (e.symm ▸ hbb)
      have hnva : v ≠ a := fun e => hvW (e.symm ▸ mem_union_left _ haa)
      have hnvb : v ≠ b := fun e => hvW (e.symm ▸ mem_union_right _ hbb)
      have hh : ({v,a,b} : Finset V) ⊆ X := by simp [insert_subset_iff,hvX,hax,hbx]
      have hl := card_le_card hh
      have h3 : ({v,a,b} : Finset V).card = 3 := by simp [hnva,hnvb,hnab]
      have hx2 := (fp X hX).2
      omega
    have case (Y : Finset V) (hY : Y ∈ P) (hd : Disjoint X Y) : False := by
      have hs : (X ∪ Y).card = 4 := by rw [card_union_of_disjoint hd,(fp X hX).2,(fp Y hY).2]
      have hR : X ∪ Y ∈ R := mem_filter.mpr ⟨hu _ (fp X hX).1 _ (fp Y hY).1,hs⟩
      have hh : X ∪ Y = W := card_le_one.mp hq _ hR _ hWR
      exact hx (hh ▸ subset_union_left)
    exact hEither.elim (case A hA) (case B hB)
  let Z := W.powersetCard 2 \ P
  have hZ1 : Z.card ≤ 1 := by
    rw [card_sdiff_of_subset cover,card_powersetCard,hW4]
    change 6 - P.card ≤ 1
    omega
  let Missing := W.powersetCard 3 \ T
  have miss1 : 1 ≤ Missing.card := by
    have h := card_sdiff_add_card_inter (W.powersetCard 3) T
    have hle := card_le_card (inter_subset_right : W.powersetCard 3 ∩ T ⊆ T)
    rw [card_powersetCard,hW4] at h
    change Missing.card + (W.powersetCard 3 ∩ T).card = 4 at h
    change T.card ≤ 3 at ht
    omega
  obtain ⟨X,hX⟩ := card_pos.mp miss1
  have impossible : False := by
    obtain ⟨hx,hXt⟩ := mem_sdiff.mp hX
    obtain ⟨hXW,hX3⟩ := mem_powersetCard.mp hx
    let Have := X.powersetCard 2 ∩ P
    let Lack := X.powersetCard 2 \ P
    have atMost : Have.card ≤ 1 := by
      apply card_le_one.mpr
      intro U hU Y hY
      by_contra! hn
      obtain ⟨hUX,hUP⟩ := mem_inter.mp hU
      obtain ⟨hYX,hYP⟩ := mem_inter.mp hY
      have hu2 := mem_powersetCard.mp hUX
      have hy2 := mem_powersetCard.mp hYX
      have hsub : U ∪ Y ⊆ X := union_subset hu2.1 hy2.1
      have hlt : 2 < (U ∪ Y).card := by
        by_contra! h
        have eU : U = U ∪ Y := eq_of_subset_of_card_le subset_union_left (by omega)
        have eY : Y = U ∪ Y := eq_of_subset_of_card_le subset_union_right (by omega)
        exact hn (eU.trans eY.symm)
      have hs : U ∪ Y = X := eq_of_subset_of_card_le hsub (by omega)
      have hj := hu _ (fp U hUP).1 _ (fp Y hYP).1
      exact hXt (mem_filter.mpr ⟨hs ▸ hj,hX3⟩)
    have hc : Lack.card + Have.card = 3 := by
      have h := card_sdiff_add_card_inter (X.powersetCard 2) P
      rw [card_powersetCard,hX3] at h
      exact h
    have hl : Lack ⊆ Z := by
      intro G hg
      obtain ⟨hG,hGP⟩ := mem_sdiff.mp hg
      obtain ⟨hs,h2⟩ := mem_powersetCard.mp hG
      exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hs.trans hXW,h2⟩,hGP⟩
    have hh := card_le_card hl
    omega
  exact impossible

/-- Three present singleton shadows and an extra pair force at least
three triple shadows. -/
theorem twin_shadow_three_singletons_four_pairs_triples
    (Q : Finset (Finset V)) (D : Finset V)
    (hsub : ∀ A ∈ Q, A ⊆ D)
    (hu : ∀ A ∈ Q, ∀ B ∈ Q, A ∪ B ∈ Q)
    (hs : (Q.filter (fun A => A.card = 1)).card = 3)
    (hp : 4 ≤ (Q.filter (fun A => A.card = 2)).card) :
    3 ≤ (Q.filter (fun A => A.card = 3)).card := by
  classical
  let E := D.filter (fun v => ({v} : Finset V) ∈ Q)
  let S := Q.filter (fun A => A.card = 1)
  let P := Q.filter (fun A => A.card = 2)
  let T := Q.filter (fun A => A.card = 3)
  have hE : E.image (fun v => ({v} : Finset V)) = S := by
    ext A
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hv).2,card_singleton _⟩
    · intro h
      obtain ⟨ha,h1⟩ := mem_filter.mp h
      obtain ⟨v,rfl⟩ := card_eq_one.mp h1
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hsub _ ha (mem_singleton_self _),ha⟩,rfl⟩
  have hES : S.card = E.card := by
    rw [← hE,card_image_of_injective _]
    intro a b he
    simpa using he
  have hE3 : E.card = 3 := hES.symm.trans hs
  have hET : E ∈ T := mem_filter.mpr ⟨singleton_generated Q hu E
    (card_pos.mp (by omega)) (fun v hv => (mem_filter.mp hv).2),hE3⟩
  have nex : ¬ ∀ X ∈ P, X ⊆ E := by
    intro h
    have he := card_le_card (show P ⊆ E.powersetCard 2 from fun A hA =>
      mem_powersetCard.mpr ⟨h A hA,(mem_filter.mp hA).2⟩)
    rw [card_powersetCard,hE3] at he
    change P.card ≤ 3 at he
    change 4 ≤ P.card at hp
    omega
  push Not at nex
  obtain ⟨X,hXP,hXE⟩ := nex
  obtain ⟨xf,x2⟩ := mem_filter.mp hXP
  have hI : (E ∩ X).card ≤ 1 := by
    have he : E ∩ X ⊂ X := ssubset_of_subset_of_ne inter_subset_right
      (fun h => hXE (h ▸ inter_subset_left))
    have hl := card_lt_card he
    omega
  have hN : 1 < (E \ X).card := by
    have h := card_sdiff_add_card_inter E X
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hN
  obtain ⟨ha,han⟩ := mem_sdiff.mp ha
  obtain ⟨hb,hbn⟩ := mem_sdiff.mp hb
  have team (v : V) (hv : v ∈ E) (hvn : v ∉ X) : insert v X ∈ T := by
    have h := hu _ ((mem_filter.mp hv).2) _ xf
    rw [singleton_union] at h
    exact mem_filter.mpr ⟨h,by rw [card_insert_of_notMem hvn,x2]⟩
  have xa : E ≠ insert a X := fun h => hXE (h.symm ▸ subset_insert _ _)
  have xb : E ≠ insert b X := fun h => hXE (h.symm ▸ subset_insert _ _)
  have ab : insert a X ≠ insert b X := fun h =>
    (mem_insert.mp (h ▸ mem_insert_self a X)).elim hab han
  have he : ({E,insert a X,insert b X} : Finset (Finset V)).card = 3 := by simp [xa,xb,ab]
  have hh := card_le_card (show ({E,insert a X,insert b X} : Finset (Finset V)) ⊆ T by
    simp [insert_subset_iff,hET,team a ha han,team b hb hbn])
  rwa [he] at hh

#print axioms twin_shadow_three_triples_one_quartic_pairs
#print axioms twin_shadow_three_singletons_four_pairs_triples
end UnionClosedBoundary
