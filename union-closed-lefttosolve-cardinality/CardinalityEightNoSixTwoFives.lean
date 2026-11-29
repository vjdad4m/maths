import CardinalityEightTwoIntersectingTriples
import CardinalityEightDirectRankCredit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Without six-sets, at most two quintics can support at most ten triples. -/
theorem eight_no_six_few_fives_triple_cap
    (F : Finset (Finset V)) (U : Finset V) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hn6 : ∀ A ∈ F, A.card ≠ 6)
    (hsmall : (F.filter (fun A => A.card = 5)).card ≤ 2) :
    (F.filter (fun A => A.card = 3)).card ≤ 10 := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let H := F.filter (fun A => A.card = 5)
  change T.card ≤ 10
  by_contra! hbig
  have tx (A : Finset V) (ha : A ∈ T) : A ∈ F ∧ A ⊆ U ∧ A.card = 3 :=
    ⟨(mem_filter.mp ha).1,hsub _ (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hpos (A B : Finset V) (ha : A ∈ T) (hb : B ∈ T) : 1 ≤ (A ∩ B).card := by
    have hi := card_union_add_card_inter A B
    have hn := hn6 _ (hu _ (tx A ha).1 _ (tx B hb).1)
    have hA := (tx A ha).2.2
    have hB := (tx B hb).2.2
    omega
  have ns : ¬ ∀ A ∈ T, ∀ B ∈ T, 2 ≤ (A ∩ B).card := by
    intro hh
    have hc := eight_two_intersecting_triples_le_six T U hU (fun A hA => (tx A hA).2) hh
    omega
  push Not at ns
  obtain ⟨A,ha,B,hb,hab⟩ := ns
  have sab : (A ∩ B).card = 1 := by have hi := hpos A B ha hb; omega
  let W := A ∪ B
  have hW5 : W.card = 5 := by
    have hi := card_union_add_card_inter A B
    have hA := (tx A ha).2.2
    have hB := (tx B hb).2.2
    change (A ∪ B).card = 5
    omega
  have hWH : W ∈ H := mem_filter.mpr ⟨hu _ (tx A ha).1 _ (tx B hb).1,hW5⟩
  have Tcovered : ∀ C ∈ T, ∃ S ∈ H, C ⊆ S := by
    intro C hC
    by_cases hCW : C ⊆ W
    · exact ⟨W,hWH,hCW⟩
    have c3 := (tx C hC).2.2
    have hI : (C ∩ W).card ≤ 2 := by
      have hs : C ∩ W ⊂ C := ssubset_of_subset_of_ne inter_subset_left
        (fun e => hCW (e ▸ inter_subset_right))
      have hlt := card_lt_card hs
      omega
    have some : (C ∩ A).card = 1 ∨ (C ∩ B).card = 1 := by
      by_contra! h
      have leA : C ∩ A ⊆ C ∩ W := inter_subset_inter (Subset.rfl : C ⊆ C) subset_union_left
      have leB : C ∩ B ⊆ C ∩ W := inter_subset_inter (Subset.rfl : C ⊆ C) subset_union_right
      have lowA := hpos C A hC ha
      have lowB := hpos C B hC hb
      have eA := eq_of_subset_of_card_le leA (by omega : (C ∩ W).card ≤ (C ∩ A).card)
      have eB := eq_of_subset_of_card_le leB (by omega : (C ∩ W).card ≤ (C ∩ B).card)
      have head : C ∩ W ⊆ A ∩ B := subset_inter (eA ▸ inter_subset_right) (eB ▸ inter_subset_right)
      have h1 := card_le_card head
      have h2 := card_le_card leA
      omega
    have make (X : Finset V) (hX : X ∈ T) (hi : (C ∩ X).card = 1) : ∃ S ∈ H, C ⊆ S := by
      have hX3 := (tx X hX).2.2
      have hW := card_union_add_card_inter C X
      exact ⟨C ∪ X,mem_filter.mpr ⟨hu _ (tx C hC).1 _ (tx X hX).1,by omega⟩,subset_union_left⟩
    exact some.elim (make A ha) (make B hb)
  have hne : H.card ≠ 0 := fun hz => by
    rw [card_eq_zero.mp hz] at hWH
    exact notMem_empty _ hWH
  change H.card ≤ 2 at hsmall
  have contained (A : Finset V) (hA : A ∈ H) (hT : ∀ B ∈ T, B ⊆ A) : T.card ≤ 10 := by
    have hc := card_le_card (show T ⊆ A.powersetCard 3 from fun B hB =>
      mem_powersetCard.mpr ⟨hT B hB,(tx B hB).2.2⟩)
    rw [card_powersetCard,(mem_filter.mp hA).2] at hc
    exact hc
  by_cases hH1 : H.card = 1
  · obtain ⟨S,hs⟩ := card_eq_one.mp hH1
    have hSH : S ∈ H := by rw [hs]; exact mem_singleton_self _
    apply (not_le_of_gt hbig) (contained S hSH _)
    intro X hX
    obtain ⟨Z,hZ,hXZ⟩ := Tcovered X hX
    rw [hs,mem_singleton] at hZ
    exact hZ ▸ hXZ
  have hrest : (H.erase W).card = 1 := by rw [card_erase_of_mem hWH]; omega
  obtain ⟨D,hD⟩ := card_eq_one.mp hrest
  have hDm : D ∈ H.erase W := by rw [hD]; exact mem_singleton_self _
  obtain ⟨hDW,hDH⟩ := mem_erase.mp hDm
  have only (S : Finset V) (hS : S ∈ H) : S = W ∨ S = D := by
    by_cases he : S = W
    · exact Or.inl he
    right
    have hh := mem_erase.mpr ⟨he,hS⟩
    rwa [hD,mem_singleton] at hh
  have cov (X : Finset V) (hX : X ∈ T) : X ⊆ W ∨ X ⊆ D := by
    obtain ⟨S,hs,hxs⟩ := Tcovered X hX
    rcases only S hs with rfl|rfl
    · exact Or.inl hxs
    · exact Or.inr hxs
  by_cases allW : ∀ X ∈ T, X ⊆ W
  · exact (not_le_of_gt hbig) (contained W hWH allW)
  by_cases allD : ∀ X ∈ T, X ⊆ D
  · exact (not_le_of_gt hbig) (contained D hDH allD)
  push Not at allW allD
  obtain ⟨X,hX,hXno⟩ := allW
  obtain ⟨Y,hY,hYno⟩ := allD
  have cross (R S P Q : Finset V) (hr : R ∈ T) (hs : S ∈ T)
      (hrP : R ⊆ P) (hNoR : ¬ R ⊆ Q) (hNoS : ¬ S ⊆ P)
      (onlyP : ∀ B ∈ H, B = P ∨ B = Q) :
      P ∩ S ⊆ R ∧ (P ∩ S).card = 2 := by
    have hI := card_union_add_card_inter R S
    have hR3 := (tx R hr).2.2
    have hS3 := (tx S hs).2.2
    have hf := hu R (tx R hr).1 S (tx S hs).1
    have h6 := hn6 _ hf
    have h5 : (R ∪ S).card ≠ 5 := by
      intro he
      rcases onlyP (R ∪ S) (mem_filter.mpr ⟨hf,he⟩) with hh|hh
      · exact hNoS (hh ▸ subset_union_right)
      · exact hNoR (hh ▸ subset_union_left)
    have big : 2 ≤ (R ∩ S).card := by omega
    have small : (P ∩ S).card ≤ 2 := by
      have hlt := card_lt_card (show P ∩ S ⊂ S from ssubset_of_subset_of_ne inter_subset_right
        (fun e => hNoS (e ▸ inter_subset_left)))
      omega
    have sub : R ∩ S ⊆ P ∩ S := inter_subset_inter hrP (Subset.rfl : S ⊆ S)
    have eq := eq_of_subset_of_card_le sub (by omega : (P ∩ S).card ≤ (R ∩ S).card)
    have hb := card_le_card sub
    exact ⟨eq ▸ inter_subset_left,by omega⟩
  let left := T.filter (fun Z => ¬ Z ⊆ D)
  let right := T.filter (fun Z => ¬ Z ⊆ W)
  let both := T.filter (fun Z => Z ⊆ W ∧ Z ⊆ D)
  have hleft : left.card ≤ 3 := by
    let I := W ∩ X
    have hi1 := (cross Y X W D hY hX ((cov Y hY).resolve_right hYno) hYno hXno only).2
    change I.card = 2 at hi1
    have hW5' := (mem_filter.mp hWH).2
    have hcap := card_le_card_of_injOn (fun R : Finset V => R \ I)
      (s := left) (t := (W \ I).powersetCard 1)
      (fun R hr => by
        obtain ⟨hR,hRn⟩ := mem_filter.mp hr
        have hRw := (cov R hR).resolve_right hRn
        have hi := cross R X W D hR hX hRw hRn hXno only
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left I hRw,by
          rw [card_sdiff_of_subset hi.1,(tx R hR).2.2,hi1]⟩)
      (fun R hr S hs eq => by
        have aR := (mem_filter.mp hr).1
        have nR := (mem_filter.mp hr).2
        have aS := (mem_filter.mp hs).1
        have nS := (mem_filter.mp hs).2
        have sr := (cross R X W D aR hX ((cov R aR).resolve_right nR) nR hXno only).1
        have ss := (cross S X W D aS hX ((cov S aS).resolve_right nS) nS hXno only).1
        have h := congrArg (fun A => A ∪ I) eq
        rwa [sdiff_union_of_subset sr,sdiff_union_of_subset ss] at h)
    rw [card_powersetCard,card_sdiff_of_subset inter_subset_left,hW5',hi1] at hcap
    exact hcap
  have hright : right.card ≤ 3 := by
    let I := D ∩ Y
    have flip (S : Finset V) (hS : S ∈ H) : S = D ∨ S = W := (only S hS).symm
    have hi1 : I.card = 2 := (cross X Y D W hX hY ((cov X hX).resolve_left hXno) hXno hYno flip).2
    have hcap := card_le_card_of_injOn (fun R : Finset V => R \ I)
      (s := right) (t := (D \ I).powersetCard 1)
      (fun R hr => by
        obtain ⟨hR,hRn⟩ := mem_filter.mp hr
        have hRd := (cov R hR).resolve_left hRn
        have hi := cross R Y D W hR hY hRd hRn hYno flip
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left I hRd,by
          rw [card_sdiff_of_subset hi.1,(tx R hR).2.2,hi1]⟩)
      (fun R hr S hs eq => by
        have aR := (mem_filter.mp hr).1
        have nR := (mem_filter.mp hr).2
        have aS := (mem_filter.mp hs).1
        have nS := (mem_filter.mp hs).2
        have sr := (cross R Y D W aR hY ((cov R aR).resolve_left nR) nR hYno flip).1
        have ss := (cross S Y D W aS hY ((cov S aS).resolve_left nS) nS hYno flip).1
        have h := congrArg (fun A => A ∪ I) eq
        rwa [sdiff_union_of_subset sr,sdiff_union_of_subset ss] at h)
    rw [card_powersetCard,card_sdiff_of_subset inter_subset_left,(mem_filter.mp hDH).2,hi1] at hcap
    exact hcap
  have hboth : both.card ≤ 1 := by
    have hi := card_union_add_card_inter D W
    have hD5 := (mem_filter.mp hDH).2
    have hW5 := (mem_filter.mp hWH).2
    have hneq := hn6 _ (hu D (mem_filter.mp hDH).1 W (mem_filter.mp hWH).1)
    have gt : 5 < (D ∪ W).card := by
      by_contra! he
      exact hDW ((eq_of_subset_of_card_le subset_union_left (by omega : (D ∪ W).card ≤ D.card)).trans
        (eq_of_subset_of_card_le subset_union_right (by omega : (D ∪ W).card ≤ W.card)).symm)
    apply card_le_one.mpr
    intro R hR S hS
    obtain ⟨hRt,hRw,hRd⟩ := mem_filter.mp hR
    obtain ⟨hSt,hSw,hSd⟩ := mem_filter.mp hS
    have e1 := eq_of_subset_of_card_le (subset_inter hRd hRw)
      (by have h := (tx R hRt).2.2; omega : (D ∩ W).card ≤ R.card)
    have e2 := eq_of_subset_of_card_le (subset_inter hSd hSw)
      (by have h := (tx S hSt).2.2; omega : (D ∩ W).card ≤ S.card)
    exact e1.trans e2.symm
  have hcover : T ⊆ left ∪ right ∪ both := by
    intro Z hZ
    by_cases hW : Z ⊆ W
    · by_cases hD : Z ⊆ D
      · exact mem_union_right _ (mem_filter.mpr ⟨hZ,hW,hD⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hZ,hD⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hZ,hW⟩))
  have h1 := (card_le_card hcover).trans (card_union_le (left ∪ right) both)
  have h2 := card_union_le (s := left) (t := right)
  omega

#print axioms eight_no_six_few_fives_triple_cap
end UnionClosedBoundary
