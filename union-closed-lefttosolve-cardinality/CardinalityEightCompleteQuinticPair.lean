import CardinalitySevenComplete

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Two complete quintics force either at least six quintics or at least
nine six-sets. Here complete means that every contained quartic is present. -/
theorem eight_complete_quintic_pair_forces_large_ranks
    (F : Finset (Finset V)) (U A B : Finset V)
    (hU : U.card = 8) (hAF : A ∈ F) (hBF : B ∈ F)
    (hA : A.card = 5) (hB : B.card = 5) (hAB : A ≠ B)
    (hsub : ∀ X ∈ F, X ⊆ U) (hu : ∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F)
    (ac : ∀ X ⊆ A, X.card = 4 → X ∈ F)
    (bc : ∀ X ⊆ B, X.card = 4 → X ∈ F) :
    6 ≤ (F.filter (fun X => X.card = 5)).card ∨
    9 ≤ (F.filter (fun X => X.card = 6)).card := by
  classical
  let I := A ∩ B
  let L := A \ B
  let R := B \ A
  have hLI : L.card + I.card = 5 := (card_sdiff_add_card_inter A B).trans hA
  have hRI : R.card + I.card = 5 := by
    change (B \ A).card + (A ∩ B).card = 5
    rw [inter_comm A B,card_sdiff_add_card_inter,hB]
  have hI2 : 2 ≤ I.card := by
    have h := card_union_add_card_inter A B
    have hle := card_le_card (union_subset (hsub A hAF) (hsub B hBF))
    rw [hU] at hle
    change (A ∪ B).card + I.card = A.card+B.card at h
    omega
  have hI4 : I.card ≤ 4 := by
    have hN : I ≠ A := fun e => hAB (eq_of_subset_of_card_le
      (show A ⊆ B from e ▸ inter_subset_right) (by omega))
    have hh := card_lt_card (ssubset_of_subset_of_ne (inter_subset_left : I ⊆ A) hN)
    change I.card < A.card at hh
    omega
  by_cases h3 : 3 ≤ I.card
  · left
    let K := I.powersetCard 3
    let Fives := F.filter (fun X => X.card = 5)
    let Out := (Fives.erase A).erase B
    let form : (Finset V × V) × V → Finset V := fun q => insert q.1.2 (insert q.2 q.1.1)
    have matched (J : Finset V) (hJ : J ∈ K) (a : V) (ha : a ∈ L)
        (b : V) (hb : b ∈ R) :
        form ((J,a),b) ∈ Out ∧ form ((J,a),b) ∩ I = J := by
      obtain ⟨hJI,hJ3⟩ := mem_powersetCard.mp hJ
      obtain ⟨haA,haB⟩ := mem_sdiff.mp ha
      obtain ⟨hbB,hbA⟩ := mem_sdiff.mp hb
      have anJ : a ∉ J := fun h => haB (mem_inter.mp (hJI h)).2
      have bnJ : b ∉ J := fun h => hbA (mem_inter.mp (hJI h)).1
      have hab : a ≠ b := fun h => hbA (h ▸ haA)
      have ha4 : (insert a J).card = 4 := by rw [card_insert_of_notMem anJ,hJ3]
      have hb4 : (insert b J).card = 4 := by rw [card_insert_of_notMem bnJ,hJ3]
      have faa := ac _ (insert_subset_iff.mpr ⟨haA,hJI.trans inter_subset_left⟩) ha4
      have fbb := bc _ (insert_subset_iff.mpr ⟨hbB,hJI.trans inter_subset_right⟩) hb4
      have hEq : form ((J,a),b) = insert a J ∪ insert b J := by
        ext x
        simp [form,or_left_comm]
      have hCard : (form ((J,a),b)).card = 5 := by
        change (insert a (insert b J)).card = 5
        rw [card_insert_of_notMem (by simp [hab,anJ]),hb4]
      have af : a ∈ form ((J,a),b) := mem_insert_self _ _
      have bf : b ∈ form ((J,a),b) := mem_insert_of_mem (mem_insert_self _ _)
      have hfA : form ((J,a),b) ≠ A := fun eq => hbA (eq ▸ bf)
      have hfB : form ((J,a),b) ≠ B := fun eq => haB (eq ▸ af)
      refine ⟨mem_erase.mpr ⟨hfB,mem_erase.mpr ⟨hfA,mem_filter.mpr ⟨hEq.symm ▸ hu _ faa _ fbb,hCard⟩⟩⟩,?_⟩
      ext v
      simp only [form,mem_inter,mem_insert]
      constructor
      · rintro ⟨hv,hi⟩
        rcases hv with rfl | rfl | h
        · exact (haB (mem_inter.mp hi).2).elim
        · exact (hbA (mem_inter.mp hi).1).elim
        · exact h
      · intro h
        exact ⟨Or.inr (Or.inr h),hJI h⟩
    have count : ((K ×ˢ L) ×ˢ R).card ≤ Out.card := by
      apply card_le_card_of_injOn form
      · rintro ⟨⟨J,a⟩,b⟩ h
        have hq := mem_product.mp h
        have hq' := mem_product.mp hq.1
        exact (matched J hq'.1 a hq'.2 b hq.2).1
      · rintro ⟨⟨J,a⟩,b⟩ h ⟨⟨J',a'⟩,b'⟩ h' eq
        obtain ⟨h1,hb⟩ := mem_product.mp h
        obtain ⟨hJ,ha⟩ := mem_product.mp h1
        obtain ⟨h2,hb'⟩ := mem_product.mp h'
        obtain ⟨hJ',ha'⟩ := mem_product.mp h2
        have hJJ : J = J' := (matched J hJ a ha b hb).2.symm.trans
          (((congrArg (fun X => X ∩ I) eq)).trans (matched J' hJ' a' ha' b' hb').2)
        have af : a ∈ form ((J,a),b) := mem_insert_self _ _
        have bf : b ∈ form ((J,a),b) := mem_insert_of_mem (mem_insert_self _ _)
        have af' : a ∈ form ((J',a'),b') := eq ▸ af
        have bf' : b ∈ form ((J',a'),b') := eq ▸ bf
        have hJI := (mem_powersetCard.mp hJ').1
        have ea : a = a' := by
          rcases mem_insert.mp af' with h | h
          · exact h
          rcases mem_insert.mp h with h | h
          · exact ((mem_sdiff.mp ha).2 (h.symm ▸ (mem_sdiff.mp hb').1)).elim
          · exact ((mem_sdiff.mp ha).2 (mem_inter.mp (hJI h)).2).elim
        have eb : b = b' := by
          rcases mem_insert.mp bf' with h | h
          · exact ((mem_sdiff.mp hb).2 (h.symm ▸ (mem_sdiff.mp ha').1)).elim
          rcases mem_insert.mp h with h | h
          · exact h
          · exact ((mem_sdiff.mp hb).2 (mem_inter.mp (hJI h)).1).elim
        subst J'; subst a'; subst b'; rfl
    have hd : ((K ×ˢ L) ×ˢ R).card = 4 := by
      rw [card_product,card_product,card_powersetCard]
      rcases (show I.card = 3 ∨ I.card = 4 by omega) with h|h
      · have hL : L.card = 2 := by omega
        have hR : R.card = 2 := by omega
        rw [h,hL,hR]; decide
      · have hL : L.card = 1 := by omega
        have hR : R.card = 1 := by omega
        rw [h,hL,hR]; decide
    have hfa : A ∈ Fives := mem_filter.mpr ⟨hAF,hA⟩
    have hfb : B ∈ Fives.erase A := mem_erase.mpr ⟨hAB.symm,mem_filter.mpr ⟨hBF,hB⟩⟩
    rw [hd] at count
    change 4 ≤ ((Fives.erase A).erase B).card at count
    rw [card_erase_of_mem hfb,card_erase_of_mem hfa] at count
    change 6 ≤ Fives.card
    omega
  · right
    have hIeq : I.card = 2 := by omega
    have hLeq : L.card = 3 := by omega
    have hReq : R.card = 3 := by omega
    let form : Finset V × Finset V → Finset V := fun q => (I ∪ q.1) ∪ q.2
    have mk (P Q : Finset V) (hP : P ∈ L.powersetCard 2) (hQ : Q ∈ R.powersetCard 2) :
        form (P,Q) ∈ F ∧ (form (P,Q)).card = 6 ∧ form (P,Q) ∩ L = P ∧ form (P,Q) ∩ R = Q := by
      obtain ⟨hPL,hP2⟩ := mem_powersetCard.mp hP
      obtain ⟨hQR,hQ2⟩ := mem_powersetCard.mp hQ
      have dP : Disjoint I P := disjoint_left.mpr (fun z hz hP => (mem_sdiff.mp (hPL hP)).2 (mem_inter.mp hz).2)
      have dQ : Disjoint I Q := disjoint_left.mpr (fun z hz hQ => (mem_sdiff.mp (hQR hQ)).2 (mem_inter.mp hz).1)
      have faf : I ∪ P ∈ F := ac _ (union_subset inter_subset_left (hPL.trans sdiff_subset))
        (by rw [card_union_of_disjoint dP,hIeq,hP2])
      have fbf : I ∪ Q ∈ F := bc _ (union_subset inter_subset_right (hQR.trans sdiff_subset))
        (by rw [card_union_of_disjoint dQ,hIeq,hQ2])
      have fEq : form (P,Q) = (I ∪ P) ∪ (I ∪ Q) := by
        ext z
        simp [form,or_left_comm]
      have dPQ : Disjoint (I ∪ P) Q := by
        apply disjoint_left.mpr
        intro z hz hQ
        exact (mem_sdiff.mp (hQR hQ)).2 ((mem_union.mp hz).elim
          (fun h => (mem_inter.mp h).1) (fun h => (mem_sdiff.mp (hPL h)).1))
      refine ⟨fEq.symm ▸ hu _ faf _ fbf,?_,?_,?_⟩
      · change ((I ∪ P) ∪ Q).card = 6
        rw [card_union_of_disjoint dPQ,card_union_of_disjoint dP,hIeq,hP2,hQ2]
      · ext z
        simp only [form,mem_inter,mem_union]
        constructor
        · rintro ⟨⟨h|h⟩|h,hL⟩
          · exact ((mem_sdiff.mp hL).2 (mem_inter.mp h).2).elim
          · exact h
          · exact ((mem_sdiff.mp hL).2 (mem_sdiff.mp (hQR h)).1).elim
        · intro h
          exact ⟨Or.inl (Or.inr h),hPL h⟩
      · ext z
        simp only [form,mem_inter,mem_union]
        constructor
        · rintro ⟨⟨h|h⟩|h,hR⟩
          · exact ((mem_sdiff.mp hR).2 (mem_inter.mp h).1).elim
          · exact ((mem_sdiff.mp hR).2 (mem_sdiff.mp (hPL h)).1).elim
          · exact h
        · intro h
          exact ⟨Or.inr h,hQR h⟩
    have count : (L.powersetCard 2 ×ˢ R.powersetCard 2).card ≤
        (F.filter (fun X => X.card = 6)).card := by
      apply card_le_card_of_injOn form
      · intro x hx
        have h := mk _ _ (mem_product.mp hx).1 (mem_product.mp hx).2
        exact mem_filter.mpr ⟨h.1,h.2.1⟩
      · intro x hx y hy e
        have h1 := mk _ _ (mem_product.mp hx).1 (mem_product.mp hx).2
        have h2 := mk _ _ (mem_product.mp hy).1 (mem_product.mp hy).2
        exact Prod.ext (h1.2.2.1.symm.trans ((congrArg (fun Z => Z ∩ L) e).trans h2.2.2.1))
          (h1.2.2.2.symm.trans ((congrArg (fun Z => Z ∩ R) e).trans h2.2.2.2))
    rw [card_product,card_powersetCard,card_powersetCard,hLeq,hReq] at count
    exact count

#print axioms eight_complete_quintic_pair_forces_large_ranks
end UnionClosedBoundary
