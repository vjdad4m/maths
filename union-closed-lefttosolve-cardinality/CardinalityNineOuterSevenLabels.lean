import CardinalityNineBlockLabels
import CardinalityNineOuterSevenTables

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

/-- Distinct seven-sets containing a point missed by the only octic have
disjoint omitted pairs. There are at most four such seven-sets. -/
theorem outer_seven_omissions (F : Finset (Finset V)) (U O : Finset V) (x : V)
    (hU : U.card = 9) (hO : O.card = 8) (_hOU : O ⊆ U)
    (hx : U \ O = {x})
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (unique : ∀ A ∈ F, A.card = 8 → A = O) :
    let E := F.filter (fun A => A.card = 7 ∧ x ∈ A)
    (∀ A ∈ E, ∀ B ∈ E, A ≠ B → Disjoint (U \ A) (U \ B)) ∧ E.card ≤ 4 := by
  classical
  let E := F.filter (fun A => A.card = 7 ∧ x ∈ A)
  have hxo : x ∉ O := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self _)).2
  have dis (A : Finset V) (ha : A ∈ E) (B : Finset V) (hb : B ∈ E)
      (hne : A ≠ B) : Disjoint (U \ A) (U \ B) := by
    obtain ⟨hAF,ha7,xA⟩ := mem_filter.mp ha
    obtain ⟨hBF,hb7,_⟩ := mem_filter.mp hb
    have hF := hu _ hAF _ hBF
    have lo : 7 < (A ∪ B).card := by
      by_contra! hh
      have ea : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
      have eb : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
      exact hne (ea.trans eb.symm)
    have ub := union_subset (hsub _ hAF) (hsub _ hBF)
    have hi := card_le_card ub
    rw [hU] at hi
    have no8 : (A ∪ B).card ≠ 8 := fun h => hxo (unique _ hF h ▸ mem_union_left _ xA)
    have e : A ∪ B = U := eq_of_subset_of_card_le ub (by omega)
    apply Finset.disjoint_left.mpr
    intro z za zb
    have zu : z ∈ A ∪ B := e.symm ▸ (mem_sdiff.mp za).1
    exact (mem_union.mp zu).elim (mem_sdiff.mp za).2 (mem_sdiff.mp zb).2
  refine ⟨dis,?_⟩
  have sub : E.biUnion (fun A => U \ A) ⊆ O := by
    intro y hy
    obtain ⟨A,ha,hh⟩ := mem_biUnion.mp hy
    have yo := (mem_sdiff.mp hh).1
    by_contra! h
    have eq : y = x := mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨yo,h⟩)
    exact (mem_sdiff.mp hh).2 (eq.symm ▸ (mem_filter.mp ha).2.2)
  have le := card_le_card sub
  have c : (E.biUnion (fun A => U \ A)).card = ∑ A ∈ E, (U \ A).card :=
    card_biUnion (fun A ha B hb hn => dis A ha B hb hn)
  have sm : (∑ A ∈ E, (U \ A).card) = E.card * 2 := by
    rw [show (∑ A ∈ E, (U \ A).card) = ∑ _ ∈ E, (2:ℕ) from
      sum_congr rfl (fun A hA => by
        obtain ⟨hAF,a7,_⟩ := mem_filter.mp hA
        rw [card_sdiff_of_subset (hsub _ hAF),hU,a7])]
    simp
  rw [c,sm,hO] at le
  change E.card ≤ 4
  omega

/-- Normalize the omitted singleton and the disjoint omitted pairs at once. -/
theorem encode_nine_outer_sevens
    (U O : Finset V) (E : Finset (Finset V)) (k : ℕ) (x : V)
    (hU : U.card = 9) (hO : O ⊆ U) (hx : U \ O = {x})
    (hc : E.card = k) (hk : k ≤ 4)
    (he : ∀ A ∈ E, A ⊆ U ∧ A.card = 7 ∧ x ∈ A)
    (hd : ∀ A ∈ E, ∀ B ∈ E, A ≠ B → Disjoint (U \ A) (U \ B)) :
    ∃ enc : Finset V → ℕ,
      (∀ A, enc A < 512) ∧
      (∀ A ⊆ U, width (enc A) = A.card) ∧
      (∀ x < 512, ∃ A ⊆ U, enc A = x) ∧
      (∀ A B, enc (A ∪ B) = enc A ||| enc B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B) ∧
      (∀ A, (enc A).testBit 8 = true ↔ x ∈ A) ∧
      enc O = 255 ∧ (∀ y, y ∈ sevens k ↔ y ∈ E.image enc) := by
  classical
  let e : E ≃ Fin k := E.equivFinOfCardEq hc
  let A (i : Fin k) : E := e.symm i
  let P (i : Fin (k+1)) : Finset V :=
    if h : i.val < k then U \ (A ⟨i.val,h⟩).val else U \ O
  let Q (i : Fin (k+1)) : Finset (Fin 9) :=
    if i.val < k then bitset (3 <<< (2*i.val)) else bitset 256
  have pp : ∀ i, P i ⊆ U := by intro i; unfold P; split <;> exact sdiff_subset
  have cl : ∀ i : Fin 4, (bitset (3 <<< (2*i.val))).card = 2 := by decide +kernel
  have ct : (bitset 256).card = 1 := by decide +kernel
  have same (i : Fin (k+1)) : (P i).card = (Q i).card := by
    by_cases h : i.val < k
    · unfold P Q
      rw [dif_pos h,if_pos h]
      have inf := he _ (A ⟨i.val,h⟩).property
      rw [card_sdiff_of_subset inf.1,hU,inf.2.1]
      exact (cl ⟨i.val,by omega⟩).symm
    · unfold P Q
      rw [dif_neg h,if_neg h,hx,card_singleton,ct]
  have dp (i j : Fin (k+1)) (hij : i ≠ j) : Disjoint (P i) (P j) := by
    unfold P
    split
    · rename_i hi
      split
      · rename_i hj
        apply hd _ (A ⟨i.val,hi⟩).property _ (A ⟨j.val,hj⟩).property
        intro a
        have qq := e.symm.injective (Subtype.ext a)
        exact hij (Fin.ext (congrArg (fun z : Fin k => z.val) qq))
      · rw [hx]
        apply Finset.disjoint_left.mpr
        intro z za zb
        have q := he _ (A ⟨i.val,hi⟩).property
        exact (mem_sdiff.mp za).2 (mem_singleton.mp zb ▸ q.2.2)
    · rename_i hi
      split
      · rename_i hj
        rw [hx]
        apply Finset.disjoint_left.mpr
        intro z za zb
        have q := he _ (A ⟨j.val,hj⟩).property
        exact (mem_sdiff.mp zb).2 (mem_singleton.mp za ▸ q.2.2)
      · rename_i hj
        exact False.elim (hij (Fin.ext (by have := i.isLt; have := j.isLt; omega)))
  have dc : ∀ i j : Fin 4, i ≠ j →
      Disjoint (bitset (3 <<< (2*i.val))) (bitset (3 <<< (2*j.val))) := by decide +kernel
  have dx : ∀ i : Fin 4, Disjoint (bitset (3 <<< (2*i.val))) (bitset 256) := by decide +kernel
  have dq (i j : Fin (k+1)) (hij : i ≠ j) : Disjoint (Q i) (Q j) := by
    unfold Q
    split
    · rename_i hi
      split
      · rename_i hj
        refine dc ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ ?_
        intro eq
        exact hij (Fin.ext (congrArg (fun z : Fin 4 => z.val) eq))
      · exact dx ⟨i.val,by omega⟩
    · rename_i hi
      split
      · rename_i hj
        exact (dx ⟨j.val,by omega⟩).symm
      · rename_i hj
        exact False.elim (hij (Fin.ext (by have := i.isLt; have := j.isLt; omega)))
  obtain ⟨enc,lim,rank,surj,join,inj,inter,mark,cm⟩ :=
    encode_nine_mark_blocks U hU P Q pp same dp dq
  have ex : enc ({x} : Finset V) = 256 := by
    have h := mark (Fin.last k)
    dsimp only [P,Q,Fin.val_last] at h
    rw [dif_neg (Nat.lt_irrefl _),if_neg (Nat.lt_irrefl _),hx] at h
    exact h.trans (by decide +kernel)
  have rest (A : Finset V) : (enc A).testBit 8 = true ↔ x ∈ A := by
    have h := inter A {x}
    rw [ex] at h
    have test := congrArg (fun n : ℕ => n.testBit 8) h
    rw [Nat.testBit_and,show Nat.testBit 256 8 = true by decide,Bool.and_true] at test
    by_cases ht : x ∈ A
    · have eq : A ∩ {x} = {x} := inter_eq_right.mpr (singleton_subset_iff.mpr ht)
      rw [eq,ex,show Nat.testBit 256 8 = true by decide] at test
      simp [ht,test.symm]
    · have eq : A ∩ {x} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact ht ((mem_singleton.mp (mem_inter.mp hz).2) ▸ (mem_inter.mp hz).1)
      have z : enc (∅ : Finset V) = 0 := widthZero _ (lim _) (rank _ (empty_subset _))
      rw [eq,z] at test
      simp [ht,test.symm]
  have oct : enc O = 255 := by
    have h := cm (Fin.last k)
    dsimp only [P,Q,Fin.val_last] at h
    rw [dif_neg (Nat.lt_irrefl _),if_neg (Nat.lt_irrefl _),Finset.sdiff_sdiff_eq_self hO] at h
    exact h.trans (by decide +kernel)
  have m (i : Fin k) : enc (A i).val = nineSeven i.val := by
    have h := cm i.castSucc
    dsimp only [P,Q,Fin.val_castSucc] at h
    rw [dif_pos i.isLt,if_pos i.isLt,Finset.sdiff_sdiff_eq_self (he _ (A i).property).1] at h
    have v : ∀ j : Fin 4, bits ((univ : Finset (Fin 9)) \ bitset (3 <<< (2*j.val))) =
        nineSeven j.val := by decide +kernel
    exact h.trans (v ⟨i.val,by have := i.isLt; omega⟩)
  refine ⟨enc,lim,rank,surj,join,inj,rest,oct,?_⟩
  intro a
  unfold sevens
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    let t : Fin k := ⟨i,List.mem_range.mp hi⟩
    exact mem_image.mpr ⟨(A t).val,(A t).property,m t⟩
  · intro ha
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
    let i := e ⟨B,hB⟩
    have eq : (A i).val = B := by simp [A,i]
    exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,(m i).symm.trans (congrArg enc eq)⟩

#print axioms outer_seven_omissions
#print axioms encode_nine_outer_sevens
end UnionClosedBoundary
