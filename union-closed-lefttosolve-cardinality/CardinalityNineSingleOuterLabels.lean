import CardinalityNineOuterSevenLabels

namespace UnionClosedBoundary.NineMask
def innerSevenCode (i : ℕ) : ℕ := 255 ^^^ (1 <<< (i+2))
def outerSixCode (i : ℕ) : ℕ := 508 ^^^ (1 <<< (i+2))
def innerSevenCodes (m : ℕ) : List ℕ := (List.range m).map innerSevenCode
def outerSixCodes (m : ℕ) : List ℕ := (List.range m).map outerSixCode
end UnionClosedBoundary.NineMask

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

/-- Mark additionally an arbitrary subset of the six ordinary points.
Used to put either the inner-seven or outer-six omissions in initial order. -/
theorem encode_nine_single_outer_with_marks
    (U O D Z : Finset V) (x : V) (hU : U.card = 9)
    (hO : O ⊆ U) (hD : D ⊆ U) (d7 : D.card = 7) (xD : x ∈ D)
    (hx : U \ O = {x}) (hZ : Z ⊆ O ∩ D) (zt : Z.card ≤ 6) :
    ∃ enc : Finset V → ℕ,
      (∀ A, enc A < 512) ∧
      (∀ A ⊆ U, width (enc A) = A.card) ∧
      (∀ a < 512, ∃ A ⊆ U, enc A = a) ∧
      (∀ A B, enc (A ∪ B) = enc A ||| enc B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B) ∧
      (∀ A, (enc A).testBit 8 = true ↔ x ∈ A) ∧ enc O = 255 ∧ enc D = 508 ∧
      (∀ z ∈ Z, ∃ i < Z.card, enc (O \ {z}) = innerSevenCode i ∧ enc (D \ {z}) = outerSixCode i) ∧
      (∀ i < Z.card, ∃ z ∈ Z, enc (O \ {z}) = innerSevenCode i ∧ enc (D \ {z}) = outerSixCode i) := by
  classical
  let X := U \ O
  let Y := U \ D
  let n := Z.card
  let e : Z ≃ Fin n := Z.equivFinOfCardEq rfl
  let v (i : Fin n) : V := (e.symm i).val
  have vx (i : Fin n) : v i ∈ O ∧ v i ∈ D := mem_inter.mp (hZ (e.symm i).property)
  let X' := bitset 256
  let Y' := bitset 3
  let W' (i : ℕ) := bitset (1 <<< (i+2))
  let ix (i : Fin (n+2)) (hi : 2 ≤ i.val) : Fin n :=
    ⟨i.val-2,by have := i.isLt; omega⟩
  let P (i : Fin (n+2)) : Finset V :=
    if hi : 2 ≤ i.val then {v (ix i hi)} else if i.val = 0 then X else Y
  let Q (i : Fin (n+2)) : Finset (Fin 9) :=
    if 2 ≤ i.val then W' (i.val-2) else if i.val = 0 then X' else Y'
  have sP (i : Fin (n+2)) : P i ⊆ U := by
    unfold P
    split
    · exact singleton_subset_iff.mpr (hO (vx _).1)
    · split <;> exact sdiff_subset
  have cX : X'.card = 1 := by decide +kernel
  have cY : Y'.card = 2 := by decide +kernel
  have cW : ∀ j : Fin 6, (W' j.val).card = 1 := by decide +kernel
  have same (i : Fin (n+2)) : (P i).card = (Q i).card := by
    unfold P Q
    by_cases h : 2 ≤ i.val
    · rw [dif_pos h,if_pos h,card_singleton]
      exact (cW ⟨i.val-2,by have := i.isLt; change n ≤ 6 at zt; omega⟩).symm
    rw [dif_neg h,if_neg h]
    by_cases h0 : i.val = 0
    · rw [if_pos h0,if_pos h0,cX]
      change (U \ O).card = 1
      rw [hx,card_singleton]
    · rw [if_neg h0,if_neg h0,cY]
      change (U \ D).card = 2
      rw [card_sdiff_of_subset hD,hU,d7]
  have dXY : Disjoint X Y := by
    change Disjoint (U \ O) (U \ D)
    rw [hx]
    exact Finset.disjoint_left.mpr (fun z hz hh => (mem_sdiff.mp hh).2 (mem_singleton.mp hz ▸ xD))
  have dXV (i : Fin n) : Disjoint X ({v i} : Finset V) := by
    exact Finset.disjoint_left.mpr (fun z hz hh => (mem_sdiff.mp hz).2 ((mem_singleton.mp hh).symm ▸ (vx i).1))
  have dYV (i : Fin n) : Disjoint Y ({v i} : Finset V) := by
    exact Finset.disjoint_left.mpr (fun z hz hh => (mem_sdiff.mp hz).2 ((mem_singleton.mp hh).symm ▸ (vx i).2))
  have dv (i j : Fin n) (h : i ≠ j) : Disjoint ({v i} : Finset V) {v j} := by
    apply Finset.disjoint_left.mpr
    intro z hz hh
    have eq := (mem_singleton.mp hz).symm.trans (mem_singleton.mp hh)
    exact h (e.symm.injective (Subtype.ext eq))
  have dP (i j : Fin (n+2)) (ne : i ≠ j) : Disjoint (P i) (P j) := by
    unfold P
    by_cases hi : 2 ≤ i.val <;> by_cases hj : 2 ≤ j.val
    · rw [dif_pos hi,dif_pos hj]
      exact dv _ _ (fun h => ne (Fin.ext (by have ee := congrArg (fun b : Fin n => b.val) h; dsimp [ix] at ee; omega)))
    · rw [dif_pos hi,dif_neg hj]
      split
      · exact (dXV _).symm
      · exact (dYV _).symm
    · rw [dif_neg hi,dif_pos hj]
      split
      · exact dXV _
      · exact dYV _
    · rw [dif_neg hi,dif_neg hj]
      by_cases i0 : i.val = 0 <;> by_cases j0 : j.val = 0
      · exact False.elim (ne (Fin.ext (by omega)))
      · rw [if_pos i0,if_neg j0]; exact dXY
      · rw [if_neg i0,if_pos j0]; exact dXY.symm
      · exact False.elim (ne (Fin.ext (by omega)))
  have dXY' : Disjoint X' Y' := by decide +kernel
  have dXW : ∀ i : Fin 6, Disjoint X' (W' i.val) := by decide +kernel
  have dYW : ∀ i : Fin 6, Disjoint Y' (W' i.val) := by decide +kernel
  have dW : ∀ i j : Fin 6, i ≠ j → Disjoint (W' i.val) (W' j.val) := by decide +kernel
  have to6 (i : Fin (n+2)) (hi : 2 ≤ i.val) : i.val-2 < 6 := by
    have := i.isLt
    change n ≤ 6 at zt
    omega
  have dQ (i j : Fin (n+2)) (ne : i ≠ j) : Disjoint (Q i) (Q j) := by
    unfold Q
    by_cases hi : 2 ≤ i.val <;> by_cases hj : 2 ≤ j.val
    · rw [if_pos hi,if_pos hj]
      exact dW ⟨_,to6 i hi⟩ ⟨_,to6 j hj⟩
        (fun h => ne (Fin.ext (by have ee := congrArg (fun b : Fin 6 => b.val) h; change i.val-2 = j.val-2 at ee; omega)))
    · rw [if_pos hi,if_neg hj]
      split
      · exact (dXW ⟨_,to6 i hi⟩).symm
      · exact (dYW ⟨_,to6 i hi⟩).symm
    · rw [if_neg hi,if_pos hj]
      split
      · exact dXW ⟨_,to6 j hj⟩
      · exact dYW ⟨_,to6 j hj⟩
    · rw [if_neg hi,if_neg hj]
      by_cases i0 : i.val = 0 <;> by_cases j0 : j.val = 0
      · exact False.elim (ne (Fin.ext (by omega)))
      · rw [if_pos i0,if_neg j0]; exact dXY'
      · rw [if_neg i0,if_pos j0]; exact dXY'.symm
      · exact False.elim (ne (Fin.ext (by omega)))
  obtain ⟨enc,lim,rank,surj,join,inj,inter,m,cm⟩ :=
    encode_nine_mark_blocks U hU P Q sP same dP dQ
  have ex : enc ({x} : Finset V) = 256 := by
    have h := m (0 : Fin (n+2))
    change enc (U \ O) = bits (bitset 256) at h
    rw [hx] at h
    exact h.trans (by decide +kernel)
  have eo : enc O = 255 := by
    have h := cm (0 : Fin (n+2))
    change enc (U \ (U \ O)) = bits ((univ : Finset (Fin 9)) \ bitset 256) at h
    rw [Finset.sdiff_sdiff_eq_self hO] at h
    exact h.trans (by decide +kernel)
  have ed : enc D = 508 := by
    have h := cm (1 : Fin (n+2))
    change enc (U \ (U \ D)) = bits ((univ : Finset (Fin 9)) \ bitset 3) at h
    rw [Finset.sdiff_sdiff_eq_self hD] at h
    exact h.trans (by decide +kernel)
  have bitx (A : Finset V) : (enc A).testBit 8 = true ↔ x ∈ A := by
    have h := inter A {x}
    rw [ex] at h
    have test := congrArg (fun t : ℕ => t.testBit 8) h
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
  have codeCorrect : ∀ i : Fin 6,
      255 &&& bits ((univ : Finset (Fin 9)) \ W' i.val) = innerSevenCode i.val ∧
      508 &&& bits ((univ : Finset (Fin 9)) \ W' i.val) = outerSixCode i.val := by decide +kernel
  have named (i : Fin n) :
      enc (O \ {v i}) = innerSevenCode i.val ∧ enc (D \ {v i}) = outerSixCode i.val := by
    let j : Fin (n+2) := ⟨i.val+2,by have := i.isLt; omega⟩
    have hj : 2 ≤ j.val := by dsimp [j]; omega
    have h := cm j
    dsimp only [P,Q] at h
    rw [dif_pos hj,if_pos hj] at h
    have ij : ix j hj = i := Fin.ext (by simp [ix,j])
    rw [ij] at h
    have jf : j.val-2 = i.val := by simp [j]
    rw [jf] at h
    have eq (A : Finset V) (hA : A ⊆ U) : A \ {v i} = A ∩ (U \ {v i}) := by
      ext a
      simp only [mem_sdiff,mem_inter]
      exact ⟨fun p => ⟨p.1,hA p.1,p.2⟩,fun p => ⟨p.1,p.2.2⟩⟩
    rw [eq _ hO,eq _ hD,inter,inter,eo,ed,h]
    exact codeCorrect ⟨i.val,by have := i.isLt; change n ≤ 6 at zt; omega⟩
  refine ⟨enc,lim,rank,surj,join,inj,bitx,eo,ed,?_,?_⟩
  · intro z hz
    let i := e ⟨z,hz⟩
    have ev : v i = z := by simp [v,i]
    exact ⟨i.val,i.isLt,(ev ▸ named i)⟩
  · intro i hi
    let j : Fin n := ⟨i,hi⟩
    exact ⟨v j,(e.symm j).property,named j⟩

#print axioms encode_nine_single_outer_with_marks
end UnionClosedBoundary
