import CardinalitySevenData

namespace UnionClosedBoundary.Search.Seven

open Finset

def original (m : Mask) : Finset (Fin 7) := univ \ maskSet m

theorem original_meet (a b : Mask) :
    original (maskMeet a b) = original a ∪ original b := by
  ext k
  simp [original, maskSet_meet]
  tauto

theorem original_bijective : Function.Bijective original := by
  have e : Function.Bijective (fun s : Finset (Fin 7) => univ \ s) :=
    (show Function.Involutive (fun s : Finset (Fin 7) => univ \ s) by
      intro s; ext k; simp).bijective
  exact e.comp maskSet_bijective

theorem original_card (m : Mask) : (original m).card = 7 - size m := by
  revert m
  decide +kernel

theorem signed_is_contribution (k : Fin 7) (m : Mask) :
    signed k.val m = contribution k (original m) := by
  have hsize : size m ≤ 7 := by
    revert m
    decide +kernel
  have hh : ((original m).card : ℤ) = 7 - size m := by
    rw [original_card, Nat.cast_sub hsize]
    norm_num
  have hk : k ∈ original m ↔ m.val.testBit k.val = false := by
    simp [original,maskSet]
  cases h : m.val.testBit k.val
  · have hm := hk.mpr h
    simp [signed,contribution,h,hm,hh]
  · have hm : k ∉ original m := by simp [hk,h]
    simp [signed,contribution,h,hm,hh]
    omega

def membership (F : Finset (Finset (Fin 7))) (m : Mask) : Bool :=
  decide (original m ∈ F)

theorem membership_horn (F : Finset (Finset (Fin 7)))
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (a b : Mask)
    (ha : membership F a = true) (hb : membership F b = true) :
    membership F (maskMeet a b) = true := by
  simp only [membership,decide_eq_true_eq] at *
  rw [original_meet]
  exact closed _ ha _ hb

theorem actualRow_single (F : Finset (Finset (Fin 7))) (k : Fin 7) :
    actualRow (fun m => signed k.val m) (membership F) = score F k := by
  classical
  let e : Mask ≃ Finset (Fin 7) := Equiv.ofBijective original original_bijective
  unfold actualRow score
  calc
    ∑ m, value (signed k.val m) (membership F m) =
        ∑ A : Finset (Fin 7), if A ∈ F then contribution k A else 0 := by
      apply Fintype.sum_equiv e
      intro m
      change value (signed k.val m) (membership F m) =
        if original m ∈ F then contribution k (original m) else 0
      simp [value,membership,signed_is_contribution]
    _ = ∑ A ∈ F, contribution k A := by
      rw [← sum_filter]
      simp



theorem weight_eq_sum (g m : Mask) :
    weight g.val m = ∑ k ∈ maskSet g, signed k.val m := by
  let L := (List.range 7).filter (fun k => g.val.testBit k)
  have hn : L.Nodup := (List.nodup_range).filter _
  unfold weight
  change L.foldl (fun t k => t + signed k m) 0 = _
  rw [← List.foldl_map, ← List.sum_eq_foldl, ← List.sum_toFinset _ hn]
  symm
  apply sum_bij (fun k _ => k.val)
  · intro k hk
    simp only [maskSet,mem_filter,mem_univ,true_and] at hk
    simp [L,k.isLt,hk]
  · intro a ha b hb h
    exact Fin.ext h
  · intro i hi
    have hi' : i < 7 ∧ g.val.testBit i = true := by simpa [L] using hi
    refine ⟨⟨i,hi'.1⟩, ?_,rfl⟩
    simp [maskSet,hi'.2]
  · intros
    rfl

theorem mask_card (m : Mask) : (maskSet m).card = size m := by
  revert m
  decide +kernel

theorem actualRow_group (F : Finset (Finset (Fin 7))) (g : Mask) :
    actualRow (weight g.val) (membership F) = ∑ k ∈ maskSet g, score F k := by
  classical
  simp only [actualRow, ← actualRow_single F]
  simp_rw [weight_eq_sum]
  have hval (m : Mask) :
      value (∑ k ∈ maskSet g, signed k.val m) (membership F m) =
        ∑ k ∈ maskSet g, value (signed k.val m) (membership F m) := by
    cases membership F m <;> simp [value]
  simp only [hval]
  exact sum_comm

theorem actualRow_group_bound (F : Finset (Finset (Fin 7))) (g : Mask)
    (hneg : ∀ k, score F k < 0) :
    actualRow (weight g.val) (membership F) ≤ -(size g : Int) := by
  rw [actualRow_group, ← mask_card]
  calc
    _ ≤ ∑ _k ∈ maskSet g, (-1 : Int) := by
      apply sum_le_sum
      intro k _
      have h := hneg k
      omega
    _ = _ := by simp

/-- The fixed coordinates of the search are consequences of the anchored case,
not extra restrictions on the union-closed family. -/
theorem membership_agrees (F : Finset (Finset (Fin 7)))
    (hTop : univ ∈ F) (hEmpty : ∅ ∈ F) (hAnchor : ({0,1,2} : Finset (Fin 7)) ∈ F)
    (hShort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card) :
    Agrees initialMask (membership F) := by
  intro m v hv
  unfold initialMask at hv
  split at hv
  · rename_i hl
    have hv' : v = true := (Option.some.inj hv).symm
    rw [hv']
    simp only [membership, decide_eq_true_eq]
    simp only [Bool.or_eq_true, beq_iff_eq] at hl
    rcases hl with (h | h) | h
    · have hm : m = 0 := Fin.ext h
      rw [hm, show original 0 = univ by decide +kernel]
      exact hTop
    · have hm : m = 127 := Fin.ext h
      rw [hm, show original 127 = ∅ by decide +kernel]
      exact hEmpty
    · have hm : m = 120 := Fin.ext h
      rw [hm, show original 120 = ({0,1,2} : Finset (Fin 7)) by decide +kernel]
      exact hAnchor
  · split at hv
    · contradiction
    · rename_i he
      have hv' : v = false := (Option.some.inj hv).symm
      rw [hv']
      simp only [membership, decide_eq_false_iff_not]
      intro hm
      have hsize : 4 < size m := by
        apply Nat.lt_of_not_ge
        intro hh
        exact he (by simp [eligible,hh])
      have hne : (original m).Nonempty := by
        by_contra hn
        have e : original m = ∅ := not_nonempty_iff_eq_empty.mp hn
        have ee : original (127 : Mask) = ∅ := by decide +kernel
        have h127 : m = (127 : Mask) := original_bijective.injective (e.trans ee.symm)
        subst m
        exact he (by decide)
      have h := hShort _ hm hne
      rw [original_card] at h
      omega

#print axioms membership_agrees
#print axioms actualRow_single
#print axioms actualRow_group_bound
#print axioms membership_horn

end UnionClosedBoundary.Search.Seven
