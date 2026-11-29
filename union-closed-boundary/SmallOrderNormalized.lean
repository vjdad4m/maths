import SmallOrderMaskFamily
import SmallOrderWindowTransport

namespace UnionClosedBoundary.SmallOrder
open Finset

/-- Direct integer window score of a subset family with a fixed labeling. -/
def setWindowScore {n : Nat} (i : Fin n) (C : Finset (Finset (Fin n))) : Int :=
  ∑ A ∈ C.filter (fun a => a.card ≤ 5),
    ∑ T ∈ (univ : Finset (Fin n)).powersetCard 5, setEntry i A T

theorem eligibleMasks_nodup (n : Nat) (core : List Nat) :
    (eligibleMasks n core).toList.Nodup := by
  unfold eligibleMasks
  simpa only [List.toList_toArray] using (List.nodup_range (n := 2^n)).filter _

theorem eligibleMasks_card_getD {n j : Nat} {core : List Nat}
    (hj : j < (eligibleMasks n core).size) :
    (eligibleMasks n core)[j]?.getD 0 < 2^n ∧
      (decode n ((eligibleMasks n core)[j]?.getD 0)).card ≤ 5 := by
  have hh := Array.getElem_mem_toList hj
  rw [← show (eligibleMasks n core)[j]?.getD 0 = (eligibleMasks n core)[j] from by simp [hj]] at hh
  generalize (eligibleMasks n core)[j]?.getD 0 = a at hh ⊢
  simp only [eligibleMasks,List.toList_toArray,List.mem_filter,List.mem_range,
    Bool.and_eq_true,decide_eq_true_eq,order_eq_card_decode] at hh
  exact ⟨hh.1,hh.2.1⟩

/-- The direct row evaluates to a sum over the actual small members of
the encoded finite-set family. The core hypothesis is explicit. -/
theorem evalRow_eq_setWindowScore {n : Nat} (i : Fin n) (core : List Nat)
    (C : Finset (Finset (Fin n)))
    (hb : ∀ j < n, core[j]?.getD 0 < 2^n)
    (hc : ∀ A ∈ C, ∀ j : Fin n, j ∈ A → decode n (core[j.val]?.getD 0) ⊆ A) :
    evalRow (selectMasks (encodeFamily n C) (eligibleMasks n core))
      (directRow n (eligibleMasks n core) i.val) = setWindowScore i C := by
  rw [evalRow_directRow]
  rw [← List.sum_toFinset _ List.nodup_range]
  rw [show (List.range (eligibleMasks n core).size).toFinset = range (eligibleMasks n core).size from by
    ext j; simp]
  rw [← sum_filter]
  let M := eligibleMasks n core
  let atMask := fun j : Nat => M[j]?.getD 0
  change (∑ j ∈ (range M.size).filter (fun j => selectMasks (encodeFamily n C) M j = true),
    ((windowMasks n).map (entry i.val (atMask j))).sum) = _
  have bounds {j : Nat} (hj : j < M.size) :
      atMask j < 2^n ∧ (decode n (atMask j)).card ≤ 5 :=
    eligibleMasks_card_getD hj
  have aeq {j : Nat} (hj : j < M.size) : atMask j = M[j] := by
    simp [atMask,hj]
  have selected {j : Nat} :
      selectMasks (encodeFamily n C) M j = true ↔
        atMask j < 2^n ∧ decode n (atMask j) ∈ C := by
    simp [selectMasks,encodeFamily,atMask]
  refine sum_bij (fun j _ => decode n (atMask j)) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hr,hs⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(selected.mp hs).2,(bounds (mem_range.mp hr)).2⟩
  · intro j hj k hk e
    have jlt := mem_range.mp (mem_filter.mp hj).1
    have klt := mem_range.mp (mem_filter.mp hk).1
    have hm := decode_injective_bounded (bounds jlt).1 (bounds klt).1 e
    rw [aeq jlt,aeq klt,← Array.getElem_toList,← Array.getElem_toList] at hm
    exact (List.Nodup.getElem_inj_iff (eligibleMasks_nodup n core)).mp hm
  · intro A hA
    obtain ⟨hAC,hAs⟩ := mem_filter.mp hA
    obtain ⟨a,ha⟩ := (decode_bijective n).2 A
    change decode n a.val = A at ha
    have hmem : a.val ∈ M.toList := eligible_of_decoded a.isLt
      (ha.symm ▸ hAs) hb (by rw [ha]; exact hc A hAC)
    obtain ⟨j,hj,hja⟩ := List.mem_iff_getElem.mp hmem
    have jlt : j < M.size := by simpa using hj
    have hja' : atMask j = a.val := (aeq jlt).trans (by simpa using hja)
    have e' : decode n (atMask j) = A := (congrArg (decode n) hja').trans ha
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr jlt,selected.mpr
      ⟨hja'.symm ▸ a.isLt,e'.symm ▸ hAC⟩⟩,e'⟩
  · intro j hj
    have hj' := mem_range.mp (mem_filter.mp hj).1
    calc
      _ = ((windowMasks n).map fun t => setEntry i (decode n (atMask j)) (decode n t)).sum := by
        congr 1
        apply List.map_congr_left
        intro t _
        exact entry_eq_setEntry i (bounds hj').1
      _ = _ := windowSum_decode _

/-- All small, intersection-closed families whose least cores have a
certified residual profile satisfy the nonnegative five-window bound. -/
theorem normalized_nonnegative {n : Nat} (lo : 5 ≤ n) (hi : n ≤ 7)
    (P : Profile) (hs : P.size = n) (ha : 1 ≤ P.oneDep + P.twoDep)
    (C : Finset (Finset (Fin n))) (bot : ∅ ∈ C) (close : InterClosed C)
    (allCore : ∀ a ∈ P.coreMasks, a < 2^n ∧ decode n a ∈ C)
    (hb : ∀ j < n, P.coreMasks[j]?.getD 0 < 2^n)
    (hc : ∀ A ∈ C, ∀ j : Fin n, j ∈ A → decode n (P.coreMasks[j.val]?.getD 0) ⊆ A) :
    ∃ i : Fin n, 0 ≤ setWindowScore i C := by
  have hbot : 0 ∈ encodeFamily n C := by simpa [encodeFamily] using bot
  have hcore : ∀ a ∈ P.coreMasks, a ∈ encodeFamily n C := by
    simpa [encodeFamily] using allCore
  obtain ⟨i,hi',hscore⟩ := maskFamily_nonnegative (encodeFamily n C) n lo hi
    P hs ha hbot hcore (encodeFamily_inter n C close)
  exact ⟨⟨i,hi'⟩, (evalRow_eq_setWindowScore ⟨i,hi'⟩ P.coreMasks C hb hc) ▸ hscore⟩

theorem cast_setWindowScore {n : Nat} (i : Fin n) (C : Finset (Finset (Fin n))) :
    (setWindowScore i C : ℝ) =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard 5,
        if i ∈ T then balance C i T else 0 := by
  unfold setWindowScore
  rw [sum_comm]
  push_cast
  apply sum_congr rfl
  intro T hT
  have ht : T.card = 5 := (mem_powersetCard.mp hT).2
  rw [sum_filter]
  by_cases hi : i ∈ T
  · rw [if_pos hi]
    unfold balance contains omits
    rw [natCast_card_filter,natCast_card_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro A _
    by_cases hsub : A ⊆ T
    · have hcard := card_le_card hsub
      rw [ht] at hcard
      by_cases hm : i ∈ A <;> simp [setEntry,hcard,hi,hsub,hm]
    · simp [setEntry,hi,hsub]
  · simp [setEntry,hi]

/-- Finite-set formulation in the same window-balance convention as
the general weighted conjecture. The required core labeling is explicit. -/
theorem normalized_balance {n : Nat} (lo : 5 ≤ n) (hi : n ≤ 7)
    (P : Profile) (hs : P.size = n) (ha : 1 ≤ P.oneDep + P.twoDep)
    (C : Finset (Finset (Fin n))) (bot : ∅ ∈ C) (close : InterClosed C)
    (allCore : ∀ a ∈ P.coreMasks, a < 2^n ∧ decode n a ∈ C)
    (hb : ∀ j < n, P.coreMasks[j]?.getD 0 < 2^n)
    (hc : ∀ A ∈ C, ∀ j : Fin n, j ∈ A → decode n (P.coreMasks[j.val]?.getD 0) ⊆ A) :
    ∃ i : Fin n, 0 ≤ ∑ T ∈ (univ : Finset (Fin n)).powersetCard 5,
      if i ∈ T then balance C i T else 0 := by
  obtain ⟨i,h⟩ := normalized_nonnegative lo hi P hs ha C bot close allCore hb hc
  refine ⟨i,?_⟩
  rw [← cast_setWindowScore]
  exact_mod_cast h

#print axioms normalized_balance
#print axioms normalized_nonnegative
end UnionClosedBoundary.SmallOrder
