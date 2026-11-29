import SmallOrderDirect

namespace UnionClosedBoundary.SmallOrder

/-- The eligible patterns from a family of bit masks. -/
def selectMasks (C : Finset Nat) (masks : Array Nat) : Nat → Bool :=
  fun j => decide (masks[j]?.getD 0 ∈ C)

theorem selectMarks (C : Finset Nat) (n : Nat) (core : List Nat)
    (bot : 0 ∈ C) (allCore : ∀ a ∈ core, a ∈ C) :
    Extends (selectMasks C (eligibleMasks n core)) (giveMarks n core) := by
  intro p hp
  unfold giveMarks at hp
  obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hp
  generalize hval : (eligibleMasks n core)[j]?.getD 0 = a at hj ⊢
  by_cases h : forced core a
  · simp [h] at hj
    subst p
    simp only [forced,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at h
    simp only [selectMasks,hval,decide_eq_true_eq]
    exact h.elim (fun e => e.symm ▸ bot) (allCore a)
  · simp [h] at hj

theorem selectHorns (C : Finset Nat) (masks : Array Nat) (core : List Nat)
    (close : ∀ a ∈ C, ∀ b ∈ C, (a &&& b) ∈ C) :
    ∀ h ∈ (horns masks core).toList, selectMasks C masks h.left = true →
      selectMasks C masks h.right = true → selectMasks C masks h.head = true := by
  intro h hh hleft hright
  simp only [horns,List.toList_toArray,List.mem_flatMap,List.mem_filterMap] at hh
  obtain ⟨i,_,j,_,he⟩ := hh
  split at he
  · cases hz : (List.range masks.size).find?
        (fun k => masks[k]?.getD 0 == (masks[i]?.getD 0 &&& masks[j]?.getD 0)) with
    | none => simp [hz] at he
    | some k =>
      have hval := List.find?_some hz
      simp only [beq_iff_eq] at hval
      rw [hz] at he
      change some (⟨i,j,k⟩ : Horn) = some h at he
      have heq := Option.some.inj he
      subst h
      simp only [selectMasks,decide_eq_true_eq] at hleft hright ⊢
      rw [hval]
      exact close _ hleft _ hright
  · simp at he

/-- A bit-mask family closed under intersection and containing the
required core masks has a coordinate with nonnegative window balance. -/
theorem maskFamily_nonnegative (C : Finset Nat)
    (n : Nat) (lo : 5 ≤ n) (hi : n ≤ 7)
    (P : Profile) (hs : P.size = n) (ha : 1 ≤ P.oneDep + P.twoDep)
    (bot : 0 ∈ C) (allCore : ∀ a ∈ P.coreMasks, a ∈ C)
    (close : ∀ a ∈ C, ∀ b ∈ C, (a &&& b) ∈ C) :
    ∃ i < n, 0 ≤ evalRow (selectMasks C (eligibleMasks n P.coreMasks))
      (directRow n (eligibleMasks n P.coreMasks) i) :=
  direct_nonnegative n lo hi P hs ha _ (selectHorns C _ _ close) (selectMarks C n _ bot allCore)

#print axioms maskFamily_nonnegative
end UnionClosedBoundary.SmallOrder
