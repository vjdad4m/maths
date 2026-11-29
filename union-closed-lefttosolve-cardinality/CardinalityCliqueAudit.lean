import CardinalitySmallClique

namespace UnionClosedBoundary
open Finset
variable {X : Type*} [DecidableEq X]

/-- Check the predicate on every size-`n` compatible subset of the candidate list. -/
def auditCliques (edge : X → X → Bool) (check : Finset X → Bool) :
    Nat → Nat → List X → Finset X → Bool
  | _, 0, _, acc => check acc
  | 0, _+1, _, _ => true
  | _+1, _+1, [], _ => true
  | fuel+1, n+1, a::xs, acc =>
    if xs.length < n then true else
      auditCliques edge check fuel n (xs.filter (edge a)) (insert a acc) &&
      auditCliques edge check fuel (n+1) xs acc

theorem auditCliques_sound (edge : X → X → Bool) (check : Finset X → Bool)
    (fuel n : ℕ) (xs : List X) (acc R : Finset X) (hf : xs.length ≤ fuel)
    (hR : ∀ x ∈ R, x ∈ xs) (hn : R.card = n)
    (hedge : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → edge a b = true)
    (hc : auditCliques edge check fuel n xs acc = true) : check (acc ∪ R) = true := by
  induction fuel generalizing n xs acc R with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hf)
    subst xs
    have hr : R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact False.elim (List.not_mem_nil (hR x hx))
    simp [hr] at hn
    subst n
    simpa [hr,auditCliques] using hc
  | succ fuel ih =>
    cases n with
    | zero =>
      simpa [card_eq_zero.mp hn,auditCliques] using hc
    | succ n =>
      cases xs with
      | nil =>
        exfalso
        obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < R.card)
        exact List.not_mem_nil (hR x hx)
      | cons a xs =>
        have hxs : xs.length ≤ fuel := by simpa using hf
        have hb : R.card ≤ xs.length+1 := by
          exact (card_le_card (fun x hx => List.mem_toFinset.mpr (hR x hx))).trans (List.toFinset_card_le _)
        have hlen : ¬ xs.length < n := by omega
        rw [auditCliques,if_neg hlen,Bool.and_eq_true] at hc
        by_cases ha : a ∈ R
        · have hrr : ∀ x ∈ R.erase a, x ∈ xs.filter (edge a) := by
            intro x hx
            obtain ⟨hne,hxR⟩ := mem_erase.mp hx
            have hm := (List.mem_cons.mp (hR x hxR)).resolve_left hne
            exact List.mem_filter.mpr ⟨hm,hedge a ha x hxR hne.symm⟩
          have hlf := (List.length_filter_le (p := edge a) (l := xs)).trans hxs
          have hcard : (R.erase a).card = n := by rw [card_erase_of_mem ha,hn]; omega
          have res := ih n _ (insert a acc) _ hlf hrr hcard
            (fun x hx y hy => hedge x (mem_erase.mp hx).2 y (mem_erase.mp hy).2) hc.1
          rwa [insert_union,union_comm acc,← insert_union,insert_erase ha,union_comm] at res
        · have hr : ∀ x ∈ R, x ∈ xs := by
            intro x hx
            apply (List.mem_cons.mp (hR x hx)).resolve_left
            rintro rfl
            exact ha hx
          exact ih _ _ _ _ hxs hr hn hedge hc.2

#print axioms auditCliques_sound
end UnionClosedBoundary
