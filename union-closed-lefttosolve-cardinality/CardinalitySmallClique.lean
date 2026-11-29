import CardinalitySevenComplete

namespace UnionClosedBoundary
open Finset
variable {X : Type*} [DecidableEq X]

/-- Check whether a candidate list contains a compatible subfamily of size at least n. -/
def searchClique (ok : X → X → Bool) : Nat → Nat → List X → Bool
  | _, 0, _ => true
  | 0, _+1, _ => false
  | _+1, _+1, [] => false
  | fuel+1, n+1, a::xs =>
    if xs.length < n then false else
      searchClique ok fuel n (xs.filter (ok a)) || searchClique ok fuel (n+1) xs

theorem searchClique_complete (ok : X → X → Bool)
    (fuel n : ℕ) (xs : List X) (hf : xs.length ≤ fuel) (R : Finset X)
    (hR : ∀ x ∈ R, x ∈ xs) (hn : n ≤ R.card)
    (hok : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ok a b = true) :
    searchClique ok fuel n xs = true := by
  induction fuel generalizing n xs R with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hf)
    subst xs
    have hr : R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact False.elim (List.not_mem_nil (hR x hx))
    rw [hr,card_empty] at hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    rfl
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases xs with
      | nil =>
        exfalso
        obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < R.card)
        exact List.not_mem_nil (hR x hx)
      | cons a xs =>
        have hxs : xs.length ≤ fuel := by simpa using hf
        have hc : R.card ≤ xs.length + 1 := by
          calc
            _ ≤ (a::xs).toFinset.card := card_le_card (fun x hx => List.mem_toFinset.mpr (hR x hx))
            _ ≤ _ := List.toFinset_card_le _
        have hnxs : ¬ xs.length < n := by omega
        rw [searchClique,if_neg hnxs]
        by_cases ha : a ∈ R
        · have hrr : ∀ x ∈ R.erase a, x ∈ xs.filter (ok a) := by
            intro x hx
            obtain ⟨hne,hxR⟩ := mem_erase.mp hx
            have hm := (List.mem_cons.mp (hR x hxR)).resolve_left hne
            exact List.mem_filter.mpr ⟨hm,hok a ha x hxR hne.symm⟩
          have hlen := (List.length_filter_le (p := ok a) (l := xs)).trans hxs
          have hcard : n ≤ (R.erase a).card := by rw [card_erase_of_mem ha]; omega
          rw [ih n _ hlen _ hrr hcard (fun x hx y hy => hok x (mem_erase.mp hx).2 y (mem_erase.mp hy).2)]
          rfl
        · have hr : ∀ x ∈ R, x ∈ xs := by
            intro x hx
            apply (List.mem_cons.mp (hR x hx)).resolve_left
            rintro rfl
            exact ha hx
          rw [ih (n+1) xs hxs R hr hn hok]
          exact Bool.or_true _

#print axioms searchClique_complete
end UnionClosedBoundary
