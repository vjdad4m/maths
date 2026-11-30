import CardinalitySmall

namespace UnionClosedBoundary
open Finset
variable {X : Type*} [DecidableEq X]

/-- Search for a compatible subfamily of a short list whose total
nonnegative vertex weight reaches the stated threshold. -/
def searchWeightedClique (ok : X→X→Bool) (w : X→ℕ) (cap : ℕ) :
    ℕ → ℕ → List X → Bool
  | _, 0, _ => true
  | 0, _+1, _ => false
  | _+1, _+1, [] => false
  | fuel+1, n+1, a::xs =>
    if cap*(xs.length+1)<n+1 then false else
      searchWeightedClique ok w cap fuel (n+1-w a) (xs.filter (ok a)) ||
        searchWeightedClique ok w cap fuel (n+1) xs

theorem searchWeightedClique_complete (ok : X→X→Bool) (w : X→ℕ) (cap fuel n : ℕ)
    (xs : List X) (hf : xs.length≤fuel) (R : Finset X)
    (hR : ∀ x∈R,x∈xs) (bound : ∀ x∈R,w x≤cap)
    (good : n≤∑ x∈R,w x) (hok : ∀ a∈R,∀ b∈R,a≠b → ok a b=true) :
    searchWeightedClique ok w cap fuel n xs=true := by
  induction fuel generalizing n xs R with
  | zero =>
    have hx : xs=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hf)
    subst xs
    have e : R=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => List.not_mem_nil (hR x hx))
    rw [e,sum_empty] at good
    obtain rfl := Nat.eq_zero_of_le_zero good
    rfl
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases xs with
      | nil =>
        exfalso
        have rne : R.Nonempty := by
          apply nonempty_iff_ne_empty.mpr
          intro e
          rw [e,sum_empty] at good
          omega
        obtain ⟨x,hx⟩ := rne
        exact List.not_mem_nil (hR x hx)
      | cons a xs =>
        have hxs : xs.length≤fuel := by simpa using hf
        have card : R.card≤xs.length+1 := by
          calc
            _≤(a::xs).toFinset.card := card_le_card (fun x hx => List.mem_toFinset.mpr (hR x hx))
            _≤_ := List.toFinset_card_le _
        have upper : (∑ x∈R,w x)≤cap*(xs.length+1) := by
          have h : (∑ x∈R,w x)≤R.card*cap := by
            simpa using sum_le_sum bound
          exact h.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right cap card)
        rw [searchWeightedClique,if_neg (not_lt_of_ge (good.trans upper))]
        by_cases ha : a∈R
        · have hx : ∀ x∈R.erase a,x∈xs.filter (ok a) := by
            intro x xx
            obtain ⟨ne,xR⟩ := mem_erase.mp xx
            exact List.mem_filter.mpr
              ⟨(List.mem_cons.mp (hR x xR)).resolve_left ne,hok a ha x xR ne.symm⟩
          have lesser : n+1-w a≤∑ x∈R.erase a,w x := by
            have h : (∑ x∈R.erase a,w x)+w a=∑ x∈R,w x := sum_erase_add _ _ ha
            omega
          have hlen := (List.length_filter_le (p := ok a) (l := xs)).trans hxs
          rw [ih _ _ hlen _ hx (fun x xx => bound x (mem_erase.mp xx).2)
            lesser (fun x xx y yy => hok x (mem_erase.mp xx).2 y (mem_erase.mp yy).2)]
          rfl
        · have hx : ∀ x∈R,x∈xs := by
            intro x xx
            exact (List.mem_cons.mp (hR x xx)).resolve_left (fun e => ha (e ▸ xx))
          rw [ih _ _ hxs _ hx bound good hok]
          exact Bool.or_true _

#print axioms searchWeightedClique_complete
end UnionClosedBoundary
