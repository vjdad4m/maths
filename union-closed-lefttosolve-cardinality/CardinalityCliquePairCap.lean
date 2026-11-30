import CardinalitySmallClique

namespace UnionClosedBoundary
open Finset
variable {X : Type*} [DecidableEq X]

/-- A disjoint incompatible pair consumes one slot of every clique. Greedily
pairing candidates gives a safe bound without enumerating cliques. -/
def pairCapacity (edge : X → X → Bool) : Nat → List X → Nat
  | 0, xs => xs.length
  | _+1, [] => 0
  | f+1, x::xs =>
    match xs.find? (fun y => decide (x ≠ y) && !(edge x y)) with
    | none => 1 + pairCapacity edge f xs
    | some y => 1 + pairCapacity edge f (xs.erase y)

theorem pairCapacity_sound (edge : X → X → Bool) (f : ℕ) (xs : List X)
    (R : Finset X) (hR : ∀ a ∈ R, a ∈ xs)
    (hg : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → edge a b = true) :
    R.card ≤ pairCapacity edge f xs := by
  induction f generalizing xs R with
  | zero =>
    exact (card_le_card (fun a ha => List.mem_toFinset.mpr (hR a ha))).trans (List.toFinset_card_le _)
  | succ f ih =>
    cases xs with
    | nil =>
      have h : R = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact List.not_mem_nil (hR a ha)
      rw [h,card_empty,pairCapacity]
    | cons a xs =>
      have rg (u v : X) : ∀ R' ⊆ R, u ∈ R' → v ∈ R' → u ≠ v → edge u v = true :=
        fun _ hR' hu hv hn => hg u (hR' hu) v (hR' hv) hn
      rw [pairCapacity]
      split
      · have h' : ∀ x ∈ R.erase a, x ∈ xs := fun x hx =>
          (List.mem_cons.mp (hR x (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
        have q := ih xs (R.erase a) h' (fun u hu v hv hn => rg u v _ (erase_subset _ _) hu hv hn)
        have bnd : R.card - 1 ≤ (R.erase a).card := pred_card_le_card_erase
        omega
      · rename_i b hb
        have hb' : b ∈ xs := List.mem_of_find?_eq_some hb
        have bits := List.find?_some hb
        simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at bits
        have kab : ¬ (a ∈ R ∧ b ∈ R) := fun h => by
          have e := hg a h.1 b h.2 bits.1
          rw [bits.2] at e
          contradiction
        let T := (R.erase a).erase b
        have tt : T ⊆ R := (erase_subset _ _).trans (erase_subset _ _)
        have hT (x : X) (hx : x ∈ T) : x ∈ xs.erase b := by
          obtain ⟨hxB,hxA⟩ := mem_erase.mp hx
          obtain ⟨hne,hr⟩ := mem_erase.mp hxA
          exact (List.mem_erase_of_ne hxB).mpr ((List.mem_cons.mp (hR _ hr)).resolve_left hne)
        have q := ih _ T hT (fun u hu v hv hn => rg u v _ tt hu hv hn)
        have card : R.card ≤ T.card + 1 := by
          by_cases ha : a ∈ R
          · have hBn : b ∉ R.erase a := fun h => kab ⟨ha,(mem_erase.mp h).2⟩
            dsimp only [T]
            rw [erase_eq_of_notMem hBn,card_erase_of_mem ha]
            omega
          · dsimp only [T]
            rw [erase_eq_of_notMem ha]
            have bnd : R.card - 1 ≤ (R.erase b).card := pred_card_le_card_erase
            omega
        omega

#print axioms pairCapacity_sound
end UnionClosedBoundary
