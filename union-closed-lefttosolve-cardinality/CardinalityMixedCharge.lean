import CardinalityPairCharge

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

def mixedPairs (D E : Finset (Finset V)) : Finset (Finset V × Finset V) :=
  (D ×ˢ E).filter (fun p => ¬ p.1 ⊆ p.2)

/-- Each noncontributing mixed pair has its second set containing the first.
The second set is then determined by the extra elements outside the first. -/
theorem mixedPairs_lower (D E : Finset (Finset V)) (U : Finset V) (r s : ℕ)
    (hD : ∀ A ∈ D, A ⊆ U ∧ A.card = r)
    (hE : ∀ B ∈ E, B ⊆ U ∧ B.card = s) :
    D.card * E.card ≤ (mixedPairs D E).card + D.card * ((U.card-r).choose (s-r)) := by
  let Q := (D ×ˢ E).filter (fun p => p.1 ⊆ p.2)
  have hq (p : Finset V × Finset V) (hp : p ∈ Q) :
    p.1 ∈ D ∧ p.2 ∈ E ∧ p.1 ⊆ p.2 := by
    exact ⟨(mem_product.mp (mem_filter.mp hp).1).1,
      (mem_product.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  have hf (A : Finset V) (ha : A ∈ D) :
      (Q.filter (fun p => p.1 = A)).card ≤ (U.card-r).choose (s-r) := by
    calc
      _ ≤ ((U \ A).powersetCard (s-r)).card := by
        apply card_le_card_of_injOn (fun p => p.2 \ A)
        · intro p hp
          obtain ⟨hp,he⟩ := mem_filter.mp hp
          obtain ⟨_,he',h⟩ := hq p hp
          rw [he] at h
          exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left A (hE _ he').1, by
            rw [card_sdiff_of_subset h,(hE _ he').2,(hD _ ha).2]⟩
        · intro p hp q hq' he
          obtain ⟨hp,hpA⟩ := mem_filter.mp hp
          obtain ⟨hq',hqA⟩ := mem_filter.mp hq'
          have hp' := (hq p hp).2.2
          have hq'' := (hq q hq').2.2
          rw [hpA] at hp'
          rw [hqA] at hq''
          refine Prod.ext (hpA.trans hqA.symm) ?_
          ext x
          by_cases hx : x ∈ A
          · simp [hp' hx,hq'' hx]
          · have h := congrArg (fun X : Finset V => x ∈ X) he
            simpa [mem_sdiff,hx] using iff_of_eq h
      _ = _ := by rw [card_powersetCard,card_sdiff_of_subset (hD _ ha).1,(hD _ ha).2]
  have hqcap : Q.card ≤ D.card * ((U.card-r).choose (s-r)) := by
    calc
      _ = ∑ A ∈ D, (Q.filter (fun p => p.1 = A)).card :=
        card_eq_sum_card_fiberwise (fun p hp => (hq p hp).1)
      _ ≤ ∑ _ ∈ D, (U.card-r).choose (s-r) := sum_le_sum hf
      _ = _ := by simp
  have hsum := card_filter_add_card_filter_not (s := D ×ˢ E) (fun p => p.1 ⊆ p.2)
  change Q.card + (mixedPairs D E).card = _ at hsum
  rw [card_product] at hsum
  omega

theorem mixedPairs_fiber_le (D E : Finset (Finset V)) (C : Finset V) (r s : ℕ)
    (hD : ∀ A ∈ D, A.card = r) (hE : ∀ B ∈ E, B.card = s) :
    ((mixedPairs D E).filter (fun p => p.1 ∪ p.2 = C)).card ≤
      D.card * r.choose (r+s-C.card) := by
  let P := (mixedPairs D E).filter (fun p => p.1 ∪ p.2 = C)
  have kv (p : Finset V × Finset V) (hp : p ∈ P) :
    p.1 ∈ D ∧ p.2 ∈ E ∧ p.1 ∪ p.2 = C := by
    obtain ⟨hm,hu⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hm).1
    exact ⟨h1,h2,hu⟩
  have hf (A : Finset V) (ha : A ∈ D) :
      (P.filter (fun p => p.1 = A)).card ≤ r.choose (r+s-C.card) := by
    calc
      _ ≤ (A.powersetCard (r+s-C.card)).card := by
        apply card_le_card_of_injOn (fun p => p.1 ∩ p.2)
        · intro p hp
          obtain ⟨hP,hA⟩ := mem_filter.mp hp
          obtain ⟨hd,he,hu⟩ := kv p hP
          have eq := card_union_add_card_inter p.1 p.2
          rw [hu,hD _ hd,hE _ he] at eq
          exact mem_powersetCard.mpr ⟨hA ▸ inter_subset_left, by
            change (p.1 ∩ p.2).card = _
            omega⟩
        · intro p hp q hq he
          have h1 := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
          have h2 := (kv p (mem_filter.mp hp).1).2.2.trans (kv q (mem_filter.mp hq).1).2.2.symm
          refine Prod.ext h1 ?_
          ext x
          by_cases hx : x ∈ p.1
          · have h := congrArg (fun X : Finset V => x ∈ X) he
            simpa [mem_inter,← h1,hx] using iff_of_eq h
          · have h := congrArg (fun X : Finset V => x ∈ X) h2
            simpa [mem_union,← h1,hx] using iff_of_eq h
      _ = _ := by rw [card_powersetCard,hD _ ha]
  calc
    P.card = ∑ A ∈ D, (P.filter (fun p => p.1 = A)).card :=
      card_eq_sum_card_fiberwise (fun p hp => (kv p hp).1)
    _ ≤ ∑ _ ∈ D, r.choose (r+s-C.card) := sum_le_sum hf
    _ = _ := by simp

#print axioms mixedPairs_lower
#print axioms mixedPairs_fiber_le

end UnionClosedBoundary
