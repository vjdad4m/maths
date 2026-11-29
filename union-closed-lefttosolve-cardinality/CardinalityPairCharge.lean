import CardinalityEightFewFour
import Mathlib.Data.Finset.Prod

namespace UnionClosedBoundary

open Finset
variable {V : Type*} [DecidableEq V]

def properPairs (D : Finset (Finset V)) (U : Finset V) : Finset (Finset V × Finset V) :=
  (D ×ˢ D).filter (fun p => p.1 ≠ p.2 ∧ p.1 ∪ p.2 ≠ U)

theorem properPairs_lower (D : Finset (Finset V)) (U : Finset V) (r : ℕ)
    (hU : U.card = 2*r) (hD : ∀ A ∈ D, A ⊆ U ∧ A.card = r) :
    D.card * D.card ≤ (properPairs D U).card + 2*D.card := by
  let Q := (D ×ˢ D).filter (fun p => ¬ (p.1 ≠ p.2 ∧ p.1 ∪ p.2 ≠ U))
  have hQ (p : Finset V × Finset V) (hp : p ∈ Q) :
      p.1 ∈ D ∧ (p.2 = p.1 ∨ p.2 = U \ p.1) := by
    have hm := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hm.1
    refine ⟨ha,?_⟩
    by_cases hab : p.1 = p.2
    · exact Or.inl hab.symm
    · right
      have hu : p.1 ∪ p.2 = U := by
        by_contra hh
        exact hm.2 ⟨hab,hh⟩
      have eq := card_union_add_card_inter p.1 p.2
      rw [hu,hU,(hD _ ha).2,(hD _ hb).2] at eq
      have hi : p.1 ∩ p.2 = ∅ := card_eq_zero.mp (by omega)
      ext x
      constructor
      · intro hx
        refine mem_sdiff.mpr ⟨(hD _ hb).1 hx, ?_⟩
        intro hx'
        have h : x ∈ p.1 ∩ p.2 := mem_inter.mpr ⟨hx',hx⟩
        simp [hi] at h
      · intro hx
        obtain ⟨hxU,hxA⟩ := mem_sdiff.mp hx
        rw [← hu] at hxU
        exact (mem_union.mp hxU).resolve_left hxA
  have hcap (A : Finset V) : (Q.filter (fun p => p.1 = A)).card ≤ 2 := by
    calc
      _ ≤ ({A,U \ A} : Finset (Finset V)).card := by
        apply card_le_card_of_injOn Prod.snd
        · intro p hp
          obtain ⟨hP,hE⟩ := mem_filter.mp hp
          rcases (hQ p hP).2 with h | h <;> simp [h,hE]
        · intro p hp q hq he
          exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
      _ ≤ 2 := by
        simpa using (card_insert_le (s := ({U \ A} : Finset (Finset V))) A)
  have hcard : Q.card ≤ 2*D.card := by
    calc
      _ = ∑ A ∈ D, (Q.filter (fun p => p.1 = A)).card :=
        card_eq_sum_card_fiberwise (fun p hp => (hQ p hp).1)
      _ ≤ ∑ _ ∈ D, 2 := sum_le_sum (fun A _ => hcap A)
      _ = _ := by simp [mul_comm]
  have hsum := card_filter_add_card_filter_not (s := D ×ˢ D)
    (fun p => p.1 ≠ p.2 ∧ p.1 ∪ p.2 ≠ U)
  change (properPairs D U).card + Q.card = _ at hsum
  rw [card_product] at hsum
  omega

/-- For each ordered pair with fixed union C, choose A ⊆ C and then A ∩ B.
The missing part C \ A of B is forced. -/
theorem properPairs_fiber_le (D : Finset (Finset V)) (U C : Finset V) (r : ℕ)
    (hD : ∀ A ∈ D, A.card = r) :
    ((properPairs D U).filter (fun p => p.1 ∪ p.2 = C)).card ≤
      (C.card.choose r) * (r.choose (2*r-C.card)) := by
  let W := (properPairs D U).filter (fun p => p.1 ∪ p.2 = C)
  let K := C.powersetCard r
  have hval (p : Finset V × Finset V) (hp : p ∈ W) :
      p.1 ⊆ C ∧ p.1.card = r ∧ p.2.card = r ∧ p.1 ∪ p.2 = C := by
    obtain ⟨hP,hE⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hP).1
    exact ⟨hE ▸ subset_union_left,hD _ ha,hD _ hb,hE⟩
  have hm : ∀ p ∈ W, p.1 ∈ K :=
    fun p hp => mem_powersetCard.mpr ⟨(hval p hp).1,(hval p hp).2.1⟩
  have hf (A : Finset V) (ha : A ∈ K) :
      (W.filter (fun p => p.1 = A)).card ≤ r.choose (2*r-C.card) := by
    have ar := (mem_powersetCard.mp ha).2
    calc
      _ ≤ (A.powersetCard (2*r-C.card)).card := by
        apply card_le_card_of_injOn (fun p => p.1 ∩ p.2)
        · intro p hp
          obtain ⟨hP,hE⟩ := mem_filter.mp hp
          obtain ⟨_,ha',hb',hu⟩ := hval p hP
          have hC := card_union_add_card_inter p.1 p.2
          rw [hu,ha',hb'] at hC
          exact mem_powersetCard.mpr ⟨hE ▸ inter_subset_left, by change (p.1 ∩ p.2).card = _; omega⟩
        · intro p hp q hq he
          obtain ⟨hp',hpA⟩ := mem_filter.mp hp
          obtain ⟨hq',hqA⟩ := mem_filter.mp hq
          have h1 := hpA.trans hqA.symm
          have hU := (hval p hp').2.2.2.trans (hval q hq').2.2.2.symm
          refine Prod.ext h1 ?_
          ext x
          by_cases hx : x ∈ p.1
          · have h := congrArg (fun X : Finset V => x ∈ X) he
            simpa [mem_inter,← h1,hx] using iff_of_eq h
          · have h := congrArg (fun X : Finset V => x ∈ X) hU
            simpa [mem_union,← h1,hx] using iff_of_eq h
      _ = _ := by rw [card_powersetCard,ar]
  calc
    W.card = ∑ A ∈ K, (W.filter (fun p => p.1 = A)).card :=
      card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _ ∈ K, r.choose (2*r-C.card) := sum_le_sum hf
    _ = _ := by simp [K,card_powersetCard]

#print axioms properPairs_lower
#print axioms properPairs_fiber_le

end UnionClosedBoundary
