import CardinalitySevenComplete

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem pair_eq {s : Finset V} {x y : V}
    (h : s.card = 2) (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    s = {x,y} := by
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff, hx, hy]
  · simp [h, hne]

private theorem pair_from_point {s : Finset V} {x : V}
    (h : s.card = 2) (hx : x ∈ s) :
    ∃ y ≠ x, s = {x,y} := by
  have hcard : (s.erase x).card = 1 := by rw [card_erase_of_mem hx,h]
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (s.erase x).card by omega)
  obtain ⟨hne,hys⟩ := mem_erase.mp hy
  exact ⟨y,hne,pair_eq h hx hys (Ne.symm hne)⟩

omit [DecidableEq V] in
/-- An intersecting family of four or more pairs has a common point. -/
theorem intersecting_four_pairs_common (P : Finset (Finset V))
    (hcard : 4 ≤ P.card) (hp : ∀ p ∈ P, p.card = 2)
    (hi : ∀ p ∈ P, ∀ q ∈ P, ¬ Disjoint p q) :
    ∃ x, ∀ p ∈ P, x ∈ p := by
  classical
  obtain ⟨A,hA,B,hB,hne⟩ := one_lt_card.mp (show 1 < P.card by omega)
  obtain ⟨x,hxA,hxB⟩ := Finset.not_disjoint_iff.mp (hi A hA B hB)
  obtain ⟨a,hax,ha⟩ := pair_from_point (hp A hA) hxA
  obtain ⟨b,hbx,hb⟩ := pair_from_point (hp B hB) hxB
  have hab : a ≠ b := fun h => hne (ha.trans ((h ▸ hb : B = {x,a}).symm))
  refine ⟨x,?_⟩
  intro C hC
  by_contra hnx
  have miss (Q : Finset V) (hQ : Q ∈ P) (hx : x ∉ Q) : Q = {a,b} := by
    obtain ⟨u,hu,huA⟩ := Finset.not_disjoint_iff.mp (hi Q hQ A hA)
    obtain ⟨v,hv,hvB⟩ := Finset.not_disjoint_iff.mp (hi Q hQ B hB)
    have hua : u = a := by simpa [ha,show u ≠ x from fun he => hx (he ▸ hu)] using huA
    have hvb : v = b := by simpa [hb,show v ≠ x from fun he => hx (he ▸ hv)] using hvB
    exact pair_eq (hp Q hQ) (hua ▸ hu) (hvb ▸ hv) hab
  have hc := miss C hC hnx
  have hsub : P ⊆ {A,B,C} := by
    intro Q hQ
    by_cases hx : x ∈ Q
    · obtain ⟨u,hu,huC⟩ := Finset.not_disjoint_iff.mp (hi Q hQ C hC)
      simp only [hc,mem_insert,mem_singleton] at huC
      rcases huC with rfl | rfl
      · have he : Q = A := (pair_eq (hp Q hQ) hx hu (Ne.symm hax)).trans ha.symm
        simp [he]
      · have he : Q = B := (pair_eq (hp Q hQ) hx hu (Ne.symm hbx)).trans hb.symm
        simp [he]
    · simp [(miss Q hQ hx).trans hc.symm]
  have hle := card_le_card hsub
  have h3 : ({A,B,C} : Finset (Finset V)).card ≤ 3 := by
    have h1 := card_insert_le A ({B,C} : Finset (Finset V))
    have h2 := card_insert_le B ({C} : Finset (Finset V))
    simp only [card_singleton] at h2
    omega
  omega


#print axioms intersecting_four_pairs_common
end UnionClosedBoundary
