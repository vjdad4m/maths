import SmallOrderNormalized

namespace UnionClosedBoundary
open Finset
variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype U] [Fintype V]

/-- Relabel every member of a family by the same bijection. -/
def relabelFamily (e : U ≃ V) (C : Finset (Finset U)) : Finset (Finset V) :=
  C.map (mapEmbedding e.toEmbedding).toEmbedding

omit [Fintype U] [Fintype V] in
theorem balance_relabel (e : U ≃ V) (C : Finset (Finset U)) (i : U) (T : Finset U) :
    balance (relabelFamily e C) (e i) (T.map e.toEmbedding) = balance C i T := by
  unfold balance contains omits relabelFamily
  congr 2 <;> rw [filter_map,card_map] <;> congr 1
  · ext S
    simp only [mem_filter]
    change (_ ∧ (S.map e.toEmbedding ⊆ T.map e.toEmbedding ∧ e i ∉ S.map e.toEmbedding)) ↔ _
    simp [map_subset_map]
  · ext S
    simp only [mem_filter]
    change (_ ∧ (S.map e.toEmbedding ⊆ T.map e.toEmbedding ∧ e i ∈ S.map e.toEmbedding)) ↔ _
    simp [map_subset_map]

omit [Fintype U] [Fintype V] in
theorem interClosed_relabel (e : U ≃ V) (C : Finset (Finset U))
    (h : InterClosed C) : InterClosed (relabelFamily e C) := by
  intro S hs T ht
  obtain ⟨S',hS,rfl⟩ := mem_map.mp hs
  obtain ⟨T',hT,rfl⟩ := mem_map.mp ht
  exact mem_map.mpr ⟨S' ∩ T', h _ hS _ hT, map_inter _ _⟩

omit [DecidableEq U] [DecidableEq V] in
theorem relabelFamily_univ_windows (e : U ≃ V) (k : Nat) :
    relabelFamily e ((univ : Finset U).powersetCard k) =
      (univ : Finset V).powersetCard k := by
  unfold relabelFamily
  rw [← powersetCard_map]
  congr 1
  ext v
  simp [e.surjective.exists]

/-- The uniform five-window sum, not just each window, is invariant under
an arbitrary relabeling. -/
theorem uniform_window_relabel (e : U ≃ V) (C : Finset (Finset U)) (i : U) :
    (∑ T ∈ (univ : Finset V).powersetCard 5,
      if e i ∈ T then balance (relabelFamily e C) (e i) T else 0) =
    ∑ T ∈ (univ : Finset U).powersetCard 5,
      if i ∈ T then balance C i T else 0 := by
  rw [← relabelFamily_univ_windows e 5]
  unfold relabelFamily at *
  rw [sum_map]
  apply sum_congr rfl
  intro T _
  change (if e i ∈ T.map e.toEmbedding then
      balance (relabelFamily e C) (e i) (T.map e.toEmbedding) else 0) = _
  rw [balance_relabel]
  simp

omit [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] in
theorem isCore_relabel (e : U ≃ V) {C : Finset (Finset U)} {i : U} {K : Finset U}
    (h : IsCore C i K) : IsCore (relabelFamily e C) (e i) (K.map e.toEmbedding) := by
  refine ⟨mem_map.mpr ⟨K,h.1,rfl⟩,by simpa using h.2.1,?_⟩
  intro S hS hi
  obtain ⟨T,hT,rfl⟩ := mem_map.mp hS
  change e i ∈ T.map e.toEmbedding at hi
  exact map_subset_map.mpr (h.2.2 T hT (by simpa using hi))

/-- With a labeling realizing the profile, the checked finite certificate
applies to the original family on its original vertex type. -/
theorem uniform_window_of_profile {n : Nat} (lo : 5 ≤ n) (hi : n ≤ 7)
    (e : U ≃ Fin n) (P : SmallOrder.Profile) (hs : P.size = n)
    (ha : 1 ≤ P.oneDep + P.twoDep) (C : Finset (Finset U))
    (bot : ∅ ∈ C) (cl : InterClosed C)
    (K : U → Finset U) (core : ∀ i, IsCore C i (K i))
    (allCore : ∀ a ∈ P.coreMasks, a < 2^n ∧
      ∃ i, SmallOrder.decode n a = (K i).map e.toEmbedding)
    (hb : ∀ j < n, P.coreMasks[j]?.getD 0 < 2^n)
    (hc : ∀ i : U, SmallOrder.decode n (P.coreMasks[(e i).val]?.getD 0) =
      (K i).map e.toEmbedding) :
    ∃ k : U, 0 ≤ ∑ T ∈ (univ : Finset U).powersetCard 5,
      if k ∈ T then balance C k T else 0 := by
  let D := relabelFamily e C
  have bot' : ∅ ∈ D := mem_map.mpr ⟨∅,bot,rfl⟩
  have all' (a : Nat) (h : a ∈ P.coreMasks) : a < 2^n ∧ SmallOrder.decode n a ∈ D := by
    obtain ⟨bound,i,eq⟩ := allCore a h
    rw [eq]
    exact ⟨bound,(isCore_relabel e (core i)).1⟩
  have sub' (A : Finset (Fin n)) (hA : A ∈ D) (j : Fin n) (hj : j ∈ A) :
      SmallOrder.decode n (P.coreMasks[j.val]?.getD 0) ⊆ A := by
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [hc]
    exact (isCore_relabel e (core i)).2.2 _ hA hj
  obtain ⟨j,hj⟩ := SmallOrder.normalized_balance lo hi P hs ha D bot'
    (interClosed_relabel e C cl) all' hb sub'
  obtain ⟨i,rfl⟩ := e.surjective j
  exact ⟨i,uniform_window_relabel e C i ▸ hj⟩

#print axioms isCore_relabel
#print axioms uniform_window_of_profile
#print axioms balance_relabel
#print axioms interClosed_relabel
#print axioms uniform_window_relabel
end UnionClosedBoundary
