import CardinalityTiedLocalTransfer

namespace UnionClosedBoundary
open Finset

/-- Sparse transport only needs a proved board of admissible states
and stability under moves, not the stronger full-product identity. -/
theorem stable_board_sparse_budget
    (n : ℕ) (Board Moves : Finset ℕ) (w : Finset (Fin n)→ℤ)
    (bound : ∀ a∈Board,a<2^n)
    (E : Finset (LocalCreditEdge ℕ))
    (row : ∀ a∈Board,signedImageDeficit (w (decodeSubset n a))≤outgoingCredit E a)
    (column : ∀ a∈Board,incomingCredit E a≤max 0 (w (decodeSubset n a)))
    (dest : ∀ e∈E,e.target∈Board)
    (move : ∀ e∈E,∃ b∈Moves,e.source|||b=e.target)
    (J : Finset (Finset (Fin n))) (sub : J⊆Board.image (decodeSubset n))
    (stable : ∀ A∈J,∀ b∈Moves,A∪decodeSubset n b∈J) :
    0≤∑ A∈J,w A := by
  classical
  let Z := Board.filter (fun a => decodeSubset n a∈J)
  have eq : Z.image (decodeSubset n)=J := by
    ext A
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp ha).2
    · intro h
      obtain ⟨a,aB,rfl⟩ := mem_image.mp (sub h)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨aB,h⟩)
  have promotes (e : LocalCreditEdge ℕ) (ee : e∈E) (es : e.source∈Z) : e.target∈Z := by
    obtain ⟨b,bm,eq⟩ := move e ee
    refine mem_filter.mpr ⟨dest e ee,?_⟩
    rw [←eq,decodeSubset_or]
    exact stable _ (mem_filter.mp es).2 b bm
  have zSub : Z⊆Board := filter_subset _ _
  have p := sparse_transport_budget Board Z zSub (fun a => w (decodeSubset n a)) E row column promotes
  rw [←eq,sum_image ((decodeSubset_inj_below n).mono (fun _ h => bound _ (zSub h)))]
  exact p

#print axioms stable_board_sparse_budget
end UnionClosedBoundary
