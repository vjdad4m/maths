import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask

theorem orbitCoverage_append {V : Type*} {P : V → Prop} {A B : List V}
    (a : ∀ q∈A, P q) (b : ∀ q∈B, P q) : ∀ q∈A++B, P q := by
  intro q h
  rcases List.mem_append.mp h with h|h
  · exact a q h
  · exact b q h

#print axioms orbitCoverage_append
end UnionClosedBoundary.FiniteMask
