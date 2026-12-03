import LapForkTwinIndex
import LapForkValueClass

namespace LapComplement

theorem fork_index_classify (i : Fin 5) :
    forkValueClass (forkEigenVec forkEndpoint i) = forkIndexClass i := by
  fin_cases i
  · exact fork_class_center fork_endpoint_center
  · exact fork_class_neg_one
  · exact fork_class_neg_one
  · exact fork_class_stem fork_endpoint_stem.2
  · exact fork_class_tip fork_endpoint_tip.1 fork_endpoint_tip.2

theorem fork_equal_distinct_coordinates {i j : Fin 5} (ne : i≠j)
    (h : forkEigenVec forkEndpoint i=forkEigenVec forkEndpoint j) :
    shortPair i j := by
  apply fork_equal_distinct_indices i j ne
  rw [←fork_index_classify i,←fork_index_classify j,h]

#print axioms fork_equal_distinct_coordinates
end LapComplement
