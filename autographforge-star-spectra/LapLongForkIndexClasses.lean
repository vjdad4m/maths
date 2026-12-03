import LapLongForkTwinIndices
import LapLongForkValueClass

open Matrix SimpleGraph
namespace LapComplement

theorem long_fork_index_classify (i : Fin 6) :
    longForkValueClass (longForkVec longForkEndpoint i)=longForkIndexClass i := by
  fin_cases i
  · exact long_class_center (fork_center_bounds (lt_trans (by norm_num : (25:ℝ)/6<59/14)
      longForkEndpoint_spec.1))
  · exact long_class_neg_one
  · exact long_class_neg_one
  · exact long_class_stem (long_fork_stem_lt longForkEndpoint_spec.1)
  · change longForkValueClass (longForkFourth longForkEndpoint)=4
    rw [long_fork_fourth_of_cubic longForkEndpoint_spec.2.2]
    exact long_class_one
  · obtain ⟨l,r⟩ := long_fork_fifth_bounds longForkEndpoint_spec.1 longForkEndpoint_spec.2.2
    exact long_class_final l r

theorem long_fork_equal_distinct_coordinates {i j : Fin 6} (ne : i≠j)
    (h : longForkVec longForkEndpoint i=longForkVec longForkEndpoint j) :
    (SimpleGraph.edge (1:Fin 6) 2).Adj i j := by
  apply long_fork_equal_distinct_indices i j ne
  rw [←long_fork_index_classify i,←long_fork_index_classify j,h]

#print axioms long_fork_equal_distinct_coordinates
end LapComplement
