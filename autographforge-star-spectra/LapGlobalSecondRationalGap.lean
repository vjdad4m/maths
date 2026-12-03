import LapConnectedSecondRationalGap
import LapComponentRoots

open SimpleGraph Matrix Polynomial
namespace LapComplement
set_option linter.style.haveILetI false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem lap_second_rational_gap {s : ℝ}
    (max : IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} s)
    (gt : forkEndpoint<s) : (59:ℝ)/14≤s := by
  classical
  obtain ⟨C,r⟩ := host_root_is_component_root G max.1
  letI : Fintype C.supp := Fintype.ofFinite _
  letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  have bound (a : ℝ) (ha : (C.toSimpleGraph.lapMatrix ℝ).charpoly.IsRoot a) : a≤s :=
    max.2 (component_root_is_host_root G C a ha)
  exact connected_lap_second_rational_gap C.toSimpleGraph C.connected_toSimpleGraph ⟨r,bound⟩ gt

#print axioms lap_second_rational_gap
end LapComplement
