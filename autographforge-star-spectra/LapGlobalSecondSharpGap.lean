import LapLongForkMaximum
import LapConnectedSecondSharpGap
import LapComponentRoots

open SimpleGraph Matrix Polynomial
namespace LapComplement
set_option linter.style.haveILetI false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem lap_second_sharp_gap {s : ℝ}
    (max : IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} s)
    (gt : forkEndpoint<s) : longForkEndpoint≤s := by
  classical
  obtain ⟨C,r⟩ := host_root_is_component_root G max.1
  letI : Fintype C.supp := Fintype.ofFinite _
  letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  have bound (a : ℝ) (ha : (C.toSimpleGraph.lapMatrix ℝ).charpoly.IsRoot a) : a≤s :=
    max.2 (component_root_is_host_root G C a ha)
  exact connected_lap_second_sharp_gap C.toSimpleGraph C.connected_toSimpleGraph ⟨r,bound⟩ gt

theorem long_fork_attains_second_gap :
    forkEndpoint<longForkEndpoint ∧
    IsGreatest {a : ℝ | (longFork.lapMatrix ℝ).charpoly.IsRoot a} longForkEndpoint :=
  ⟨forkEndpoint_spec.2.1.trans
      ((show (21:ℝ)/5<59/14 by norm_num).trans longForkEndpoint_spec.1),
    longForkEndpoint_greatest⟩

#print axioms lap_second_sharp_gap
end LapComplement
