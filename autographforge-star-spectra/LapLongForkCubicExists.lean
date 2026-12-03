import LapLongForkCubicMonotone
import Mathlib.Topology.Order.IntermediateValue

open Set
namespace LapComplement

theorem exists_long_fork_cubic_root :
    ∃ a : ℝ, (59:ℝ)/14<a ∧ a<(17:ℝ)/4 ∧ longForkCubic a=0 := by
  have lo : longForkCubic (59/14)<0 := by norm_num [longForkCubic]
  have hi : 0<longForkCubic (17/4) := by norm_num [longForkCubic]
  have c : Continuous longForkCubic := by unfold longForkCubic; fun_prop
  obtain ⟨a,ha,eq⟩ :=
    intermediate_value_Icc (show (59:ℝ)/14≤17/4 by norm_num) c.continuousOn
       (show (0:ℝ)∈Icc (longForkCubic (59/14)) (longForkCubic (17/4)) from ⟨lo.le,hi.le⟩)
  exact ⟨a,lt_of_le_of_ne ha.1 (by intro h; rw [h,eq] at lo; exact (lt_irrefl _ lo)),
    lt_of_le_of_ne ha.2 (by intro h; rw [←h,eq] at hi; exact (lt_irrefl _ hi)),eq⟩

#print axioms exists_long_fork_cubic_root
end LapComplement
