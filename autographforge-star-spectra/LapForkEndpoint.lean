import LapForkEigen
import Mathlib.Topology.Order.IntermediateValue

open Matrix Polynomial Set Module.End
namespace LapComplement

theorem forkCubic_shift (u : ℝ) :
    forkCubic (4+u)=u^3+5*u^2+5*u-1 := by unfold forkCubic; ring

theorem forkCubic_mono : StrictMonoOn forkCubic (Ici 4) := by
  intro x hx y hy xy
  have a : 0≤x-4 := sub_nonneg.mpr hx
  have b : 0≤y-4 := sub_nonneg.mpr hy
  have ab : x-4≤y-4 := by linarith
  have q2 := pow_le_pow_left₀ a ab 2
  have q3 := pow_le_pow_left₀ a ab 3
  calc
    forkCubic x = (x-4)^3+5*(x-4)^2+5*(x-4)-1 := by
      conv_lhs => rw [show x=4+(x-4) by ring, forkCubic_shift]
    _ < (y-4)^3+5*(y-4)^2+5*(y-4)-1 := by linarith
    _ = forkCubic y := by
      conv_rhs => rw [show y=4+(y-4) by ring, forkCubic_shift]

theorem exists_fork_cubic_root :
    ∃ a : ℝ, (25:ℝ)/6<a ∧ a<(21:ℝ)/5 ∧ forkCubic a=0 := by
  have lo : forkCubic (25/6)<0 := by norm_num [forkCubic]
  have hi : 0<forkCubic (21/5) := by norm_num [forkCubic]
  have c : Continuous forkCubic := by unfold forkCubic; fun_prop
  obtain ⟨a,ha,eq⟩ :=
    intermediate_value_Icc (show (25:ℝ)/6≤21/5 by norm_num) c.continuousOn
       (show (0:ℝ)∈Icc (forkCubic (25/6)) (forkCubic (21/5)) from ⟨lo.le,hi.le⟩)
  exact ⟨a,lt_of_le_of_ne ha.1 (by intro h; rw [h,eq] at lo; exact (lt_irrefl _ lo)),
    lt_of_le_of_ne ha.2 (by intro h; rw [←h,eq] at hi; exact (lt_irrefl _ hi)),eq⟩

noncomputable def forkEndpoint : ℝ := Classical.choose exists_fork_cubic_root

theorem forkEndpoint_spec : (25:ℝ)/6<forkEndpoint ∧ forkEndpoint<21/5 ∧
    forkCubic forkEndpoint=0 := Classical.choose_spec exists_fork_cubic_root

theorem forkEndpoint_root : (forkGraph.lapMatrix ℝ).charpoly.IsRoot forkEndpoint :=
  fork_eigen_of_cubic forkEndpoint_spec.2.2

#print axioms forkEndpoint_root
end LapComplement
