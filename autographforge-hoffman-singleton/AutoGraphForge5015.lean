import HoffmanSingletonCommon
import HoffmanSingletonBottomRoot
import ColorModeSpectralBound

open Matrix Polynomial SimpleGraph
namespace HoffmanSingleton

/-- Physical row 5015 fails on the 50-vertex Hoffman–Singleton graph. -/
theorem row5015_counterexample :
    graph.CliqueFree 3 ∧
    IsGreatest {s : ℝ | (graph.lapMatrix ℝ).charpoly.IsRoot s} 10 ∧
    (graph.adjMatrix ℝ).charpoly.IsRoot 7 ∧
    (∀ a : ℝ,(graph.adjMatrix ℝ).charpoly.IsRoot a → |a|≤7) ∧
    (10:ℝ)<(3/2)*7 := by
  obtain ⟨hit,upper⟩ := hof_radius common_exact
  exact ⟨hof_triangle_free common_exact,hof_lap_exact common_exact,hit,upper,by norm_num⟩

theorem hof_not_three_colorable : ¬graph.Colorable 3 := by
  rintro ⟨c⟩
  have h := LapComplement.colorable_bound_times_colors_minus_one graph c (by decide : 1<3)
    7 10 (hof_radius common_exact).1 (hof_lap_upper common_exact)
  norm_num at h

#print axioms row5015_counterexample
#print axioms hof_not_three_colorable
end HoffmanSingleton
