import QuarticRootEquation

open Matrix Polynomial SimpleGraph
namespace Quartic41
set_option linter.unusedSimpArgs false

theorem quartic_lap_upper {a : ℝ} (ar : (graph.lapMatrix ℝ).charpoly.IsRoot a) : a<119/8 := by
  have h := lap_root_equation ar
  let b := 15-a
  change -b^5+34*b^4-405*b^3+2057*b^2-3886*b+465=0 at h
  by_contra! au
  let t := 1-8*b
  have pos : 0≤t := by dsimp [t,b]; linarith only [au]
  have E : t^5+267*t^4+24842*t^3+977046*t^2+13887365*t+347599=
      32768*(-b^5+34*b^4-405*b^3+2057*b^2-3886*b+465) := by
    dsimp [t]
    ring
  have z : 0<t^5+267*t^4+24842*t^3+977046*t^2+13887365*t+347599 := by positivity
  rw [E,h,mul_zero] at z
  exact (lt_irrefl _ z)

theorem row5015_smaller_witness :
    graph.CliqueFree 3 ∧ (graph.adjMatrix ℝ).charpoly.IsRoot 10 ∧
      (∀ a : ℝ,(graph.adjMatrix ℝ).charpoly.IsRoot a → |a|≤10) ∧
      (∀ a : ℝ,(graph.lapMatrix ℝ).charpoly.IsRoot a → a<119/8) := by
  exact ⟨triangle_free,adjacency_radius.1,adjacency_radius.2,fun _=>quartic_lap_upper⟩

#print axioms row5015_smaller_witness
end Quartic41
