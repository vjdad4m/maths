import CardinalityEightDenseIncidenceNumeric

namespace UnionClosedBoundary.EightDenseIncidence

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkDense50 :
    ∀ t ∈ List.range 10, 0 ≤ t → ∀ q ∈ List.range 71, denseOK 5 7 t q := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkDense51 :
    ∀ t ∈ List.range 20, 10 ≤ t → ∀ q ∈ List.range 71, denseOK 5 7 t q := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkDense52 :
    ∀ t ∈ List.range 30, 20 ≤ t → ∀ q ∈ List.range 71, denseOK 5 7 t q := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkDense53 :
    ∀ t ∈ List.range 40, 30 ≤ t → ∀ q ∈ List.range 71, denseOK 5 7 t q := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkDense54 :
    ∀ t ∈ List.range 50, 40 ≤ t → ∀ q ∈ List.range 71, denseOK 5 7 t q := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkDense55 :
    ∀ t ∈ List.range 57, 50 ≤ t → ∀ q ∈ List.range 71, denseOK 5 7 t q := by decide +kernel

theorem certificateDense5 (t q : ℕ) (ht : t ≤ 56) (hq : q ≤ 70) : denseOK 5 7 t q := by
  have lq := List.mem_range.mpr (show q < 71 by omega)
  by_cases x0 : t < 10
  · exact checkDense50 t (List.mem_range.mpr x0) (by omega) q lq
  by_cases x1 : t < 20
  · exact checkDense51 t (List.mem_range.mpr x1) (by omega) q lq
  by_cases x2 : t < 30
  · exact checkDense52 t (List.mem_range.mpr x2) (by omega) q lq
  by_cases x3 : t < 40
  · exact checkDense53 t (List.mem_range.mpr x3) (by omega) q lq
  by_cases x4 : t < 50
  · exact checkDense54 t (List.mem_range.mpr x4) (by omega) q lq
  exact checkDense55 t (List.mem_range.mpr (by omega)) (by omega) q lq

end UnionClosedBoundary.EightDenseIncidence
