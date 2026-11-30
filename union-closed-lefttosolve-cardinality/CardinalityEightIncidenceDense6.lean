import CardinalityEightDenseIncidenceNumeric

namespace UnionClosedBoundary.EightDenseIncidence

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkDense60 :
    ∀ t ∈ List.range 10, 0 ≤ t → ∀ q ∈ List.range 71, denseOK 6 5 t q := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkDense61 :
    ∀ t ∈ List.range 20, 10 ≤ t → ∀ q ∈ List.range 71, denseOK 6 5 t q := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkDense62 :
    ∀ t ∈ List.range 30, 20 ≤ t → ∀ q ∈ List.range 71, denseOK 6 5 t q := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkDense63 :
    ∀ t ∈ List.range 40, 30 ≤ t → ∀ q ∈ List.range 71, denseOK 6 5 t q := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkDense64 :
    ∀ t ∈ List.range 50, 40 ≤ t → ∀ q ∈ List.range 71, denseOK 6 5 t q := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkDense65 :
    ∀ t ∈ List.range 57, 50 ≤ t → ∀ q ∈ List.range 71, denseOK 6 5 t q := by decide +kernel

theorem certificateDense6 (t q : ℕ) (ht : t ≤ 56) (hq : q ≤ 70) : denseOK 6 5 t q := by
  have lq := List.mem_range.mpr (show q < 71 by omega)
  by_cases x0 : t < 10
  · exact checkDense60 t (List.mem_range.mpr x0) (by omega) q lq
  by_cases x1 : t < 20
  · exact checkDense61 t (List.mem_range.mpr x1) (by omega) q lq
  by_cases x2 : t < 30
  · exact checkDense62 t (List.mem_range.mpr x2) (by omega) q lq
  by_cases x3 : t < 40
  · exact checkDense63 t (List.mem_range.mpr x3) (by omega) q lq
  by_cases x4 : t < 50
  · exact checkDense64 t (List.mem_range.mpr x4) (by omega) q lq
  exact checkDense65 t (List.mem_range.mpr (by omega)) (by omega) q lq

end UnionClosedBoundary.EightDenseIncidence
