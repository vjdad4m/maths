import CardinalityEightDenseIncidenceNumeric

namespace UnionClosedBoundary.EightDenseIncidence

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkWide80 :
    ∀ t ∈ List.range 10, 0 ≤ t → ∀ q ∈ List.range 71, wideOK 8 t q := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkWide81 :
    ∀ t ∈ List.range 20, 10 ≤ t → ∀ q ∈ List.range 71, wideOK 8 t q := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkWide82 :
    ∀ t ∈ List.range 30, 20 ≤ t → ∀ q ∈ List.range 71, wideOK 8 t q := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkWide83 :
    ∀ t ∈ List.range 40, 30 ≤ t → ∀ q ∈ List.range 71, wideOK 8 t q := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkWide84 :
    ∀ t ∈ List.range 50, 40 ≤ t → ∀ q ∈ List.range 71, wideOK 8 t q := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkWide85 :
    ∀ t ∈ List.range 57, 50 ≤ t → ∀ q ∈ List.range 71, wideOK 8 t q := by decide +kernel

theorem certificateWide8 (t q : ℕ) (ht : t ≤ 56) (hq : q ≤ 70) : wideOK 8 t q := by
  have lq := List.mem_range.mpr (show q < 71 by omega)
  by_cases x0 : t < 10
  · exact checkWide80 t (List.mem_range.mpr x0) (by omega) q lq
  by_cases x1 : t < 20
  · exact checkWide81 t (List.mem_range.mpr x1) (by omega) q lq
  by_cases x2 : t < 30
  · exact checkWide82 t (List.mem_range.mpr x2) (by omega) q lq
  by_cases x3 : t < 40
  · exact checkWide83 t (List.mem_range.mpr x3) (by omega) q lq
  by_cases x4 : t < 50
  · exact checkWide84 t (List.mem_range.mpr x4) (by omega) q lq
  exact checkWide85 t (List.mem_range.mpr (by omega)) (by omega) q lq

end UnionClosedBoundary.EightDenseIncidence
