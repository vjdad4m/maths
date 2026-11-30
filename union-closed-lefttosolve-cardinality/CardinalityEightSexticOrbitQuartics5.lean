import CardinalityEightSexticOrbitQuartics5Part0
import CardinalityEightSexticOrbitQuartics5Part1
import CardinalityEightSexticOrbitQuartics5Part2

namespace UnionClosedBoundary.SexticOrbits

theorem qProfile5 (j : ℕ) (h : j ∈ indices 5) : quarticAudit 5 j := by
  change j ∈ List.range 24 at h
  have jlim := List.mem_range.mp h
  by_cases h0 : j < 10
  · exact qCheck5_0 j (List.mem_range.mpr h0) (by omega)
  by_cases h1 : j < 20
  · exact qCheck5_1 j (List.mem_range.mpr h1) (by omega)
  exact qCheck5_2 j (List.mem_range.mpr jlim) (by omega)

end UnionClosedBoundary.SexticOrbits
