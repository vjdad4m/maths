import CardinalityEightSexticOrbitQuartics6Part0
import CardinalityEightSexticOrbitQuartics6Part1
import CardinalityEightSexticOrbitQuartics6Part2
import CardinalityEightSexticOrbitQuartics6Part3
import CardinalityEightSexticOrbitQuartics6Part4
import CardinalityEightSexticOrbitQuartics6Part5

namespace UnionClosedBoundary.SexticOrbits

theorem qProfile6 (j : ℕ) (h : j ∈ indices 6) : quarticAudit 6 j := by
  change j ∈ List.range 56 at h
  have jlim := List.mem_range.mp h
  by_cases h0 : j < 10
  · exact qCheck6_0 j (List.mem_range.mpr h0) (by omega)
  by_cases h1 : j < 20
  · exact qCheck6_1 j (List.mem_range.mpr h1) (by omega)
  by_cases h2 : j < 30
  · exact qCheck6_2 j (List.mem_range.mpr h2) (by omega)
  by_cases h3 : j < 40
  · exact qCheck6_3 j (List.mem_range.mpr h3) (by omega)
  by_cases h4 : j < 50
  · exact qCheck6_4 j (List.mem_range.mpr h4) (by omega)
  exact qCheck6_5 j (List.mem_range.mpr jlim) (by omega)

end UnionClosedBoundary.SexticOrbits
