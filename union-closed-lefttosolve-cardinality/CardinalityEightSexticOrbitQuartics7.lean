import CardinalityEightSexticOrbitQuartics7Part0
import CardinalityEightSexticOrbitQuartics7Part1
import CardinalityEightSexticOrbitQuartics7Part2
import CardinalityEightSexticOrbitQuartics7Part3
import CardinalityEightSexticOrbitQuartics7Part4
import CardinalityEightSexticOrbitQuartics7Part5
import CardinalityEightSexticOrbitQuartics7Part6
import CardinalityEightSexticOrbitQuartics7Part7
import CardinalityEightSexticOrbitQuartics7Part8
import CardinalityEightSexticOrbitQuartics7Part9
import CardinalityEightSexticOrbitQuartics7Part10
import CardinalityEightSexticOrbitQuartics7Part11

namespace UnionClosedBoundary.SexticOrbits

theorem qProfile7 (j : ℕ) (h : j ∈ indices 7) : quarticAudit 7 j := by
  change j ∈ List.range 115 at h
  have jlim := List.mem_range.mp h
  by_cases h0 : j < 10
  · exact qCheck7_0 j (List.mem_range.mpr h0) (by omega)
  by_cases h1 : j < 20
  · exact qCheck7_1 j (List.mem_range.mpr h1) (by omega)
  by_cases h2 : j < 30
  · exact qCheck7_2 j (List.mem_range.mpr h2) (by omega)
  by_cases h3 : j < 40
  · exact qCheck7_3 j (List.mem_range.mpr h3) (by omega)
  by_cases h4 : j < 50
  · exact qCheck7_4 j (List.mem_range.mpr h4) (by omega)
  by_cases h5 : j < 60
  · exact qCheck7_5 j (List.mem_range.mpr h5) (by omega)
  by_cases h6 : j < 70
  · exact qCheck7_6 j (List.mem_range.mpr h6) (by omega)
  by_cases h7 : j < 80
  · exact qCheck7_7 j (List.mem_range.mpr h7) (by omega)
  by_cases h8 : j < 90
  · exact qCheck7_8 j (List.mem_range.mpr h8) (by omega)
  by_cases h9 : j < 100
  · exact qCheck7_9 j (List.mem_range.mpr h9) (by omega)
  by_cases h10 : j < 110
  · exact qCheck7_10 j (List.mem_range.mpr h10) (by omega)
  exact qCheck7_11 j (List.mem_range.mpr jlim) (by omega)

end UnionClosedBoundary.SexticOrbits
