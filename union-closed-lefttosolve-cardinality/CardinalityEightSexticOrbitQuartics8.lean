import CardinalityEightSexticOrbitQuartics8Part0
import CardinalityEightSexticOrbitQuartics8Part1
import CardinalityEightSexticOrbitQuartics8Part2
import CardinalityEightSexticOrbitQuartics8Part3
import CardinalityEightSexticOrbitQuartics8Part4
import CardinalityEightSexticOrbitQuartics8Part5
import CardinalityEightSexticOrbitQuartics8Part6
import CardinalityEightSexticOrbitQuartics8Part7
import CardinalityEightSexticOrbitQuartics8Part8
import CardinalityEightSexticOrbitQuartics8Part9
import CardinalityEightSexticOrbitQuartics8Part10
import CardinalityEightSexticOrbitQuartics8Part11
import CardinalityEightSexticOrbitQuartics8Part12
import CardinalityEightSexticOrbitQuartics8Part13
import CardinalityEightSexticOrbitQuartics8Part14
import CardinalityEightSexticOrbitQuartics8Part15
import CardinalityEightSexticOrbitQuartics8Part16
import CardinalityEightSexticOrbitQuartics8Part17
import CardinalityEightSexticOrbitQuartics8Part18
import CardinalityEightSexticOrbitQuartics8Part19
import CardinalityEightSexticOrbitQuartics8Part20
import CardinalityEightSexticOrbitQuartics8Part21
import CardinalityEightSexticOrbitQuartics8Part22

namespace UnionClosedBoundary.SexticOrbits

theorem qProfile8 (j : ℕ) (h : j ∈ indices 8) : quarticAudit 8 j := by
  change j ∈ List.range 221 at h
  have jlim := List.mem_range.mp h
  by_cases h0 : j < 10
  · exact qCheck8_0 j (List.mem_range.mpr h0) (by omega)
  by_cases h1 : j < 20
  · exact qCheck8_1 j (List.mem_range.mpr h1) (by omega)
  by_cases h2 : j < 30
  · exact qCheck8_2 j (List.mem_range.mpr h2) (by omega)
  by_cases h3 : j < 40
  · exact qCheck8_3 j (List.mem_range.mpr h3) (by omega)
  by_cases h4 : j < 50
  · exact qCheck8_4 j (List.mem_range.mpr h4) (by omega)
  by_cases h5 : j < 60
  · exact qCheck8_5 j (List.mem_range.mpr h5) (by omega)
  by_cases h6 : j < 70
  · exact qCheck8_6 j (List.mem_range.mpr h6) (by omega)
  by_cases h7 : j < 80
  · exact qCheck8_7 j (List.mem_range.mpr h7) (by omega)
  by_cases h8 : j < 90
  · exact qCheck8_8 j (List.mem_range.mpr h8) (by omega)
  by_cases h9 : j < 100
  · exact qCheck8_9 j (List.mem_range.mpr h9) (by omega)
  by_cases h10 : j < 110
  · exact qCheck8_10 j (List.mem_range.mpr h10) (by omega)
  by_cases h11 : j < 120
  · exact qCheck8_11 j (List.mem_range.mpr h11) (by omega)
  by_cases h12 : j < 130
  · exact qCheck8_12 j (List.mem_range.mpr h12) (by omega)
  by_cases h13 : j < 140
  · exact qCheck8_13 j (List.mem_range.mpr h13) (by omega)
  by_cases h14 : j < 150
  · exact qCheck8_14 j (List.mem_range.mpr h14) (by omega)
  by_cases h15 : j < 160
  · exact qCheck8_15 j (List.mem_range.mpr h15) (by omega)
  by_cases h16 : j < 170
  · exact qCheck8_16 j (List.mem_range.mpr h16) (by omega)
  by_cases h17 : j < 180
  · exact qCheck8_17 j (List.mem_range.mpr h17) (by omega)
  by_cases h18 : j < 190
  · exact qCheck8_18 j (List.mem_range.mpr h18) (by omega)
  by_cases h19 : j < 200
  · exact qCheck8_19 j (List.mem_range.mpr h19) (by omega)
  by_cases h20 : j < 210
  · exact qCheck8_20 j (List.mem_range.mpr h20) (by omega)
  by_cases h21 : j < 220
  · exact qCheck8_21 j (List.mem_range.mpr h21) (by omega)
  exact qCheck8_22 j (List.mem_range.mpr jlim) (by omega)

end UnionClosedBoundary.SexticOrbits
