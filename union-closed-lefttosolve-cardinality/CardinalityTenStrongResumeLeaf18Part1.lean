import CardinalityTenStrongResumeLeaf18Inputs

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem strongResumeChunks18_8 : strongFastCachedChunk strongResumeMask strongResumeCombo18 8 = (0:ℤ) := by decide +kernel
theorem strongResumeChunks18_9 : strongFastCachedChunk strongResumeMask strongResumeCombo18 9 = (0:ℤ) := by decide +kernel
theorem strongResumeChunks18_10 : strongFastCachedChunk strongResumeMask strongResumeCombo18 10 = (-12:ℤ) := by decide +kernel
theorem strongResumeChunks18_11 : strongFastCachedChunk strongResumeMask strongResumeCombo18 11 = (-3:ℤ) := by decide +kernel
theorem strongResumeChunks18_12 : strongFastCachedChunk strongResumeMask strongResumeCombo18 12 = (-12:ℤ) := by decide +kernel
theorem strongResumeChunks18_13 : strongFastCachedChunk strongResumeMask strongResumeCombo18 13 = (-3:ℤ) := by decide +kernel
theorem strongResumeChunks18_14 : strongFastCachedChunk strongResumeMask strongResumeCombo18 14 = (-50:ℤ) := by decide +kernel
theorem strongResumeChunks18_15 : strongFastCachedChunk strongResumeMask strongResumeCombo18 15 = (-17:ℤ) := by decide +kernel

end UnionClosedBoundary.FiniteMask
