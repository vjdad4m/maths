import CardinalityTenStrongResumeLeaf16Inputs

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem strongResumeChunks16_8 : strongFastCachedChunk strongResumeMask strongResumeCombo16 8 = (0:ℤ) := by decide +kernel
theorem strongResumeChunks16_9 : strongFastCachedChunk strongResumeMask strongResumeCombo16 9 = (0:ℤ) := by decide +kernel
theorem strongResumeChunks16_10 : strongFastCachedChunk strongResumeMask strongResumeCombo16 10 = (0:ℤ) := by decide +kernel
theorem strongResumeChunks16_11 : strongFastCachedChunk strongResumeMask strongResumeCombo16 11 = (0:ℤ) := by decide +kernel
theorem strongResumeChunks16_12 : strongFastCachedChunk strongResumeMask strongResumeCombo16 12 = (0:ℤ) := by decide +kernel
theorem strongResumeChunks16_13 : strongFastCachedChunk strongResumeMask strongResumeCombo16 13 = (0:ℤ) := by decide +kernel
theorem strongResumeChunks16_14 : strongFastCachedChunk strongResumeMask strongResumeCombo16 14 = (-10:ℤ) := by decide +kernel
theorem strongResumeChunks16_15 : strongFastCachedChunk strongResumeMask strongResumeCombo16 15 = (-2:ℤ) := by decide +kernel

end UnionClosedBoundary.FiniteMask
