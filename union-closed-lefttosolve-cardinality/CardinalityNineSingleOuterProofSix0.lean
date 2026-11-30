import CardinalityNineSingleOuterData

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk0 : ∀ a ∈ [63, 95, 111, 119, 123, 159], profileCertificate (sixAnchorHigh 0 a) (oneOuterAllowed (sixAnchorHigh 0 a) true none) true (oneOuterStrongSixData 0 a).1 (oneOuterStrongSixData 0 a).2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk1 : ∀ a ∈ [175, 183, 187, 207, 215, 219], profileCertificate (sixAnchorHigh 0 a) (oneOuterAllowed (sixAnchorHigh 0 a) true none) true (oneOuterStrongSixData 0 a).1 (oneOuterStrongSixData 0 a).2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0Chunk2 : ∀ a ∈ [231, 235, 243], profileCertificate (sixAnchorHigh 0 a) (oneOuterAllowed (sixAnchorHigh 0 a) true none) true (oneOuterStrongSixData 0 a).1 (oneOuterStrongSixData 0 a).2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem p0All : ∀ a ∈ oneUsefulSixes 0, profileCertificate (sixAnchorHigh 0 a) (oneOuterAllowed (sixAnchorHigh 0 a) true none) true (oneOuterStrongSixData 0 a).1 (oneOuterStrongSixData 0 a).2 := by
  have eq : oneUsefulSixes 0 = ([63, 95, 111, 119, 123, 159] ++ ([175, 183, 187, 207, 215, 219] ++ [231, 235, 243])) := by decide +kernel
  intro a ha
  rw [eq] at ha
  simp only [List.mem_append] at ha
  rcases ha with h|h|h
  · exact p0Chunk0 a h
  · exact p0Chunk1 a h
  · exact p0Chunk2 a h

theorem checkedStrongSixes0 : checkedStrongSixes 0 := p0All

end UnionClosedBoundary.NineMask
