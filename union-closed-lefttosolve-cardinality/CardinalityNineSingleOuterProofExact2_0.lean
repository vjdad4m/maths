import CardinalityNineSingleOuterData

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved0 : residualChecked 2 0 [] (oneOuterResidualData 2 0 []) := by
  apply Or.inr
  exact ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved1 : residualChecked 2 0 [243] (oneOuterResidualData 2 0 [243]) := by
  apply Or.inr
  exact ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved2 : residualChecked 2 0 [252] (oneOuterResidualData 2 0 [252]) := by
  apply Or.inr
  exact ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved3 : residualChecked 2 0 [243, 252] (oneOuterResidualData 2 0 [243, 252]) := by
  apply Or.inr
  exact ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem checkedOneExact2_0 : checkedOneExact 2 0 := by
  have eq : (exceptionalInnerSixes 2).sublists = [[], [243], [252], [243, 252]] := by decide +kernel
  intro s hs
  rw [eq] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact solved0
  · exact solved1
  · exact solved2
  · exact solved3

end UnionClosedBoundary.NineMask
