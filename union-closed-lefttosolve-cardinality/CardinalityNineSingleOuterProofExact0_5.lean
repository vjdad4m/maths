import CardinalityNineSingleOuterData

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved0 : residualChecked 0 5 [] (oneOuterResidualData 0 5 []) := by
  apply Or.inr
  exact ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved1 : residualChecked 0 5 [252] (oneOuterResidualData 0 5 [252]) := by
  apply Or.inr
  exact ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem checkedOneExact0_5 : checkedOneExact 0 5 := by
  have eq : (exceptionalInnerSixes 0).sublists = [[], [252]] := by decide +kernel
  intro s hs
  rw [eq] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · exact solved0
  · exact solved1

end UnionClosedBoundary.NineMask
