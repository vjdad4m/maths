import CardinalityNineSingleOuterData

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved0 : residualChecked 3 0 [] (oneOuterResidualData 3 0 []) := by
  apply Or.inr
  exact ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved1 : residualChecked 3 0 [231] (oneOuterResidualData 3 0 [231]) := by
  apply Or.inr
  exact ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved2 : residualChecked 3 0 [235] (oneOuterResidualData 3 0 [235]) := by
  apply Or.inr
  exact ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved3 : residualChecked 3 0 [231, 235] (oneOuterResidualData 3 0 [231, 235]) := by
  apply Or.inr
  exact ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved4 : residualChecked 3 0 [243] (oneOuterResidualData 3 0 [243]) := by
  apply Or.inr
  exact ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved5 : residualChecked 3 0 [231, 243] (oneOuterResidualData 3 0 [231, 243]) := by
  apply Or.inr
  exact ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved6 : residualChecked 3 0 [235, 243] (oneOuterResidualData 3 0 [235, 243]) := by
  apply Or.inr
  exact ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem solved7 : residualChecked 3 0 [231, 235, 243] (oneOuterResidualData 3 0 [231, 235, 243]) := by
  apply Or.inr
  exact ⟨by decide +kernel, fun _ _ => Or.inl rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem checkedOneExact3_0 : checkedOneExact 3 0 := by
  have eq : (exceptionalInnerSixes 3).sublists = [[], [231], [235], [231, 235], [243], [231, 243], [235, 243], [231, 235, 243]] := by decide +kernel
  intro s hs
  rw [eq] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact solved0
  · exact solved1
  · exact solved2
  · exact solved3
  · exact solved4
  · exact solved5
  · exact solved6
  · exact solved7

end UnionClosedBoundary.NineMask
