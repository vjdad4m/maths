import CardinalityNineSingleDoubleSevenTables

namespace UnionClosedBoundary.NineMask

def twoSixCondition (a : ℕ) : Prop :=
  ∀ b ∈ secondSixes a, certificate (certTwo a b) false true 508 (rawGroups (certTwo a b) false true 508)

instance (a : ℕ) : Decidable (twoSixCondition a) := by unfold twoSixCondition; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem block0 : ∀ a ∈ [63, 95, 111, 119, 123], twoSixCondition a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem block1 : ∀ a ∈ [159, 175, 183, 187, 207], twoSixCondition a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem block2 : ∀ a ∈ [215, 219, 231, 235, 243], twoSixCondition a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem block3 : ∀ a ∈ [287, 303, 311, 315, 335], twoSixCondition a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem block4 : ∀ a ∈ [343, 347, 359, 363, 371], twoSixCondition a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem block5 : ∀ a ∈ [399, 407, 411, 423, 427], twoSixCondition a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
private theorem block6 : ∀ a ∈ [435, 455, 459, 467, 483], twoSixCondition a := by decide +kernel

theorem e1TwoCertificate (a : ℕ) (ha : a ∈ twinSixes) : twoSixCondition a := by
  have all : twinSixes = [63, 95, 111, 119, 123, 159, 175, 183, 187, 207, 215, 219, 231, 235, 243, 287, 303, 311, 315, 335, 343, 347, 359, 363, 371, 399, 407, 411, 423, 427, 435, 455, 459, 467, 483] := by decide +kernel
  rw [all] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block0 63 (by decide)
  · exact block0 95 (by decide)
  · exact block0 111 (by decide)
  · exact block0 119 (by decide)
  · exact block0 123 (by decide)
  · exact block1 159 (by decide)
  · exact block1 175 (by decide)
  · exact block1 183 (by decide)
  · exact block1 187 (by decide)
  · exact block1 207 (by decide)
  · exact block2 215 (by decide)
  · exact block2 219 (by decide)
  · exact block2 231 (by decide)
  · exact block2 235 (by decide)
  · exact block2 243 (by decide)
  · exact block3 287 (by decide)
  · exact block3 303 (by decide)
  · exact block3 311 (by decide)
  · exact block3 315 (by decide)
  · exact block3 335 (by decide)
  · exact block4 343 (by decide)
  · exact block4 347 (by decide)
  · exact block4 359 (by decide)
  · exact block4 363 (by decide)
  · exact block4 371 (by decide)
  · exact block5 399 (by decide)
  · exact block5 407 (by decide)
  · exact block5 411 (by decide)
  · exact block5 423 (by decide)
  · exact block5 427 (by decide)
  · exact block6 435 (by decide)
  · exact block6 455 (by decide)
  · exact block6 459 (by decide)
  · exact block6 467 (by decide)
  · exact block6 483 (by decide)

#print axioms e1TwoCertificate

end UnionClosedBoundary.NineMask
