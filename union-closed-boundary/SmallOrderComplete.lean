import SmallOrderProfiles
import SmallOrderCompact5
import SmallOrderEasy6
import SmallOrderHard6
import SmallOrderCompact7

namespace UnionClosedBoundary.SmallOrder

/-- Every residual profile of size five, six or seven gives an infeasible
finite Boolean model. This does not assume that abstract families have
already been transported to these models. -/
theorem residual_profile_unsat (n : Nat) (lo : 5 ≤ n) (hi : n ≤ 7)
    (P : Profile) (hs : P.size = n) (ha : 1 ≤ P.oneDep + P.twoDep)
    (x : Nat → Bool) (hp : Holds x (giveProblem n P.coreMasks))
    (he : Extends x (giveMarks n P.coreMasks)) : False := by
  have hp' := mem_profiles n hi P hs ha
  interval_cases n
  · have eq : profiles 5 = [⟨2,0,1,0,0⟩, ⟨0,0,1,1,0⟩, ⟨3,1,0,0,0⟩, ⟨0,1,0,0,1⟩, ⟨1,1,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨1,2,0,0,0⟩] := by rfl
    simp only [eq,List.mem_cons,List.not_mem_nil,or_false] at hp'
    rcases hp' with h | h | h | h | h | h | h
    · subst P
      exact p5_2_0_1_0_0Unsat x hp he
    · subst P
      exact p5_0_0_1_1_0Unsat x hp he
    · subst P
      exact p5_3_1_0_0_0Unsat x hp he
    · subst P
      exact p5_0_1_0_0_1Unsat x hp he
    · subst P
      exact p5_1_1_0_1_0Unsat x hp he
    · subst P
      exact p5_0_1_1_0_0Unsat x hp he
    · subst P
      exact p5_1_2_0_0_0Unsat x hp he
  · have eq : profiles 6 = [⟨3,0,1,0,0⟩, ⟨0,0,1,0,1⟩, ⟨1,0,1,1,0⟩, ⟨0,0,2,0,0⟩, ⟨4,1,0,0,0⟩, ⟨1,1,0,0,1⟩, ⟨2,1,0,1,0⟩, ⟨0,1,0,2,0⟩, ⟨1,1,1,0,0⟩, ⟨2,2,0,0,0⟩, ⟨0,2,0,1,0⟩, ⟨0,3,0,0,0⟩] := by rfl
    simp only [eq,List.mem_cons,List.not_mem_nil,or_false] at hp'
    rcases hp' with h | h | h | h | h | h | h | h | h | h | h | h
    · subst P
      exact p6_3_0_1_0_0Unsat x hp he
    · subst P
      exact p6_0_0_1_0_1Unsat x hp he
    · subst P
      exact p6_1_0_1_1_0Unsat x hp he
    · subst P
      exact p6_0_0_2_0_0Unsat x hp he
    · subst P
      exact p6_4_1_0_0_0Unsat x hp he
    · subst P
      exact p6_1_1_0_0_1Unsat x hp he
    · subst P
      exact p6_2_1_0_1_0Unsat x hp he
    · subst P
      exact p6_0_1_0_2_0Unsat x hp he
    · subst P
      exact p6_1_1_1_0_0Unsat x hp he
    · subst P
      exact p6_2_2_0_0_0Unsat x hp he
    · subst P
      exact p6_0_2_0_1_0Unsat x hp he
    · subst P
      exact p6_0_3_0_0_0Unsat x hp he
  · have eq : profiles 7 = [⟨4,0,1,0,0⟩, ⟨1,0,1,0,1⟩, ⟨2,0,1,1,0⟩, ⟨0,0,1,2,0⟩, ⟨1,0,2,0,0⟩, ⟨5,1,0,0,0⟩, ⟨2,1,0,0,1⟩, ⟨3,1,0,1,0⟩, ⟨0,1,0,1,1⟩, ⟨1,1,0,2,0⟩, ⟨2,1,1,0,0⟩, ⟨0,1,1,1,0⟩, ⟨3,2,0,0,0⟩, ⟨0,2,0,0,1⟩, ⟨1,2,0,1,0⟩, ⟨0,2,1,0,0⟩, ⟨1,3,0,0,0⟩] := by rfl
    simp only [eq,List.mem_cons,List.not_mem_nil,or_false] at hp'
    rcases hp' with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst P
      exact p7_4_0_1_0_0Unsat x hp he
    · subst P
      exact p7_1_0_1_0_1Unsat x hp he
    · subst P
      exact p7_2_0_1_1_0Unsat x hp he
    · subst P
      exact p7_0_0_1_2_0Unsat x hp he
    · subst P
      exact p7_1_0_2_0_0Unsat x hp he
    · subst P
      exact p7_5_1_0_0_0Unsat x hp he
    · subst P
      exact p7_2_1_0_0_1Unsat x hp he
    · subst P
      exact p7_3_1_0_1_0Unsat x hp he
    · subst P
      exact p7_0_1_0_1_1Unsat x hp he
    · subst P
      exact p7_1_1_0_2_0Unsat x hp he
    · subst P
      exact p7_2_1_1_0_0Unsat x hp he
    · subst P
      exact p7_0_1_1_1_0Unsat x hp he
    · subst P
      exact p7_3_2_0_0_0Unsat x hp he
    · subst P
      exact p7_0_2_0_0_1Unsat x hp he
    · subst P
      exact p7_1_2_0_1_0Unsat x hp he
    · subst P
      exact p7_0_2_1_0_0Unsat x hp he
    · subst P
      exact p7_1_3_0_0_0Unsat x hp he

#print axioms residual_profile_unsat
end UnionClosedBoundary.SmallOrder
