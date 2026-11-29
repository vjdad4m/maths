import SmallOrderRowSum

namespace UnionClosedBoundary.SmallOrder
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def p6_3_0_1_0_0Core : List Nat := [1,2,4,8,24,40]
def p6_3_0_1_0_0 : Constraints := giveProblem 6 p6_3_0_1_0_0Core
def p6_3_0_1_0_0Initial : Marks := giveMarks 6 p6_3_0_1_0_0Core
def p6_3_0_1_0_0Certificate : CombinedRefutation := (.split 6 (.split 10 (.split 12 (.split 14 (.split 17 (.sumRow 0 [4]) (.split 19 (.sumRow 0 [4]) (.split 21 (.sumRow 0 [4]) (.split 26 (.split 28 (.split 33 (.sumRow 0 [4]) (.sumRow 1 [4])) (.sumRow 0 [4])) (.sumRow 0 [4]))))) (.sumRow 0 [4])) (.sumRow 0 [4])) (.sumRow 0 [4])) (.sumRow 0 [4]))

theorem p6_3_0_1_0_0Unsat (x : Nat → Bool) (hh : Holds x p6_3_0_1_0_0) (he : Extends x p6_3_0_1_0_0Initial) :
  False := check_combined_sound p6_3_0_1_0_0 p6_3_0_1_0_0Certificate p6_3_0_1_0_0Initial (by rfl) x hh he

#print axioms p6_3_0_1_0_0Unsat

def p6_4_1_0_0_0Core : List Nat := [1,2,4,8,16,48]
def p6_4_1_0_0_0 : Constraints := giveProblem 6 p6_4_1_0_0_0Core
def p6_4_1_0_0_0Initial : Marks := giveMarks 6 p6_4_1_0_0_0Core
def p6_4_1_0_0_0Certificate : CombinedRefutation := (.split 6 (.split 10 (.split 12 (.split 18 (.split 20 (.split 24 (.split 33 (.sumRow 0 [5]) (.split 5 (.split 9 (.split 13 (.split 17 (.split 21 (.split 25 (.split 28 (.split 34 (.sumRow 1 [5]) (.split 35 (.sumRow 1 [5]) (.split 38 (.sumRow 1 [5]) (.split 42 (.sumRow 1 [5]) (.split 3 (.sumRow 0 [1,5]) (.sumRow 2 [5])))))) (.sumRow 1 [5])) (.sumRow 1 [5])) (.sumRow 1 [5])) (.sumRow 1 [5])) (.sumRow 1 [5])) (.sumRow 1 [5])) (.sumRow 1 [5]))) (.sumRow 0 [5])) (.sumRow 0 [5])) (.sumRow 0 [5])) (.sumRow 0 [5])) (.sumRow 0 [5])) (.sumRow 0 [5]))

theorem p6_4_1_0_0_0Unsat (x : Nat → Bool) (hh : Holds x p6_4_1_0_0_0) (he : Extends x p6_4_1_0_0_0Initial) :
  False := check_combined_sound p6_4_1_0_0_0 p6_4_1_0_0_0Certificate p6_4_1_0_0_0Initial (by rfl) x hh he

#print axioms p6_4_1_0_0_0Unsat

end UnionClosedBoundary.SmallOrder
