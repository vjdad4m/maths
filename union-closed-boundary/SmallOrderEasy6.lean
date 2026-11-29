import SmallOrderSpec

namespace UnionClosedBoundary.SmallOrder
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def p6_0_0_1_0_1Core : List Nat := [1, 3, 5, 56, 56, 56]

def p6_0_0_1_0_1 : Constraints := giveProblem 6 p6_0_0_1_0_1Core
def p6_0_0_1_0_1Initial : Marks := giveMarks 6 p6_0_0_1_0_1Core
def p6_0_0_1_0_1Certificate : Refutation := (.row 1)

theorem p6_0_0_1_0_1Unsat (x : Nat → Bool) (hh : Holds x p6_0_0_1_0_1) (he : Extends x p6_0_0_1_0_1Initial) :
    False := check_sound p6_0_0_1_0_1 p6_0_0_1_0_1Certificate p6_0_0_1_0_1Initial (by rfl) x hh he

#print axioms p6_0_0_1_0_1Unsat

def p6_1_0_1_1_0Core : List Nat := [1, 2, 6, 10, 48, 48]

def p6_1_0_1_1_0 : Constraints := giveProblem 6 p6_1_0_1_1_0Core
def p6_1_0_1_1_0Initial : Marks := giveMarks 6 p6_1_0_1_1_0Core
def p6_1_0_1_1_0Certificate : Refutation := (.row 2)

theorem p6_1_0_1_1_0Unsat (x : Nat → Bool) (hh : Holds x p6_1_0_1_1_0) (he : Extends x p6_1_0_1_1_0Initial) :
    False := check_sound p6_1_0_1_1_0 p6_1_0_1_1_0Certificate p6_1_0_1_1_0Initial (by rfl) x hh he

#print axioms p6_1_0_1_1_0Unsat

def p6_0_0_2_0_0Core : List Nat := [1, 3, 5, 8, 24, 40]

def p6_0_0_2_0_0 : Constraints := giveProblem 6 p6_0_0_2_0_0Core
def p6_0_0_2_0_0Initial : Marks := giveMarks 6 p6_0_0_2_0_0Core
def p6_0_0_2_0_0Certificate : Refutation := (.row 1)

theorem p6_0_0_2_0_0Unsat (x : Nat → Bool) (hh : Holds x p6_0_0_2_0_0) (he : Extends x p6_0_0_2_0_0Initial) :
    False := check_sound p6_0_0_2_0_0 p6_0_0_2_0_0Certificate p6_0_0_2_0_0Initial (by rfl) x hh he

#print axioms p6_0_0_2_0_0Unsat

def p6_1_1_0_0_1Core : List Nat := [1, 2, 6, 56, 56, 56]

def p6_1_1_0_0_1 : Constraints := giveProblem 6 p6_1_1_0_0_1Core
def p6_1_1_0_0_1Initial : Marks := giveMarks 6 p6_1_1_0_0_1Core
def p6_1_1_0_0_1Certificate : Refutation := (.split 3 (.row 0) (.split 5 (.row 0) (.split 7 (.row 0) (.split 8 (.split 9 (.row 0) (.row 2)) (.row 0)))))

theorem p6_1_1_0_0_1Unsat (x : Nat → Bool) (hh : Holds x p6_1_1_0_0_1) (he : Extends x p6_1_1_0_0_1Initial) :
    False := check_sound p6_1_1_0_0_1 p6_1_1_0_0_1Certificate p6_1_1_0_0_1Initial (by rfl) x hh he

#print axioms p6_1_1_0_0_1Unsat

def p6_2_1_0_1_0Core : List Nat := [1, 2, 4, 12, 48, 48]

def p6_2_1_0_1_0 : Constraints := giveProblem 6 p6_2_1_0_1_0Core
def p6_2_1_0_1_0Initial : Marks := giveMarks 6 p6_2_1_0_1_0Core
def p6_2_1_0_1_0Certificate : Refutation := (.row 3)

theorem p6_2_1_0_1_0Unsat (x : Nat → Bool) (hh : Holds x p6_2_1_0_1_0) (he : Extends x p6_2_1_0_1_0Initial) :
    False := check_sound p6_2_1_0_1_0 p6_2_1_0_1_0Certificate p6_2_1_0_1_0Initial (by rfl) x hh he

#print axioms p6_2_1_0_1_0Unsat

def p6_0_1_0_2_0Core : List Nat := [1, 3, 12, 12, 48, 48]

def p6_0_1_0_2_0 : Constraints := giveProblem 6 p6_0_1_0_2_0Core
def p6_0_1_0_2_0Initial : Marks := giveMarks 6 p6_0_1_0_2_0Core
def p6_0_1_0_2_0Certificate : Refutation := (.row 1)

theorem p6_0_1_0_2_0Unsat (x : Nat → Bool) (hh : Holds x p6_0_1_0_2_0) (he : Extends x p6_0_1_0_2_0Initial) :
    False := check_sound p6_0_1_0_2_0 p6_0_1_0_2_0Certificate p6_0_1_0_2_0Initial (by rfl) x hh he

#print axioms p6_0_1_0_2_0Unsat

def p6_1_1_1_0_0Core : List Nat := [1, 2, 6, 8, 24, 40]

def p6_1_1_1_0_0 : Constraints := giveProblem 6 p6_1_1_1_0_0Core
def p6_1_1_1_0_0Initial : Marks := giveMarks 6 p6_1_1_1_0_0Core
def p6_1_1_1_0_0Certificate : Refutation := (.row 2)

theorem p6_1_1_1_0_0Unsat (x : Nat → Bool) (hh : Holds x p6_1_1_1_0_0) (he : Extends x p6_1_1_1_0_0Initial) :
    False := check_sound p6_1_1_1_0_0 p6_1_1_1_0_0Certificate p6_1_1_1_0_0Initial (by rfl) x hh he

#print axioms p6_1_1_1_0_0Unsat

def p6_2_2_0_0_0Core : List Nat := [1, 2, 4, 12, 16, 48]

def p6_2_2_0_0_0 : Constraints := giveProblem 6 p6_2_2_0_0_0Core
def p6_2_2_0_0_0Initial : Marks := giveMarks 6 p6_2_2_0_0_0Core
def p6_2_2_0_0_0Certificate : Refutation := (.row 3)

theorem p6_2_2_0_0_0Unsat (x : Nat → Bool) (hh : Holds x p6_2_2_0_0_0) (he : Extends x p6_2_2_0_0_0Initial) :
    False := check_sound p6_2_2_0_0_0 p6_2_2_0_0_0Certificate p6_2_2_0_0_0Initial (by rfl) x hh he

#print axioms p6_2_2_0_0_0Unsat

def p6_0_2_0_1_0Core : List Nat := [1, 3, 4, 12, 48, 48]

def p6_0_2_0_1_0 : Constraints := giveProblem 6 p6_0_2_0_1_0Core
def p6_0_2_0_1_0Initial : Marks := giveMarks 6 p6_0_2_0_1_0Core
def p6_0_2_0_1_0Certificate : Refutation := (.row 1)

theorem p6_0_2_0_1_0Unsat (x : Nat → Bool) (hh : Holds x p6_0_2_0_1_0) (he : Extends x p6_0_2_0_1_0Initial) :
    False := check_sound p6_0_2_0_1_0 p6_0_2_0_1_0Certificate p6_0_2_0_1_0Initial (by rfl) x hh he

#print axioms p6_0_2_0_1_0Unsat

def p6_0_3_0_0_0Core : List Nat := [1, 3, 4, 12, 16, 48]

def p6_0_3_0_0_0 : Constraints := giveProblem 6 p6_0_3_0_0_0Core
def p6_0_3_0_0_0Initial : Marks := giveMarks 6 p6_0_3_0_0_0Core
def p6_0_3_0_0_0Certificate : Refutation := (.row 1)

theorem p6_0_3_0_0_0Unsat (x : Nat → Bool) (hh : Holds x p6_0_3_0_0_0) (he : Extends x p6_0_3_0_0_0Initial) :
    False := check_sound p6_0_3_0_0_0 p6_0_3_0_0_0Certificate p6_0_3_0_0_0Initial (by rfl) x hh he

#print axioms p6_0_3_0_0_0Unsat

end UnionClosedBoundary.SmallOrder
