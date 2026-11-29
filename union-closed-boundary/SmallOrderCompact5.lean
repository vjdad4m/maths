import SmallOrderSpec

namespace UnionClosedBoundary.SmallOrder
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def p5_2_0_1_0_0Core : List Nat := [1, 2, 4, 12, 20]

def p5_2_0_1_0_0 : Constraints := giveProblem 5 p5_2_0_1_0_0Core
def p5_2_0_1_0_0Initial : Marks := giveMarks 5 p5_2_0_1_0_0Core
def p5_2_0_1_0_0Certificate : Refutation := (.split 3 (.split 5 (.split 6 (.split 7 (.split 9 (.split 10 (.split 11 (.row 0) (.split 13 (.row 0) (.split 14 (.split 15 (.row 0) (.split 16 (.split 17 (.row 0) (.split 18 (.split 19 (.row 0) (.row 1)) (.row 0))) (.row 0))) (.row 0)))) (.row 0)) (.split 13 (.split 15 (.row 0) (.horn 7)) (.horn 6))) (.split 9 (.split 10 (.split 13 (.split 14 (.split 17 (.split 18 (.row 0) (.horn 5)) (.horn 4)) (.horn 3)) (.horn 2)) (.horn 1)) (.horn 0))) (.split 7 (.split 9 (.row 0) (.split 10 (.split 11 (.row 0) (.split 13 (.row 0) (.split 14 (.split 15 (.row 0) (.split 16 (.split 17 (.row 0) (.split 18 (.split 19 (.row 0) (.row 1)) (.row 0))) (.row 0))) (.row 0)))) (.row 0))) (.split 9 (.split 13 (.split 17 (.row 0) (.horn 4)) (.horn 2)) (.horn 0)))) (.split 6 (.split 7 (.split 9 (.split 10 (.row 1) (.split 11 (.row 1) (.split 13 (.split 14 (.row 1) (.split 15 (.row 1) (.split 16 (.split 17 (.split 18 (.row 1) (.split 19 (.row 1) (.row 3))) (.row 1)) (.row 1)))) (.row 1)))) (.row 1)) (.split 10 (.split 14 (.split 18 (.row 1) (.horn 5)) (.horn 3)) (.horn 1))) (.split 7 (.split 9 (.row 3) (.split 10 (.row 3) (.split 11 (.row 3) (.split 13 (.split 14 (.split 15 (.split 16 (.row 3) (.split 17 (.row 3) (.split 18 (.row 3) (.split 19 (.row 3) (.row 4))))) (.row 3)) (.row 3)) (.row 3))))) (.row 3)))) (.split 5 (.split 6 (.split 7 (.split 9 (.split 10 (.row 3) (.split 11 (.row 3) (.split 13 (.split 14 (.split 15 (.split 16 (.row 3) (.split 17 (.row 3) (.split 18 (.row 3) (.split 19 (.row 3) (.row 4))))) (.row 3)) (.row 3)) (.row 3)))) (.split 13 (.split 15 (.split 10 (.split 11 (.row 0) (.split 14 (.split 16 (.split 17 (.row 0) (.split 18 (.split 19 (.row 0) (.row 1)) (.row 0))) (.row 0)) (.row 0))) (.row 0)) (.horn 7)) (.horn 6))) (.split 9 (.split 10 (.split 13 (.split 14 (.split 17 (.split 18 (.split 11 (.row 0) (.split 15 (.row 0) (.split 16 (.split 19 (.row 0) (.row 3)) (.row 0)))) (.horn 5)) (.horn 4)) (.horn 3)) (.horn 2)) (.horn 1)) (.horn 0))) (.split 7 (.split 9 (.row 3) (.split 10 (.row 3) (.split 11 (.row 3) (.split 13 (.split 14 (.split 15 (.split 16 (.row 3) (.split 17 (.row 3) (.split 18 (.row 3) (.split 19 (.row 3) (.row 4))))) (.row 3)) (.row 3)) (.row 3))))) (.row 3))) (.split 6 (.split 7 (.split 9 (.row 3) (.split 10 (.row 3) (.split 11 (.row 3) (.split 13 (.split 14 (.split 15 (.split 16 (.row 3) (.split 17 (.row 3) (.split 18 (.row 3) (.split 19 (.row 3) (.row 4))))) (.row 3)) (.row 3)) (.row 3))))) (.row 3)) (.row 3))))

theorem p5_2_0_1_0_0Unsat (x : Nat → Bool) (hh : Holds x p5_2_0_1_0_0) (he : Extends x p5_2_0_1_0_0Initial) :
    False := check_sound p5_2_0_1_0_0 p5_2_0_1_0_0Certificate p5_2_0_1_0_0Initial (by rfl) x hh he

def p5_0_0_1_1_0Core : List Nat := [1, 3, 5, 24, 24]

def p5_0_0_1_1_0 : Constraints := giveProblem 5 p5_0_0_1_1_0Core
def p5_0_0_1_1_0Initial : Marks := giveMarks 5 p5_0_0_1_1_0Core
def p5_0_0_1_1_0Certificate : Refutation := (.row 1)

theorem p5_0_0_1_1_0Unsat (x : Nat → Bool) (hh : Holds x p5_0_0_1_1_0) (he : Extends x p5_0_0_1_1_0Initial) :
    False := check_sound p5_0_0_1_1_0 p5_0_0_1_1_0Certificate p5_0_0_1_1_0Initial (by rfl) x hh he

def p5_3_1_0_0_0Core : List Nat := [1, 2, 4, 8, 24]

def p5_3_1_0_0_0 : Constraints := giveProblem 5 p5_3_1_0_0_0Core
def p5_3_1_0_0_0Initial : Marks := giveMarks 5 p5_3_1_0_0_0Core
def p5_3_1_0_0_0Certificate : Refutation := (.split 3 (.split 5 (.split 6 (.split 7 (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.row 0) (.split 17 (.row 0) (.split 18 (.split 19 (.row 0) (.split 20 (.split 21 (.row 0) (.split 22 (.split 23 (.row 0) (.row 1)) (.row 0))) (.row 0))) (.row 0)))) (.row 0)) (.split 14 (.split 17 (.split 19 (.split 20 (.split 22 (.row 0) (.horn 16)) (.horn 15)) (.horn 14)) (.horn 13)) (.horn 12))) (.split 13 (.row 0) (.split 14 (.split 15 (.row 0) (.split 17 (.row 0) (.split 18 (.split 19 (.row 0) (.split 20 (.split 21 (.row 0) (.split 22 (.split 23 (.row 0) (.row 1)) (.row 0))) (.row 0))) (.row 0)))) (.row 0)))) (.split 13 (.split 14 (.split 17 (.split 18 (.split 21 (.split 22 (.row 0) (.horn 11)) (.horn 10)) (.horn 9)) (.horn 8)) (.horn 7)) (.horn 6))) (.split 11 (.split 12 (.split 13 (.row 0) (.split 14 (.split 15 (.row 0) (.split 17 (.row 0) (.split 18 (.split 19 (.row 0) (.split 20 (.split 21 (.row 0) (.split 22 (.split 23 (.row 0) (.row 1)) (.row 0))) (.row 0))) (.row 0)))) (.row 0))) (.row 0)) (.split 13 (.split 17 (.split 21 (.row 0) (.horn 10)) (.horn 8)) (.horn 6)))) (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.row 1) (.split 15 (.row 1) (.split 17 (.split 18 (.row 1) (.split 19 (.row 1) (.split 20 (.split 21 (.split 22 (.row 1) (.split 23 (.row 1) (.row 2))) (.row 1)) (.row 1)))) (.row 1)))) (.row 1)) (.row 1)) (.split 14 (.split 18 (.split 22 (.row 1) (.horn 11)) (.horn 9)) (.horn 7))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 17 (.row 4) (.split 18 (.row 4) (.split 19 (.row 4) (.split 20 (.row 4) (.split 21 (.row 4) (.split 22 (.row 4) (.split 23 (.row 4) (.row 0)))))))) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4)))) (.split 11 (.split 13 (.split 14 (.split 19 (.split 21 (.split 22 (.split 9 (.row 0) (.split 10 (.split 12 (.split 15 (.row 0) (.split 17 (.row 0) (.split 18 (.split 20 (.split 23 (.row 0) (.row 1)) (.row 0)) (.row 0)))) (.row 0)) (.row 0))) (.horn 5)) (.horn 4)) (.horn 3)) (.horn 2)) (.horn 1)) (.horn 0))) (.split 7 (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.row 0) (.split 14 (.split 15 (.row 0) (.split 17 (.row 0) (.split 18 (.split 19 (.row 0) (.split 20 (.split 21 (.row 0) (.split 22 (.split 23 (.row 0) (.row 1)) (.row 0))) (.row 0))) (.row 0)))) (.row 0))) (.row 0)) (.split 13 (.split 14 (.split 17 (.split 18 (.split 21 (.split 22 (.row 0) (.horn 11)) (.horn 10)) (.horn 9)) (.horn 8)) (.horn 7)) (.horn 6))) (.split 11 (.row 0) (.split 12 (.split 13 (.row 0) (.split 14 (.split 15 (.row 0) (.split 17 (.row 0) (.split 18 (.split 19 (.row 0) (.split 20 (.split 21 (.row 0) (.split 22 (.split 23 (.row 0) (.row 1)) (.row 0))) (.row 0))) (.row 0)))) (.row 0))) (.row 0)))) (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 17 (.row 4) (.split 18 (.row 4) (.split 19 (.row 4) (.split 20 (.row 4) (.split 21 (.row 4) (.split 22 (.row 4) (.split 23 (.row 4) (.row 0)))))))) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4))) (.split 11 (.split 13 (.split 19 (.split 21 (.row 0) (.horn 4)) (.horn 3)) (.horn 1)) (.horn 0)))) (.split 6 (.split 7 (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.row 1) (.split 15 (.row 1) (.split 17 (.split 18 (.row 1) (.split 19 (.row 1) (.split 20 (.split 21 (.split 22 (.row 1) (.split 23 (.row 1) (.row 2))) (.row 1)) (.row 1)))) (.row 1)))) (.row 1)) (.row 1)) (.split 13 (.split 14 (.split 17 (.split 18 (.split 21 (.split 22 (.split 12 (.split 15 (.row 0) (.split 19 (.row 0) (.split 20 (.split 23 (.row 0) (.row 1)) (.row 0)))) (.row 0)) (.horn 11)) (.horn 10)) (.horn 9)) (.horn 8)) (.horn 7)) (.horn 6))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 17 (.row 4) (.split 18 (.row 4) (.split 19 (.row 4) (.split 20 (.row 4) (.split 21 (.row 4) (.split 22 (.row 4) (.split 23 (.row 4) (.row 0)))))))) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4))) (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 17 (.row 4) (.split 18 (.row 4) (.split 19 (.row 4) (.split 20 (.row 4) (.split 21 (.row 4) (.split 22 (.row 4) (.split 23 (.row 4) (.row 0)))))))) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4))) (.split 11 (.split 14 (.split 19 (.split 22 (.row 1) (.horn 5)) (.horn 3)) (.horn 2)) (.horn 0))) (.split 7 (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 17 (.row 4) (.split 18 (.row 4) (.split 19 (.row 4) (.split 20 (.row 4) (.split 21 (.row 4) (.split 22 (.row 4) (.split 23 (.row 4) (.row 0)))))))) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4)))) (.split 5 (.split 6 (.split 7 (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.row 2) (.split 15 (.row 2) (.split 17 (.split 18 (.split 19 (.split 20 (.row 2) (.split 21 (.row 2) (.split 22 (.row 2) (.split 23 (.row 2) (.row 4))))) (.row 2)) (.row 2)) (.row 2)))) (.split 14 (.split 17 (.split 19 (.split 20 (.split 22 (.split 15 (.row 0) (.split 18 (.split 21 (.row 0) (.split 23 (.row 0) (.row 1))) (.row 0))) (.horn 16)) (.horn 15)) (.horn 14)) (.horn 13)) (.horn 12))) (.split 13 (.split 14 (.split 15 (.split 17 (.row 4) (.split 18 (.row 4) (.split 19 (.row 4) (.split 20 (.row 4) (.split 21 (.row 4) (.split 22 (.row 4) (.split 23 (.row 4) (.row 0)))))))) (.row 4)) (.row 4)) (.row 4))) (.split 13 (.split 14 (.split 17 (.split 18 (.split 21 (.split 22 (.split 12 (.split 15 (.row 0) (.split 19 (.row 0) (.split 20 (.split 23 (.row 0) (.row 2)) (.row 0)))) (.row 0)) (.horn 11)) (.horn 10)) (.horn 9)) (.horn 8)) (.horn 7)) (.horn 6))) (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 17 (.row 4) (.split 18 (.row 4) (.split 19 (.row 4) (.split 20 (.row 4) (.split 21 (.row 4) (.split 22 (.row 4) (.split 23 (.row 4) (.row 0)))))))) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4))) (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 17 (.row 4) (.split 18 (.row 4) (.split 19 (.row 4) (.split 20 (.row 4) (.split 21 (.row 4) (.split 22 (.row 4) (.split 23 (.row 4) (.row 0)))))))) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4))) (.split 13 (.split 14 (.split 21 (.split 22 (.row 2) (.horn 5)) (.horn 4)) (.horn 2)) (.horn 1))) (.split 7 (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 17 (.row 4) (.split 18 (.row 4) (.split 19 (.row 4) (.split 20 (.row 4) (.split 21 (.row 4) (.split 22 (.row 4) (.split 23 (.row 4) (.row 0)))))))) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4))) (.split 6 (.split 7 (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 15 (.split 17 (.row 4) (.split 18 (.row 4) (.split 19 (.row 4) (.split 20 (.row 4) (.split 21 (.row 4) (.split 22 (.row 4) (.split 23 (.row 4) (.row 0)))))))) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4)) (.row 4))))

theorem p5_3_1_0_0_0Unsat (x : Nat → Bool) (hh : Holds x p5_3_1_0_0_0) (he : Extends x p5_3_1_0_0_0Initial) :
    False := check_sound p5_3_1_0_0_0 p5_3_1_0_0_0Certificate p5_3_1_0_0_0Initial (by rfl) x hh he

def p5_0_1_0_0_1Core : List Nat := [1, 3, 28, 28, 28]

def p5_0_1_0_0_1 : Constraints := giveProblem 5 p5_0_1_0_0_1Core
def p5_0_1_0_0_1Initial : Marks := giveMarks 5 p5_0_1_0_0_1Core
def p5_0_1_0_0_1Certificate : Refutation := (.row 1)

theorem p5_0_1_0_0_1Unsat (x : Nat → Bool) (hh : Holds x p5_0_1_0_0_1) (he : Extends x p5_0_1_0_0_1Initial) :
    False := check_sound p5_0_1_0_0_1 p5_0_1_0_0_1Certificate p5_0_1_0_0_1Initial (by rfl) x hh he

def p5_1_1_0_1_0Core : List Nat := [1, 2, 6, 24, 24]

def p5_1_1_0_1_0 : Constraints := giveProblem 5 p5_1_1_0_1_0Core
def p5_1_1_0_1_0Initial : Marks := giveMarks 5 p5_1_1_0_1_0Core
def p5_1_1_0_1_0Certificate : Refutation := (.row 2)

theorem p5_1_1_0_1_0Unsat (x : Nat → Bool) (hh : Holds x p5_1_1_0_1_0) (he : Extends x p5_1_1_0_1_0Initial) :
    False := check_sound p5_1_1_0_1_0 p5_1_1_0_1_0Certificate p5_1_1_0_1_0Initial (by rfl) x hh he

def p5_0_1_1_0_0Core : List Nat := [1, 3, 4, 12, 20]

def p5_0_1_1_0_0 : Constraints := giveProblem 5 p5_0_1_1_0_0Core
def p5_0_1_1_0_0Initial : Marks := giveMarks 5 p5_0_1_1_0_0Core
def p5_0_1_1_0_0Certificate : Refutation := (.row 1)

theorem p5_0_1_1_0_0Unsat (x : Nat → Bool) (hh : Holds x p5_0_1_1_0_0) (he : Extends x p5_0_1_1_0_0Initial) :
    False := check_sound p5_0_1_1_0_0 p5_0_1_1_0_0Certificate p5_0_1_1_0_0Initial (by rfl) x hh he

def p5_1_2_0_0_0Core : List Nat := [1, 2, 6, 8, 24]

def p5_1_2_0_0_0 : Constraints := giveProblem 5 p5_1_2_0_0_0Core
def p5_1_2_0_0_0Initial : Marks := giveMarks 5 p5_1_2_0_0_0Core
def p5_1_2_0_0_0Certificate : Refutation := (.split 3 (.split 5 (.row 2) (.split 7 (.split 8 (.split 9 (.split 10 (.row 2) (.split 11 (.row 2) (.split 13 (.split 14 (.split 15 (.split 16 (.row 2) (.split 17 (.row 2) (.row 4))) (.row 2)) (.row 2)) (.row 2)))) (.row 2)) (.row 2)) (.row 2))) (.row 2))

theorem p5_1_2_0_0_0Unsat (x : Nat → Bool) (hh : Holds x p5_1_2_0_0_0) (he : Extends x p5_1_2_0_0_0Initial) :
    False := check_sound p5_1_2_0_0_0 p5_1_2_0_0_0Certificate p5_1_2_0_0_0Initial (by rfl) x hh he

end UnionClosedBoundary.SmallOrder
