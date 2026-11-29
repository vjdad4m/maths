import SmallOrderSpec

namespace UnionClosedBoundary.SmallOrder
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def p7_4_0_1_0_0Core : List Nat := [1, 2, 4, 8, 16, 48, 80]

def p7_4_0_1_0_0 : Constraints := giveProblem 7 p7_4_0_1_0_0Core
def p7_4_0_1_0_0Initial : Marks := giveMarks 7 p7_4_0_1_0_0Core
def p7_4_0_1_0_0Certificate : Refutation := (.split 3 (.split 5 (.split 6 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.split 7 (.split 11 (.split 13 (.split 14 (.split 19 (.split 21 (.split 22 (.split 25 (.split 15 (.row 0) (.split 23 (.row 0) (.split 26 (.split 27 (.row 0) (.split 28 (.split 29 (.row 0) (.split 33 (.row 0) (.split 34 (.split 35 (.row 0) (.split 36 (.split 37 (.row 0) (.split 40 (.split 41 (.row 0) (.split 48 (.row 0) (.split 49 (.split 50 (.row 0) (.split 51 (.split 52 (.row 0) (.split 55 (.split 56 (.row 0) (.split 62 (.split 63 (.row 0) (.row 1)) (.row 0))) (.row 0))) (.row 0))) (.row 0)))) (.row 0))) (.row 0))) (.row 0)))) (.row 0))) (.row 0)))) (.split 15 (.split 23 (.split 26 (.split 28 (.split 30 (.split 33 (.split 35 (.split 37 (.split 39 (.split 40 (.split 42 (.split 44 (.split 46 (.split 48 (.split 50 (.split 52 (.split 54 (.split 55 (.split 57 (.split 59 (.split 61 (.split 63 (.split 65 (.split 67 (.split 69 (.split 71 (.split 72 (.row 0) (.horn 270)) (.horn 269)) (.horn 268)) (.horn 267)) (.horn 266)) (.horn 265)) (.horn 264)) (.horn 263)) (.horn 262)) (.horn 261)) (.horn 260)) (.horn 259)) (.horn 258)) (.horn 257)) (.horn 256)) (.horn 255)) (.horn 254)) (.horn 253)) (.horn 252)) (.horn 251)) (.horn 250)) (.horn 249)) (.horn 248)) (.horn 247)) (.horn 246)) (.horn 207)) (.horn 94))) (.split 15 (.split 26 (.split 27 (.split 28 (.split 29 (.split 34 (.split 35 (.split 36 (.split 37 (.split 42 (.split 43 (.split 44 (.split 45 (.split 49 (.split 50 (.split 51 (.split 52 (.split 57 (.split 58 (.split 59 (.split 60 (.split 64 (.split 65 (.split 66 (.split 67 (.split 71 (.split 72 (.row 0) (.horn 206)) (.horn 205)) (.horn 204)) (.horn 203)) (.horn 202)) (.horn 201)) (.horn 200)) (.horn 199)) (.horn 198)) (.horn 197)) (.horn 196)) (.horn 195)) (.horn 194)) (.horn 193)) (.horn 192)) (.horn 191)) (.horn 190)) (.horn 189)) (.horn 188)) (.horn 187)) (.horn 186)) (.horn 185)) (.horn 184)) (.horn 183)) (.horn 182)) (.horn 181)) (.horn 92))) (.split 15 (.split 22 (.split 25 (.split 27 (.split 28 (.split 30 (.split 33 (.split 35 (.split 36 (.split 38 (.split 41 (.split 43 (.split 44 (.split 46 (.split 48 (.split 50 (.split 51 (.split 53 (.split 56 (.split 58 (.split 59 (.split 61 (.split 63 (.split 65 (.split 66 (.split 68 (.split 70 (.split 72 (.row 0) (.horn 180)) (.horn 179)) (.horn 178)) (.horn 177)) (.horn 176)) (.horn 175)) (.horn 174)) (.horn 173)) (.horn 172)) (.horn 171)) (.horn 170)) (.horn 169)) (.horn 168)) (.horn 167)) (.horn 166)) (.horn 165)) (.horn 164)) (.horn 163)) (.horn 162)) (.horn 161)) (.horn 160)) (.horn 159)) (.horn 158)) (.horn 157)) (.horn 156)) (.horn 155)) (.horn 154)) (.horn 91))) (.split 15 (.split 21 (.split 22 (.split 25 (.split 26 (.split 29 (.split 30 (.split 33 (.split 34 (.split 37 (.split 38 (.split 41 (.split 42 (.split 45 (.split 46 (.split 48 (.split 49 (.split 52 (.split 53 (.split 56 (.split 57 (.split 60 (.split 61 (.split 63 (.split 64 (.split 67 (.split 68 (.split 70 (.split 71 (.row 0) (.horn 153)) (.horn 152)) (.horn 151)) (.horn 150)) (.horn 149)) (.horn 148)) (.horn 147)) (.horn 146)) (.horn 145)) (.horn 144)) (.horn 143)) (.horn 142)) (.horn 141)) (.horn 140)) (.horn 139)) (.horn 138)) (.horn 137)) (.horn 136)) (.horn 135)) (.horn 134)) (.horn 133)) (.horn 132)) (.horn 131)) (.horn 130)) (.horn 129)) (.horn 128)) (.horn 127)) (.horn 126)) (.horn 90))) (.split 22 (.split 23 (.split 26 (.split 27 (.split 28 (.split 29 (.split 38 (.split 39 (.split 42 (.split 43 (.split 44 (.split 45 (.split 53 (.split 54 (.split 57 (.split 58 (.split 59 (.split 60 (.split 68 (.split 71 (.split 72 (.split 15 (.row 0) (.split 19 (.row 0) (.split 21 (.row 0) (.split 25 (.row 0) (.split 33 (.row 0) (.split 34 (.split 35 (.row 0) (.split 36 (.split 37 (.row 0) (.split 40 (.split 41 (.row 0) (.split 48 (.row 0) (.split 49 (.split 50 (.row 0) (.split 51 (.split 52 (.row 0) (.split 55 (.split 56 (.row 0) (.split 62 (.split 63 (.row 0) (.row 1)) (.row 0))) (.row 0))) (.row 0))) (.row 0)))) (.row 0))) (.row 0))) (.row 0))))))) (.horn 89)) (.horn 88)) (.horn 87)) (.horn 86)) (.horn 85)) (.horn 84)) (.horn 83)) (.horn 82)) (.horn 81)) (.horn 80)) (.horn 79)) (.horn 78)) (.horn 77)) (.horn 76)) (.horn 75)) (.horn 74)) (.horn 73)) (.horn 72)) (.horn 71)) (.horn 70)) (.horn 69))) (.split 14 (.split 21 (.split 23 (.split 25 (.split 27 (.split 28 (.split 30 (.split 37 (.split 39 (.split 41 (.split 43 (.split 44 (.split 46 (.split 52 (.split 54 (.split 56 (.split 58 (.split 59 (.split 61 (.split 67 (.split 70 (.split 72 (.row 0) (.horn 68)) (.horn 67)) (.horn 66)) (.horn 65)) (.horn 64)) (.horn 63)) (.horn 62)) (.horn 61)) (.horn 60)) (.horn 59)) (.horn 58)) (.horn 57)) (.horn 56)) (.horn 55)) (.horn 54)) (.horn 53)) (.horn 52)) (.horn 51)) (.horn 50)) (.horn 49)) (.horn 48)) (.horn 47))) (.split 13 (.split 14 (.split 19 (.split 23 (.split 25 (.split 26 (.split 29 (.split 30 (.split 35 (.split 39 (.split 41 (.split 42 (.split 45 (.split 46 (.split 50 (.split 54 (.split 56 (.split 57 (.split 60 (.split 61 (.split 65 (.split 70 (.split 71 (.row 0) (.horn 46)) (.horn 45)) (.horn 44)) (.horn 43)) (.horn 42)) (.horn 41)) (.horn 40)) (.horn 39)) (.horn 38)) (.horn 37)) (.horn 36)) (.horn 35)) (.horn 34)) (.horn 33)) (.horn 32)) (.horn 31)) (.horn 30)) (.horn 29)) (.horn 28)) (.horn 27)) (.horn 26)) (.horn 25)) (.horn 24))) (.split 11 (.split 13 (.split 14 (.split 19 (.split 21 (.split 22 (.split 27 (.split 29 (.split 30 (.split 35 (.split 37 (.split 38 (.split 43 (.split 45 (.split 46 (.split 50 (.split 52 (.split 53 (.split 58 (.split 60 (.split 61 (.split 65 (.split 67 (.split 68 (.row 0) (.horn 23)) (.horn 22)) (.horn 21)) (.horn 20)) (.horn 19)) (.horn 18)) (.horn 17)) (.horn 16)) (.horn 15)) (.horn 14)) (.horn 13)) (.horn 12)) (.horn 11)) (.horn 10)) (.horn 9)) (.horn 8)) (.horn 7)) (.horn 6)) (.horn 5)) (.horn 4)) (.horn 3)) (.horn 2)) (.horn 1)) (.horn 0))) (.split 7 (.split 11 (.split 13 (.split 14 (.split 19 (.split 21 (.split 22 (.split 25 (.split 26 (.split 28 (.split 33 (.row 5) (.split 34 (.row 5) (.split 35 (.row 5) (.split 36 (.row 5) (.split 37 (.row 5) (.split 38 (.row 5) (.split 40 (.row 5) (.split 41 (.row 5) (.split 42 (.row 5) (.split 44 (.row 5) (.split 48 (.split 49 (.split 51 (.split 55 (.split 62 (.row 5) (.split 63 (.row 5) (.split 64 (.row 5) (.split 66 (.row 5) (.split 69 (.row 5) (.row 6)))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)))))))))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5))) (.split 7 (.split 11 (.split 13 (.split 14 (.split 19 (.split 21 (.split 22 (.split 24 (.split 25 (.split 26 (.split 28 (.split 33 (.row 5) (.split 34 (.row 5) (.split 35 (.row 5) (.split 36 (.row 5) (.split 37 (.row 5) (.split 38 (.row 5) (.split 40 (.row 5) (.split 41 (.row 5) (.split 42 (.row 5) (.split 44 (.row 5) (.split 48 (.split 49 (.split 51 (.split 55 (.split 62 (.row 5) (.split 63 (.row 5) (.split 64 (.row 5) (.split 66 (.row 5) (.split 69 (.row 5) (.row 6)))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)))))))))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5))) (.split 7 (.split 11 (.split 13 (.split 14 (.split 19 (.split 20 (.split 21 (.split 22 (.split 24 (.split 25 (.split 26 (.split 28 (.split 33 (.row 5) (.split 34 (.row 5) (.split 35 (.row 5) (.split 36 (.row 5) (.split 37 (.row 5) (.split 38 (.row 5) (.split 40 (.row 5) (.split 41 (.row 5) (.split 42 (.row 5) (.split 44 (.row 5) (.split 48 (.split 49 (.split 51 (.split 55 (.split 62 (.row 5) (.split 63 (.row 5) (.split 64 (.row 5) (.split 66 (.row 5) (.split 69 (.row 5) (.row 6)))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)))))))))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5))) (.split 7 (.split 11 (.split 13 (.split 14 (.split 18 (.split 19 (.split 20 (.split 21 (.split 22 (.split 24 (.split 25 (.split 26 (.split 28 (.split 33 (.row 5) (.split 34 (.row 5) (.split 35 (.row 5) (.split 36 (.row 5) (.split 37 (.row 5) (.split 38 (.row 5) (.split 40 (.row 5) (.split 41 (.row 5) (.split 42 (.row 5) (.split 44 (.row 5) (.split 48 (.split 49 (.split 51 (.split 55 (.split 62 (.row 5) (.split 63 (.row 5) (.split 64 (.row 5) (.split 66 (.row 5) (.split 69 (.row 5) (.row 6)))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)))))))))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5))) (.split 7 (.split 11 (.split 13 (.split 14 (.split 17 (.split 18 (.split 19 (.split 20 (.split 21 (.split 22 (.split 24 (.split 25 (.split 26 (.split 28 (.split 33 (.row 5) (.split 34 (.row 5) (.split 35 (.row 5) (.split 36 (.row 5) (.split 37 (.row 5) (.split 38 (.row 5) (.split 40 (.row 5) (.split 41 (.row 5) (.split 42 (.row 5) (.split 44 (.row 5) (.split 48 (.split 49 (.split 51 (.split 55 (.split 62 (.row 5) (.split 63 (.row 5) (.split 64 (.row 5) (.split 66 (.row 5) (.split 69 (.row 5) (.row 6)))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)))))))))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5))) (.split 7 (.split 11 (.split 12 (.split 13 (.split 14 (.split 17 (.split 18 (.split 19 (.split 20 (.split 21 (.split 22 (.split 24 (.split 25 (.split 26 (.split 28 (.split 33 (.row 5) (.split 34 (.row 5) (.split 35 (.row 5) (.split 36 (.row 5) (.split 37 (.row 5) (.split 38 (.row 5) (.split 40 (.row 5) (.split 41 (.row 5) (.split 42 (.row 5) (.split 44 (.row 5) (.split 48 (.split 49 (.split 51 (.split 55 (.split 62 (.row 5) (.split 63 (.row 5) (.split 64 (.row 5) (.split 66 (.row 5) (.split 69 (.row 5) (.row 6)))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)))))))))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5))) (.split 7 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 17 (.split 18 (.split 19 (.split 20 (.split 21 (.split 22 (.split 24 (.split 25 (.split 26 (.split 28 (.split 33 (.row 5) (.split 34 (.row 5) (.split 35 (.row 5) (.split 36 (.row 5) (.split 37 (.row 5) (.split 38 (.row 5) (.split 40 (.row 5) (.split 41 (.row 5) (.split 42 (.row 5) (.split 44 (.row 5) (.split 48 (.split 49 (.split 51 (.split 55 (.split 62 (.row 5) (.split 63 (.row 5) (.split 64 (.row 5) (.split 66 (.row 5) (.split 69 (.row 5) (.row 6)))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)))))))))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5))) (.split 7 (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 17 (.split 18 (.split 19 (.split 20 (.split 21 (.split 22 (.split 24 (.split 25 (.split 26 (.split 28 (.split 33 (.row 5) (.split 34 (.row 5) (.split 35 (.row 5) (.split 36 (.row 5) (.split 37 (.row 5) (.split 38 (.row 5) (.split 40 (.row 5) (.split 41 (.row 5) (.split 42 (.row 5) (.split 44 (.row 5) (.split 48 (.split 49 (.split 51 (.split 55 (.split 62 (.row 5) (.split 63 (.row 5) (.split 64 (.row 5) (.split 66 (.row 5) (.split 69 (.row 5) (.row 6)))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)))))))))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5))) (.split 6 (.split 7 (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 17 (.split 18 (.split 19 (.split 20 (.split 21 (.split 22 (.split 24 (.split 25 (.split 26 (.split 28 (.split 33 (.row 5) (.split 34 (.row 5) (.split 35 (.row 5) (.split 36 (.row 5) (.split 37 (.row 5) (.split 38 (.row 5) (.split 40 (.row 5) (.split 41 (.row 5) (.split 42 (.row 5) (.split 44 (.row 5) (.split 48 (.split 49 (.split 51 (.split 55 (.split 62 (.row 5) (.split 63 (.row 5) (.split 64 (.row 5) (.split 66 (.row 5) (.split 69 (.row 5) (.row 6)))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)))))))))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5))) (.split 5 (.split 6 (.split 7 (.split 9 (.split 10 (.split 11 (.split 12 (.split 13 (.split 14 (.split 17 (.split 18 (.split 19 (.split 20 (.split 21 (.split 22 (.split 24 (.split 25 (.split 26 (.split 28 (.split 33 (.row 5) (.split 34 (.row 5) (.split 35 (.row 5) (.split 36 (.row 5) (.split 37 (.row 5) (.split 38 (.row 5) (.split 40 (.row 5) (.split 41 (.row 5) (.split 42 (.row 5) (.split 44 (.row 5) (.split 48 (.split 49 (.split 51 (.split 55 (.split 62 (.row 5) (.split 63 (.row 5) (.split 64 (.row 5) (.split 66 (.row 5) (.split 69 (.row 5) (.row 6)))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)))))))))))) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)) (.row 5)))

theorem p7_4_0_1_0_0Unsat (x : Nat → Bool) (hh : Holds x p7_4_0_1_0_0) (he : Extends x p7_4_0_1_0_0Initial) :
    False := check_sound p7_4_0_1_0_0 p7_4_0_1_0_0Certificate p7_4_0_1_0_0Initial (by rfl) x hh he

def p7_1_0_1_0_1Core : List Nat := [1, 2, 6, 10, 112, 112, 112]

def p7_1_0_1_0_1 : Constraints := giveProblem 7 p7_1_0_1_0_1Core
def p7_1_0_1_0_1Initial : Marks := giveMarks 7 p7_1_0_1_0_1Core
def p7_1_0_1_0_1Certificate : Refutation := (.split 3 (.row 0) (.split 5 (.row 0) (.split 7 (.row 0) (.row 2))))

theorem p7_1_0_1_0_1Unsat (x : Nat → Bool) (hh : Holds x p7_1_0_1_0_1) (he : Extends x p7_1_0_1_0_1Initial) :
    False := check_sound p7_1_0_1_0_1 p7_1_0_1_0_1Certificate p7_1_0_1_0_1Initial (by rfl) x hh he

def p7_2_0_1_1_0Core : List Nat := [1, 2, 4, 12, 20, 96, 96]

def p7_2_0_1_1_0 : Constraints := giveProblem 7 p7_2_0_1_1_0Core
def p7_2_0_1_1_0Initial : Marks := giveMarks 7 p7_2_0_1_1_0Core
def p7_2_0_1_1_0Certificate : Refutation := (.row 3)

theorem p7_2_0_1_1_0Unsat (x : Nat → Bool) (hh : Holds x p7_2_0_1_1_0) (he : Extends x p7_2_0_1_1_0Initial) :
    False := check_sound p7_2_0_1_1_0 p7_2_0_1_1_0Certificate p7_2_0_1_1_0Initial (by rfl) x hh he

def p7_0_0_1_2_0Core : List Nat := [1, 3, 5, 24, 24, 96, 96]

def p7_0_0_1_2_0 : Constraints := giveProblem 7 p7_0_0_1_2_0Core
def p7_0_0_1_2_0Initial : Marks := giveMarks 7 p7_0_0_1_2_0Core
def p7_0_0_1_2_0Certificate : Refutation := (.row 1)

theorem p7_0_0_1_2_0Unsat (x : Nat → Bool) (hh : Holds x p7_0_0_1_2_0) (he : Extends x p7_0_0_1_2_0Initial) :
    False := check_sound p7_0_0_1_2_0 p7_0_0_1_2_0Certificate p7_0_0_1_2_0Initial (by rfl) x hh he

def p7_1_0_2_0_0Core : List Nat := [1, 2, 6, 10, 16, 48, 80]

def p7_1_0_2_0_0 : Constraints := giveProblem 7 p7_1_0_2_0_0Core
def p7_1_0_2_0_0Initial : Marks := giveMarks 7 p7_1_0_2_0_0Core
def p7_1_0_2_0_0Certificate : Refutation := (.row 2)

theorem p7_1_0_2_0_0Unsat (x : Nat → Bool) (hh : Holds x p7_1_0_2_0_0) (he : Extends x p7_1_0_2_0_0Initial) :
    False := check_sound p7_1_0_2_0_0 p7_1_0_2_0_0Certificate p7_1_0_2_0_0Initial (by rfl) x hh he

def p7_5_1_0_0_0Core : List Nat := [1, 2, 4, 8, 16, 32, 96]

def p7_5_1_0_0_0 : Constraints := giveProblem 7 p7_5_1_0_0_0Core
def p7_5_1_0_0_0Initial : Marks := giveMarks 7 p7_5_1_0_0_0Core
def p7_5_1_0_0_0Certificate : Refutation := (.split 3 (.split 5 (.split 6 (.split 9 (.split 10 (.split 12 (.split 17 (.split 18 (.split 20 (.split 24 (.split 33 (.split 34 (.split 36 (.split 40 (.split 48 (.split 64 (.row 6) (.split 65 (.row 6) (.split 67 (.row 6) (.split 71 (.row 6) (.split 78 (.row 6) (.split 35 (.split 37 (.split 38 (.split 39 (.split 41 (.split 42 (.split 43 (.split 44 (.split 45 (.split 46 (.split 47 (.split 49 (.split 50 (.split 51 (.split 52 (.split 53 (.split 54 (.split 55 (.split 56 (.split 57 (.split 58 (.split 59 (.split 60 (.split 61 (.split 62 (.split 7 (.row 0) (.split 11 (.row 0) (.split 13 (.row 0) (.split 19 (.row 0) (.split 21 (.row 0) (.split 25 (.row 0) (.row 1))))))) (.horn 1146)) (.horn 1122)) (.horn 1100)) (.horn 1076)) (.horn 1052)) (.horn 1029)) (.horn 1012)) (.horn 988)) (.horn 960)) (.horn 933)) (.horn 912)) (.horn 887)) (.horn 864)) (.horn 844)) (.horn 813)) (.horn 778)) (.horn 745)) (.horn 718)) (.horn 689)) (.horn 660)) (.horn 636)) (.horn 604)) (.horn 572)) (.horn 546)) (.horn 519))))))) (.row 6)) (.row 6)) (.row 6)) (.row 6)) (.row 6)) (.row 6)) (.row 6)) (.row 6)) (.row 6)) (.row 6)) (.row 6)) (.row 6)) (.row 6)) (.row 6)) (.row 6))

theorem p7_5_1_0_0_0Unsat (x : Nat → Bool) (hh : Holds x p7_5_1_0_0_0) (he : Extends x p7_5_1_0_0_0Initial) :
    False := check_sound p7_5_1_0_0_0 p7_5_1_0_0_0Certificate p7_5_1_0_0_0Initial (by rfl) x hh he

def p7_2_1_0_0_1Core : List Nat := [1, 2, 4, 12, 112, 112, 112]

def p7_2_1_0_0_1 : Constraints := giveProblem 7 p7_2_1_0_0_1Core
def p7_2_1_0_0_1Initial : Marks := giveMarks 7 p7_2_1_0_0_1Core
def p7_2_1_0_0_1Certificate : Refutation := (.row 3)

theorem p7_2_1_0_0_1Unsat (x : Nat → Bool) (hh : Holds x p7_2_1_0_0_1) (he : Extends x p7_2_1_0_0_1Initial) :
    False := check_sound p7_2_1_0_0_1 p7_2_1_0_0_1Certificate p7_2_1_0_0_1Initial (by rfl) x hh he

def p7_3_1_0_1_0Core : List Nat := [1, 2, 4, 8, 24, 96, 96]

def p7_3_1_0_1_0 : Constraints := giveProblem 7 p7_3_1_0_1_0Core
def p7_3_1_0_1_0Initial : Marks := giveMarks 7 p7_3_1_0_1_0Core
def p7_3_1_0_1_0Certificate : Refutation := (.row 4)

theorem p7_3_1_0_1_0Unsat (x : Nat → Bool) (hh : Holds x p7_3_1_0_1_0) (he : Extends x p7_3_1_0_1_0Initial) :
    False := check_sound p7_3_1_0_1_0 p7_3_1_0_1_0Certificate p7_3_1_0_1_0Initial (by rfl) x hh he

def p7_0_1_0_1_1Core : List Nat := [1, 3, 12, 12, 112, 112, 112]

def p7_0_1_0_1_1 : Constraints := giveProblem 7 p7_0_1_0_1_1Core
def p7_0_1_0_1_1Initial : Marks := giveMarks 7 p7_0_1_0_1_1Core
def p7_0_1_0_1_1Certificate : Refutation := (.row 1)

theorem p7_0_1_0_1_1Unsat (x : Nat → Bool) (hh : Holds x p7_0_1_0_1_1) (he : Extends x p7_0_1_0_1_1Initial) :
    False := check_sound p7_0_1_0_1_1 p7_0_1_0_1_1Certificate p7_0_1_0_1_1Initial (by rfl) x hh he

def p7_1_1_0_2_0Core : List Nat := [1, 2, 6, 24, 24, 96, 96]

def p7_1_1_0_2_0 : Constraints := giveProblem 7 p7_1_1_0_2_0Core
def p7_1_1_0_2_0Initial : Marks := giveMarks 7 p7_1_1_0_2_0Core
def p7_1_1_0_2_0Certificate : Refutation := (.split 3 (.row 0) (.row 2))

theorem p7_1_1_0_2_0Unsat (x : Nat → Bool) (hh : Holds x p7_1_1_0_2_0) (he : Extends x p7_1_1_0_2_0Initial) :
    False := check_sound p7_1_1_0_2_0 p7_1_1_0_2_0Certificate p7_1_1_0_2_0Initial (by rfl) x hh he

def p7_2_1_1_0_0Core : List Nat := [1, 2, 4, 12, 16, 48, 80]

def p7_2_1_1_0_0 : Constraints := giveProblem 7 p7_2_1_1_0_0Core
def p7_2_1_1_0_0Initial : Marks := giveMarks 7 p7_2_1_1_0_0Core
def p7_2_1_1_0_0Certificate : Refutation := (.row 3)

theorem p7_2_1_1_0_0Unsat (x : Nat → Bool) (hh : Holds x p7_2_1_1_0_0) (he : Extends x p7_2_1_1_0_0Initial) :
    False := check_sound p7_2_1_1_0_0 p7_2_1_1_0_0Certificate p7_2_1_1_0_0Initial (by rfl) x hh he

def p7_0_1_1_1_0Core : List Nat := [1, 3, 4, 12, 20, 96, 96]

def p7_0_1_1_1_0 : Constraints := giveProblem 7 p7_0_1_1_1_0Core
def p7_0_1_1_1_0Initial : Marks := giveMarks 7 p7_0_1_1_1_0Core
def p7_0_1_1_1_0Certificate : Refutation := (.row 1)

theorem p7_0_1_1_1_0Unsat (x : Nat → Bool) (hh : Holds x p7_0_1_1_1_0) (he : Extends x p7_0_1_1_1_0Initial) :
    False := check_sound p7_0_1_1_1_0 p7_0_1_1_1_0Certificate p7_0_1_1_1_0Initial (by rfl) x hh he

def p7_3_2_0_0_0Core : List Nat := [1, 2, 4, 8, 24, 32, 96]

def p7_3_2_0_0_0 : Constraints := giveProblem 7 p7_3_2_0_0_0Core
def p7_3_2_0_0_0Initial : Marks := giveMarks 7 p7_3_2_0_0_0Core
def p7_3_2_0_0_0Certificate : Refutation := (.row 4)

theorem p7_3_2_0_0_0Unsat (x : Nat → Bool) (hh : Holds x p7_3_2_0_0_0) (he : Extends x p7_3_2_0_0_0Initial) :
    False := check_sound p7_3_2_0_0_0 p7_3_2_0_0_0Certificate p7_3_2_0_0_0Initial (by rfl) x hh he

def p7_0_2_0_0_1Core : List Nat := [1, 3, 4, 12, 112, 112, 112]

def p7_0_2_0_0_1 : Constraints := giveProblem 7 p7_0_2_0_0_1Core
def p7_0_2_0_0_1Initial : Marks := giveMarks 7 p7_0_2_0_0_1Core
def p7_0_2_0_0_1Certificate : Refutation := (.row 1)

theorem p7_0_2_0_0_1Unsat (x : Nat → Bool) (hh : Holds x p7_0_2_0_0_1) (he : Extends x p7_0_2_0_0_1Initial) :
    False := check_sound p7_0_2_0_0_1 p7_0_2_0_0_1Certificate p7_0_2_0_0_1Initial (by rfl) x hh he

def p7_1_2_0_1_0Core : List Nat := [1, 2, 6, 8, 24, 96, 96]

def p7_1_2_0_1_0 : Constraints := giveProblem 7 p7_1_2_0_1_0Core
def p7_1_2_0_1_0Initial : Marks := giveMarks 7 p7_1_2_0_1_0Core
def p7_1_2_0_1_0Certificate : Refutation := (.row 2)

theorem p7_1_2_0_1_0Unsat (x : Nat → Bool) (hh : Holds x p7_1_2_0_1_0) (he : Extends x p7_1_2_0_1_0Initial) :
    False := check_sound p7_1_2_0_1_0 p7_1_2_0_1_0Certificate p7_1_2_0_1_0Initial (by rfl) x hh he

def p7_0_2_1_0_0Core : List Nat := [1, 3, 4, 12, 16, 48, 80]

def p7_0_2_1_0_0 : Constraints := giveProblem 7 p7_0_2_1_0_0Core
def p7_0_2_1_0_0Initial : Marks := giveMarks 7 p7_0_2_1_0_0Core
def p7_0_2_1_0_0Certificate : Refutation := (.row 1)

theorem p7_0_2_1_0_0Unsat (x : Nat → Bool) (hh : Holds x p7_0_2_1_0_0) (he : Extends x p7_0_2_1_0_0Initial) :
    False := check_sound p7_0_2_1_0_0 p7_0_2_1_0_0Certificate p7_0_2_1_0_0Initial (by rfl) x hh he

def p7_1_3_0_0_0Core : List Nat := [1, 2, 6, 8, 24, 32, 96]

def p7_1_3_0_0_0 : Constraints := giveProblem 7 p7_1_3_0_0_0Core
def p7_1_3_0_0_0Initial : Marks := giveMarks 7 p7_1_3_0_0_0Core
def p7_1_3_0_0_0Certificate : Refutation := (.row 2)

theorem p7_1_3_0_0_0Unsat (x : Nat → Bool) (hh : Holds x p7_1_3_0_0_0) (he : Extends x p7_1_3_0_0_0Initial) :
    False := check_sound p7_1_3_0_0_0 p7_1_3_0_0_0Certificate p7_1_3_0_0_0Initial (by rfl) x hh he

end UnionClosedBoundary.SmallOrder
