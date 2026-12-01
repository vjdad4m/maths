import CardinalityRegularFourteenSymmetry

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def reg14C1K0OrdYes0 : Finset ℕ := {0,63,95,111,119,123,125,126,127}
def reg14C1K0OrdNo0 : Finset ℕ := {1,2,4,8,16,32,64}
private def reg14C1K0OrdL0Yes : List ℕ := [0,63,95,111,119,123,125,126,127]
private def reg14C1K0OrdL0No : List ℕ := [1,2,4,8,16,32,64]
private def reg14C1K0OrdL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 3 20,1),(.join 3 44,4),(.join 3 84,4),(.join 3 96,2),(.join 3 100,1),
  (.join 5 26,2),(.join 5 34,2),(.join 5 56,3),(.join 5 74,4),(.join 5 88,2),
  (.join 6 9,2),(.join 6 25,2),(.join 6 72,1),(.join 6 97,2),(.join 6 104,4),
  (.join 7 48,4),(.join 9 18,2),(.join 9 36,2),(.join 9 38,2),(.join 9 68,1),
  (.join 9 112,4),(.join 10 21,3),(.join 10 33,3),(.join 10 36,3),(.join 10 65,1),
  (.join 10 80,2),(.join 11 80,4),(.join 12 17,1),(.join 12 18,2),(.join 12 48,2),
  (.join 12 49,2),(.join 12 67,4),(.join 12 98,1),(.join 13 96,4),(.join 14 48,2),
  (.join 14 80,1),(.join 14 96,1),(.join 17 40,2),(.join 17 66,1),(.join 17 70,4),
  (.join 17 72,1),(.join 17 76,1),(.join 17 100,2),(.join 18 33,2),(.join 18 73,3),
  (.join 18 76,3),(.join 19 40,4),(.join 20 33,1),(.join 20 34,2),(.join 20 42,3),
  (.join 20 66,1),(.join 20 73,1),(.join 20 96,1),(.join 20 97,2),(.join 21 66,1),
  (.join 22 33,3),(.join 22 96,1),(.join 24 34,3),(.join 24 35,1),(.join 24 68,1),
  (.join 24 69,3),(.join 24 98,3),(.join 24 100,1),(.join 25 68,2),(.join 26 68,2),
  (.join 28 33,1),(.join 28 96,3),(.join 33 68,1),(.join 33 82,2),(.join 34 69,1),
  (.join 34 81,4),(.join 35 72,3),(.join 36 66,2),(.join 36 72,2),(.join 36 82,2),
  (.join 36 88,2),(.join 37 72,4),(.join 38 65,2),(.join 40 65,2),(.join 40 66,3),
  (.join 40 80,1),(.join 41 66,2),(.join 41 80,2),(.join 42 80,1),(.join 48 65,1),
  (.join 48 66,2),(.join 48 72,1),(.join 49 68,2),(.join 50 65,1),(.join 50 68,3),
  (.join 52 65,4),(.join 56 65,1),(.c4Ge 0 8,1),(.c4Ge 2 8,1),(.c4Ge 4 8,1),
  (.c4Ge 6 8,1),(.c5Ge 1 4,2),(.c5Ge 3 4,2),(.c5Ge 4 4,1),(.c5Ge 5 4,2),
  (.upper 0,28),(.absent 1,20),(.absent 2,20),(.absent 4,20),(.lower 5,1),
  (.upper 6,1),(.absent 8,20),(.lower 9,1),(.absent 16,20),(.absent 32,20),
  (.lower 33,1),(.lower 36,1),(.lower 61,1),(.present 63,20),(.absent 64,20),
  (.lower 71,1),(.lower 75,1),(.lower 78,1),(.upper 80,1),(.lower 94,1),
  (.present 95,20),(.lower 103,2),(.lower 107,1),(.present 111,20),(.upper 117,1),
  (.lower 118,1),(.present 119,20),(.lower 122,1),(.present 123,20),(.lower 124,1),
  (.present 125,20),(.present 126,20),(.present 127,28)
]
private theorem reg14C1K0OrdL0Valid : checkReg14Valid 1 0 reg14C1K0OrdL0Yes reg14C1K0OrdL0No reg14C1K0OrdL0Rows = true := by decide
private theorem reg14C1K0OrdL0Off : reg14CertOffset reg14C1K0OrdL0Rows<(4:ℤ) := by decide
private theorem reg14C1K0OrdL0Coeff : checkReg14Coeff reg14C1K0OrdL0Rows 4 reg14OrdScore 128 = true := by decide
theorem reg14_c1_k0_ord
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 1 0 S)
    (hYes0 : ∀ S, P S → reg14C1K0OrdYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C1K0OrdNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 0 ↔ i.val < 0) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14OrdScore a) = ∑ a ∈ S, reg14OrdScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14OrdScore a := by
  have _ := hSym
  refine reg14_linear_certificate 1 0 S reg14C1K0OrdL0Yes reg14C1K0OrdL0No reg14OrdScore reg14C1K0OrdL0Rows 4
    (hHyp S hP) ?_ ?_ reg14C1K0OrdL0Valid (by decide) reg14C1K0OrdL0Off reg14C1K0OrdL0Coeff
  · intro a ha
    have hsub : ∀ x ∈ reg14C1K0OrdL0Yes, x ∈ reg14C1K0OrdYes0 := by decide
    exact hYes0 S hP (hsub a ha)
  · intro a ha aS
    have hsub : ∀ x ∈ reg14C1K0OrdL0No, x ∈ reg14C1K0OrdNo0 := by decide
    exact disjoint_left.mp (hNo0 S hP) (hsub a ha) aS

def reg14C1K0IntYes0 : Finset ℕ := {0,63,95,111,119,123,125,126,127}
def reg14C1K0IntNo0 : Finset ℕ := {1,2,4,8,16,32,64}
private def reg14C1K0IntL0Yes : List ℕ := [0,63,95,111,119,123,125,126,127]
private def reg14C1K0IntL0No : List ℕ := [1,2,4,8,16,32,64]
private def reg14C1K0IntL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 3 28,3),(.join 3 84,1),(.join 3 88,3),(.join 3 112,4),(.join 5 50,5),
  (.join 5 88,3),(.join 5 112,3),(.join 6 25,6),(.join 6 56,1),(.join 6 97,4),
  (.join 7 48,7),(.join 9 52,4),(.join 9 82,3),(.join 9 98,3),(.join 10 69,4),
  (.join 10 81,3),(.join 10 84,1),(.join 10 100,2),(.join 11 36,5),(.join 11 80,2),
  (.join 12 67,5),(.join 12 97,3),(.join 12 98,3),(.join 13 34,7),(.join 14 17,4),
  (.join 14 80,3),(.join 17 42,7),(.join 17 98,1),(.join 18 41,4),(.join 18 44,7),
  (.join 19 68,7),(.join 20 73,4),(.join 20 104,7),(.join 21 40,7),(.join 22 65,3),
  (.join 22 96,4),(.join 24 38,4),(.join 24 70,7),(.join 25 34,1),(.join 26 96,7),
  (.join 28 65,4),(.join 33 74,5),(.join 33 84,5),(.join 33 88,1),(.join 34 76,3),
  (.join 35 68,2),(.join 35 80,5),(.join 36 73,1),(.join 36 74,2),(.join 36 82,4),
  (.join 37 66,2),(.join 37 72,5),(.join 38 65,3),(.join 40 81,4),(.join 41 66,3),
  (.join 48 69,3),(.join 48 76,2),(.join 49 72,6),(.join 49 100,1),(.join 50 65,1),
  (.join 50 100,1),(.join 52 66,2),(.join 56 66,4),(.join 56 68,2),(.join 67 76,2),
  (.join 73 100,2),(.c5Ge 5 4,1),(.c5Ge 6 4,1),(.upper 0,7),(.absent 1,11),
  (.absent 2,11),(.absent 4,11),(.absent 8,11),(.upper 9,1),(.upper 10,1),
  (.lower 15,1),(.absent 16,11),(.lower 17,1),(.lower 23,1),(.lower 27,1),
  (.lower 29,1),(.lower 30,1),(.absent 32,11),(.lower 36,1),(.lower 39,1),
  (.lower 43,1),(.lower 45,1),(.lower 46,1),(.lower 48,1),(.lower 51,1),
  (.upper 52,1),(.lower 53,1),(.lower 54,1),(.lower 57,1),(.lower 58,1),
  (.lower 60,1),(.lower 61,1),(.present 63,29),(.absent 64,11),(.lower 71,1),
  (.lower 75,1),(.lower 77,1),(.lower 78,1),(.lower 79,1),(.upper 80,1),
  (.lower 83,1),(.lower 85,1),(.lower 86,1),(.lower 87,1),(.lower 89,1),
  (.lower 90,1),(.lower 91,1),(.lower 92,1),(.lower 93,1),(.lower 94,1),
  (.present 95,29),(.lower 99,1),(.upper 100,1),(.lower 101,1),(.lower 102,1),
  (.lower 105,1),(.lower 106,1),(.lower 108,1),(.lower 110,1),(.present 111,29),
  (.lower 113,1),(.lower 114,1),(.lower 116,1),(.upper 117,1),(.present 119,29),
  (.lower 120,1),(.present 123,29),(.present 125,29),(.present 126,29),(.present 127,49)
]
private theorem reg14C1K0IntL0Valid : checkReg14Valid 1 0 reg14C1K0IntL0Yes reg14C1K0IntL0No reg14C1K0IntL0Rows = true := by decide
private theorem reg14C1K0IntL0Off : reg14CertOffset reg14C1K0IntL0Rows<(1:ℤ) := by decide
private theorem reg14C1K0IntL0Coeff : checkReg14Coeff reg14C1K0IntL0Rows 1 reg14IntScore 128 = true := by decide
theorem reg14_c1_k0_int
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 1 0 S)
    (hYes0 : ∀ S, P S → reg14C1K0IntYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C1K0IntNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 0 ↔ i.val < 0) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14IntScore a) = ∑ a ∈ S, reg14IntScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14IntScore a := by
  have _ := hSym
  refine reg14_linear_certificate 1 0 S reg14C1K0IntL0Yes reg14C1K0IntL0No reg14IntScore reg14C1K0IntL0Rows 1
    (hHyp S hP) ?_ ?_ reg14C1K0IntL0Valid (by decide) reg14C1K0IntL0Off reg14C1K0IntL0Coeff
  · intro a ha
    have hsub : ∀ x ∈ reg14C1K0IntL0Yes, x ∈ reg14C1K0IntYes0 := by decide
    exact hYes0 S hP (hsub a ha)
  · intro a ha aS
    have hsub : ∀ x ∈ reg14C1K0IntL0No, x ∈ reg14C1K0IntNo0 := by decide
    exact disjoint_left.mp (hNo0 S hP) (hsub a ha) aS

def reg14C1K1OrdYes0 : Finset ℕ := {0,1,63,95,111,119,123,125,126,127}
def reg14C1K1OrdNo0 : Finset ℕ := {2,4,8,16,32,64}
private def reg14C1K1OrdL0Yes : List ℕ := [0,1,63,95,111,119,123,125,126,127]
private def reg14C1K1OrdL0No : List ℕ := [2,4,8,16,32,64]
private def reg14C1K1OrdL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 14,5),(.join 1 50,2),(.join 1 56,4),(.join 1 70,5),(.join 1 76,1),
  (.join 1 112,7),(.join 3 9,3),(.join 3 20,1),(.join 3 36,1),(.join 3 37,1),
  (.join 3 41,8),(.join 3 49,9),(.join 3 69,3),(.join 3 72,1),(.join 3 73,9),
  (.join 5 11,6),(.join 5 19,10),(.join 5 25,9),(.join 5 65,8),(.join 5 81,4),
  (.join 6 40,11),(.join 6 56,7),(.join 6 72,8),(.join 6 104,11),(.join 7 33,9),
  (.join 7 65,3),(.join 9 19,2),(.join 9 21,1),(.join 9 35,1),(.join 9 49,3),
  (.join 9 67,1),(.join 9 69,10),(.join 9 81,5),(.join 9 97,11),(.join 10 20,11),
  (.join 10 33,2),(.join 10 48,5),(.join 10 68,3),(.join 10 84,10),(.join 10 112,5),
  (.join 11 17,9),(.join 12 48,10),(.join 12 80,11),(.join 12 96,9),(.join 12 98,6),
  (.join 13 17,1),(.join 13 33,11),(.join 14 80,3),(.join 14 96,4),(.join 17 41,4),
  (.join 17 67,11),(.join 17 69,7),(.join 17 73,3),(.join 17 97,1),(.join 18 36,11),
  (.join 18 40,6),(.join 18 44,9),(.join 18 96,11),(.join 20 40,1),(.join 20 66,11),
  (.join 20 74,12),(.join 20 104,1),(.join 21 33,11),(.join 22 40,8),(.join 22 72,4),
  (.join 24 66,11),(.join 24 70,7),(.join 24 98,6),(.join 24 100,12),(.join 25 65,3),
  (.join 26 96,12),(.join 28 34,12),(.join 33 81,3),(.join 34 72,11),(.join 34 84,2),
  (.join 34 88,12),(.join 35 65,11),(.join 36 66,11),(.join 36 72,1),(.join 36 82,12),
  (.join 37 65,11),(.join 38 80,12),(.join 40 80,11),(.join 42 68,12),(.join 44 66,3),
  (.join 48 68,11),(.join 48 76,11),(.join 50 68,10),(.join 52 72,12),(.join 56 66,1),
  (.c5Ge 0 6,36),(.upper 0,84),(.upper 1,36),(.absent 2,60),(.absent 4,60),
  (.lower 5,1),(.lower 6,1),(.absent 8,60),(.lower 9,1),(.lower 15,1),
  (.absent 16,60),(.lower 18,1),(.lower 20,1),(.lower 23,1),(.lower 27,1),
  (.lower 29,1),(.lower 30,1),(.absent 32,60),(.lower 34,1),(.lower 39,1),
  (.lower 40,1),(.lower 43,1),(.lower 45,1),(.lower 46,1),(.lower 48,1),
  (.lower 51,1),(.lower 53,1),(.lower 54,1),(.lower 57,1),(.lower 58,1),
  (.lower 60,1),(.present 63,60),(.absent 64,60),(.lower 66,1),(.lower 71,1),
  (.lower 72,1),(.lower 75,1),(.lower 77,1),(.lower 78,1),(.lower 80,1),
  (.lower 83,1),(.lower 85,1),(.lower 86,1),(.lower 89,1),(.lower 90,1),
  (.lower 92,1),(.present 95,60),(.lower 99,1),(.lower 101,1),(.lower 102,1),
  (.lower 105,1),(.lower 106,1),(.lower 108,2),(.present 111,60),(.lower 113,1),
  (.lower 114,1),(.lower 116,1),(.present 119,60),(.lower 120,1),(.present 123,60),
  (.present 125,60),(.present 126,60),(.present 127,84)
]
private theorem reg14C1K1OrdL0Valid : checkReg14Valid 1 1 reg14C1K1OrdL0Yes reg14C1K1OrdL0No reg14C1K1OrdL0Rows = true := by decide
private theorem reg14C1K1OrdL0Off : reg14CertOffset reg14C1K1OrdL0Rows<(12:ℤ) := by decide
private theorem reg14C1K1OrdL0Coeff : checkReg14Coeff reg14C1K1OrdL0Rows 12 reg14OrdScore 128 = true := by decide
theorem reg14_c1_k1_ord
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 1 1 S)
    (hYes0 : ∀ S, P S → reg14C1K1OrdYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C1K1OrdNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 1 ↔ i.val < 1) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14OrdScore a) = ∑ a ∈ S, reg14OrdScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14OrdScore a := by
  have _ := hSym
  refine reg14_linear_certificate 1 1 S reg14C1K1OrdL0Yes reg14C1K1OrdL0No reg14OrdScore reg14C1K1OrdL0Rows 12
    (hHyp S hP) ?_ ?_ reg14C1K1OrdL0Valid (by decide) reg14C1K1OrdL0Off reg14C1K1OrdL0Coeff
  · intro a ha
    have hsub : ∀ x ∈ reg14C1K1OrdL0Yes, x ∈ reg14C1K1OrdYes0 := by decide
    exact hYes0 S hP (hsub a ha)
  · intro a ha aS
    have hsub : ∀ x ∈ reg14C1K1OrdL0No, x ∈ reg14C1K1OrdNo0 := by decide
    exact disjoint_left.mp (hNo0 S hP) (hsub a ha) aS

def reg14C1K1IntYes0 : Finset ℕ := {0,1,63,95,111,119,123,125,126,127}
def reg14C1K1IntNo0 : Finset ℕ := {2,4,8,16,32,64}
private def reg14C1K1IntL0Yes : List ℕ := [0,1,63,95,111,119,123,125,126,127]
private def reg14C1K1IntL0No : List ℕ := [2,4,8,16,32,64]
private def reg14C1K1IntL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 14,1),(.join 1 38,1),(.join 1 50,1),(.join 1 70,1),(.join 1 76,1),
  (.join 1 80,1),(.join 1 84,1),(.join 1 98,1),(.join 1 104,1),(.join 3 76,6),
  (.join 3 80,1),(.join 3 84,2),(.join 3 104,2),(.join 5 19,1),(.join 5 50,3),
  (.join 5 112,7),(.join 6 24,1),(.join 6 40,1),(.join 6 48,1),(.join 6 56,1),
  (.join 6 73,2),(.join 6 96,1),(.join 6 104,4),(.join 7 24,4),(.join 7 97,2),
  (.join 9 19,1),(.join 9 22,3),(.join 9 35,1),(.join 9 36,1),(.join 9 38,3),
  (.join 9 49,1),(.join 9 80,1),(.join 10 48,1),(.join 10 81,6),(.join 10 84,4),
  (.join 11 48,6),(.join 11 65,1),(.join 12 49,3),(.join 12 50,3),(.join 12 66,1),
  (.join 12 98,4),(.join 13 17,1),(.join 13 19,1),(.join 13 49,4),(.join 13 97,2),
  (.join 14 33,6),(.join 14 80,1),(.join 17 36,1),(.join 17 70,6),(.join 17 96,1),
  (.join 17 98,2),(.join 18 41,3),(.join 18 72,1),(.join 18 100,7),(.join 19 96,4),
  (.join 20 35,1),(.join 20 40,1),(.join 20 42,2),(.join 20 66,1),(.join 20 72,1),
  (.join 20 74,5),(.join 21 34,3),(.join 21 35,2),(.join 21 66,1),(.join 21 73,2),
  (.join 22 72,4),(.join 24 67,3),(.join 24 97,3),(.join 25 69,7),(.join 26 36,7),
  (.join 28 33,2),(.join 28 96,5),(.join 33 68,1),(.join 33 74,2),(.join 34 72,1),
  (.join 34 80,1),(.join 34 88,6),(.join 35 68,1),(.join 35 81,2),(.join 36 80,1),
  (.join 36 88,1),(.join 37 66,5),(.join 37 80,2),(.join 38 80,3),(.join 40 68,1),
  (.join 40 80,1),(.join 40 82,7),(.join 41 67,4),(.join 42 68,5),(.join 44 65,7),
  (.join 48 73,3),(.join 52 66,3),(.join 52 72,4),(.join 56 65,3),(.join 56 68,3),
  (.c5Ge 0 6,4),(.upper 0,7),(.upper 1,2),(.absent 2,11),(.absent 4,11),
  (.upper 7,1),(.absent 8,11),(.lower 13,1),(.lower 14,1),(.absent 16,11),
  (.lower 21,1),(.lower 31,1),(.absent 32,11),(.lower 49,1),(.present 63,29),
  (.absent 64,11),(.lower 79,1),(.lower 80,1),(.upper 94,1),(.present 95,29),
  (.lower 103,1),(.lower 107,1),(.present 111,29),(.lower 115,1),(.present 119,29),
  (.present 123,29),(.present 125,29),(.present 126,29),(.present 127,49)
]
private theorem reg14C1K1IntL0Valid : checkReg14Valid 1 1 reg14C1K1IntL0Yes reg14C1K1IntL0No reg14C1K1IntL0Rows = true := by decide
private theorem reg14C1K1IntL0Off : reg14CertOffset reg14C1K1IntL0Rows<(1:ℤ) := by decide
private theorem reg14C1K1IntL0Coeff : checkReg14Coeff reg14C1K1IntL0Rows 1 reg14IntScore 128 = true := by decide
theorem reg14_c1_k1_int
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 1 1 S)
    (hYes0 : ∀ S, P S → reg14C1K1IntYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C1K1IntNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 1 ↔ i.val < 1) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14IntScore a) = ∑ a ∈ S, reg14IntScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14IntScore a := by
  have _ := hSym
  refine reg14_linear_certificate 1 1 S reg14C1K1IntL0Yes reg14C1K1IntL0No reg14IntScore reg14C1K1IntL0Rows 1
    (hHyp S hP) ?_ ?_ reg14C1K1IntL0Valid (by decide) reg14C1K1IntL0Off reg14C1K1IntL0Coeff
  · intro a ha
    have hsub : ∀ x ∈ reg14C1K1IntL0Yes, x ∈ reg14C1K1IntYes0 := by decide
    exact hYes0 S hP (hsub a ha)
  · intro a ha aS
    have hsub : ∀ x ∈ reg14C1K1IntL0No, x ∈ reg14C1K1IntNo0 := by decide
    exact disjoint_left.mp (hNo0 S hP) (hsub a ha) aS

def reg14C1K2OrdYes0 : Finset ℕ := {0,1,2,3,63,95,111,119,123,125,126,127}
def reg14C1K2OrdNo0 : Finset ℕ := {4,8,16,32,64}
private def reg14C1K2OrdOrb0 : Finset ℕ := {12,20,24,36,40,48,68,72,80,96}
private theorem reg14C1K2OrdOrb0_spec :
    ∀ x ∈ reg14C1K2OrdOrb0, x < 128 ∧ popIn 2 x = 0 ∧ popOut 2 x = 2 := by decide
private def reg14C1K2OrdL0Yes : List ℕ := [0,1,2,3,12,13,14,15,48,49,50,51,60,61,62,63,95,111,119,123,125,126,127]
private def reg14C1K2OrdL0No : List ℕ := [4,8,16,32,64]
private def reg14C1K2OrdL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 2 21,2),(.join 3 40,2),(.join 3 44,2),(.join 3 52,1),(.join 3 56,2),
  (.join 3 76,1),(.join 3 88,1),(.join 3 112,2),(.join 5 24,2),(.join 5 50,4),
  (.join 6 40,2),(.join 6 48,2),(.join 6 65,1),(.join 7 28,1),(.join 7 48,1),
  (.join 9 18,2),(.join 9 36,1),(.join 9 48,1),(.join 10 37,4),(.join 10 97,2),
  (.join 11 48,2),(.join 12 18,2),(.join 12 19,2),(.join 12 82,2),(.join 12 96,1),
  (.join 12 98,5),(.join 13 18,2),(.join 13 40,1),(.join 13 80,5),(.join 13 96,4),
  (.join 14 65,1),(.join 14 73,1),(.join 14 80,1),(.join 15 20,1),(.join 17 42,2),
  (.join 17 70,2),(.join 17 71,1),(.join 17 100,1),(.join 20 33,2),(.join 20 76,1),
  (.join 20 113,2),(.join 22 72,1),(.join 22 74,1),(.join 24 75,1),(.join 24 114,3),
  (.join 25 83,1),(.join 26 34,2),(.join 28 96,1),(.join 33 36,3),(.join 33 71,1),
  (.join 34 66,3),(.join 35 36,2),(.join 36 73,1),(.join 37 99,1),(.join 38 65,2),
  (.join 40 88,1),(.join 41 48,1),(.join 41 67,1),(.join 48 65,2),(.join 48 66,3),
  (.join 48 69,2),(.join 48 74,1),(.join 49 72,4),(.join 50 68,3),(.join 50 81,2),
  (.join 50 84,2),(.join 52 100,1),(.join 60 68,3),(.join 60 104,2),(.c4Ge 6 8,1),
  (.xy45 6 0,1),(.xy45 6 1,1),(.upper 0,14),(.upper 1,10),(.upper 2,8),
  (.present 3,5),(.absent 4,10),(.upper 6,1),(.absent 8,10),(.upper 9,2),
  (.present 12,6),(.present 13,10),(.present 14,1),(.present 15,3),(.absent 16,10),
  (.upper 25,1),(.absent 32,10),(.upper 34,1),(.lower 36,1),(.present 48,9),
  (.present 49,2),(.present 50,9),(.present 51,2),(.present 60,7),(.present 61,6),
  (.present 62,6),(.present 63,10),(.absent 64,10),(.upper 67,1),(.upper 72,1),
  (.lower 79,1),(.lower 87,1),(.lower 91,1),(.present 95,10),(.lower 107,1),
  (.present 111,10),(.present 119,10),(.lower 121,1),(.lower 122,1),(.present 123,10),
  (.present 125,10),(.present 126,10),(.present 127,14)
]
private theorem reg14C1K2OrdL0Valid : checkReg14Valid 1 2 reg14C1K2OrdL0Yes reg14C1K2OrdL0No reg14C1K2OrdL0Rows = true := by decide
private theorem reg14C1K2OrdL0Off : reg14CertOffset reg14C1K2OrdL0Rows<(2:ℤ) := by decide
private theorem reg14C1K2OrdL0Coeff : checkReg14Coeff reg14C1K2OrdL0Rows 2 reg14OrdScore 128 = true := by decide
private def reg14C1K2OrdL1Yes : List ℕ := [0,1,2,3,12,13,14,15,63,80,81,82,83,92,93,94,95,111,119,123,125,126,127]
private def reg14C1K2OrdL1No : List ℕ := [4,8,16,32,48,64]
private def reg14C1K2OrdL1Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 102,2),(.join 2 24,2),(.join 2 25,2),(.join 2 76,2),(.join 3 28,2),
  (.join 3 52,2),(.join 3 88,2),(.join 3 100,2),(.join 5 24,2),(.join 5 51,2),
  (.join 5 112,2),(.join 6 81,4),(.join 6 104,2),(.join 7 24,2),(.join 9 68,1),
  (.join 9 80,1),(.join 9 82,4),(.join 10 65,2),(.join 10 70,1),(.join 10 80,2),
  (.join 10 99,1),(.join 11 20,2),(.join 12 49,2),(.join 12 50,1),(.join 12 54,1),
  (.join 12 65,1),(.join 12 97,2),(.join 13 34,4),(.join 13 56,2),(.join 13 96,4),
  (.join 14 20,2),(.join 14 96,1),(.join 15 72,6),(.join 17 39,2),(.join 17 44,2),
  (.join 17 73,1),(.join 17 98,1),(.join 18 21,2),(.join 18 68,2),(.join 18 106,2),
  (.join 19 98,1),(.join 20 42,2),(.join 22 65,2),(.join 26 33,4),(.join 33 84,2),
  (.join 34 84,2),(.join 35 80,2),(.join 36 82,1),(.join 36 92,5),(.join 37 80,2),
  (.join 38 80,2),(.join 40 81,6),(.join 41 67,2),(.join 43 65,2),(.join 46 66,1),
  (.join 50 72,1),(.join 58 80,1),(.join 66 69,2),(.join 68 80,1),(.join 68 81,2),
  (.join 73 78,1),(.join 74 114,2),(.join 92 96,1),(.c4Ge 5 8,2),(.xy45 5 1,2),
  (.upper 0,14),(.upper 1,8),(.upper 2,4),(.present 3,2),(.absent 4,10),
  (.absent 8,10),(.present 12,1),(.present 13,8),(.present 14,1),(.present 15,8),
  (.absent 16,10),(.upper 19,1),(.absent 32,10),(.upper 46,1),(.absent 48,6),
  (.upper 54,1),(.upper 55,2),(.upper 58,1),(.present 63,10),(.absent 64,10),
  (.lower 65,1),(.upper 66,3),(.upper 70,1),(.lower 72,1),(.upper 79,1),
  (.present 80,5),(.present 81,10),(.present 82,3),(.present 83,2),(.lower 84,1),
  (.present 92,8),(.present 93,6),(.present 94,6),(.present 95,10),(.upper 99,1),
  (.upper 107,1),(.present 111,10),(.upper 118,1),(.present 119,10),(.upper 122,2),
  (.present 123,10),(.present 125,10),(.present 126,10),(.present 127,14)
]
private theorem reg14C1K2OrdL1Valid : checkReg14Valid 1 2 reg14C1K2OrdL1Yes reg14C1K2OrdL1No reg14C1K2OrdL1Rows = true := by decide
private theorem reg14C1K2OrdL1Off : reg14CertOffset reg14C1K2OrdL1Rows<(2:ℤ) := by decide
private theorem reg14C1K2OrdL1Coeff : checkReg14Coeff reg14C1K2OrdL1Rows 2 reg14OrdScore 128 = true := by decide
private def reg14C1K2OrdL2Yes : List ℕ := [0,1,2,3,12,13,14,15,63,95,96,97,98,99,108,109,110,111,119,123,125,126,127]
private def reg14C1K2OrdL2No : List ℕ := [4,8,16,32,48,64,80]
private def reg14C1K2OrdL2Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 42,1),(.join 3 72,1),(.join 5 98,2),(.join 6 81,1),(.join 7 65,1),
  (.join 9 98,2),(.join 9 113,1),(.join 10 84,1),(.join 10 97,1),(.join 10 112,1),
  (.join 11 83,1),(.join 12 33,1),(.join 12 34,1),(.join 12 35,1),(.join 12 49,1),
  (.join 12 82,1),(.join 13 18,1),(.join 13 66,3),(.join 14 33,1),(.join 15 40,1),
  (.join 17 76,1),(.join 17 98,1),(.join 17 100,1),(.join 18 44,1),(.join 19 40,1),
  (.join 20 96,1),(.join 20 98,2),(.join 21 96,1),(.join 22 67,1),(.join 23 36,1),
  (.join 24 97,1),(.join 24 108,2),(.join 25 68,1),(.join 26 36,1),(.join 27 65,1),
  (.join 28 72,1),(.join 33 38,1),(.join 34 104,1),(.join 36 98,1),(.join 41 98,1),
  (.join 50 72,1),(.join 51 65,1),(.join 52 108,1),(.join 56 96,1),(.join 68 74,1),
  (.join 68 97,1),(.join 70 97,1),(.join 72 97,1),(.join 88 97,1),(.xy45 4 0,1),
  (.xy45 4 1,1),(.upper 0,7),(.upper 1,4),(.upper 2,5),(.upper 3,2),
  (.absent 4,5),(.upper 5,1),(.upper 6,2),(.absent 8,5),(.present 12,2),
  (.present 13,3),(.present 15,2),(.absent 16,5),(.upper 18,1),(.absent 32,5),
  (.upper 34,1),(.upper 37,1),(.upper 40,1),(.absent 48,3),(.lower 60,1),
  (.lower 61,1),(.present 63,5),(.absent 64,5),(.upper 69,1),(.lower 72,1),
  (.upper 73,1),(.lower 77,1),(.absent 80,3),(.upper 87,1),(.upper 91,1),
  (.present 95,5),(.present 97,5),(.present 98,8),(.present 99,1),(.upper 107,1),
  (.present 108,4),(.present 109,3),(.present 110,3),(.present 111,5),(.lower 113,1),
  (.upper 115,1),(.present 119,5),(.upper 121,1),(.present 123,5),(.present 125,5),
  (.present 126,5),(.present 127,7)
]
private theorem reg14C1K2OrdL2Valid : checkReg14Valid 1 2 reg14C1K2OrdL2Yes reg14C1K2OrdL2No reg14C1K2OrdL2Rows = true := by decide
private theorem reg14C1K2OrdL2Off : reg14CertOffset reg14C1K2OrdL2Rows<(1:ℤ) := by decide
private theorem reg14C1K2OrdL2Coeff : checkReg14Coeff reg14C1K2OrdL2Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C1K2OrdL3Yes : List ℕ := [0,1,2,3,12,13,14,15,17,19,29,31,63,95,111,119,123,125,126,127]
private def reg14C1K2OrdL3No : List ℕ := [4,8,16,32,48,64,80,96]
private def reg14C1K2OrdL3Rows : List (Reg14MaskRow×ℕ) := [
  (.join 3 20,2),(.join 3 52,1),(.join 3 88,2),(.join 5 42,1),(.join 5 99,2),
  (.join 5 112,2),(.join 5 113,1),(.join 6 24,2),(.join 6 114,2),(.join 9 19,2),
  (.join 9 34,1),(.join 9 37,1),(.join 10 97,1),(.join 11 51,1),(.join 11 78,1),
  (.join 11 90,1),(.join 12 34,1),(.join 12 35,2),(.join 12 67,2),(.join 12 82,2),
  (.join 12 98,2),(.join 12 101,1),(.join 12 102,1),(.join 12 116,1),(.join 13 34,1),
  (.join 13 66,3),(.join 14 52,1),(.join 17 36,1),(.join 17 38,2),(.join 17 99,1),
  (.join 17 100,1),(.join 17 104,2),(.join 18 40,1),(.join 18 41,1),(.join 18 44,2),
  (.join 18 102,1),(.join 18 106,1),(.join 19 37,1),(.join 19 40,1),(.join 19 68,3),
  (.join 19 72,2),(.join 20 34,1),(.join 20 74,2),(.join 20 97,1),(.join 21 66,2),
  (.join 22 40,2),(.join 24 33,1),(.join 24 36,2),(.join 24 70,1),(.join 25 83,1),
  (.join 25 105,1),(.join 26 43,1),(.join 26 106,1),(.join 28 86,1),(.join 28 100,1),
  (.join 29 33,5),(.join 29 65,6),(.join 34 76,1),(.join 34 81,2),(.join 34 84,1),
  (.join 36 73,2),(.join 36 84,1),(.join 39 71,1),(.join 40 69,2),(.join 40 75,1),
  (.join 41 66,1),(.join 42 70,1),(.join 49 72,2),(.join 50 72,2),(.join 52 76,1),
  (.join 56 68,2),(.c4Ge 6 8,2),(.xy45 5 0,1),(.xy45 5 1,1),(.xy45 6 1,1),
  (.upper 0,14),(.upper 1,10),(.upper 2,10),(.upper 3,1),(.absent 4,10),
  (.upper 6,2),(.upper 7,2),(.absent 8,10),(.upper 9,2),(.upper 10,5),
  (.lower 11,1),(.present 12,6),(.present 13,2),(.upper 14,1),(.present 15,2),
  (.absent 16,10),(.present 17,1),(.present 19,7),(.present 29,13),(.present 31,6),
  (.absent 32,10),(.lower 34,2),(.lower 39,1),(.lower 40,1),(.absent 48,6),
  (.lower 51,1),(.lower 52,1),(.present 63,10),(.absent 64,10),(.upper 68,1),
  (.upper 79,1),(.absent 80,6),(.upper 91,1),(.upper 94,1),(.present 95,10),
  (.absent 96,6),(.upper 110,1),(.present 111,10),(.present 119,10),(.present 123,10),
  (.lower 124,1),(.present 125,10),(.present 126,10),(.present 127,14)
]
private theorem reg14C1K2OrdL3Valid : checkReg14Valid 1 2 reg14C1K2OrdL3Yes reg14C1K2OrdL3No reg14C1K2OrdL3Rows = true := by decide
private theorem reg14C1K2OrdL3Off : reg14CertOffset reg14C1K2OrdL3Rows<(2:ℤ) := by decide
private theorem reg14C1K2OrdL3Coeff : checkReg14Coeff reg14C1K2OrdL3Rows 2 reg14OrdScore 128 = true := by decide
private def reg14C1K2OrdL4Yes : List ℕ := [0,1,2,3,12,13,14,15,63,95,111,119,123,125,126,127]
private def reg14C1K2OrdL4No : List ℕ := [4,8,16,17,32,48,64,80,96]
private def reg14C1K2OrdL4Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 24,4),(.join 1 34,3),(.join 1 114,1),(.join 3 36,4),(.join 3 76,2),
  (.join 3 84,1),(.join 3 104,3),(.join 5 44,6),(.join 5 56,3),(.join 5 73,4),
  (.join 5 82,3),(.join 5 113,3),(.join 6 18,6),(.join 6 74,5),(.join 6 82,1),
  (.join 6 98,2),(.join 7 21,2),(.join 7 66,4),(.join 9 18,2),(.join 9 20,3),
  (.join 9 66,4),(.join 9 100,4),(.join 9 112,5),(.join 10 20,6),(.join 10 33,4),
  (.join 10 112,1),(.join 11 70,3),(.join 12 34,4),(.join 12 81,6),(.join 12 82,1),
  (.join 12 88,1),(.join 12 97,1),(.join 12 116,2),(.join 12 120,2),(.join 13 18,6),
  (.join 13 34,6),(.join 13 56,3),(.join 13 100,2),(.join 18 35,3),(.join 19 40,6),
  (.join 20 74,1),(.join 20 97,5),(.join 20 98,3),(.join 21 67,1),(.join 21 72,3),
  (.join 22 35,6),(.join 22 40,6),(.join 24 33,8),(.join 24 69,6),(.join 25 36,6),
  (.join 25 68,1),(.join 25 104,3),(.join 26 65,5),(.join 26 66,1),(.join 28 33,4),
  (.join 28 45,2),(.join 29 65,1),(.join 30 66,4),(.join 33 66,1),(.join 33 72,1),
  (.join 34 72,2),(.join 34 73,2),(.join 36 72,2),(.join 36 88,5),(.join 37 65,1),
  (.join 37 72,4),(.join 38 67,5),(.join 38 82,1),(.join 40 82,1),(.join 40 84,5),
  (.join 41 68,6),(.join 42 68,5),(.join 42 70,1),(.join 49 68,6),(.join 50 70,2),
  (.join 50 72,4),(.join 51 66,4),(.join 52 65,2),(.join 52 76,4),(.join 57 65,8),
  (.c4Ge 4 8,4),(.c4Ge 5 8,2),(.c4Ge 6 8,1),(.c5Ge 1 6,12),(.xy45 6 0,1),
  (.upper 0,42),(.upper 1,22),(.upper 2,30),(.upper 3,8),(.absent 4,30),
  (.lower 5,1),(.upper 6,4),(.absent 8,30),(.upper 10,7),(.upper 11,3),
  (.upper 12,1),(.present 13,11),(.upper 14,6),(.present 15,6),(.absent 16,30),
  (.absent 17,18),(.upper 18,1),(.absent 32,30),(.upper 34,1),(.upper 36,1),
  (.upper 37,1),(.absent 48,18),(.lower 51,1),(.present 63,30),(.absent 64,30),
  (.upper 65,1),(.upper 72,2),(.absent 80,18),(.lower 82,1),(.present 95,30),
  (.absent 96,18),(.upper 98,1),(.lower 99,1),(.lower 101,1),(.lower 102,1),
  (.lower 105,1),(.lower 106,1),(.lower 108,1),(.present 111,30),(.lower 113,1),
  (.lower 116,1),(.lower 117,1),(.present 119,30),(.lower 120,1),(.lower 121,1),
  (.present 123,30),(.present 125,30),(.present 126,30),(.present 127,42)
]
private theorem reg14C1K2OrdL4Valid : checkReg14Valid 1 2 reg14C1K2OrdL4Yes reg14C1K2OrdL4No reg14C1K2OrdL4Rows = true := by decide
private theorem reg14C1K2OrdL4Off : reg14CertOffset reg14C1K2OrdL4Rows<(6:ℤ) := by decide
private theorem reg14C1K2OrdL4Coeff : checkReg14Coeff reg14C1K2OrdL4Rows 6 reg14OrdScore 128 = true := by decide
private def reg14C1K2OrdL5Yes : List ℕ := [0,1,2,3,63,95,111,119,123,125,126,127]
private def reg14C1K2OrdL5No : List ℕ := [4,8,12,16,20,24,32,36,40,48,64,68,72,80,96]
private def reg14C1K2OrdL5Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 22,1),(.join 1 26,1),(.join 1 70,1),(.join 3 44,1),(.join 3 104,1),
  (.join 5 10,1),(.join 5 56,1),(.join 6 18,1),(.join 6 33,1),(.join 6 81,1),
  (.join 6 112,1),(.join 7 25,1),(.join 9 82,1),(.join 9 100,1),(.join 9 101,1),
  (.join 10 35,1),(.join 10 52,1),(.join 13 66,1),(.join 14 98,1),(.join 17 34,1),
  (.join 17 38,1),(.join 17 76,1),(.join 18 41,1),(.join 18 66,1),(.join 19 66,1),
  (.join 21 97,1),(.join 22 74,1),(.join 28 33,1),(.join 33 84,1),(.join 33 88,1),
  (.join 34 65,1),(.join 34 69,1),(.join 37 65,1),(.join 42 82,1),(.join 49 73,1),
  (.join 50 67,1),(.c5Ge 1 6,1),(.nxy45 1 0,1),(.nxy45 0 1,1),(.upper 0,7),
  (.upper 1,2),(.upper 2,5),(.upper 3,1),(.absent 4,5),(.upper 5,1),
  (.lower 6,1),(.absent 8,5),(.upper 11,1),(.absent 12,3),(.absent 16,5),
  (.absent 20,3),(.absent 24,3),(.lower 31,1),(.absent 32,5),(.lower 33,1),
  (.absent 36,3),(.absent 40,3),(.lower 47,1),(.absent 48,3),(.lower 55,1),
  (.lower 59,1),(.lower 60,1),(.present 63,5),(.absent 64,5),(.upper 65,1),
  (.absent 68,3),(.absent 72,3),(.lower 75,1),(.lower 79,1),(.absent 80,3),
  (.lower 87,1),(.lower 91,1),(.lower 92,1),(.lower 93,1),(.present 95,5),
  (.absent 96,3),(.lower 103,1),(.lower 107,1),(.lower 108,1),(.present 111,5),
  (.lower 115,1),(.lower 116,1),(.present 119,5),(.lower 120,1),(.present 123,5),
  (.lower 124,3),(.present 125,5),(.present 126,5),(.present 127,7)
]
private theorem reg14C1K2OrdL5Valid : checkReg14Valid 1 2 reg14C1K2OrdL5Yes reg14C1K2OrdL5No reg14C1K2OrdL5Rows = true := by decide
private theorem reg14C1K2OrdL5Off : reg14CertOffset reg14C1K2OrdL5Rows<(1:ℤ) := by decide
private theorem reg14C1K2OrdL5Coeff : checkReg14Coeff reg14C1K2OrdL5Rows 1 reg14OrdScore 128 = true := by decide
theorem reg14_c1_k2_ord
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 1 2 S)
    (hYes0 : ∀ S, P S → reg14C1K2OrdYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C1K2OrdNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 2 ↔ i.val < 2) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14OrdScore a) = ∑ a ∈ S, reg14OrdScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14OrdScore a := by
  have _ := hSym
  by_cases h_orb0 : ∃ x ∈ reg14C1K2OrdOrb0, x ∈ S
  · obtain ⟨x, hxOrb, hxS⟩ := h_orb0
    have hxSpec := reg14C1K2OrdOrb0_spec x hxOrb
    have hbSpec : 12 < 128 ∧ popIn 2 12 = 0 ∧ popOut 2 12 = 2 := by decide
    obtain ⟨p, hp, hpx⟩ := exists_block_perm 2 x 12 hxSpec.1 hbSpec.1 (hxSpec.2.1.trans hbSpec.2.1.symm) (hxSpec.2.2.trans hbSpec.2.2.symm)
    obtain ⟨hP_o0, hEqSum⟩ := hSym S p hp hP
    rw [← hEqSum]
    let S_o0 := S.image (maskPerm7 p)
    change 0 ≤ ∑ a ∈ S_o0, reg14OrdScore a
    have h_12_in : 12 ∈ S_o0 := hpx ▸ mem_image_of_mem (maskPerm7 p) hxS
    have h_u_0_13 : 13 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 12 h_12_in
    have h_u_0_14 : 14 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 12 h_12_in
    have h_u_0_15 : 15 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 3 (hYes0 S_o0 hP_o0 (by decide)) 12 h_12_in
    by_cases h_S_o0_48 : 48 ∈ S_o0
    ·
      have h_S_o0_u_48_49 : 49 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 48 h_S_o0_48
      have h_S_o0_u_48_50 : 50 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 48 h_S_o0_48
      have h_S_o0_u_48_51 : 51 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 3 (hYes0 S_o0 hP_o0 (by decide)) 48 h_S_o0_48
      have h_S_o0_u_48_60 : 60 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 h_12_in 48 h_S_o0_48
      have h_S_o0_u_48_61 : 61 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 13 h_u_0_13 48 h_S_o0_48
      have h_S_o0_u_48_62 : 62 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 14 h_u_0_14 48 h_S_o0_48
      refine reg14_linear_certificate 1 2 S_o0 reg14C1K2OrdL0Yes reg14C1K2OrdL0No reg14OrdScore reg14C1K2OrdL0Rows 2
        (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K2OrdL0Valid (by decide) reg14C1K2OrdL0Off reg14C1K2OrdL0Coeff
      · intro a ha
        by_cases hy0 : a ∈ reg14C1K2OrdYes0
        · exact hYes0 S_o0 hP_o0 hy0
        · have hcov : ∀ x ∈ reg14C1K2OrdL0Yes, x ∈ reg14C1K2OrdYes0 ∨ x ∈ ([12,13,14,15,48,49,50,51,60,61,62] : List ℕ) := by decide
          have hex : a ∈ ([12,13,14,15,48,49,50,51,60,61,62] : List ℕ) := (hcov a ha).resolve_left hy0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
          rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact h_12_in
          · exact h_u_0_13
          · exact h_u_0_14
          · exact h_u_0_15
          · exact h_S_o0_48
          · exact h_S_o0_u_48_49
          · exact h_S_o0_u_48_50
          · exact h_S_o0_u_48_51
          · exact h_S_o0_u_48_60
          · exact h_S_o0_u_48_61
          · exact h_S_o0_u_48_62
      · intro a ha aS
        have hsub : ∀ x ∈ reg14C1K2OrdL0No, x ∈ reg14C1K2OrdNo0 := by decide
        exact disjoint_left.mp (hNo0 S_o0 hP_o0) (hsub a ha) aS
    ·
      by_cases h_S_o0_80 : 80 ∈ S_o0
      ·
        have h_S_o0_u_80_81 : 81 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
        have h_S_o0_u_80_82 : 82 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
        have h_S_o0_u_80_83 : 83 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 3 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
        have h_S_o0_u_80_92 : 92 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 h_12_in 80 h_S_o0_80
        have h_S_o0_u_80_93 : 93 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 13 h_u_0_13 80 h_S_o0_80
        have h_S_o0_u_80_94 : 94 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 14 h_u_0_14 80 h_S_o0_80
        refine reg14_linear_certificate 1 2 S_o0 reg14C1K2OrdL1Yes reg14C1K2OrdL1No reg14OrdScore reg14C1K2OrdL1Rows 2
          (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K2OrdL1Valid (by decide) reg14C1K2OrdL1Off reg14C1K2OrdL1Coeff
        · intro a ha
          by_cases hy0 : a ∈ reg14C1K2OrdYes0
          · exact hYes0 S_o0 hP_o0 hy0
          · have hcov : ∀ x ∈ reg14C1K2OrdL1Yes, x ∈ reg14C1K2OrdYes0 ∨ x ∈ ([12,13,14,15,80,81,82,83,92,93,94] : List ℕ) := by decide
            have hex : a ∈ ([12,13,14,15,80,81,82,83,92,93,94] : List ℕ) := (hcov a ha).resolve_left hy0
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
            rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact h_12_in
            · exact h_u_0_13
            · exact h_u_0_14
            · exact h_u_0_15
            · exact h_S_o0_80
            · exact h_S_o0_u_80_81
            · exact h_S_o0_u_80_82
            · exact h_S_o0_u_80_83
            · exact h_S_o0_u_80_92
            · exact h_S_o0_u_80_93
            · exact h_S_o0_u_80_94
        · intro a ha aS
          by_cases hn0 : a ∈ reg14C1K2OrdNo0
          · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
          · have hcov : ∀ x ∈ reg14C1K2OrdL1No, x ∈ reg14C1K2OrdNo0 ∨ x ∈ ([48] : List ℕ) := by decide
            have hrem : a ∈ ([48] : List ℕ) := by have hm := hcov a ha; tauto
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
            subst a; exact h_S_o0_48 aS
      ·
        by_cases h_S_o0_96 : 96 ∈ S_o0
        ·
          have h_S_o0_u_96_97 : 97 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
          have h_S_o0_u_96_98 : 98 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
          have h_S_o0_u_96_99 : 99 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 3 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
          have h_S_o0_u_96_108 : 108 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 h_12_in 96 h_S_o0_96
          have h_S_o0_u_96_109 : 109 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 13 h_u_0_13 96 h_S_o0_96
          have h_S_o0_u_96_110 : 110 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 14 h_u_0_14 96 h_S_o0_96
          refine reg14_linear_certificate 1 2 S_o0 reg14C1K2OrdL2Yes reg14C1K2OrdL2No reg14OrdScore reg14C1K2OrdL2Rows 1
            (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K2OrdL2Valid (by decide) reg14C1K2OrdL2Off reg14C1K2OrdL2Coeff
          · intro a ha
            by_cases hy0 : a ∈ reg14C1K2OrdYes0
            · exact hYes0 S_o0 hP_o0 hy0
            · have hcov : ∀ x ∈ reg14C1K2OrdL2Yes, x ∈ reg14C1K2OrdYes0 ∨ x ∈ ([12,13,14,15,96,97,98,99,108,109,110] : List ℕ) := by decide
              have hex : a ∈ ([12,13,14,15,96,97,98,99,108,109,110] : List ℕ) := (hcov a ha).resolve_left hy0
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
              rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact h_12_in
              · exact h_u_0_13
              · exact h_u_0_14
              · exact h_u_0_15
              · exact h_S_o0_96
              · exact h_S_o0_u_96_97
              · exact h_S_o0_u_96_98
              · exact h_S_o0_u_96_99
              · exact h_S_o0_u_96_108
              · exact h_S_o0_u_96_109
              · exact h_S_o0_u_96_110
          · intro a ha aS
            by_cases hn0 : a ∈ reg14C1K2OrdNo0
            · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
            · have hcov : ∀ x ∈ reg14C1K2OrdL2No, x ∈ reg14C1K2OrdNo0 ∨ x ∈ ([48,80] : List ℕ) := by decide
              have hrem : a ∈ ([48,80] : List ℕ) := by have hm := hcov a ha; tauto
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
              rcases hrem with rfl|rfl
              · exact h_S_o0_48 aS
              · exact h_S_o0_80 aS
        ·
          by_cases h_S_o0_17 : 17 ∈ S_o0
          ·
            have h_S_o0_u_17_19 : 19 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 17 h_S_o0_17
            have h_S_o0_u_17_29 : 29 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 h_12_in 17 h_S_o0_17
            have h_S_o0_u_17_31 : 31 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 14 h_u_0_14 17 h_S_o0_17
            refine reg14_linear_certificate 1 2 S_o0 reg14C1K2OrdL3Yes reg14C1K2OrdL3No reg14OrdScore reg14C1K2OrdL3Rows 2
              (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K2OrdL3Valid (by decide) reg14C1K2OrdL3Off reg14C1K2OrdL3Coeff
            · intro a ha
              by_cases hy0 : a ∈ reg14C1K2OrdYes0
              · exact hYes0 S_o0 hP_o0 hy0
              · have hcov : ∀ x ∈ reg14C1K2OrdL3Yes, x ∈ reg14C1K2OrdYes0 ∨ x ∈ ([12,13,14,15,17,19,29,31] : List ℕ) := by decide
                have hex : a ∈ ([12,13,14,15,17,19,29,31] : List ℕ) := (hcov a ha).resolve_left hy0
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h_12_in
                · exact h_u_0_13
                · exact h_u_0_14
                · exact h_u_0_15
                · exact h_S_o0_17
                · exact h_S_o0_u_17_19
                · exact h_S_o0_u_17_29
                · exact h_S_o0_u_17_31
            · intro a ha aS
              by_cases hn0 : a ∈ reg14C1K2OrdNo0
              · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
              · have hcov : ∀ x ∈ reg14C1K2OrdL3No, x ∈ reg14C1K2OrdNo0 ∨ x ∈ ([48,80,96] : List ℕ) := by decide
                have hrem : a ∈ ([48,80,96] : List ℕ) := by have hm := hcov a ha; tauto
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                rcases hrem with rfl|rfl|rfl
                · exact h_S_o0_48 aS
                · exact h_S_o0_80 aS
                · exact h_S_o0_96 aS
          ·
            refine reg14_linear_certificate 1 2 S_o0 reg14C1K2OrdL4Yes reg14C1K2OrdL4No reg14OrdScore reg14C1K2OrdL4Rows 6
              (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K2OrdL4Valid (by decide) reg14C1K2OrdL4Off reg14C1K2OrdL4Coeff
            · intro a ha
              by_cases hy0 : a ∈ reg14C1K2OrdYes0
              · exact hYes0 S_o0 hP_o0 hy0
              · have hcov : ∀ x ∈ reg14C1K2OrdL4Yes, x ∈ reg14C1K2OrdYes0 ∨ x ∈ ([12,13,14,15] : List ℕ) := by decide
                have hex : a ∈ ([12,13,14,15] : List ℕ) := (hcov a ha).resolve_left hy0
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                rcases hex with rfl|rfl|rfl|rfl
                · exact h_12_in
                · exact h_u_0_13
                · exact h_u_0_14
                · exact h_u_0_15
            · intro a ha aS
              by_cases hn0 : a ∈ reg14C1K2OrdNo0
              · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
              · have hcov : ∀ x ∈ reg14C1K2OrdL4No, x ∈ reg14C1K2OrdNo0 ∨ x ∈ ([17,48,80,96] : List ℕ) := by decide
                have hrem : a ∈ ([17,48,80,96] : List ℕ) := by have hm := hcov a ha; tauto
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                rcases hrem with rfl|rfl|rfl|rfl
                · exact h_S_o0_17 aS
                · exact h_S_o0_48 aS
                · exact h_S_o0_80 aS
                · exact h_S_o0_96 aS
  · have hDisjOrb0 : Disjoint reg14C1K2OrdOrb0 S := by
      refine disjoint_left.mpr (fun x hx hS => h_orb0 ⟨x, hx, hS⟩)
    refine reg14_linear_certificate 1 2 S reg14C1K2OrdL5Yes reg14C1K2OrdL5No reg14OrdScore reg14C1K2OrdL5Rows 1
      (hHyp S hP) ?_ ?_ reg14C1K2OrdL5Valid (by decide) reg14C1K2OrdL5Off reg14C1K2OrdL5Coeff
    · intro a ha
      have hsub : ∀ x ∈ reg14C1K2OrdL5Yes, x ∈ reg14C1K2OrdYes0 := by decide
      exact hYes0 S hP (hsub a ha)
    · intro a ha aS
      by_cases hn0 : a ∈ reg14C1K2OrdNo0
      · exact disjoint_left.mp (hNo0 S hP) hn0 aS
      · by_cases horb0 : a ∈ reg14C1K2OrdOrb0
        · exact disjoint_left.mp hDisjOrb0 horb0 aS
        · exfalso
          have hcov : ∀ x ∈ reg14C1K2OrdL5No, x ∈ reg14C1K2OrdNo0 ∨ x ∈ reg14C1K2OrdOrb0 := by decide
          have hm := hcov a ha; tauto

def reg14C1K2IntYes0 : Finset ℕ := {0,1,2,3,63,95,111,119,123,125,126,127}
def reg14C1K2IntNo0 : Finset ℕ := {4,8,16,32,64}
private def reg14C1K2IntL0Yes : List ℕ := [0,1,2,3,63,95,111,119,123,125,126,127]
private def reg14C1K2IntL0No : List ℕ := [4,8,16,32,64]
private def reg14C1K2IntL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 2 21,1),(.join 2 84,1),(.join 2 97,1),(.join 3 28,3),(.join 3 52,1),
  (.join 3 56,5),(.join 3 68,1),(.join 3 76,4),(.join 3 88,5),(.join 3 112,7),
  (.join 5 40,1),(.join 5 82,2),(.join 5 88,2),(.join 5 98,6),(.join 6 9,1),
  (.join 6 25,2),(.join 6 72,1),(.join 6 73,2),(.join 6 81,2),(.join 6 104,3),
  (.join 7 35,3),(.join 7 81,4),(.join 9 18,1),(.join 9 21,1),(.join 9 33,3),
  (.join 9 49,1),(.join 9 52,4),(.join 9 81,1),(.join 10 21,4),(.join 10 33,1),
  (.join 10 36,1),(.join 10 39,2),(.join 10 98,1),(.join 10 102,2),(.join 11 49,3),
  (.join 11 66,1),(.join 11 69,3),(.join 12 18,1),(.join 12 49,3),(.join 12 65,1),
  (.join 12 80,1),(.join 12 97,5),(.join 13 34,5),(.join 13 35,2),(.join 14 48,2),
  (.join 14 82,5),(.join 17 34,1),(.join 17 36,1),(.join 17 65,3),(.join 17 66,1),
  (.join 17 68,1),(.join 17 97,1),(.join 17 104,4),(.join 18 40,1),(.join 18 44,7),
  (.join 18 72,1),(.join 19 37,5),(.join 19 69,1),(.join 20 73,4),(.join 20 74,7),
  (.join 21 40,1),(.join 22 34,1),(.join 22 35,2),(.join 22 40,4),(.join 24 36,1),
  (.join 24 67,2),(.join 24 96,1),(.join 24 100,7),(.join 25 37,2),(.join 25 96,3),
  (.join 26 65,2),(.join 26 96,5),(.join 28 65,3),(.join 28 96,2),(.join 33 68,1),
  (.join 33 84,6),(.join 34 68,3),(.join 34 80,1),(.join 36 67,3),(.join 36 73,1),
  (.join 36 80,1),(.join 36 81,4),(.join 38 72,7),(.join 40 68,1),(.join 40 69,3),
  (.join 41 65,1),(.join 41 66,9),(.join 41 80,1),(.join 42 80,7),(.join 48 67,2),
  (.join 48 70,5),(.join 48 76,3),(.join 50 68,5),(.join 50 70,2),(.join 52 72,2),
  (.join 56 65,2),(.c5Ge 0 6,3),(.c5Ge 1 6,1),(.upper 0,7),(.upper 1,11),
  (.upper 2,8),(.present 3,15),(.absent 4,11),(.absent 8,11),(.lower 9,1),
  (.absent 16,11),(.lower 17,1),(.upper 19,1),(.lower 28,1),(.absent 32,11),
  (.lower 36,1),(.lower 41,1),(.lower 48,1),(.lower 55,1),(.lower 59,1),
  (.upper 62,1),(.present 63,29),(.absent 64,11),(.lower 65,1),(.lower 68,1),
  (.lower 81,1),(.lower 93,1),(.present 95,29),(.lower 109,1),(.present 111,29),
  (.present 119,29),(.present 123,29),(.upper 124,1),(.present 125,29),(.present 126,29),
  (.present 127,49)
]
private theorem reg14C1K2IntL0Valid : checkReg14Valid 1 2 reg14C1K2IntL0Yes reg14C1K2IntL0No reg14C1K2IntL0Rows = true := by decide
private theorem reg14C1K2IntL0Off : reg14CertOffset reg14C1K2IntL0Rows<(1:ℤ) := by decide
private theorem reg14C1K2IntL0Coeff : checkReg14Coeff reg14C1K2IntL0Rows 1 reg14IntScore 128 = true := by decide
theorem reg14_c1_k2_int
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 1 2 S)
    (hYes0 : ∀ S, P S → reg14C1K2IntYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C1K2IntNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 2 ↔ i.val < 2) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14IntScore a) = ∑ a ∈ S, reg14IntScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14IntScore a := by
  have _ := hSym
  refine reg14_linear_certificate 1 2 S reg14C1K2IntL0Yes reg14C1K2IntL0No reg14IntScore reg14C1K2IntL0Rows 1
    (hHyp S hP) ?_ ?_ reg14C1K2IntL0Valid (by decide) reg14C1K2IntL0Off reg14C1K2IntL0Coeff
  · intro a ha
    have hsub : ∀ x ∈ reg14C1K2IntL0Yes, x ∈ reg14C1K2IntYes0 := by decide
    exact hYes0 S hP (hsub a ha)
  · intro a ha aS
    have hsub : ∀ x ∈ reg14C1K2IntL0No, x ∈ reg14C1K2IntNo0 := by decide
    exact disjoint_left.mp (hNo0 S hP) (hsub a ha) aS

def reg14C1K3OrdYes0 : Finset ℕ := {0,1,2,3,4,5,6,7,63,95,111,119,123,125,126,127}
def reg14C1K3OrdNo0 : Finset ℕ := {8,16,32,64}
private def reg14C1K3OrdOrb0 : Finset ℕ := {24,40,48,72,80,96}
private theorem reg14C1K3OrdOrb0_spec :
    ∀ x ∈ reg14C1K3OrdOrb0, x < 128 ∧ popIn 3 x = 0 ∧ popOut 3 x = 2 := by decide
private def reg14C1K3OrdL0Yes : List ℕ := [0,1,2,3,4,5,6,7,9,11,13,15,63,95,96,97,98,99,100,101,102,103,105,107,109,111,119,123,125,126,127]
private def reg14C1K3OrdL0No : List ℕ := [8,16,32,64]
private def reg14C1K3OrdL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 54,1),(.join 1 120,1),(.join 3 44,1),(.join 3 56,1),(.join 3 68,2),
  (.join 3 72,2),(.join 3 112,2),(.join 4 35,2),(.join 5 82,2),(.join 5 88,1),
  (.join 6 40,1),(.join 6 104,2),(.join 9 20,2),(.join 9 68,2),(.join 9 80,1),
  (.join 9 83,2),(.join 10 21,2),(.join 10 68,2),(.join 11 20,1),(.join 11 33,2),
  (.join 11 36,5),(.join 12 33,2),(.join 12 49,2),(.join 12 50,2),(.join 13 18,1),
  (.join 13 66,6),(.join 13 80,3),(.join 14 80,2),(.join 17 44,1),(.join 17 98,2),
  (.join 17 105,3),(.join 18 41,2),(.join 18 69,2),(.join 18 73,2),(.join 19 36,1),
  (.join 19 65,1),(.join 20 74,2),(.join 20 97,1),(.join 22 33,1),(.join 22 40,1),
  (.join 23 33,1),(.join 24 98,2),(.join 24 100,4),(.join 25 34,2),(.join 26 96,2),
  (.join 28 65,1),(.join 28 96,1),(.join 29 37,2),(.join 30 34,1),(.join 38 40,1),
  (.join 38 86,1),(.join 40 81,1),(.join 40 102,2),(.join 42 100,2),(.join 48 65,1),
  (.join 48 70,2),(.join 48 72,1),(.join 48 102,1),(.join 52 65,2),(.join 56 65,1),
  (.join 67 81,1),(.join 67 114,1),(.join 72 98,2),(.join 76 96,2),(.join 84 97,2),
  (.join 88 96,1),(.c4Ge 4 8,1),(.xy45 4 1,1),(.xy45 4 2,1),(.upper 0,14),
  (.upper 1,8),(.upper 2,10),(.present 3,2),(.upper 4,8),(.upper 5,3),
  (.upper 6,3),(.upper 7,2),(.absent 8,10),(.present 9,1),(.upper 10,2),
  (.present 11,6),(.present 13,8),(.present 15,2),(.absent 16,10),(.lower 18,1),
  (.absent 32,10),(.upper 34,3),(.upper 48,1),(.lower 57,1),(.present 63,10),
  (.absent 64,10),(.upper 72,1),(.lower 91,1),(.present 95,10),(.present 97,1),
  (.present 98,4),(.present 99,2),(.present 100,4),(.present 101,2),(.present 102,5),
  (.present 103,6),(.present 105,5),(.present 107,6),(.present 109,6),(.present 111,10),
  (.lower 114,1),(.present 119,10),(.lower 122,1),(.present 123,10),(.present 125,10),
  (.present 126,10),(.present 127,14)
]
private theorem reg14C1K3OrdL0Valid : checkReg14Valid 1 3 reg14C1K3OrdL0Yes reg14C1K3OrdL0No reg14C1K3OrdL0Rows = true := by decide
private theorem reg14C1K3OrdL0Off : reg14CertOffset reg14C1K3OrdL0Rows<(2:ℤ) := by decide
private theorem reg14C1K3OrdL0Coeff : checkReg14Coeff reg14C1K3OrdL0Rows 2 reg14OrdScore 128 = true := by decide
private def reg14C1K3OrdL1Yes : List ℕ := [0,1,2,3,4,5,6,7,10,11,14,15,63,95,96,97,98,99,100,101,102,103,106,107,110,111,119,123,125,126,127]
private def reg14C1K3OrdL1No : List ℕ := [8,9,16,32,64]
private def reg14C1K3OrdL1Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 38,2),(.join 3 28,1),(.join 3 56,2),(.join 3 68,2),(.join 4 17,1),
  (.join 4 113,2),(.join 5 50,2),(.join 7 80,2),(.join 10 23,1),(.join 10 65,2),
  (.join 10 66,2),(.join 10 70,2),(.join 10 84,2),(.join 11 20,3),(.join 11 34,3),
  (.join 11 68,2),(.join 12 49,1),(.join 12 53,1),(.join 12 65,2),(.join 12 82,2),
  (.join 13 40,2),(.join 14 33,6),(.join 14 34,2),(.join 14 48,4),(.join 15 66,4),
  (.join 17 74,3),(.join 17 98,2),(.join 18 41,1),(.join 18 76,1),(.join 18 100,4),
  (.join 19 96,2),(.join 20 67,1),(.join 20 104,2),(.join 21 41,1),(.join 21 73,2),
  (.join 22 35,2),(.join 23 34,1),(.join 24 97,5),(.join 24 100,1),(.join 25 68,2),
  (.join 26 36,1),(.join 27 34,1),(.join 28 96,1),(.join 29 37,1),(.join 37 57,1),
  (.join 40 65,2),(.join 40 100,2),(.join 42 112,2),(.join 43 49,1),(.join 44 88,2),
  (.join 48 102,2),(.join 51 96,1),(.join 52 69,1),(.join 52 97,1),(.join 67 89,1),
  (.join 69 83,1),(.join 72 101,6),(.join 76 85,1),(.join 80 106,4),(.join 81 96,2),
  (.c4Ge 4 8,2),(.xy45 4 0,1),(.upper 0,14),(.upper 1,8),(.upper 2,10),
  (.upper 3,1),(.upper 4,7),(.upper 5,4),(.upper 6,6),(.absent 8,10),
  (.absent 9,6),(.present 10,3),(.present 11,6),(.present 14,10),(.present 15,6),
  (.absent 16,10),(.lower 23,1),(.upper 26,1),(.absent 32,10),(.lower 34,1),
  (.upper 36,5),(.lower 62,1),(.present 63,10),(.absent 64,10),(.upper 74,1),
  (.lower 87,1),(.lower 91,1),(.lower 94,1),(.present 95,10),(.present 97,4),
  (.present 99,2),(.present 100,5),(.present 101,8),(.present 102,4),(.present 103,6),
  (.present 106,6),(.present 107,6),(.present 110,6),(.present 111,10),(.upper 113,1),
  (.lower 117,1),(.present 119,10),(.present 123,10),(.present 125,10),(.present 126,10),
  (.present 127,14)
]
private theorem reg14C1K3OrdL1Valid : checkReg14Valid 1 3 reg14C1K3OrdL1Yes reg14C1K3OrdL1No reg14C1K3OrdL1Rows = true := by decide
private theorem reg14C1K3OrdL1Off : reg14CertOffset reg14C1K3OrdL1Rows<(2:ℤ) := by decide
private theorem reg14C1K3OrdL1Coeff : checkReg14Coeff reg14C1K3OrdL1Rows 2 reg14OrdScore 128 = true := by decide
private def reg14C1K3OrdL2Yes : List ℕ := [0,1,2,3,4,5,6,7,12,13,14,15,63,95,96,97,98,99,100,101,102,103,108,109,110,111,119,123,125,126,127]
private def reg14C1K3OrdL2No : List ℕ := [8,9,10,16,32,64]
private def reg14C1K3OrdL2Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 70,2),(.join 3 36,2),(.join 3 40,2),(.join 3 72,2),(.join 5 50,2),
  (.join 6 112,1),(.join 11 82,2),(.join 12 49,2),(.join 12 65,1),(.join 12 66,3),
  (.join 12 67,2),(.join 12 81,1),(.join 13 18,4),(.join 13 34,2),(.join 13 48,3),
  (.join 14 33,4),(.join 14 36,1),(.join 14 48,3),(.join 14 68,1),(.join 14 80,3),
  (.join 15 68,4),(.join 17 76,2),(.join 17 100,4),(.join 18 41,1),(.join 18 104,2),
  (.join 19 38,1),(.join 19 40,1),(.join 20 98,2),(.join 20 108,4),(.join 21 66,2),
  (.join 22 78,2),(.join 23 65,1),(.join 24 68,1),(.join 24 97,3),(.join 24 98,2),
  (.join 25 34,2),(.join 26 36,2),(.join 27 65,1),(.join 28 65,2),(.join 33 72,2),
  (.join 33 83,1),(.join 34 73,2),(.join 35 72,2),(.join 36 88,1),(.join 37 40,2),
  (.join 38 44,1),(.join 40 81,1),(.join 41 66,1),(.join 42 96,2),(.join 44 52,1),
  (.join 51 96,1),(.join 52 96,1),(.join 56 66,1),(.join 56 96,1),(.join 69 72,1),
  (.join 69 112,1),(.join 74 97,2),(.join 80 99,2),(.join 80 100,1),(.join 84 98,2),
  (.join 88 100,1),(.c4Ge 4 8,1),(.xy45 4 0,1),(.xy45 4 1,1),(.upper 0,14),
  (.upper 1,8),(.upper 2,10),(.upper 4,10),(.upper 5,4),(.upper 6,5),
  (.upper 7,2),(.absent 8,10),(.absent 9,6),(.absent 10,6),(.present 12,3),
  (.present 13,7),(.present 14,10),(.present 15,6),(.absent 16,10),(.lower 18,1),
  (.absent 32,10),(.lower 33,1),(.lower 55,1),(.present 63,10),(.absent 64,10),
  (.upper 65,1),(.lower 66,1),(.lower 72,1),(.lower 87,1),(.lower 91,1),
  (.present 95,10),(.upper 96,1),(.present 97,3),(.present 98,4),(.present 99,4),
  (.present 100,4),(.present 101,2),(.present 102,2),(.present 103,6),(.upper 107,1),
  (.present 108,6),(.present 109,6),(.present 110,6),(.present 111,10),(.upper 116,1),
  (.present 119,10),(.lower 121,1),(.present 123,10),(.present 125,10),(.present 126,10),
  (.present 127,14)
]
private theorem reg14C1K3OrdL2Valid : checkReg14Valid 1 3 reg14C1K3OrdL2Yes reg14C1K3OrdL2No reg14C1K3OrdL2Rows = true := by decide
private theorem reg14C1K3OrdL2Off : reg14CertOffset reg14C1K3OrdL2Rows<(2:ℤ) := by decide
private theorem reg14C1K3OrdL2Coeff : checkReg14Coeff reg14C1K3OrdL2Rows 2 reg14OrdScore 128 = true := by decide
private def reg14C1K3OrdL3Yes : List ℕ := [0,1,2,3,4,5,6,7,17,19,21,23,63,95,96,97,98,99,100,101,102,103,111,113,115,117,119,123,125,126,127]
private def reg14C1K3OrdL3No : List ℕ := [8,9,10,12,16,32,64]
private def reg14C1K3OrdL3Rows : List (Reg14MaskRow×ℕ) := [
  (.join 3 68,2),(.join 3 80,1),(.join 4 27,2),(.join 4 50,2),(.join 4 65,1),
  (.join 5 48,1),(.join 5 82,2),(.join 6 81,2),(.join 6 88,1),(.join 7 80,2),
  (.join 11 68,1),(.join 11 69,1),(.join 13 19,1),(.join 14 96,2),(.join 15 36,1),
  (.join 15 70,1),(.join 17 34,2),(.join 17 38,2),(.join 17 42,2),(.join 17 69,2),
  (.join 17 75,2),(.join 17 105,1),(.join 18 68,2),(.join 18 100,4),(.join 19 40,2),
  (.join 20 41,2),(.join 20 58,1),(.join 20 73,1),(.join 20 74,1),(.join 20 96,1),
  (.join 21 72,2),(.join 21 73,1),(.join 22 40,1),(.join 22 96,1),(.join 23 33,4),
  (.join 24 97,5),(.join 24 100,1),(.join 25 36,2),(.join 26 65,2),(.join 28 49,1),
  (.join 28 112,1),(.join 30 34,2),(.join 33 74,1),(.join 33 104,1),(.join 34 37,2),
  (.join 35 44,2),(.join 36 49,1),(.join 40 84,2),(.join 40 101,1),(.join 43 65,1),
  (.join 43 96,1),(.join 46 66,2),(.join 48 66,2),(.join 48 70,1),(.join 52 72,2),
  (.join 56 66,2),(.join 65 78,1),(.join 67 80,1),(.join 67 104,1),(.join 68 90,1),
  (.join 72 101,2),(.join 76 97,2),(.join 78 80,1),(.join 80 100,1),(.join 88 98,1),
  (.join 106 112,1),(.c4Ge 3 8,2),(.xy45 3 1,2),(.upper 0,14),(.upper 1,10),
  (.upper 2,10),(.upper 3,3),(.upper 4,5),(.upper 5,3),(.upper 6,3),
  (.absent 8,10),(.absent 9,6),(.absent 10,6),(.absent 12,6),(.upper 13,1),
  (.absent 16,10),(.present 17,5),(.present 19,1),(.present 21,1),(.present 23,6),
  (.lower 31,1),(.absent 32,10),(.upper 36,2),(.lower 47,1),(.upper 48,2),
  (.upper 58,1),(.lower 61,1),(.present 63,10),(.absent 64,10),(.upper 65,1),
  (.upper 90,1),(.lower 93,2),(.present 95,10),(.upper 96,1),(.present 97,5),
  (.upper 98,1),(.present 99,2),(.present 100,4),(.present 101,5),(.present 102,2),
  (.present 103,6),(.upper 106,1),(.lower 109,1),(.present 111,10),(.present 113,2),
  (.present 115,6),(.present 117,6),(.present 119,10),(.present 123,10),(.present 125,10),
  (.present 126,10),(.present 127,14)
]
private theorem reg14C1K3OrdL3Valid : checkReg14Valid 1 3 reg14C1K3OrdL3Yes reg14C1K3OrdL3No reg14C1K3OrdL3Rows = true := by decide
private theorem reg14C1K3OrdL3Off : reg14CertOffset reg14C1K3OrdL3Rows<(2:ℤ) := by decide
private theorem reg14C1K3OrdL3Coeff : checkReg14Coeff reg14C1K3OrdL3Rows 2 reg14OrdScore 128 = true := by decide
private def reg14C1K3OrdL4Yes : List ℕ := [0,1,2,3,4,5,6,7,63,95,96,97,98,99,100,101,102,103,111,119,123,125,126,127]
private def reg14C1K3OrdL4No : List ℕ := [8,9,10,12,16,17,32,64]
private def reg14C1K3OrdL4Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 70,2),(.join 2 76,1),(.join 3 52,1),(.join 3 56,2),(.join 3 80,2),
  (.join 3 84,2),(.join 3 104,1),(.join 4 18,1),(.join 4 27,1),(.join 4 43,1),
  (.join 5 88,2),(.join 5 112,2),(.join 6 40,1),(.join 6 73,1),(.join 11 96,2),
  (.join 13 34,2),(.join 14 48,2),(.join 15 65,1),(.join 18 100,4),(.join 19 33,2),
  (.join 20 35,3),(.join 20 40,1),(.join 20 44,1),(.join 20 104,1),(.join 21 96,2),
  (.join 22 65,2),(.join 22 72,1),(.join 24 35,1),(.join 24 67,2),(.join 24 96,2),
  (.join 24 98,1),(.join 25 96,2),(.join 26 96,2),(.join 28 66,2),(.join 29 36,2),
  (.join 30 34,1),(.join 33 34,2),(.join 33 38,2),(.join 36 73,1),(.join 36 74,1),
  (.join 40 68,1),(.join 40 69,1),(.join 40 81,2),(.join 41 68,2),(.join 42 50,1),
  (.join 42 96,1),(.join 44 80,1),(.join 48 99,4),(.join 49 65,2),(.join 50 72,1),
  (.join 52 69,1),(.join 60 68,2),(.join 72 102,4),(.join 74 80,1),(.join 75 80,1),
  (.join 76 96,1),(.join 80 99,2),(.join 82 96,2),(.xy45 3 0,2),(.xy45 3 1,1),
  (.xy45 4 2,2),(.upper 0,14),(.upper 1,8),(.upper 2,9),(.present 3,2),
  (.upper 4,7),(.upper 5,2),(.upper 6,4),(.upper 7,2),(.absent 8,10),
  (.absent 9,6),(.absent 10,6),(.absent 12,6),(.absent 16,10),(.absent 17,6),
  (.upper 18,1),(.absent 32,10),(.upper 34,1),(.upper 36,2),(.upper 37,2),
  (.present 63,10),(.absent 64,10),(.upper 65,1),(.upper 66,4),(.upper 68,1),
  (.lower 79,1),(.lower 80,1),(.present 95,10),(.present 96,8),(.upper 97,2),
  (.upper 98,1),(.present 99,8),(.present 100,2),(.present 101,2),(.present 102,6),
  (.present 103,6),(.present 111,10),(.upper 117,1),(.present 119,10),(.lower 122,1),
  (.present 123,10),(.present 125,10),(.present 126,10),(.present 127,14)
]
private theorem reg14C1K3OrdL4Valid : checkReg14Valid 1 3 reg14C1K3OrdL4Yes reg14C1K3OrdL4No reg14C1K3OrdL4Rows = true := by decide
private theorem reg14C1K3OrdL4Off : reg14CertOffset reg14C1K3OrdL4Rows<(2:ℤ) := by decide
private theorem reg14C1K3OrdL4Coeff : checkReg14Coeff reg14C1K3OrdL4Rows 2 reg14OrdScore 128 = true := by decide
private def reg14C1K3OrdL5Yes : List ℕ := [0,1,2,3,4,5,6,7,63,95,111,119,123,125,126,127]
private def reg14C1K3OrdL5No : List ℕ := [8,16,24,32,40,48,64,72,80,96]
private def reg14C1K3OrdL5Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 14,2),(.join 1 20,3),(.join 2 21,4),(.join 2 69,4),(.join 3 28,4),
  (.join 3 36,4),(.join 3 44,3),(.join 3 84,4),(.join 3 104,1),(.join 4 11,2),
  (.join 5 74,4),(.join 6 41,1),(.join 6 104,1),(.join 9 52,2),(.join 9 65,2),
  (.join 9 82,4),(.join 9 100,4),(.join 10 21,3),(.join 10 49,7),(.join 10 68,1),
  (.join 11 68,2),(.join 12 20,4),(.join 12 35,2),(.join 12 36,2),(.join 12 112,4),
  (.join 13 52,2),(.join 13 66,2),(.join 14 35,2),(.join 17 33,8),(.join 17 38,2),
  (.join 17 104,2),(.join 18 37,4),(.join 18 44,3),(.join 18 76,3),(.join 18 78,1),
  (.join 19 36,2),(.join 19 68,2),(.join 20 36,1),(.join 20 97,4),(.join 22 67,2),
  (.join 22 98,2),(.join 25 66,3),(.join 26 36,2),(.join 26 98,2),(.join 28 65,4),
  (.join 33 70,4),(.join 34 73,6),(.join 34 81,1),(.join 34 88,4),(.join 36 67,2),
  (.join 38 65,2),(.join 41 81,3),(.join 42 68,4),(.join 49 66,5),(.join 50 65,1),
  (.join 50 68,3),(.join 52 76,1),(.join 56 65,2),(.join 56 66,2),(.c5Ge 0 6,1),
  (.c5Ge 2 6,3),(.nxy45 2 0,4),(.nxy45 0 1,4),(.nxy45 1 2,4),(.upper 0,28),
  (.upper 1,15),(.upper 2,12),(.present 3,4),(.upper 4,18),(.upper 5,8),
  (.upper 6,10),(.upper 7,4),(.absent 8,20),(.upper 10,1),(.absent 16,20),
  (.upper 18,1),(.absent 24,12),(.upper 25,1),(.lower 31,1),(.absent 32,20),
  (.upper 34,1),(.lower 36,1),(.absent 40,12),(.absent 48,12),(.present 63,20),
  (.absent 64,20),(.upper 65,1),(.absent 72,12),(.absent 80,12),(.lower 94,1),
  (.present 95,20),(.absent 96,12),(.present 111,20),(.present 119,20),(.lower 120,4),
  (.present 123,20),(.present 125,20),(.present 126,20),(.present 127,28)
]
private theorem reg14C1K3OrdL5Valid : checkReg14Valid 1 3 reg14C1K3OrdL5Yes reg14C1K3OrdL5No reg14C1K3OrdL5Rows = true := by decide
private theorem reg14C1K3OrdL5Off : reg14CertOffset reg14C1K3OrdL5Rows<(4:ℤ) := by decide
private theorem reg14C1K3OrdL5Coeff : checkReg14Coeff reg14C1K3OrdL5Rows 4 reg14OrdScore 128 = true := by decide
theorem reg14_c1_k3_ord
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 1 3 S)
    (hYes0 : ∀ S, P S → reg14C1K3OrdYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C1K3OrdNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 3 ↔ i.val < 3) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14OrdScore a) = ∑ a ∈ S, reg14OrdScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14OrdScore a := by
  have _ := hSym
  by_cases h_orb0 : ∃ x ∈ reg14C1K3OrdOrb0, x ∈ S
  · obtain ⟨x, hxOrb, hxS⟩ := h_orb0
    have hxSpec := reg14C1K3OrdOrb0_spec x hxOrb
    have hbSpec : 96 < 128 ∧ popIn 3 96 = 0 ∧ popOut 3 96 = 2 := by decide
    obtain ⟨p, hp, hpx⟩ := exists_block_perm 3 x 96 hxSpec.1 hbSpec.1 (hxSpec.2.1.trans hbSpec.2.1.symm) (hxSpec.2.2.trans hbSpec.2.2.symm)
    obtain ⟨hP_o0, hEqSum⟩ := hSym S p hp hP
    rw [← hEqSum]
    let S_o0 := S.image (maskPerm7 p)
    change 0 ≤ ∑ a ∈ S_o0, reg14OrdScore a
    have h_96_in : 96 ∈ S_o0 := hpx ▸ mem_image_of_mem (maskPerm7 p) hxS
    have h_u_0_97 : 97 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 96 h_96_in
    have h_u_0_98 : 98 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 96 h_96_in
    have h_u_0_99 : 99 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 3 (hYes0 S_o0 hP_o0 (by decide)) 96 h_96_in
    have h_u_0_100 : 100 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 96 h_96_in
    have h_u_0_101 : 101 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 5 (hYes0 S_o0 hP_o0 (by decide)) 96 h_96_in
    have h_u_0_102 : 102 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 96 h_96_in
    have h_u_0_103 : 103 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 7 (hYes0 S_o0 hP_o0 (by decide)) 96 h_96_in
    by_cases h_S_o0_9 : 9 ∈ S_o0
    ·
      have h_S_o0_u_9_11 : 11 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 9 h_S_o0_9
      have h_S_o0_u_9_13 : 13 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 9 h_S_o0_9
      have h_S_o0_u_9_15 : 15 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 9 h_S_o0_9
      have h_S_o0_u_9_105 : 105 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 9 h_S_o0_9 96 h_96_in
      have h_S_o0_u_9_107 : 107 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 9 h_S_o0_9 98 h_u_0_98
      have h_S_o0_u_9_109 : 109 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 9 h_S_o0_9 100 h_u_0_100
      refine reg14_linear_certificate 1 3 S_o0 reg14C1K3OrdL0Yes reg14C1K3OrdL0No reg14OrdScore reg14C1K3OrdL0Rows 2
        (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K3OrdL0Valid (by decide) reg14C1K3OrdL0Off reg14C1K3OrdL0Coeff
      · intro a ha
        by_cases hy0 : a ∈ reg14C1K3OrdYes0
        · exact hYes0 S_o0 hP_o0 hy0
        · have hcov : ∀ x ∈ reg14C1K3OrdL0Yes, x ∈ reg14C1K3OrdYes0 ∨ x ∈ ([9,11,13,15,96,97,98,99,100,101,102,103,105,107,109] : List ℕ) := by decide
          have hex : a ∈ ([9,11,13,15,96,97,98,99,100,101,102,103,105,107,109] : List ℕ) := (hcov a ha).resolve_left hy0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
          rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact h_S_o0_9
          · exact h_S_o0_u_9_11
          · exact h_S_o0_u_9_13
          · exact h_S_o0_u_9_15
          · exact h_96_in
          · exact h_u_0_97
          · exact h_u_0_98
          · exact h_u_0_99
          · exact h_u_0_100
          · exact h_u_0_101
          · exact h_u_0_102
          · exact h_u_0_103
          · exact h_S_o0_u_9_105
          · exact h_S_o0_u_9_107
          · exact h_S_o0_u_9_109
      · intro a ha aS
        have hsub : ∀ x ∈ reg14C1K3OrdL0No, x ∈ reg14C1K3OrdNo0 := by decide
        exact disjoint_left.mp (hNo0 S_o0 hP_o0) (hsub a ha) aS
    ·
      by_cases h_S_o0_10 : 10 ∈ S_o0
      ·
        have h_S_o0_u_10_11 : 11 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 10 h_S_o0_10
        have h_S_o0_u_10_14 : 14 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 10 h_S_o0_10
        have h_S_o0_u_10_15 : 15 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 5 (hYes0 S_o0 hP_o0 (by decide)) 10 h_S_o0_10
        have h_S_o0_u_10_106 : 106 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 h_S_o0_10 96 h_96_in
        have h_S_o0_u_10_107 : 107 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 h_S_o0_10 97 h_u_0_97
        have h_S_o0_u_10_110 : 110 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 h_S_o0_10 100 h_u_0_100
        refine reg14_linear_certificate 1 3 S_o0 reg14C1K3OrdL1Yes reg14C1K3OrdL1No reg14OrdScore reg14C1K3OrdL1Rows 2
          (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K3OrdL1Valid (by decide) reg14C1K3OrdL1Off reg14C1K3OrdL1Coeff
        · intro a ha
          by_cases hy0 : a ∈ reg14C1K3OrdYes0
          · exact hYes0 S_o0 hP_o0 hy0
          · have hcov : ∀ x ∈ reg14C1K3OrdL1Yes, x ∈ reg14C1K3OrdYes0 ∨ x ∈ ([10,11,14,15,96,97,98,99,100,101,102,103,106,107,110] : List ℕ) := by decide
            have hex : a ∈ ([10,11,14,15,96,97,98,99,100,101,102,103,106,107,110] : List ℕ) := (hcov a ha).resolve_left hy0
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
            rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact h_S_o0_10
            · exact h_S_o0_u_10_11
            · exact h_S_o0_u_10_14
            · exact h_S_o0_u_10_15
            · exact h_96_in
            · exact h_u_0_97
            · exact h_u_0_98
            · exact h_u_0_99
            · exact h_u_0_100
            · exact h_u_0_101
            · exact h_u_0_102
            · exact h_u_0_103
            · exact h_S_o0_u_10_106
            · exact h_S_o0_u_10_107
            · exact h_S_o0_u_10_110
        · intro a ha aS
          by_cases hn0 : a ∈ reg14C1K3OrdNo0
          · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
          · have hcov : ∀ x ∈ reg14C1K3OrdL1No, x ∈ reg14C1K3OrdNo0 ∨ x ∈ ([9] : List ℕ) := by decide
            have hrem : a ∈ ([9] : List ℕ) := by have hm := hcov a ha; tauto
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
            subst a; exact h_S_o0_9 aS
      ·
        by_cases h_S_o0_12 : 12 ∈ S_o0
        ·
          have h_S_o0_u_12_13 : 13 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 12 h_S_o0_12
          have h_S_o0_u_12_14 : 14 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 12 h_S_o0_12
          have h_S_o0_u_12_15 : 15 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 3 (hYes0 S_o0 hP_o0 (by decide)) 12 h_S_o0_12
          have h_S_o0_u_12_108 : 108 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 h_S_o0_12 96 h_96_in
          have h_S_o0_u_12_109 : 109 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 h_S_o0_12 97 h_u_0_97
          have h_S_o0_u_12_110 : 110 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 h_S_o0_12 98 h_u_0_98
          refine reg14_linear_certificate 1 3 S_o0 reg14C1K3OrdL2Yes reg14C1K3OrdL2No reg14OrdScore reg14C1K3OrdL2Rows 2
            (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K3OrdL2Valid (by decide) reg14C1K3OrdL2Off reg14C1K3OrdL2Coeff
          · intro a ha
            by_cases hy0 : a ∈ reg14C1K3OrdYes0
            · exact hYes0 S_o0 hP_o0 hy0
            · have hcov : ∀ x ∈ reg14C1K3OrdL2Yes, x ∈ reg14C1K3OrdYes0 ∨ x ∈ ([12,13,14,15,96,97,98,99,100,101,102,103,108,109,110] : List ℕ) := by decide
              have hex : a ∈ ([12,13,14,15,96,97,98,99,100,101,102,103,108,109,110] : List ℕ) := (hcov a ha).resolve_left hy0
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
              rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact h_S_o0_12
              · exact h_S_o0_u_12_13
              · exact h_S_o0_u_12_14
              · exact h_S_o0_u_12_15
              · exact h_96_in
              · exact h_u_0_97
              · exact h_u_0_98
              · exact h_u_0_99
              · exact h_u_0_100
              · exact h_u_0_101
              · exact h_u_0_102
              · exact h_u_0_103
              · exact h_S_o0_u_12_108
              · exact h_S_o0_u_12_109
              · exact h_S_o0_u_12_110
          · intro a ha aS
            by_cases hn0 : a ∈ reg14C1K3OrdNo0
            · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
            · have hcov : ∀ x ∈ reg14C1K3OrdL2No, x ∈ reg14C1K3OrdNo0 ∨ x ∈ ([9,10] : List ℕ) := by decide
              have hrem : a ∈ ([9,10] : List ℕ) := by have hm := hcov a ha; tauto
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
              rcases hrem with rfl|rfl
              · exact h_S_o0_9 aS
              · exact h_S_o0_10 aS
        ·
          by_cases h_S_o0_17 : 17 ∈ S_o0
          ·
            have h_S_o0_u_17_19 : 19 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 17 h_S_o0_17
            have h_S_o0_u_17_21 : 21 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 17 h_S_o0_17
            have h_S_o0_u_17_23 : 23 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 17 h_S_o0_17
            have h_S_o0_u_17_113 : 113 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 17 h_S_o0_17 96 h_96_in
            have h_S_o0_u_17_115 : 115 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 17 h_S_o0_17 98 h_u_0_98
            have h_S_o0_u_17_117 : 117 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 17 h_S_o0_17 100 h_u_0_100
            refine reg14_linear_certificate 1 3 S_o0 reg14C1K3OrdL3Yes reg14C1K3OrdL3No reg14OrdScore reg14C1K3OrdL3Rows 2
              (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K3OrdL3Valid (by decide) reg14C1K3OrdL3Off reg14C1K3OrdL3Coeff
            · intro a ha
              by_cases hy0 : a ∈ reg14C1K3OrdYes0
              · exact hYes0 S_o0 hP_o0 hy0
              · have hcov : ∀ x ∈ reg14C1K3OrdL3Yes, x ∈ reg14C1K3OrdYes0 ∨ x ∈ ([17,19,21,23,96,97,98,99,100,101,102,103,113,115,117] : List ℕ) := by decide
                have hex : a ∈ ([17,19,21,23,96,97,98,99,100,101,102,103,113,115,117] : List ℕ) := (hcov a ha).resolve_left hy0
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h_S_o0_17
                · exact h_S_o0_u_17_19
                · exact h_S_o0_u_17_21
                · exact h_S_o0_u_17_23
                · exact h_96_in
                · exact h_u_0_97
                · exact h_u_0_98
                · exact h_u_0_99
                · exact h_u_0_100
                · exact h_u_0_101
                · exact h_u_0_102
                · exact h_u_0_103
                · exact h_S_o0_u_17_113
                · exact h_S_o0_u_17_115
                · exact h_S_o0_u_17_117
            · intro a ha aS
              by_cases hn0 : a ∈ reg14C1K3OrdNo0
              · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
              · have hcov : ∀ x ∈ reg14C1K3OrdL3No, x ∈ reg14C1K3OrdNo0 ∨ x ∈ ([9,10,12] : List ℕ) := by decide
                have hrem : a ∈ ([9,10,12] : List ℕ) := by have hm := hcov a ha; tauto
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                rcases hrem with rfl|rfl|rfl
                · exact h_S_o0_9 aS
                · exact h_S_o0_10 aS
                · exact h_S_o0_12 aS
          ·
            refine reg14_linear_certificate 1 3 S_o0 reg14C1K3OrdL4Yes reg14C1K3OrdL4No reg14OrdScore reg14C1K3OrdL4Rows 2
              (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K3OrdL4Valid (by decide) reg14C1K3OrdL4Off reg14C1K3OrdL4Coeff
            · intro a ha
              by_cases hy0 : a ∈ reg14C1K3OrdYes0
              · exact hYes0 S_o0 hP_o0 hy0
              · have hcov : ∀ x ∈ reg14C1K3OrdL4Yes, x ∈ reg14C1K3OrdYes0 ∨ x ∈ ([96,97,98,99,100,101,102,103] : List ℕ) := by decide
                have hex : a ∈ ([96,97,98,99,100,101,102,103] : List ℕ) := (hcov a ha).resolve_left hy0
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h_96_in
                · exact h_u_0_97
                · exact h_u_0_98
                · exact h_u_0_99
                · exact h_u_0_100
                · exact h_u_0_101
                · exact h_u_0_102
                · exact h_u_0_103
            · intro a ha aS
              by_cases hn0 : a ∈ reg14C1K3OrdNo0
              · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
              · have hcov : ∀ x ∈ reg14C1K3OrdL4No, x ∈ reg14C1K3OrdNo0 ∨ x ∈ ([9,10,12,17] : List ℕ) := by decide
                have hrem : a ∈ ([9,10,12,17] : List ℕ) := by have hm := hcov a ha; tauto
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                rcases hrem with rfl|rfl|rfl|rfl
                · exact h_S_o0_9 aS
                · exact h_S_o0_10 aS
                · exact h_S_o0_12 aS
                · exact h_S_o0_17 aS
  · have hDisjOrb0 : Disjoint reg14C1K3OrdOrb0 S := by
      refine disjoint_left.mpr (fun x hx hS => h_orb0 ⟨x, hx, hS⟩)
    refine reg14_linear_certificate 1 3 S reg14C1K3OrdL5Yes reg14C1K3OrdL5No reg14OrdScore reg14C1K3OrdL5Rows 4
      (hHyp S hP) ?_ ?_ reg14C1K3OrdL5Valid (by decide) reg14C1K3OrdL5Off reg14C1K3OrdL5Coeff
    · intro a ha
      have hsub : ∀ x ∈ reg14C1K3OrdL5Yes, x ∈ reg14C1K3OrdYes0 := by decide
      exact hYes0 S hP (hsub a ha)
    · intro a ha aS
      by_cases hn0 : a ∈ reg14C1K3OrdNo0
      · exact disjoint_left.mp (hNo0 S hP) hn0 aS
      · by_cases horb0 : a ∈ reg14C1K3OrdOrb0
        · exact disjoint_left.mp hDisjOrb0 horb0 aS
        · exfalso
          have hcov : ∀ x ∈ reg14C1K3OrdL5No, x ∈ reg14C1K3OrdNo0 ∨ x ∈ reg14C1K3OrdOrb0 := by decide
          have hm := hcov a ha; tauto

def reg14C1K3IntYes0 : Finset ℕ := {0,1,2,3,4,5,6,7,63,95,111,119,123,125,126,127}
def reg14C1K3IntNo0 : Finset ℕ := {8,16,32,64}
private def reg14C1K3IntL0Yes : List ℕ := [0,1,2,3,4,5,6,7,63,95,111,119,123,125,126,127]
private def reg14C1K3IntL0No : List ℕ := [8,16,32,64]
private def reg14C1K3IntL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 14,2),(.join 1 38,2),(.join 1 52,2),(.join 1 70,2),(.join 2 20,7),
  (.join 2 56,1),(.join 2 84,2),(.join 3 44,13),(.join 3 52,7),(.join 3 56,5),
  (.join 3 76,7),(.join 4 19,2),(.join 4 26,2),(.join 4 34,3),(.join 4 42,2),
  (.join 4 90,3),(.join 5 26,1),(.join 5 82,6),(.join 5 88,9),(.join 5 104,9),
  (.join 5 112,5),(.join 6 25,13),(.join 6 49,7),(.join 7 96,7),(.join 9 38,7),
  (.join 9 52,5),(.join 9 68,2),(.join 9 112,9),(.join 10 66,7),(.join 10 80,4),
  (.join 10 97,11),(.join 11 49,8),(.join 11 96,6),(.join 12 19,5),(.join 12 21,2),
  (.join 12 37,2),(.join 12 48,2),(.join 12 66,2),(.join 12 97,3),(.join 12 98,6),
  (.join 13 48,3),(.join 13 70,4),(.join 13 96,7),(.join 14 65,9),(.join 14 80,3),
  (.join 17 33,1),(.join 17 74,10),(.join 17 98,6),(.join 17 104,5),(.join 18 33,2),
  (.join 18 36,2),(.join 18 41,9),(.join 18 42,1),(.join 18 76,7),(.join 18 98,2),
  (.join 19 68,7),(.join 20 65,2),(.join 20 73,11),(.join 20 96,2),(.join 21 34,5),
  (.join 21 66,7),(.join 22 40,20),(.join 22 44,1),(.join 24 70,8),(.join 24 100,14),
  (.join 25 67,1),(.join 26 65,11),(.join 28 33,12),(.join 28 68,2),(.join 33 68,2),
  (.join 33 88,5),(.join 34 74,2),(.join 34 84,12),(.join 35 81,14),(.join 36 67,1),
  (.join 36 72,2),(.join 36 74,9),(.join 36 82,8),(.join 37 66,2),(.join 37 67,10),
  (.join 38 68,2),(.join 38 72,6),(.join 38 80,1),(.join 40 80,2),(.join 41 66,5),
  (.join 42 80,12),(.join 48 69,14),(.join 48 73,3),(.join 50 72,14),(.join 51 67,2),
  (.join 56 68,7),(.c5Ge 0 6,2),(.c5Ge 2 6,5),(.nxy45 2 0,2),(.upper 0,14),
  (.upper 1,14),(.upper 2,12),(.present 3,10),(.upper 4,10),(.present 5,8),
  (.upper 6,2),(.upper 7,7),(.absent 8,22),(.lower 9,1),(.absent 16,22),
  (.lower 18,1),(.absent 32,22),(.lower 38,1),(.lower 42,1),(.upper 47,1),
  (.upper 56,1),(.upper 61,1),(.present 63,58),(.absent 64,22),(.lower 66,1),
  (.upper 79,1),(.upper 87,1),(.lower 90,1),(.upper 93,1),(.present 95,58),
  (.upper 103,1),(.present 111,58),(.present 119,58),(.present 123,58),(.present 125,58),
  (.present 126,58),(.present 127,98)
]
private theorem reg14C1K3IntL0Valid : checkReg14Valid 1 3 reg14C1K3IntL0Yes reg14C1K3IntL0No reg14C1K3IntL0Rows = true := by decide
private theorem reg14C1K3IntL0Off : reg14CertOffset reg14C1K3IntL0Rows<(2:ℤ) := by decide
private theorem reg14C1K3IntL0Coeff : checkReg14Coeff reg14C1K3IntL0Rows 2 reg14IntScore 128 = true := by decide
theorem reg14_c1_k3_int
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 1 3 S)
    (hYes0 : ∀ S, P S → reg14C1K3IntYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C1K3IntNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 3 ↔ i.val < 3) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14IntScore a) = ∑ a ∈ S, reg14IntScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14IntScore a := by
  have _ := hSym
  refine reg14_linear_certificate 1 3 S reg14C1K3IntL0Yes reg14C1K3IntL0No reg14IntScore reg14C1K3IntL0Rows 2
    (hHyp S hP) ?_ ?_ reg14C1K3IntL0Valid (by decide) reg14C1K3IntL0Off reg14C1K3IntL0Coeff
  · intro a ha
    have hsub : ∀ x ∈ reg14C1K3IntL0Yes, x ∈ reg14C1K3IntYes0 := by decide
    exact hYes0 S hP (hsub a ha)
  · intro a ha aS
    have hsub : ∀ x ∈ reg14C1K3IntL0No, x ∈ reg14C1K3IntNo0 := by decide
    exact disjoint_left.mp (hNo0 S hP) (hsub a ha) aS

def reg14C1K4OrdYes0 : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,63,95,111,119,123,125,126,127}
def reg14C1K4OrdNo0 : Finset ℕ := {16,32,64}
private def reg14C1K4OrdOrb0 : Finset ℕ := {48,80,96}
private theorem reg14C1K4OrdOrb0_spec :
    ∀ x ∈ reg14C1K4OrdOrb0, x < 128 ∧ popIn 4 x = 0 ∧ popOut 4 x = 2 := by decide
private def reg14C1K4OrdL0Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,69,71,73,75,77,79,95,111,113,115,117,119,121,123,125,126,127]
private def reg14C1K4OrdL0No : List ℕ := [16,32,64]
private def reg14C1K4OrdL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 2 21,1),(.join 2 37,1),(.join 2 100,1),(.join 3 28,1),(.join 3 44,1),
  (.join 4 88,1),(.join 4 104,1),(.join 4 112,1),(.join 5 42,1),(.join 6 25,1),
  (.join 6 41,1),(.join 6 80,1),(.join 7 24,1),(.join 8 35,1),(.join 8 81,1),
  (.join 8 82,1),(.join 8 97,1),(.join 8 98,1),(.join 9 18,1),(.join 9 36,1),
  (.join 10 68,1),(.join 10 84,1),(.join 12 17,1),(.join 12 18,1),(.join 12 34,1),
  (.join 14 80,2),(.join 14 96,3),(.join 17 69,1),(.join 17 71,1),(.join 18 65,1),
  (.join 19 69,1),(.join 20 73,3),(.join 22 65,1),(.join 24 67,2),(.join 26 65,1),
  (.join 33 75,3),(.join 34 65,1),(.join 34 69,1),(.join 36 65,1),(.join 36 67,1),
  (.join 38 65,1),(.join 40 69,3),(.join 48 66,1),(.join 48 70,1),(.join 48 72,1),
  (.join 48 74,1),(.join 48 76,1),(.join 50 68,2),(.join 52 72,2),(.join 56 66,2),
  (.upper 0,7),(.upper 1,5),(.upper 2,2),(.upper 3,1),(.upper 4,2),
  (.upper 5,2),(.upper 9,1),(.upper 10,1),(.upper 11,1),(.upper 13,1),
  (.present 14,4),(.present 15,1),(.absent 16,5),(.absent 32,5),(.present 48,2),
  (.upper 49,1),(.present 50,1),(.present 51,1),(.present 52,1),(.present 53,1),
  (.present 54,1),(.present 55,3),(.present 56,1),(.present 57,1),(.present 58,1),
  (.present 59,3),(.present 60,1),(.present 61,3),(.present 62,3),(.present 63,5),
  (.absent 64,5),(.present 65,3),(.present 67,2),(.present 69,5),(.present 71,2),
  (.present 73,2),(.present 75,4),(.present 77,1),(.present 79,3),(.present 95,5),
  (.present 111,5),(.present 113,1),(.present 115,3),(.present 117,3),(.present 119,5),
  (.present 121,3),(.present 123,5),(.present 125,5),(.present 126,5),(.present 127,7)
]
private theorem reg14C1K4OrdL0Valid : checkReg14Valid 1 4 reg14C1K4OrdL0Yes reg14C1K4OrdL0No reg14C1K4OrdL0Rows = true := by decide
private theorem reg14C1K4OrdL0Off : reg14CertOffset reg14C1K4OrdL0Rows<(1:ℤ) := by decide
private theorem reg14C1K4OrdL0Coeff : checkReg14Coeff reg14C1K4OrdL0Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C1K4OrdL1Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,66,67,70,71,74,75,78,79,95,111,114,115,118,119,122,123,125,126,127]
private def reg14C1K4OrdL1No : List ℕ := [16,32,64,65]
private def reg14C1K4OrdL1Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 84,1),(.join 3 24,1),(.join 3 28,1),(.join 4 88,1),(.join 4 104,1),
  (.join 5 18,1),(.join 5 26,1),(.join 5 34,1),(.join 5 40,1),(.join 5 42,1),
  (.join 5 96,1),(.join 5 112,1),(.join 6 40,1),(.join 6 41,1),(.join 7 24,1),
  (.join 7 40,1),(.join 8 35,1),(.join 8 69,1),(.join 8 82,1),(.join 8 98,1),
  (.join 9 96,1),(.join 9 100,1),(.join 12 17,1),(.join 12 18,1),(.join 12 81,1),
  (.join 12 97,1),(.join 13 80,2),(.join 13 96,1),(.join 17 66,1),(.join 17 74,1),
  (.join 18 70,1),(.join 19 70,1),(.join 20 67,1),(.join 20 74,2),(.join 21 66,1),
  (.join 22 74,1),(.join 24 67,1),(.join 25 66,1),(.join 33 74,3),(.join 34 67,1),
  (.join 34 70,1),(.join 36 67,1),(.join 36 74,2),(.join 37 66,1),(.join 38 67,1),
  (.join 44 66,1),(.join 48 68,1),(.join 48 72,1),(.join 48 73,1),(.join 48 76,1),
  (.join 49 72,2),(.join 53 80,1),(.join 56 68,2),(.upper 0,7),(.upper 1,4),
  (.upper 2,5),(.upper 3,1),(.upper 4,3),(.present 5,4),(.upper 6,1),
  (.present 7,1),(.upper 8,1),(.upper 9,1),(.upper 10,3),(.upper 11,1),
  (.present 12,1),(.present 13,2),(.upper 14,1),(.present 15,1),(.absent 16,5),
  (.absent 32,5),(.present 48,1),(.present 49,1),(.upper 50,1),(.present 51,1),
  (.upper 52,1),(.present 53,2),(.present 54,1),(.present 55,3),(.present 56,1),
  (.present 57,1),(.present 58,1),(.present 59,3),(.present 60,1),(.present 61,3),
  (.present 62,3),(.present 63,5),(.absent 64,5),(.absent 65,3),(.present 66,2),
  (.present 67,4),(.present 70,2),(.present 71,1),(.present 74,8),(.present 75,1),
  (.present 78,1),(.present 79,3),(.lower 89,1),(.present 95,5),(.present 111,5),
  (.lower 113,1),(.present 114,1),(.present 115,3),(.lower 117,1),(.present 118,3),
  (.present 119,5),(.present 122,3),(.present 123,5),(.present 125,5),(.present 126,5),
  (.present 127,7)
]
private theorem reg14C1K4OrdL1Valid : checkReg14Valid 1 4 reg14C1K4OrdL1Yes reg14C1K4OrdL1No reg14C1K4OrdL1Rows = true := by decide
private theorem reg14C1K4OrdL1Off : reg14CertOffset reg14C1K4OrdL1Rows<(1:ℤ) := by decide
private theorem reg14C1K4OrdL1Coeff : checkReg14Coeff reg14C1K4OrdL1Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C1K4OrdL2Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,68,69,70,71,76,77,78,79,95,111,116,117,118,119,123,124,125,126,127]
private def reg14C1K4OrdL2No : List ℕ := [16,32,64,65,66]
private def reg14C1K4OrdL2Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 22,1),(.join 2 37,1),(.join 2 44,1),(.join 2 85,1),(.join 2 112,1),
  (.join 3 28,1),(.join 3 88,1),(.join 3 100,1),(.join 4 41,1),(.join 5 24,1),
  (.join 5 26,1),(.join 5 42,1),(.join 6 25,1),(.join 7 40,2),(.join 9 82,1),
  (.join 9 84,1),(.join 9 96,1),(.join 10 80,1),(.join 11 96,2),(.join 12 18,1),
  (.join 17 68,2),(.join 17 76,1),(.join 18 68,1),(.join 18 69,1),(.join 19 68,1),
  (.join 20 78,3),(.join 21 76,1),(.join 24 68,1),(.join 33 68,1),(.join 33 76,2),
  (.join 34 69,1),(.join 34 74,1),(.join 34 76,1),(.join 35 68,1),(.join 36 70,1),
  (.join 36 76,1),(.join 36 78,1),(.join 38 76,1),(.join 40 69,1),(.join 48 67,1),
  (.join 48 73,1),(.join 48 81,1),(.join 48 104,1),(.join 50 72,3),(.join 50 97,1),
  (.join 57 80,2),(.nxy45 2 0,1),(.upper 0,7),(.upper 1,4),(.upper 2,1),
  (.upper 4,4),(.upper 6,2),(.present 7,1),(.upper 8,5),(.upper 10,2),
  (.present 11,1),(.upper 12,2),(.upper 13,1),(.upper 14,1),(.present 15,1),
  (.absent 16,5),(.upper 24,1),(.absent 32,5),(.present 48,1),(.upper 49,1),
  (.present 50,3),(.upper 52,1),(.present 53,1),(.present 54,1),(.present 55,3),
  (.upper 56,1),(.present 57,2),(.present 58,1),(.present 59,2),(.present 60,1),
  (.present 61,3),(.present 62,3),(.present 63,5),(.absent 64,5),(.absent 65,3),
  (.absent 66,3),(.present 68,4),(.present 69,2),(.present 71,1),(.present 76,6),
  (.present 77,1),(.present 78,5),(.present 79,3),(.present 95,5),(.upper 98,1),
  (.upper 105,1),(.present 111,5),(.upper 113,1),(.present 116,1),(.present 117,3),
  (.present 118,3),(.present 119,5),(.upper 121,1),(.present 123,5),(.present 124,3),
  (.present 125,5),(.present 126,5),(.present 127,7)
]
private theorem reg14C1K4OrdL2Valid : checkReg14Valid 1 4 reg14C1K4OrdL2Yes reg14C1K4OrdL2No reg14C1K4OrdL2Rows = true := by decide
private theorem reg14C1K4OrdL2Off : reg14CertOffset reg14C1K4OrdL2Rows<(1:ℤ) := by decide
private theorem reg14C1K4OrdL2Coeff : checkReg14Coeff reg14C1K4OrdL2Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C1K4OrdL3Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,72,73,74,75,76,77,78,79,95,111,119,120,121,122,123,124,125,126,127]
private def reg14C1K4OrdL3No : List ℕ := [16,32,64,65,66,68]
private def reg14C1K4OrdL3Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 22,1),(.join 1 104,1),(.join 2 69,1),(.join 2 88,1),(.join 2 100,1),
  (.join 2 113,1),(.join 4 26,1),(.join 5 98,1),(.join 6 41,1),(.join 6 80,1),
  (.join 6 97,1),(.join 6 112,1),(.join 7 40,2),(.join 7 80,1),(.join 8 19,1),
  (.join 8 21,1),(.join 8 35,1),(.join 11 20,3),(.join 17 76,3),(.join 18 73,3),
  (.join 23 71,1),(.join 24 78,3),(.join 25 72,1),(.join 28 72,1),(.join 33 74,3),
  (.join 34 76,3),(.join 36 73,3),(.join 40 76,1),(.join 42 72,1),(.join 48 67,1),
  (.join 48 70,1),(.join 48 81,1),(.join 48 82,1),(.join 48 84,1),(.join 53 96,2),
  (.join 54 80,1),(.nxy45 3 0,1),(.upper 0,7),(.upper 1,3),(.upper 2,1),
  (.upper 3,3),(.upper 4,4),(.upper 5,2),(.present 6,1),(.present 7,2),
  (.upper 8,2),(.upper 9,3),(.upper 10,3),(.present 11,2),(.upper 12,3),
  (.upper 13,1),(.upper 14,1),(.present 15,1),(.absent 16,5),(.absent 32,5),
  (.upper 37,1),(.upper 38,1),(.upper 44,1),(.lower 45,1),(.lower 46,1),
  (.present 48,2),(.upper 49,1),(.upper 50,1),(.upper 52,1),(.present 53,2),
  (.present 54,2),(.present 55,2),(.upper 56,1),(.present 57,1),(.present 58,1),
  (.present 59,3),(.present 60,1),(.present 61,3),(.present 62,3),(.present 63,5),
  (.absent 64,5),(.absent 65,3),(.absent 66,3),(.absent 68,3),(.present 73,5),
  (.present 74,2),(.present 75,1),(.present 76,6),(.present 77,1),(.present 78,4),
  (.present 79,3),(.present 95,5),(.upper 96,1),(.present 111,5),(.present 119,5),
  (.present 120,1),(.present 121,3),(.present 122,3),(.present 123,5),(.present 124,3),
  (.present 125,5),(.present 126,5),(.present 127,7)
]
private theorem reg14C1K4OrdL3Valid : checkReg14Valid 1 4 reg14C1K4OrdL3Yes reg14C1K4OrdL3No reg14C1K4OrdL3Rows = true := by decide
private theorem reg14C1K4OrdL3Off : reg14CertOffset reg14C1K4OrdL3Rows<(1:ℤ) := by decide
private theorem reg14C1K4OrdL3Coeff : checkReg14Coeff reg14C1K4OrdL3Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C1K4OrdL4Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,95,111,119,123,125,126,127]
private def reg14C1K4OrdL4No : List ℕ := [16,32,64,65,66,68,72]
private def reg14C1K4OrdL4Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 86,2),(.join 2 37,4),(.join 2 41,4),(.join 2 92,1),(.join 3 24,5),
  (.join 3 28,4),(.join 3 44,4),(.join 3 88,4),(.join 3 104,2),(.join 4 99,1),
  (.join 5 40,4),(.join 5 42,4),(.join 6 25,4),(.join 6 40,4),(.join 6 104,2),
  (.join 7 24,4),(.join 8 21,4),(.join 8 22,4),(.join 8 85,1),(.join 8 101,1),
  (.join 9 38,4),(.join 10 84,4),(.join 12 67,4),(.join 12 112,4),(.join 13 80,2),
  (.join 14 80,1),(.join 14 96,1),(.join 17 71,4),(.join 17 77,3),(.join 17 100,4),
  (.join 18 73,3),(.join 19 20,4),(.join 20 97,2),(.join 20 108,1),(.join 24 97,2),
  (.join 24 98,1),(.join 26 96,4),(.join 33 74,2),(.join 33 75,2),(.join 33 76,4),
  (.join 33 80,1),(.join 33 83,1),(.join 33 102,2),(.join 34 69,3),(.join 34 73,1),
  (.join 34 81,4),(.join 34 82,1),(.join 36 73,1),(.join 36 80,1),(.join 40 78,3),
  (.join 40 80,1),(.join 48 69,1),(.join 48 70,4),(.join 48 74,2),(.join 49 82,3),
  (.join 52 98,3),(.join 56 80,1),(.join 57 96,7),(.join 58 80,2),(.join 60 80,3),
  (.c4Ge 6 8,1),(.xy45 6 0,2),(.xy45 6 1,2),(.xy45 6 2,3),(.xy45 6 3,1),
  (.upper 0,28),(.upper 1,18),(.upper 2,11),(.present 3,7),(.upper 4,19),
  (.upper 5,4),(.upper 6,2),(.upper 8,10),(.upper 9,8),(.upper 10,8),
  (.upper 11,4),(.upper 12,4),(.upper 13,2),(.upper 14,2),(.present 15,4),
  (.absent 16,20),(.upper 17,1),(.upper 18,9),(.upper 20,5),(.upper 27,1),
  (.absent 32,20),(.upper 34,3),(.upper 35,4),(.upper 36,10),(.upper 48,5),
  (.upper 49,1),(.upper 50,4),(.present 51,4),(.upper 52,1),(.present 53,4),
  (.present 54,4),(.present 55,12),(.upper 56,3),(.present 57,11),(.present 58,6),
  (.present 59,12),(.present 60,7),(.present 61,12),(.present 62,12),(.present 63,20),
  (.absent 64,20),(.absent 65,12),(.absent 66,12),(.absent 68,12),(.absent 72,12),
  (.lower 73,1),(.upper 85,1),(.upper 87,1),(.present 95,20),(.upper 101,1),
  (.upper 103,1),(.present 111,20),(.upper 116,1),(.present 119,20),(.present 123,20),
  (.present 125,20),(.present 126,20),(.present 127,28)
]
private theorem reg14C1K4OrdL4Valid : checkReg14Valid 1 4 reg14C1K4OrdL4Yes reg14C1K4OrdL4No reg14C1K4OrdL4Rows = true := by decide
private theorem reg14C1K4OrdL4Off : reg14CertOffset reg14C1K4OrdL4Rows<(4:ℤ) := by decide
private theorem reg14C1K4OrdL4Coeff : checkReg14Coeff reg14C1K4OrdL4Rows 4 reg14OrdScore 128 = true := by decide
private def reg14C1K4OrdOrb1 : Finset ℕ := {17,18,20,24,33,34,36,40,65,66,68,72}
private theorem reg14C1K4OrdOrb1_spec :
    ∀ x ∈ reg14C1K4OrdOrb1, x < 128 ∧ popIn 4 x = 1 ∧ popOut 4 x = 1 := by decide
private def reg14C1K4OrdL5Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,95,111,119,123,125,126,127]
private def reg14C1K4OrdL5No : List ℕ := [16,32,48,64,80,96]
private def reg14C1K4OrdL5Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 102,1),(.join 2 28,3),(.join 2 77,1),(.join 3 76,3),(.join 3 84,3),
  (.join 4 50,1),(.join 5 88,3),(.join 6 56,3),(.join 9 100,3),(.join 10 52,2),
  (.join 10 112,3),(.join 12 34,3),(.join 17 74,3),(.join 18 36,2),(.join 18 40,3),
  (.join 18 106,1),(.join 19 97,3),(.join 20 40,1),(.join 20 71,1),(.join 20 98,3),
  (.join 20 104,3),(.join 20 108,1),(.join 22 44,1),(.join 22 72,2),(.join 23 65,3),
  (.join 24 38,3),(.join 24 44,2),(.join 24 70,3),(.join 25 66,3),(.join 29 65,3),
  (.join 33 69,1),(.join 33 81,3),(.join 34 69,2),(.join 34 78,3),(.join 34 86,1),
  (.join 36 73,3),(.join 36 82,3),(.join 36 92,1),(.join 39 65,3),(.join 40 67,3),
  (.join 40 75,1),(.join 40 113,1),(.join 41 66,2),(.join 42 68,2),(.join 49 66,4),
  (.join 49 68,7),(.join 49 72,6),(.join 50 90,1),(.join 52 72,1),(.c4Ge 6 8,1),
  (.xy45 6 1,1),(.xy45 6 2,1),(.xy45 6 3,2),(.upper 0,21),(.upper 1,14),
  (.upper 2,11),(.upper 3,3),(.upper 4,14),(.upper 5,6),(.upper 6,6),
  (.upper 7,3),(.upper 8,15),(.upper 9,6),(.upper 10,4),(.upper 11,3),
  (.upper 12,6),(.upper 13,3),(.upper 14,3),(.present 15,3),(.absent 16,15),
  (.upper 17,6),(.upper 18,3),(.upper 21,3),(.present 23,6),(.upper 24,1),
  (.upper 26,3),(.present 27,3),(.present 29,6),(.present 31,9),(.absent 32,15),
  (.upper 33,5),(.upper 35,3),(.upper 37,3),(.present 39,6),(.upper 41,1),
  (.upper 42,1),(.present 43,3),(.present 45,3),(.present 47,9),(.absent 48,9),
  (.present 49,14),(.upper 50,1),(.present 51,3),(.present 53,3),(.present 55,9),
  (.present 57,3),(.present 59,9),(.present 61,9),(.present 63,15),(.absent 64,15),
  (.lower 71,1),(.lower 78,1),(.lower 79,1),(.absent 80,9),(.lower 83,1),
  (.lower 85,1),(.lower 86,1),(.present 95,15),(.absent 96,9),(.lower 99,1),
  (.lower 102,1),(.lower 103,1),(.present 111,15),(.lower 114,1),(.lower 115,1),
  (.lower 116,1),(.lower 117,1),(.present 119,15),(.lower 122,1),(.present 123,15),
  (.present 125,15),(.present 126,15),(.present 127,21)
]
private theorem reg14C1K4OrdL5Valid : checkReg14Valid 1 4 reg14C1K4OrdL5Yes reg14C1K4OrdL5No reg14C1K4OrdL5Rows = true := by decide
private theorem reg14C1K4OrdL5Off : reg14CertOffset reg14C1K4OrdL5Rows<(3:ℤ) := by decide
private theorem reg14C1K4OrdL5Coeff : checkReg14Coeff reg14C1K4OrdL5Rows 3 reg14OrdScore 128 = true := by decide
private def reg14C1K4OrdL6Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,21,23,25,27,29,31,34,35,38,39,42,43,46,47,51,55,59,63,95,111,119,123,125,126,127]
private def reg14C1K4OrdL6No : List ℕ := [16,32,33,48,64,80,96]
private def reg14C1K4OrdL6Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 78,1),(.join 2 28,2),(.join 2 112,1),(.join 3 84,1),(.join 4 56,1),
  (.join 5 74,1),(.join 5 104,1),(.join 6 56,1),(.join 6 104,1),(.join 9 36,1),
  (.join 9 112,1),(.join 17 36,2),(.join 17 40,2),(.join 17 44,2),(.join 17 66,1),
  (.join 17 70,2),(.join 17 77,2),(.join 17 100,2),(.join 18 46,4),(.join 18 76,2),
  (.join 19 72,3),(.join 20 41,2),(.join 20 42,1),(.join 20 67,1),(.join 20 74,1),
  (.join 20 108,1),(.join 21 40,1),(.join 21 72,1),(.join 22 34,2),(.join 24 36,1),
  (.join 24 37,1),(.join 24 98,2),(.join 25 66,1),(.join 25 97,2),(.join 26 34,2),
  (.join 34 67,1),(.join 34 73,2),(.join 34 81,1),(.join 34 84,1),(.join 34 88,2),
  (.join 35 68,4),(.join 35 72,2),(.join 36 92,1),(.join 37 40,1),(.join 38 82,1),
  (.join 40 69,2),(.join 42 82,1),(.join 46 66,2),(.join 49 66,1),(.join 49 81,1),
  (.join 50 68,2),(.join 51 65,4),(.join 52 65,2),(.c4Ge 6 8,1),(.xy45 6 2,1),
  (.xy45 6 3,1),(.upper 0,14),(.upper 1,9),(.upper 2,7),(.upper 3,5),
  (.upper 4,9),(.upper 5,4),(.upper 6,4),(.upper 7,2),(.upper 8,10),
  (.upper 9,4),(.upper 10,6),(.upper 11,2),(.upper 12,6),(.upper 13,2),
  (.upper 14,2),(.present 15,2),(.absent 16,10),(.present 17,7),(.present 19,1),
  (.present 23,2),(.upper 24,2),(.present 25,1),(.present 27,2),(.present 29,2),
  (.present 31,6),(.absent 32,10),(.absent 33,6),(.present 34,5),(.present 35,4),
  (.upper 36,1),(.upper 38,1),(.present 39,2),(.present 43,2),(.present 46,8),
  (.present 47,6),(.absent 48,6),(.present 51,6),(.present 55,6),(.present 59,6),
  (.present 63,10),(.absent 64,10),(.upper 66,1),(.lower 77,1),(.lower 79,2),
  (.absent 80,6),(.lower 87,1),(.lower 91,1),(.lower 93,1),(.lower 94,1),
  (.present 95,10),(.absent 96,6),(.lower 103,1),(.lower 107,1),(.lower 109,1),
  (.lower 110,1),(.present 111,10),(.lower 117,1),(.lower 118,1),(.present 119,10),
  (.lower 121,2),(.present 123,10),(.lower 124,2),(.present 125,10),(.present 126,10),
  (.present 127,14)
]
private theorem reg14C1K4OrdL6Valid : checkReg14Valid 1 4 reg14C1K4OrdL6Yes reg14C1K4OrdL6No reg14C1K4OrdL6Rows = true := by decide
private theorem reg14C1K4OrdL6Off : reg14CertOffset reg14C1K4OrdL6Rows<(2:ℤ) := by decide
private theorem reg14C1K4OrdL6Coeff : checkReg14Coeff reg14C1K4OrdL6Rows 2 reg14OrdScore 128 = true := by decide
private def reg14C1K4OrdL7Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,21,23,25,27,29,31,36,37,38,39,44,45,46,47,53,55,61,63,95,111,119,123,125,126,127]
private def reg14C1K4OrdL7No : List ℕ := [16,32,33,34,48,64,80,96]
private def reg14C1K4OrdL7Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 42,1),(.join 1 50,1),(.join 2 28,1),(.join 2 56,1),(.join 2 89,1),
  (.join 2 105,1),(.join 2 112,1),(.join 3 84,1),(.join 4 75,1),(.join 17 40,1),
  (.join 17 77,1),(.join 17 98,1),(.join 17 101,1),(.join 18 44,1),(.join 18 66,1),
  (.join 19 40,1),(.join 19 41,1),(.join 20 38,1),(.join 20 66,1),(.join 20 100,1),
  (.join 22 44,1),(.join 23 65,2),(.join 24 36,1),(.join 24 38,1),(.join 24 70,1),
  (.join 25 35,1),(.join 25 68,1),(.join 25 97,1),(.join 26 104,1),(.join 36 67,1),
  (.join 36 69,1),(.join 36 73,1),(.join 36 82,2),(.join 36 88,1),(.join 38 68,1),
  (.join 38 72,2),(.join 39 68,1),(.join 40 81,1),(.join 49 66,1),(.join 52 76,1),
  (.join 53 65,1),(.xy45 6 0,1),(.xy45 6 3,1),(.upper 0,7),(.upper 1,3),
  (.upper 3,2),(.upper 4,4),(.upper 5,3),(.upper 6,3),(.upper 7,1),
  (.upper 8,5),(.upper 9,3),(.upper 10,3),(.upper 11,1),(.upper 12,3),
  (.upper 13,1),(.upper 14,1),(.present 15,1),(.absent 16,5),(.present 17,1),
  (.upper 18,1),(.present 19,1),(.upper 21,1),(.present 23,3),(.present 25,2),
  (.present 27,1),(.present 29,1),(.present 31,3),(.absent 32,5),(.absent 33,3),
  (.absent 34,3),(.present 36,4),(.upper 37,1),(.present 38,4),(.present 39,2),
  (.present 44,1),(.present 45,1),(.present 46,1),(.present 47,3),(.absent 48,3),
  (.present 53,2),(.present 55,3),(.present 61,3),(.present 63,5),(.absent 64,5),
  (.upper 72,1),(.upper 74,1),(.absent 80,3),(.upper 87,1),(.upper 93,1),
  (.lower 94,1),(.present 95,5),(.absent 96,3),(.present 111,5),(.lower 118,1),
  (.present 119,5),(.upper 121,1),(.lower 122,1),(.present 123,5),(.present 125,5),
  (.present 126,5),(.present 127,7)
]
private theorem reg14C1K4OrdL7Valid : checkReg14Valid 1 4 reg14C1K4OrdL7Yes reg14C1K4OrdL7No reg14C1K4OrdL7Rows = true := by decide
private theorem reg14C1K4OrdL7Off : reg14CertOffset reg14C1K4OrdL7Rows<(1:ℤ) := by decide
private theorem reg14C1K4OrdL7Coeff : checkReg14Coeff reg14C1K4OrdL7Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C1K4OrdL8Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,21,23,25,27,29,31,40,41,42,43,44,45,46,47,57,59,61,63,95,111,119,123,125,126,127]
private def reg14C1K4OrdL8No : List ℕ := [16,32,33,34,36,48,64,80,96]
private def reg14C1K4OrdL8Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 50,1),(.join 1 52,1),(.join 2 28,2),(.join 2 108,3),(.join 3 52,1),
  (.join 4 35,1),(.join 4 99,1),(.join 5 50,1),(.join 6 49,1),(.join 6 112,2),
  (.join 8 83,1),(.join 8 85,1),(.join 9 70,2),(.join 11 68,1),(.join 12 81,2),
  (.join 12 82,1),(.join 17 71,2),(.join 17 72,1),(.join 17 74,2),(.join 17 76,1),
  (.join 17 98,2),(.join 17 100,2),(.join 18 44,6),(.join 19 37,1),(.join 19 73,1),
  (.join 19 97,1),(.join 20 40,1),(.join 20 97,1),(.join 20 101,1),(.join 20 102,1),
  (.join 20 104,2),(.join 21 35,1),(.join 22 38,2),(.join 24 40,1),(.join 24 42,2),
  (.join 24 44,2),(.join 24 78,1),(.join 26 73,1),(.join 26 86,1),(.join 29 65,1),
  (.join 37 66,1),(.join 40 67,2),(.join 40 68,3),(.join 40 69,2),(.join 40 82,1),
  (.join 40 84,2),(.join 41 66,3),(.join 41 68,1),(.join 41 72,1),(.join 42 88,2),
  (.join 45 72,1),(.join 56 66,2),(.join 56 72,1),(.join 57 65,5),(.join 57 72,1),
  (.join 60 76,1),(.c4Ge 6 8,1),(.nxy45 3 0,1),(.xy45 6 1,1),(.xy45 6 2,1),
  (.upper 0,14),(.upper 1,8),(.upper 2,5),(.upper 3,5),(.upper 4,8),
  (.upper 5,5),(.upper 6,3),(.upper 7,2),(.upper 8,8),(.upper 9,4),
  (.upper 10,6),(.upper 11,1),(.upper 12,3),(.upper 13,2),(.upper 14,2),
  (.present 15,2),(.absent 16,10),(.present 17,4),(.present 19,1),(.upper 21,1),
  (.present 23,1),(.upper 25,2),(.present 27,2),(.present 29,3),(.present 31,6),
  (.absent 32,10),(.absent 33,6),(.absent 34,6),(.absent 36,6),(.present 40,6),
  (.present 41,3),(.present 42,2),(.present 43,2),(.present 44,6),(.present 45,3),
  (.present 46,2),(.present 47,6),(.absent 48,6),(.upper 49,1),(.present 57,8),
  (.present 59,6),(.present 61,6),(.present 63,10),(.absent 64,10),(.upper 68,1),
  (.upper 72,1),(.lower 79,1),(.absent 80,6),(.lower 87,1),(.lower 94,1),
  (.present 95,10),(.absent 96,6),(.lower 103,1),(.lower 109,1),(.lower 110,1),
  (.present 111,10),(.lower 115,1),(.lower 118,1),(.present 119,10),(.present 123,10),
  (.present 125,10),(.present 126,10),(.present 127,14)
]
private theorem reg14C1K4OrdL8Valid : checkReg14Valid 1 4 reg14C1K4OrdL8Yes reg14C1K4OrdL8No reg14C1K4OrdL8Rows = true := by decide
private theorem reg14C1K4OrdL8Off : reg14CertOffset reg14C1K4OrdL8Rows<(2:ℤ) := by decide
private theorem reg14C1K4OrdL8Coeff : checkReg14Coeff reg14C1K4OrdL8Rows 2 reg14OrdScore 128 = true := by decide
private def reg14C1K4OrdL9Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,21,23,25,27,29,31,63,95,111,119,123,125,126,127]
private def reg14C1K4OrdL9No : List ℕ := [16,32,33,34,36,40,48,64,80,96]
private def reg14C1K4OrdL9Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 46,3),(.join 1 102,2),(.join 1 108,4),(.join 2 116,2),(.join 3 68,1),
  (.join 4 99,3),(.join 4 120,1),(.join 5 50,2),(.join 5 56,2),(.join 5 74,6),
  (.join 5 82,6),(.join 5 104,4),(.join 6 56,4),(.join 6 73,6),(.join 6 112,2),
  (.join 8 39,3),(.join 8 102,2),(.join 8 113,2),(.join 8 114,2),(.join 9 66,2),
  (.join 9 68,1),(.join 9 70,1),(.join 9 98,6),(.join 10 20,6),(.join 10 84,6),
  (.join 11 68,4),(.join 12 66,1),(.join 12 112,4),(.join 17 38,6),(.join 17 66,2),
  (.join 17 68,1),(.join 17 70,5),(.join 17 72,2),(.join 17 101,5),(.join 18 44,5),
  (.join 18 76,6),(.join 18 99,3),(.join 18 106,5),(.join 19 41,6),(.join 20 26,4),
  (.join 20 67,6),(.join 20 104,2),(.join 21 72,8),(.join 21 97,6),(.join 22 66,1),
  (.join 22 72,1),(.join 22 102,1),(.join 24 44,1),(.join 24 45,1),(.join 24 66,2),
  (.join 24 68,1),(.join 24 69,2),(.join 24 100,6),(.join 24 105,4),(.join 25 68,2),
  (.join 25 69,4),(.join 26 43,2),(.join 27 65,18),(.join 28 37,6),(.join 30 66,4),
  (.join 35 81,6),(.join 39 68,1),(.join 42 68,6),(.join 43 72,2),(.join 45 68,1),
  (.join 49 88,6),(.join 50 72,4),(.join 51 66,2),(.join 52 66,6),(.c4Ge 6 8,4),
  (.xy45 5 0,4),(.xy45 5 1,4),(.xy45 5 2,2),(.xy45 6 2,1),(.xy45 5 3,2),
  (.upper 0,42),(.upper 1,21),(.upper 2,28),(.upper 3,17),(.upper 4,26),
  (.present 5,2),(.upper 6,6),(.upper 7,6),(.upper 8,21),(.upper 9,8),
  (.upper 10,6),(.upper 11,2),(.upper 12,13),(.upper 13,6),(.upper 14,6),
  (.present 15,6),(.absent 16,30),(.present 17,3),(.lower 18,1),(.present 21,8),
  (.upper 22,3),(.present 23,6),(.upper 24,1),(.present 27,24),(.present 29,6),
  (.present 31,18),(.absent 32,30),(.absent 33,18),(.absent 34,18),(.absent 36,18),
  (.absent 40,18),(.lower 46,1),(.absent 48,18),(.lower 60,1),(.lower 61,1),
  (.lower 62,1),(.present 63,30),(.absent 64,30),(.lower 66,2),(.upper 72,1),
  (.absent 80,18),(.lower 93,1),(.present 95,30),(.absent 96,18),(.lower 103,1),
  (.lower 106,1),(.lower 108,1),(.lower 110,1),(.present 111,30),(.upper 115,1),
  (.lower 116,1),(.present 119,30),(.lower 120,1),(.lower 122,1),(.present 123,30),
  (.present 125,30),(.present 126,30),(.present 127,42)
]
private theorem reg14C1K4OrdL9Valid : checkReg14Valid 1 4 reg14C1K4OrdL9Yes reg14C1K4OrdL9No reg14C1K4OrdL9Rows = true := by decide
private theorem reg14C1K4OrdL9Off : reg14CertOffset reg14C1K4OrdL9Rows<(6:ℤ) := by decide
private theorem reg14C1K4OrdL9Coeff : checkReg14Coeff reg14C1K4OrdL9Rows 6 reg14OrdScore 128 = true := by decide
private def reg14C1K4OrdL10Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,63,95,111,119,123,125,126,127]
private def reg14C1K4OrdL10No : List ℕ := [16,17,18,20,24,32,33,34,36,40,48,64,65,66,68,72,80,96]
private def reg14C1K4OrdL10Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 22,1),(.join 1 38,1),(.join 1 70,1),(.join 3 28,1),(.join 3 44,1),
  (.join 5 50,1),(.join 6 97,1),(.join 8 112,1),(.join 9 84,1),(.join 9 100,1),
  (.join 10 49,1),(.join 10 69,1),(.join 19 98,1),(.join 21 67,1),(.join 35 73,1),
  (.join 41 81,1),(.join 56 76,1),(.c5Ge 1 6,1),(.c5Ge 2 6,1),(.nxy45 1 0,1),
  (.nxy45 2 1,1),(.nxy45 0 2,1),(.upper 0,7),(.upper 1,2),(.upper 2,5),
  (.upper 3,1),(.upper 4,5),(.upper 5,2),(.upper 6,2),(.upper 7,1),
  (.upper 8,4),(.upper 9,1),(.upper 10,1),(.upper 11,1),(.upper 12,3),
  (.upper 13,1),(.upper 14,1),(.present 15,1),(.absent 16,5),(.absent 17,3),
  (.absent 18,3),(.absent 20,3),(.absent 24,3),(.upper 25,1),(.upper 26,1),
  (.absent 32,5),(.absent 33,3),(.absent 34,3),(.absent 36,3),(.upper 37,1),
  (.absent 40,3),(.upper 42,1),(.absent 48,3),(.upper 52,1),(.lower 61,1),
  (.present 63,5),(.absent 64,5),(.absent 65,3),(.absent 66,3),(.absent 68,3),
  (.absent 72,3),(.upper 74,1),(.absent 80,3),(.upper 82,1),(.upper 88,1),
  (.lower 91,1),(.present 95,5),(.absent 96,3),(.upper 104,1),(.present 111,5),
  (.lower 117,1),(.present 119,5),(.lower 121,1),(.lower 122,1),(.present 123,5),
  (.present 125,5),(.present 126,5),(.present 127,7)
]
private theorem reg14C1K4OrdL10Valid : checkReg14Valid 1 4 reg14C1K4OrdL10Yes reg14C1K4OrdL10No reg14C1K4OrdL10Rows = true := by decide
private theorem reg14C1K4OrdL10Off : reg14CertOffset reg14C1K4OrdL10Rows<(1:ℤ) := by decide
private theorem reg14C1K4OrdL10Coeff : checkReg14Coeff reg14C1K4OrdL10Rows 1 reg14OrdScore 128 = true := by decide
theorem reg14_c1_k4_ord
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 1 4 S)
    (hYes0 : ∀ S, P S → reg14C1K4OrdYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C1K4OrdNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 4 ↔ i.val < 4) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14OrdScore a) = ∑ a ∈ S, reg14OrdScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14OrdScore a := by
  have _ := hSym
  by_cases h_orb0 : ∃ x ∈ reg14C1K4OrdOrb0, x ∈ S
  · obtain ⟨x, hxOrb, hxS⟩ := h_orb0
    have hxSpec := reg14C1K4OrdOrb0_spec x hxOrb
    have hbSpec : 48 < 128 ∧ popIn 4 48 = 0 ∧ popOut 4 48 = 2 := by decide
    obtain ⟨p, hp, hpx⟩ := exists_block_perm 4 x 48 hxSpec.1 hbSpec.1 (hxSpec.2.1.trans hbSpec.2.1.symm) (hxSpec.2.2.trans hbSpec.2.2.symm)
    obtain ⟨hP_o0, hEqSum⟩ := hSym S p hp hP
    rw [← hEqSum]
    let S_o0 := S.image (maskPerm7 p)
    change 0 ≤ ∑ a ∈ S_o0, reg14OrdScore a
    have h_48_in : 48 ∈ S_o0 := hpx ▸ mem_image_of_mem (maskPerm7 p) hxS
    have h_u_0_49 : 49 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_50 : 50 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_51 : 51 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 3 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_52 : 52 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_53 : 53 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 5 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_54 : 54 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_55 : 55 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 7 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_56 : 56 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_57 : 57 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 9 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_58 : 58 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_59 : 59 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 11 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_60 : 60 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_61 : 61 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 13 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_62 : 62 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 14 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    by_cases h_S_o0_65 : 65 ∈ S_o0
    ·
      have h_S_o0_u_65_67 : 67 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_69 : 69 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_71 : 71 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_73 : 73 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_75 : 75 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_77 : 77 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_79 : 79 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 14 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_113 : 113 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 48 h_48_in 65 h_S_o0_65
      have h_S_o0_u_65_115 : 115 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 50 h_u_0_50 65 h_S_o0_65
      have h_S_o0_u_65_117 : 117 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 52 h_u_0_52 65 h_S_o0_65
      have h_S_o0_u_65_121 : 121 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 56 h_u_0_56 65 h_S_o0_65
      refine reg14_linear_certificate 1 4 S_o0 reg14C1K4OrdL0Yes reg14C1K4OrdL0No reg14OrdScore reg14C1K4OrdL0Rows 1
        (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K4OrdL0Valid (by decide) reg14C1K4OrdL0Off reg14C1K4OrdL0Coeff
      · intro a ha
        by_cases hy0 : a ∈ reg14C1K4OrdYes0
        · exact hYes0 S_o0 hP_o0 hy0
        · have hcov : ∀ x ∈ reg14C1K4OrdL0Yes, x ∈ reg14C1K4OrdYes0 ∨ x ∈ ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,65,67,69,71,73,75,77,79,113,115,117,121] : List ℕ) := by decide
          have hex : a ∈ ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,65,67,69,71,73,75,77,79,113,115,117,121] : List ℕ) := (hcov a ha).resolve_left hy0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
          rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact h_48_in
          · exact h_u_0_49
          · exact h_u_0_50
          · exact h_u_0_51
          · exact h_u_0_52
          · exact h_u_0_53
          · exact h_u_0_54
          · exact h_u_0_55
          · exact h_u_0_56
          · exact h_u_0_57
          · exact h_u_0_58
          · exact h_u_0_59
          · exact h_u_0_60
          · exact h_u_0_61
          · exact h_u_0_62
          · exact h_S_o0_65
          · exact h_S_o0_u_65_67
          · exact h_S_o0_u_65_69
          · exact h_S_o0_u_65_71
          · exact h_S_o0_u_65_73
          · exact h_S_o0_u_65_75
          · exact h_S_o0_u_65_77
          · exact h_S_o0_u_65_79
          · exact h_S_o0_u_65_113
          · exact h_S_o0_u_65_115
          · exact h_S_o0_u_65_117
          · exact h_S_o0_u_65_121
      · intro a ha aS
        have hsub : ∀ x ∈ reg14C1K4OrdL0No, x ∈ reg14C1K4OrdNo0 := by decide
        exact disjoint_left.mp (hNo0 S_o0 hP_o0) (hsub a ha) aS
    ·
      by_cases h_S_o0_66 : 66 ∈ S_o0
      ·
        have h_S_o0_u_66_67 : 67 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_70 : 70 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_71 : 71 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 5 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_74 : 74 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_75 : 75 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 9 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_78 : 78 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_79 : 79 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 13 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_114 : 114 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 48 h_48_in 66 h_S_o0_66
        have h_S_o0_u_66_115 : 115 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 49 h_u_0_49 66 h_S_o0_66
        have h_S_o0_u_66_118 : 118 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 52 h_u_0_52 66 h_S_o0_66
        have h_S_o0_u_66_122 : 122 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 56 h_u_0_56 66 h_S_o0_66
        refine reg14_linear_certificate 1 4 S_o0 reg14C1K4OrdL1Yes reg14C1K4OrdL1No reg14OrdScore reg14C1K4OrdL1Rows 1
          (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K4OrdL1Valid (by decide) reg14C1K4OrdL1Off reg14C1K4OrdL1Coeff
        · intro a ha
          by_cases hy0 : a ∈ reg14C1K4OrdYes0
          · exact hYes0 S_o0 hP_o0 hy0
          · have hcov : ∀ x ∈ reg14C1K4OrdL1Yes, x ∈ reg14C1K4OrdYes0 ∨ x ∈ ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,66,67,70,71,74,75,78,79,114,115,118,122] : List ℕ) := by decide
            have hex : a ∈ ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,66,67,70,71,74,75,78,79,114,115,118,122] : List ℕ) := (hcov a ha).resolve_left hy0
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
            rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact h_48_in
            · exact h_u_0_49
            · exact h_u_0_50
            · exact h_u_0_51
            · exact h_u_0_52
            · exact h_u_0_53
            · exact h_u_0_54
            · exact h_u_0_55
            · exact h_u_0_56
            · exact h_u_0_57
            · exact h_u_0_58
            · exact h_u_0_59
            · exact h_u_0_60
            · exact h_u_0_61
            · exact h_u_0_62
            · exact h_S_o0_66
            · exact h_S_o0_u_66_67
            · exact h_S_o0_u_66_70
            · exact h_S_o0_u_66_71
            · exact h_S_o0_u_66_74
            · exact h_S_o0_u_66_75
            · exact h_S_o0_u_66_78
            · exact h_S_o0_u_66_79
            · exact h_S_o0_u_66_114
            · exact h_S_o0_u_66_115
            · exact h_S_o0_u_66_118
            · exact h_S_o0_u_66_122
        · intro a ha aS
          by_cases hn0 : a ∈ reg14C1K4OrdNo0
          · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
          · have hcov : ∀ x ∈ reg14C1K4OrdL1No, x ∈ reg14C1K4OrdNo0 ∨ x ∈ ([65] : List ℕ) := by decide
            have hrem : a ∈ ([65] : List ℕ) := by have hm := hcov a ha; tauto
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
            subst a; exact h_S_o0_65 aS
      ·
        by_cases h_S_o0_68 : 68 ∈ S_o0
        ·
          have h_S_o0_u_68_69 : 69 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_70 : 70 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_71 : 71 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 3 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_76 : 76 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_77 : 77 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 9 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_78 : 78 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_79 : 79 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 11 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_116 : 116 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 48 h_48_in 68 h_S_o0_68
          have h_S_o0_u_68_117 : 117 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 49 h_u_0_49 68 h_S_o0_68
          have h_S_o0_u_68_118 : 118 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 50 h_u_0_50 68 h_S_o0_68
          have h_S_o0_u_68_124 : 124 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 56 h_u_0_56 68 h_S_o0_68
          refine reg14_linear_certificate 1 4 S_o0 reg14C1K4OrdL2Yes reg14C1K4OrdL2No reg14OrdScore reg14C1K4OrdL2Rows 1
            (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K4OrdL2Valid (by decide) reg14C1K4OrdL2Off reg14C1K4OrdL2Coeff
          · intro a ha
            by_cases hy0 : a ∈ reg14C1K4OrdYes0
            · exact hYes0 S_o0 hP_o0 hy0
            · have hcov : ∀ x ∈ reg14C1K4OrdL2Yes, x ∈ reg14C1K4OrdYes0 ∨ x ∈ ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,68,69,70,71,76,77,78,79,116,117,118,124] : List ℕ) := by decide
              have hex : a ∈ ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,68,69,70,71,76,77,78,79,116,117,118,124] : List ℕ) := (hcov a ha).resolve_left hy0
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
              rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact h_48_in
              · exact h_u_0_49
              · exact h_u_0_50
              · exact h_u_0_51
              · exact h_u_0_52
              · exact h_u_0_53
              · exact h_u_0_54
              · exact h_u_0_55
              · exact h_u_0_56
              · exact h_u_0_57
              · exact h_u_0_58
              · exact h_u_0_59
              · exact h_u_0_60
              · exact h_u_0_61
              · exact h_u_0_62
              · exact h_S_o0_68
              · exact h_S_o0_u_68_69
              · exact h_S_o0_u_68_70
              · exact h_S_o0_u_68_71
              · exact h_S_o0_u_68_76
              · exact h_S_o0_u_68_77
              · exact h_S_o0_u_68_78
              · exact h_S_o0_u_68_79
              · exact h_S_o0_u_68_116
              · exact h_S_o0_u_68_117
              · exact h_S_o0_u_68_118
              · exact h_S_o0_u_68_124
          · intro a ha aS
            by_cases hn0 : a ∈ reg14C1K4OrdNo0
            · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
            · have hcov : ∀ x ∈ reg14C1K4OrdL2No, x ∈ reg14C1K4OrdNo0 ∨ x ∈ ([65,66] : List ℕ) := by decide
              have hrem : a ∈ ([65,66] : List ℕ) := by have hm := hcov a ha; tauto
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
              rcases hrem with rfl|rfl
              · exact h_S_o0_65 aS
              · exact h_S_o0_66 aS
        ·
          by_cases h_S_o0_72 : 72 ∈ S_o0
          ·
            have h_S_o0_u_72_73 : 73 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_74 : 74 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_75 : 75 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 3 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_76 : 76 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_77 : 77 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 5 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_78 : 78 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_79 : 79 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 7 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_120 : 120 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 48 h_48_in 72 h_S_o0_72
            have h_S_o0_u_72_121 : 121 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 49 h_u_0_49 72 h_S_o0_72
            have h_S_o0_u_72_122 : 122 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 50 h_u_0_50 72 h_S_o0_72
            have h_S_o0_u_72_124 : 124 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 52 h_u_0_52 72 h_S_o0_72
            refine reg14_linear_certificate 1 4 S_o0 reg14C1K4OrdL3Yes reg14C1K4OrdL3No reg14OrdScore reg14C1K4OrdL3Rows 1
              (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K4OrdL3Valid (by decide) reg14C1K4OrdL3Off reg14C1K4OrdL3Coeff
            · intro a ha
              by_cases hy0 : a ∈ reg14C1K4OrdYes0
              · exact hYes0 S_o0 hP_o0 hy0
              · have hcov : ∀ x ∈ reg14C1K4OrdL3Yes, x ∈ reg14C1K4OrdYes0 ∨ x ∈ ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,72,73,74,75,76,77,78,79,120,121,122,124] : List ℕ) := by decide
                have hex : a ∈ ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,72,73,74,75,76,77,78,79,120,121,122,124] : List ℕ) := (hcov a ha).resolve_left hy0
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h_48_in
                · exact h_u_0_49
                · exact h_u_0_50
                · exact h_u_0_51
                · exact h_u_0_52
                · exact h_u_0_53
                · exact h_u_0_54
                · exact h_u_0_55
                · exact h_u_0_56
                · exact h_u_0_57
                · exact h_u_0_58
                · exact h_u_0_59
                · exact h_u_0_60
                · exact h_u_0_61
                · exact h_u_0_62
                · exact h_S_o0_72
                · exact h_S_o0_u_72_73
                · exact h_S_o0_u_72_74
                · exact h_S_o0_u_72_75
                · exact h_S_o0_u_72_76
                · exact h_S_o0_u_72_77
                · exact h_S_o0_u_72_78
                · exact h_S_o0_u_72_79
                · exact h_S_o0_u_72_120
                · exact h_S_o0_u_72_121
                · exact h_S_o0_u_72_122
                · exact h_S_o0_u_72_124
            · intro a ha aS
              by_cases hn0 : a ∈ reg14C1K4OrdNo0
              · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
              · have hcov : ∀ x ∈ reg14C1K4OrdL3No, x ∈ reg14C1K4OrdNo0 ∨ x ∈ ([65,66,68] : List ℕ) := by decide
                have hrem : a ∈ ([65,66,68] : List ℕ) := by have hm := hcov a ha; tauto
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                rcases hrem with rfl|rfl|rfl
                · exact h_S_o0_65 aS
                · exact h_S_o0_66 aS
                · exact h_S_o0_68 aS
          ·
            refine reg14_linear_certificate 1 4 S_o0 reg14C1K4OrdL4Yes reg14C1K4OrdL4No reg14OrdScore reg14C1K4OrdL4Rows 4
              (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K4OrdL4Valid (by decide) reg14C1K4OrdL4Off reg14C1K4OrdL4Coeff
            · intro a ha
              by_cases hy0 : a ∈ reg14C1K4OrdYes0
              · exact hYes0 S_o0 hP_o0 hy0
              · have hcov : ∀ x ∈ reg14C1K4OrdL4Yes, x ∈ reg14C1K4OrdYes0 ∨ x ∈ ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62] : List ℕ) := by decide
                have hex : a ∈ ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62] : List ℕ) := (hcov a ha).resolve_left hy0
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h_48_in
                · exact h_u_0_49
                · exact h_u_0_50
                · exact h_u_0_51
                · exact h_u_0_52
                · exact h_u_0_53
                · exact h_u_0_54
                · exact h_u_0_55
                · exact h_u_0_56
                · exact h_u_0_57
                · exact h_u_0_58
                · exact h_u_0_59
                · exact h_u_0_60
                · exact h_u_0_61
                · exact h_u_0_62
            · intro a ha aS
              by_cases hn0 : a ∈ reg14C1K4OrdNo0
              · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
              · have hcov : ∀ x ∈ reg14C1K4OrdL4No, x ∈ reg14C1K4OrdNo0 ∨ x ∈ ([65,66,68,72] : List ℕ) := by decide
                have hrem : a ∈ ([65,66,68,72] : List ℕ) := by have hm := hcov a ha; tauto
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                rcases hrem with rfl|rfl|rfl|rfl
                · exact h_S_o0_65 aS
                · exact h_S_o0_66 aS
                · exact h_S_o0_68 aS
                · exact h_S_o0_72 aS
  · have hDisjOrb0 : Disjoint reg14C1K4OrdOrb0 S := by
      refine disjoint_left.mpr (fun x hx hS => h_orb0 ⟨x, hx, hS⟩)
    by_cases h_orb1 : ∃ x ∈ reg14C1K4OrdOrb1, x ∈ S
    · obtain ⟨x, hxOrb, hxS⟩ := h_orb1
      have hxSpec := reg14C1K4OrdOrb1_spec x hxOrb
      have hbSpec : 17 < 128 ∧ popIn 4 17 = 1 ∧ popOut 4 17 = 1 := by decide
      obtain ⟨p, hp, hpx⟩ := exists_block_perm 4 x 17 hxSpec.1 hbSpec.1 (hxSpec.2.1.trans hbSpec.2.1.symm) (hxSpec.2.2.trans hbSpec.2.2.symm)
      obtain ⟨hP_o1, hEqSum⟩ := hSym S p hp hP
      rw [← hEqSum]
      let S_o1 := S.image (maskPerm7 p)
      change 0 ≤ ∑ a ∈ S_o1, reg14OrdScore a
      have h_17_in : 17 ∈ S_o1 := hpx ▸ mem_image_of_mem (maskPerm7 p) hxS
      have hNoOrb_1_0 : Disjoint reg14C1K4OrdOrb0 S_o1 := by
        refine disjoint_image_maskPerm7_of_orbit 4 p hp reg14C1K4OrdOrb0 S (hHyp S hP).sub ?_ hDisjOrb0
        exact orbit_closed_of_spec 4 reg14C1K4OrdOrb0 0 2 (by decide)
      have h_u_1_19 : 19 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 2 (hYes0 S_o1 hP_o1 (by decide)) 17 h_17_in
      have h_u_1_21 : 21 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 4 (hYes0 S_o1 hP_o1 (by decide)) 17 h_17_in
      have h_u_1_23 : 23 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 6 (hYes0 S_o1 hP_o1 (by decide)) 17 h_17_in
      have h_u_1_25 : 25 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 8 (hYes0 S_o1 hP_o1 (by decide)) 17 h_17_in
      have h_u_1_27 : 27 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 10 (hYes0 S_o1 hP_o1 (by decide)) 17 h_17_in
      have h_u_1_29 : 29 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 12 (hYes0 S_o1 hP_o1 (by decide)) 17 h_17_in
      have h_u_1_31 : 31 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 14 (hYes0 S_o1 hP_o1 (by decide)) 17 h_17_in
      by_cases h_S_o1_33 : 33 ∈ S_o1
      ·
        have h_S_o1_u_33_35 : 35 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 2 (hYes0 S_o1 hP_o1 (by decide)) 33 h_S_o1_33
        have h_S_o1_u_33_37 : 37 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 4 (hYes0 S_o1 hP_o1 (by decide)) 33 h_S_o1_33
        have h_S_o1_u_33_39 : 39 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 6 (hYes0 S_o1 hP_o1 (by decide)) 33 h_S_o1_33
        have h_S_o1_u_33_41 : 41 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 8 (hYes0 S_o1 hP_o1 (by decide)) 33 h_S_o1_33
        have h_S_o1_u_33_43 : 43 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 10 (hYes0 S_o1 hP_o1 (by decide)) 33 h_S_o1_33
        have h_S_o1_u_33_45 : 45 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 12 (hYes0 S_o1 hP_o1 (by decide)) 33 h_S_o1_33
        have h_S_o1_u_33_47 : 47 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 14 (hYes0 S_o1 hP_o1 (by decide)) 33 h_S_o1_33
        have h_S_o1_u_33_49 : 49 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 17 h_17_in 33 h_S_o1_33
        have h_S_o1_u_33_51 : 51 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 19 h_u_1_19 33 h_S_o1_33
        have h_S_o1_u_33_53 : 53 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 21 h_u_1_21 33 h_S_o1_33
        have h_S_o1_u_33_55 : 55 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 23 h_u_1_23 33 h_S_o1_33
        have h_S_o1_u_33_57 : 57 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 25 h_u_1_25 33 h_S_o1_33
        have h_S_o1_u_33_59 : 59 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 27 h_u_1_27 33 h_S_o1_33
        have h_S_o1_u_33_61 : 61 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 29 h_u_1_29 33 h_S_o1_33
        refine reg14_linear_certificate 1 4 S_o1 reg14C1K4OrdL5Yes reg14C1K4OrdL5No reg14OrdScore reg14C1K4OrdL5Rows 3
          (hHyp S_o1 hP_o1) ?_ ?_ reg14C1K4OrdL5Valid (by decide) reg14C1K4OrdL5Off reg14C1K4OrdL5Coeff
        · intro a ha
          by_cases hy0 : a ∈ reg14C1K4OrdYes0
          · exact hYes0 S_o1 hP_o1 hy0
          · have hcov : ∀ x ∈ reg14C1K4OrdL5Yes, x ∈ reg14C1K4OrdYes0 ∨ x ∈ ([17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61] : List ℕ) := by decide
            have hex : a ∈ ([17,19,21,23,25,27,29,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61] : List ℕ) := (hcov a ha).resolve_left hy0
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
            rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact h_17_in
            · exact h_u_1_19
            · exact h_u_1_21
            · exact h_u_1_23
            · exact h_u_1_25
            · exact h_u_1_27
            · exact h_u_1_29
            · exact h_u_1_31
            · exact h_S_o1_33
            · exact h_S_o1_u_33_35
            · exact h_S_o1_u_33_37
            · exact h_S_o1_u_33_39
            · exact h_S_o1_u_33_41
            · exact h_S_o1_u_33_43
            · exact h_S_o1_u_33_45
            · exact h_S_o1_u_33_47
            · exact h_S_o1_u_33_49
            · exact h_S_o1_u_33_51
            · exact h_S_o1_u_33_53
            · exact h_S_o1_u_33_55
            · exact h_S_o1_u_33_57
            · exact h_S_o1_u_33_59
            · exact h_S_o1_u_33_61
        · intro a ha aS
          by_cases hn0 : a ∈ reg14C1K4OrdNo0
          · exact disjoint_left.mp (hNo0 S_o1 hP_o1) hn0 aS
          · by_cases horb0 : a ∈ reg14C1K4OrdOrb0
            · exact disjoint_left.mp hNoOrb_1_0 horb0 aS
            · exfalso
              have hcov : ∀ x ∈ reg14C1K4OrdL5No, x ∈ reg14C1K4OrdNo0 ∨ x ∈ reg14C1K4OrdOrb0 := by decide
              have hm := hcov a ha; tauto
      ·
        by_cases h_S_o1_34 : 34 ∈ S_o1
        ·
          have h_S_o1_u_34_35 : 35 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 1 (hYes0 S_o1 hP_o1 (by decide)) 34 h_S_o1_34
          have h_S_o1_u_34_38 : 38 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 4 (hYes0 S_o1 hP_o1 (by decide)) 34 h_S_o1_34
          have h_S_o1_u_34_39 : 39 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 5 (hYes0 S_o1 hP_o1 (by decide)) 34 h_S_o1_34
          have h_S_o1_u_34_42 : 42 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 8 (hYes0 S_o1 hP_o1 (by decide)) 34 h_S_o1_34
          have h_S_o1_u_34_43 : 43 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 9 (hYes0 S_o1 hP_o1 (by decide)) 34 h_S_o1_34
          have h_S_o1_u_34_46 : 46 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 12 (hYes0 S_o1 hP_o1 (by decide)) 34 h_S_o1_34
          have h_S_o1_u_34_47 : 47 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 13 (hYes0 S_o1 hP_o1 (by decide)) 34 h_S_o1_34
          have h_S_o1_u_34_51 : 51 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 17 h_17_in 34 h_S_o1_34
          have h_S_o1_u_34_55 : 55 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 21 h_u_1_21 34 h_S_o1_34
          have h_S_o1_u_34_59 : 59 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 25 h_u_1_25 34 h_S_o1_34
          refine reg14_linear_certificate 1 4 S_o1 reg14C1K4OrdL6Yes reg14C1K4OrdL6No reg14OrdScore reg14C1K4OrdL6Rows 2
            (hHyp S_o1 hP_o1) ?_ ?_ reg14C1K4OrdL6Valid (by decide) reg14C1K4OrdL6Off reg14C1K4OrdL6Coeff
          · intro a ha
            by_cases hy0 : a ∈ reg14C1K4OrdYes0
            · exact hYes0 S_o1 hP_o1 hy0
            · have hcov : ∀ x ∈ reg14C1K4OrdL6Yes, x ∈ reg14C1K4OrdYes0 ∨ x ∈ ([17,19,21,23,25,27,29,31,34,35,38,39,42,43,46,47,51,55,59] : List ℕ) := by decide
              have hex : a ∈ ([17,19,21,23,25,27,29,31,34,35,38,39,42,43,46,47,51,55,59] : List ℕ) := (hcov a ha).resolve_left hy0
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
              rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact h_17_in
              · exact h_u_1_19
              · exact h_u_1_21
              · exact h_u_1_23
              · exact h_u_1_25
              · exact h_u_1_27
              · exact h_u_1_29
              · exact h_u_1_31
              · exact h_S_o1_34
              · exact h_S_o1_u_34_35
              · exact h_S_o1_u_34_38
              · exact h_S_o1_u_34_39
              · exact h_S_o1_u_34_42
              · exact h_S_o1_u_34_43
              · exact h_S_o1_u_34_46
              · exact h_S_o1_u_34_47
              · exact h_S_o1_u_34_51
              · exact h_S_o1_u_34_55
              · exact h_S_o1_u_34_59
          · intro a ha aS
            by_cases hn0 : a ∈ reg14C1K4OrdNo0
            · exact disjoint_left.mp (hNo0 S_o1 hP_o1) hn0 aS
            · by_cases horb0 : a ∈ reg14C1K4OrdOrb0
              · exact disjoint_left.mp hNoOrb_1_0 horb0 aS
              · have hcov : ∀ x ∈ reg14C1K4OrdL6No, x ∈ reg14C1K4OrdNo0 ∨ x ∈ reg14C1K4OrdOrb0 ∨ x ∈ ([33] : List ℕ) := by decide
                have hrem : a ∈ ([33] : List ℕ) := by have hm := hcov a ha; tauto
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                subst a; exact h_S_o1_33 aS
        ·
          by_cases h_S_o1_36 : 36 ∈ S_o1
          ·
            have h_S_o1_u_36_37 : 37 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 1 (hYes0 S_o1 hP_o1 (by decide)) 36 h_S_o1_36
            have h_S_o1_u_36_38 : 38 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 2 (hYes0 S_o1 hP_o1 (by decide)) 36 h_S_o1_36
            have h_S_o1_u_36_39 : 39 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 3 (hYes0 S_o1 hP_o1 (by decide)) 36 h_S_o1_36
            have h_S_o1_u_36_44 : 44 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 8 (hYes0 S_o1 hP_o1 (by decide)) 36 h_S_o1_36
            have h_S_o1_u_36_45 : 45 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 9 (hYes0 S_o1 hP_o1 (by decide)) 36 h_S_o1_36
            have h_S_o1_u_36_46 : 46 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 10 (hYes0 S_o1 hP_o1 (by decide)) 36 h_S_o1_36
            have h_S_o1_u_36_47 : 47 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 11 (hYes0 S_o1 hP_o1 (by decide)) 36 h_S_o1_36
            have h_S_o1_u_36_53 : 53 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 17 h_17_in 36 h_S_o1_36
            have h_S_o1_u_36_55 : 55 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 19 h_u_1_19 36 h_S_o1_36
            have h_S_o1_u_36_61 : 61 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 25 h_u_1_25 36 h_S_o1_36
            refine reg14_linear_certificate 1 4 S_o1 reg14C1K4OrdL7Yes reg14C1K4OrdL7No reg14OrdScore reg14C1K4OrdL7Rows 1
              (hHyp S_o1 hP_o1) ?_ ?_ reg14C1K4OrdL7Valid (by decide) reg14C1K4OrdL7Off reg14C1K4OrdL7Coeff
            · intro a ha
              by_cases hy0 : a ∈ reg14C1K4OrdYes0
              · exact hYes0 S_o1 hP_o1 hy0
              · have hcov : ∀ x ∈ reg14C1K4OrdL7Yes, x ∈ reg14C1K4OrdYes0 ∨ x ∈ ([17,19,21,23,25,27,29,31,36,37,38,39,44,45,46,47,53,55,61] : List ℕ) := by decide
                have hex : a ∈ ([17,19,21,23,25,27,29,31,36,37,38,39,44,45,46,47,53,55,61] : List ℕ) := (hcov a ha).resolve_left hy0
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h_17_in
                · exact h_u_1_19
                · exact h_u_1_21
                · exact h_u_1_23
                · exact h_u_1_25
                · exact h_u_1_27
                · exact h_u_1_29
                · exact h_u_1_31
                · exact h_S_o1_36
                · exact h_S_o1_u_36_37
                · exact h_S_o1_u_36_38
                · exact h_S_o1_u_36_39
                · exact h_S_o1_u_36_44
                · exact h_S_o1_u_36_45
                · exact h_S_o1_u_36_46
                · exact h_S_o1_u_36_47
                · exact h_S_o1_u_36_53
                · exact h_S_o1_u_36_55
                · exact h_S_o1_u_36_61
            · intro a ha aS
              by_cases hn0 : a ∈ reg14C1K4OrdNo0
              · exact disjoint_left.mp (hNo0 S_o1 hP_o1) hn0 aS
              · by_cases horb0 : a ∈ reg14C1K4OrdOrb0
                · exact disjoint_left.mp hNoOrb_1_0 horb0 aS
                · have hcov : ∀ x ∈ reg14C1K4OrdL7No, x ∈ reg14C1K4OrdNo0 ∨ x ∈ reg14C1K4OrdOrb0 ∨ x ∈ ([33,34] : List ℕ) := by decide
                  have hrem : a ∈ ([33,34] : List ℕ) := by have hm := hcov a ha; tauto
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                  rcases hrem with rfl|rfl
                  · exact h_S_o1_33 aS
                  · exact h_S_o1_34 aS
          ·
            by_cases h_S_o1_40 : 40 ∈ S_o1
            ·
              have h_S_o1_u_40_41 : 41 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 1 (hYes0 S_o1 hP_o1 (by decide)) 40 h_S_o1_40
              have h_S_o1_u_40_42 : 42 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 2 (hYes0 S_o1 hP_o1 (by decide)) 40 h_S_o1_40
              have h_S_o1_u_40_43 : 43 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 3 (hYes0 S_o1 hP_o1 (by decide)) 40 h_S_o1_40
              have h_S_o1_u_40_44 : 44 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 4 (hYes0 S_o1 hP_o1 (by decide)) 40 h_S_o1_40
              have h_S_o1_u_40_45 : 45 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 5 (hYes0 S_o1 hP_o1 (by decide)) 40 h_S_o1_40
              have h_S_o1_u_40_46 : 46 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 6 (hYes0 S_o1 hP_o1 (by decide)) 40 h_S_o1_40
              have h_S_o1_u_40_47 : 47 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 7 (hYes0 S_o1 hP_o1 (by decide)) 40 h_S_o1_40
              have h_S_o1_u_40_57 : 57 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 17 h_17_in 40 h_S_o1_40
              have h_S_o1_u_40_59 : 59 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 19 h_u_1_19 40 h_S_o1_40
              have h_S_o1_u_40_61 : 61 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 21 h_u_1_21 40 h_S_o1_40
              refine reg14_linear_certificate 1 4 S_o1 reg14C1K4OrdL8Yes reg14C1K4OrdL8No reg14OrdScore reg14C1K4OrdL8Rows 2
                (hHyp S_o1 hP_o1) ?_ ?_ reg14C1K4OrdL8Valid (by decide) reg14C1K4OrdL8Off reg14C1K4OrdL8Coeff
              · intro a ha
                by_cases hy0 : a ∈ reg14C1K4OrdYes0
                · exact hYes0 S_o1 hP_o1 hy0
                · have hcov : ∀ x ∈ reg14C1K4OrdL8Yes, x ∈ reg14C1K4OrdYes0 ∨ x ∈ ([17,19,21,23,25,27,29,31,40,41,42,43,44,45,46,47,57,59,61] : List ℕ) := by decide
                  have hex : a ∈ ([17,19,21,23,25,27,29,31,40,41,42,43,44,45,46,47,57,59,61] : List ℕ) := (hcov a ha).resolve_left hy0
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                  rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                  · exact h_17_in
                  · exact h_u_1_19
                  · exact h_u_1_21
                  · exact h_u_1_23
                  · exact h_u_1_25
                  · exact h_u_1_27
                  · exact h_u_1_29
                  · exact h_u_1_31
                  · exact h_S_o1_40
                  · exact h_S_o1_u_40_41
                  · exact h_S_o1_u_40_42
                  · exact h_S_o1_u_40_43
                  · exact h_S_o1_u_40_44
                  · exact h_S_o1_u_40_45
                  · exact h_S_o1_u_40_46
                  · exact h_S_o1_u_40_47
                  · exact h_S_o1_u_40_57
                  · exact h_S_o1_u_40_59
                  · exact h_S_o1_u_40_61
              · intro a ha aS
                by_cases hn0 : a ∈ reg14C1K4OrdNo0
                · exact disjoint_left.mp (hNo0 S_o1 hP_o1) hn0 aS
                · by_cases horb0 : a ∈ reg14C1K4OrdOrb0
                  · exact disjoint_left.mp hNoOrb_1_0 horb0 aS
                  · have hcov : ∀ x ∈ reg14C1K4OrdL8No, x ∈ reg14C1K4OrdNo0 ∨ x ∈ reg14C1K4OrdOrb0 ∨ x ∈ ([33,34,36] : List ℕ) := by decide
                    have hrem : a ∈ ([33,34,36] : List ℕ) := by have hm := hcov a ha; tauto
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                    rcases hrem with rfl|rfl|rfl
                    · exact h_S_o1_33 aS
                    · exact h_S_o1_34 aS
                    · exact h_S_o1_36 aS
            ·
              refine reg14_linear_certificate 1 4 S_o1 reg14C1K4OrdL9Yes reg14C1K4OrdL9No reg14OrdScore reg14C1K4OrdL9Rows 6
                (hHyp S_o1 hP_o1) ?_ ?_ reg14C1K4OrdL9Valid (by decide) reg14C1K4OrdL9Off reg14C1K4OrdL9Coeff
              · intro a ha
                by_cases hy0 : a ∈ reg14C1K4OrdYes0
                · exact hYes0 S_o1 hP_o1 hy0
                · have hcov : ∀ x ∈ reg14C1K4OrdL9Yes, x ∈ reg14C1K4OrdYes0 ∨ x ∈ ([17,19,21,23,25,27,29,31] : List ℕ) := by decide
                  have hex : a ∈ ([17,19,21,23,25,27,29,31] : List ℕ) := (hcov a ha).resolve_left hy0
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                  rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                  · exact h_17_in
                  · exact h_u_1_19
                  · exact h_u_1_21
                  · exact h_u_1_23
                  · exact h_u_1_25
                  · exact h_u_1_27
                  · exact h_u_1_29
                  · exact h_u_1_31
              · intro a ha aS
                by_cases hn0 : a ∈ reg14C1K4OrdNo0
                · exact disjoint_left.mp (hNo0 S_o1 hP_o1) hn0 aS
                · by_cases horb0 : a ∈ reg14C1K4OrdOrb0
                  · exact disjoint_left.mp hNoOrb_1_0 horb0 aS
                  · have hcov : ∀ x ∈ reg14C1K4OrdL9No, x ∈ reg14C1K4OrdNo0 ∨ x ∈ reg14C1K4OrdOrb0 ∨ x ∈ ([33,34,36,40] : List ℕ) := by decide
                    have hrem : a ∈ ([33,34,36,40] : List ℕ) := by have hm := hcov a ha; tauto
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                    rcases hrem with rfl|rfl|rfl|rfl
                    · exact h_S_o1_33 aS
                    · exact h_S_o1_34 aS
                    · exact h_S_o1_36 aS
                    · exact h_S_o1_40 aS
    · have hDisjOrb1 : Disjoint reg14C1K4OrdOrb1 S := by
        refine disjoint_left.mpr (fun x hx hS => h_orb1 ⟨x, hx, hS⟩)
      refine reg14_linear_certificate 1 4 S reg14C1K4OrdL10Yes reg14C1K4OrdL10No reg14OrdScore reg14C1K4OrdL10Rows 1
        (hHyp S hP) ?_ ?_ reg14C1K4OrdL10Valid (by decide) reg14C1K4OrdL10Off reg14C1K4OrdL10Coeff
      · intro a ha
        have hsub : ∀ x ∈ reg14C1K4OrdL10Yes, x ∈ reg14C1K4OrdYes0 := by decide
        exact hYes0 S hP (hsub a ha)
      · intro a ha aS
        by_cases hn0 : a ∈ reg14C1K4OrdNo0
        · exact disjoint_left.mp (hNo0 S hP) hn0 aS
        · by_cases horb0 : a ∈ reg14C1K4OrdOrb0
          · exact disjoint_left.mp hDisjOrb0 horb0 aS
          · by_cases horb1 : a ∈ reg14C1K4OrdOrb1
            · exact disjoint_left.mp hDisjOrb1 horb1 aS
            · exfalso
              have hcov : ∀ x ∈ reg14C1K4OrdL10No, x ∈ reg14C1K4OrdNo0 ∨ x ∈ reg14C1K4OrdOrb0 ∨ x ∈ reg14C1K4OrdOrb1 := by decide
              have hm := hcov a ha; tauto

def reg14C1K4IntYes0 : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,63,95,111,119,123,125,126,127}
def reg14C1K4IntNo0 : Finset ℕ := {16,32,64}
private def reg14C1K4IntOrb0 : Finset ℕ := {48,80,96}
private theorem reg14C1K4IntOrb0_spec :
    ∀ x ∈ reg14C1K4IntOrb0, x < 128 ∧ popIn 4 x = 0 ∧ popOut 4 x = 2 := by decide
private def reg14C1K4IntL0Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,95,111,119,123,125,126,127]
private def reg14C1K4IntL0No : List ℕ := [16,32,64]
private def reg14C1K4IntL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 22,2),(.join 1 26,2),(.join 1 42,2),(.join 1 78,1),(.join 1 92,2),
  (.join 2 113,1),(.join 3 28,14),(.join 3 44,14),(.join 3 84,12),(.join 3 100,14),
  (.join 4 41,2),(.join 4 75,1),(.join 5 26,12),(.join 5 74,5),(.join 5 104,14),
  (.join 5 112,14),(.join 6 88,14),(.join 7 72,9),(.join 8 21,2),(.join 8 22,2),
  (.join 10 69,5),(.join 11 96,7),(.join 12 35,12),(.join 13 80,18),(.join 14 96,15),
  (.join 17 71,1),(.join 17 77,1),(.join 17 98,3),(.join 18 73,13),(.join 18 76,9),
  (.join 19 68,9),(.join 19 73,1),(.join 20 76,2),(.join 20 98,10),(.join 24 67,8),
  (.join 24 97,14),(.join 25 67,1),(.join 33 70,8),(.join 33 74,9),(.join 33 80,2),
  (.join 33 84,2),(.join 34 37,2),(.join 36 42,2),(.join 36 82,14),(.join 40 69,9),
  (.join 40 70,6),(.join 42 65,5),(.join 42 76,3),(.join 42 80,2),(.join 48 67,5),
  (.join 48 68,1),(.join 48 72,1),(.join 48 98,1),(.join 50 81,14),(.join 52 65,7),
  (.join 52 72,12),(.join 56 65,10),(.join 56 66,22),(.join 56 68,12),(.xy45 6 0,1),
  (.xy45 6 1,1),(.xy45 6 2,1),(.xy45 6 3,1),(.upper 0,14),(.upper 1,13),
  (.upper 2,21),(.present 3,32),(.upper 4,19),(.present 5,23),(.upper 6,8),
  (.upper 7,5),(.upper 8,18),(.upper 9,22),(.upper 10,17),(.upper 11,7),
  (.upper 12,10),(.present 13,4),(.present 14,1),(.present 15,2),(.absent 16,22),
  (.upper 17,17),(.upper 19,4),(.upper 20,10),(.upper 21,12),(.upper 22,10),
  (.upper 25,13),(.absent 32,22),(.upper 33,1),(.upper 34,20),(.upper 35,2),
  (.upper 36,6),(.upper 37,12),(.upper 38,14),(.upper 40,7),(.upper 41,12),
  (.upper 48,14),(.upper 49,14),(.present 51,2),(.present 52,5),(.present 53,2),
  (.present 54,2),(.present 55,26),(.present 56,30),(.present 57,2),(.present 58,2),
  (.present 59,26),(.present 60,2),(.present 61,26),(.present 62,26),(.present 63,58),
  (.absent 64,22),(.lower 79,1),(.lower 87,1),(.lower 93,2),(.present 95,58),
  (.lower 103,1),(.lower 107,2),(.upper 110,1),(.present 111,58),(.lower 115,1),
  (.lower 117,1),(.present 119,58),(.present 123,58),(.present 125,58),(.present 126,58),
  (.present 127,98)
]
private theorem reg14C1K4IntL0Valid : checkReg14Valid 1 4 reg14C1K4IntL0Yes reg14C1K4IntL0No reg14C1K4IntL0Rows = true := by decide
private theorem reg14C1K4IntL0Off : reg14CertOffset reg14C1K4IntL0Rows<(2:ℤ) := by decide
private theorem reg14C1K4IntL0Coeff : checkReg14Coeff reg14C1K4IntL0Rows 2 reg14IntScore 128 = true := by decide
private def reg14C1K4IntL1Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,63,95,111,119,123,125,126,127]
private def reg14C1K4IntL1No : List ℕ := [16,32,48,64,80,96]
private def reg14C1K4IntL1Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 28,1),(.join 2 20,2),(.join 2 112,1),(.join 3 28,2),(.join 3 44,7),
  (.join 3 52,7),(.join 3 76,3),(.join 4 41,1),(.join 4 88,1),(.join 5 56,4),
  (.join 5 88,6),(.join 5 104,4),(.join 6 72,1),(.join 9 50,1),(.join 9 82,4),
  (.join 9 112,2),(.join 10 36,1),(.join 12 18,2),(.join 12 19,7),(.join 12 35,2),
  (.join 12 49,7),(.join 12 65,1),(.join 12 112,4),(.join 14 65,6),(.join 17 36,2),
  (.join 17 42,5),(.join 17 98,4),(.join 18 36,1),(.join 18 41,2),(.join 18 68,1),
  (.join 18 100,5),(.join 20 67,3),(.join 20 97,5),(.join 20 100,1),(.join 21 66,7),
  (.join 22 33,3),(.join 22 40,7),(.join 24 38,2),(.join 24 69,5),(.join 24 98,3),
  (.join 24 100,1),(.join 25 41,1),(.join 25 66,4),(.join 25 97,2),(.join 26 68,7),
  (.join 28 36,1),(.join 28 104,3),(.join 30 68,2),(.join 33 70,4),(.join 33 84,5),
  (.join 34 73,6),(.join 34 81,3),(.join 34 84,2),(.join 35 68,2),(.join 35 82,3),
  (.join 36 67,2),(.join 36 70,1),(.join 36 74,3),(.join 36 76,1),(.join 37 67,2),
  (.join 37 72,5),(.join 38 72,5),(.join 40 81,4),(.join 41 69,2),(.join 42 65,2),
  (.join 50 70,3),(.join 50 74,4),(.join 53 65,2),(.join 56 76,3),(.join 57 73,1),
  (.c5Ge 1 6,2),(.c5Ge 3 6,2),(.nxy45 3 0,1),(.nxy45 2 3,1),(.upper 0,7),
  (.upper 1,10),(.upper 2,8),(.present 3,8),(.upper 4,9),(.present 5,3),
  (.upper 6,10),(.upper 7,7),(.upper 8,11),(.upper 9,4),(.upper 10,10),
  (.upper 11,7),(.present 12,12),(.upper 13,7),(.upper 14,1),(.present 15,1),
  (.absent 16,11),(.lower 22,1),(.lower 30,1),(.absent 32,11),(.lower 33,1),
  (.lower 36,1),(.upper 41,1),(.absent 48,11),(.lower 50,1),(.present 63,29),
  (.absent 64,11),(.lower 68,1),(.lower 70,1),(.absent 80,11),(.present 95,29),
  (.absent 96,11),(.lower 110,1),(.present 111,29),(.lower 118,1),(.present 119,29),
  (.lower 121,1),(.lower 122,1),(.present 123,29),(.present 125,29),(.present 126,29),
  (.present 127,49)
]
private theorem reg14C1K4IntL1Valid : checkReg14Valid 1 4 reg14C1K4IntL1Yes reg14C1K4IntL1No reg14C1K4IntL1Rows = true := by decide
private theorem reg14C1K4IntL1Off : reg14CertOffset reg14C1K4IntL1Rows<(1:ℤ) := by decide
private theorem reg14C1K4IntL1Coeff : checkReg14Coeff reg14C1K4IntL1Rows 1 reg14IntScore 128 = true := by decide
theorem reg14_c1_k4_int
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 1 4 S)
    (hYes0 : ∀ S, P S → reg14C1K4IntYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C1K4IntNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 4 ↔ i.val < 4) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14IntScore a) = ∑ a ∈ S, reg14IntScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14IntScore a := by
  have _ := hSym
  by_cases h_orb0 : ∃ x ∈ reg14C1K4IntOrb0, x ∈ S
  · obtain ⟨x, hxOrb, hxS⟩ := h_orb0
    have hxSpec := reg14C1K4IntOrb0_spec x hxOrb
    have hbSpec : 48 < 128 ∧ popIn 4 48 = 0 ∧ popOut 4 48 = 2 := by decide
    obtain ⟨p, hp, hpx⟩ := exists_block_perm 4 x 48 hxSpec.1 hbSpec.1 (hxSpec.2.1.trans hbSpec.2.1.symm) (hxSpec.2.2.trans hbSpec.2.2.symm)
    obtain ⟨hP_o0, hEqSum⟩ := hSym S p hp hP
    rw [← hEqSum]
    let S_o0 := S.image (maskPerm7 p)
    change 0 ≤ ∑ a ∈ S_o0, reg14IntScore a
    have h_48_in : 48 ∈ S_o0 := hpx ▸ mem_image_of_mem (maskPerm7 p) hxS
    have h_u_0_49 : 49 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_50 : 50 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_51 : 51 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 3 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_52 : 52 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_53 : 53 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 5 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_54 : 54 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_55 : 55 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 7 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_56 : 56 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_57 : 57 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 9 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_58 : 58 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_59 : 59 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 11 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_60 : 60 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_61 : 61 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 13 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    have h_u_0_62 : 62 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 14 (hYes0 S_o0 hP_o0 (by decide)) 48 h_48_in
    refine reg14_linear_certificate 1 4 S_o0 reg14C1K4IntL0Yes reg14C1K4IntL0No reg14IntScore reg14C1K4IntL0Rows 2
      (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K4IntL0Valid (by decide) reg14C1K4IntL0Off reg14C1K4IntL0Coeff
    · intro a ha
      by_cases hy0 : a ∈ reg14C1K4IntYes0
      · exact hYes0 S_o0 hP_o0 hy0
      · have hcov : ∀ x ∈ reg14C1K4IntL0Yes, x ∈ reg14C1K4IntYes0 ∨ x ∈ ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62] : List ℕ) := by decide
        have hex : a ∈ ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62] : List ℕ) := (hcov a ha).resolve_left hy0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
        rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact h_48_in
        · exact h_u_0_49
        · exact h_u_0_50
        · exact h_u_0_51
        · exact h_u_0_52
        · exact h_u_0_53
        · exact h_u_0_54
        · exact h_u_0_55
        · exact h_u_0_56
        · exact h_u_0_57
        · exact h_u_0_58
        · exact h_u_0_59
        · exact h_u_0_60
        · exact h_u_0_61
        · exact h_u_0_62
    · intro a ha aS
      have hsub : ∀ x ∈ reg14C1K4IntL0No, x ∈ reg14C1K4IntNo0 := by decide
      exact disjoint_left.mp (hNo0 S_o0 hP_o0) (hsub a ha) aS
  · have hDisjOrb0 : Disjoint reg14C1K4IntOrb0 S := by
      refine disjoint_left.mpr (fun x hx hS => h_orb0 ⟨x, hx, hS⟩)
    refine reg14_linear_certificate 1 4 S reg14C1K4IntL1Yes reg14C1K4IntL1No reg14IntScore reg14C1K4IntL1Rows 1
      (hHyp S hP) ?_ ?_ reg14C1K4IntL1Valid (by decide) reg14C1K4IntL1Off reg14C1K4IntL1Coeff
    · intro a ha
      have hsub : ∀ x ∈ reg14C1K4IntL1Yes, x ∈ reg14C1K4IntYes0 := by decide
      exact hYes0 S hP (hsub a ha)
    · intro a ha aS
      by_cases hn0 : a ∈ reg14C1K4IntNo0
      · exact disjoint_left.mp (hNo0 S hP) hn0 aS
      · by_cases horb0 : a ∈ reg14C1K4IntOrb0
        · exact disjoint_left.mp hDisjOrb0 horb0 aS
        · exfalso
          have hcov : ∀ x ∈ reg14C1K4IntL1No, x ∈ reg14C1K4IntNo0 ∨ x ∈ reg14C1K4IntOrb0 := by decide
          have hm := hcov a ha; tauto

def reg14C1K5OrdYes0 : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,63,95,111,119,123,125,126,127}
def reg14C1K5OrdNo0 : Finset ℕ := {32,64}
private def reg14C1K5OrdOrb0 : Finset ℕ := {33,34,36,40,48,65,66,68,72,80}
private theorem reg14C1K5OrdOrb0_spec :
    ∀ x ∈ reg14C1K5OrdOrb0, x < 128 ∧ popIn 5 x = 1 ∧ popOut 5 x = 1 := by decide
private def reg14C1K5OrdL0Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,63,65,67,69,71,73,75,77,79,81,83,85,87,89,91,93,95,101,103,109,111,117,119,123,125,126,127]
private def reg14C1K5OrdL0No : List ℕ := [32,64]
private def reg14C1K5OrdL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 34,2),(.join 1 42,1),(.join 2 97,1),(.join 2 104,1),(.join 3 56,1),
  (.join 6 88,1),(.join 8 49,1),(.join 8 50,1),(.join 8 82,1),(.join 8 84,1),
  (.join 10 96,2),(.join 10 112,1),(.join 11 48,2),(.join 12 66,1),(.join 16 98,1),
  (.join 16 100,1),(.join 16 106,2),(.join 17 34,1),(.join 18 68,1),(.join 22 72,2),
  (.join 24 96,1),(.join 33 89,3),(.join 35 81,3),(.join 36 70,1),(.join 36 74,1),
  (.join 38 72,1),(.join 38 76,1),(.join 40 67,3),(.join 41 65,1),(.join 44 68,1),
  (.join 44 80,3),(.join 48 65,1),(.join 52 66,2),(.join 54 68,1),(.upper 0,7),
  (.upper 1,2),(.upper 2,3),(.upper 3,2),(.upper 4,5),(.upper 5,3),
  (.upper 6,2),(.upper 7,1),(.upper 8,1),(.upper 9,3),(.present 11,1),
  (.upper 12,2),(.upper 13,1),(.upper 14,1),(.present 15,1),(.upper 16,1),
  (.upper 17,2),(.upper 18,2),(.upper 19,1),(.upper 20,3),(.upper 21,1),
  (.present 22,1),(.present 23,1),(.upper 24,2),(.upper 25,1),(.upper 26,1),
  (.present 27,1),(.upper 28,1),(.present 29,1),(.present 30,1),(.present 31,3),
  (.absent 32,5),(.upper 36,1),(.upper 37,1),(.present 38,1),(.present 39,1),
  (.present 44,3),(.present 45,1),(.present 46,1),(.present 47,3),(.present 52,1),
  (.present 53,1),(.present 54,2),(.present 55,3),(.present 60,1),(.present 61,3),
  (.present 62,3),(.present 63,5),(.absent 64,5),(.upper 65,1),(.present 67,2),
  (.upper 69,1),(.present 71,1),(.upper 73,1),(.present 75,1),(.present 77,1),
  (.present 79,3),(.present 81,2),(.present 83,1),(.present 85,1),(.present 87,3),
  (.present 89,4),(.present 91,3),(.present 93,3),(.present 95,5),(.present 101,1),
  (.present 103,3),(.present 109,3),(.present 111,5),(.present 117,3),(.present 119,5),
  (.present 123,5),(.present 125,5),(.present 126,5),(.present 127,7)
]
private theorem reg14C1K5OrdL0Valid : checkReg14Valid 1 5 reg14C1K5OrdL0Yes reg14C1K5OrdL0No reg14C1K5OrdL0Rows = true := by decide
private theorem reg14C1K5OrdL0Off : reg14CertOffset reg14C1K5OrdL0Rows<(1:ℤ) := by decide
private theorem reg14C1K5OrdL0Coeff : checkReg14Coeff reg14C1K5OrdL0Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C1K5OrdL1Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,63,66,67,70,71,74,75,78,79,82,83,86,87,90,91,94,95,102,103,110,111,118,119,123,125,126,127]
private def reg14C1K5OrdL1No : List ℕ := [32,64,65]
private def reg14C1K5OrdL1Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 42,1),(.join 1 76,1),(.join 1 84,1),(.join 1 104,1),(.join 2 40,1),
  (.join 3 48,1),(.join 5 88,1),(.join 8 84,1),(.join 8 112,1),(.join 9 48,1),
  (.join 9 80,1),(.join 10 49,1),(.join 12 97,1),(.join 16 98,1),(.join 16 100,1),
  (.join 17 96,1),(.join 19 40,2),(.join 20 73,1),(.join 24 34,1),(.join 24 69,1),
  (.join 25 96,2),(.join 33 74,2),(.join 33 82,1),(.join 34 90,2),(.join 35 66,1),
  (.join 36 81,1),(.join 37 68,1),(.join 37 80,2),(.join 41 66,1),(.join 42 66,1),
  (.join 44 68,1),(.join 45 68,1),(.join 48 67,1),(.join 50 67,1),(.join 52 72,3),
  (.join 56 66,1),(.upper 0,7),(.upper 1,1),(.upper 2,4),(.upper 3,2),
  (.upper 4,5),(.upper 5,2),(.upper 6,3),(.upper 7,1),(.upper 8,3),
  (.upper 9,1),(.upper 10,2),(.upper 11,1),(.upper 12,2),(.upper 13,1),
  (.upper 14,1),(.present 15,1),(.upper 16,3),(.upper 17,2),(.upper 18,3),
  (.present 19,1),(.upper 20,2),(.upper 21,1),(.upper 22,1),(.present 23,1),
  (.upper 24,1),(.present 25,1),(.upper 26,1),(.present 27,1),(.upper 28,1),
  (.present 29,1),(.present 30,1),(.present 31,3),(.absent 32,5),(.upper 36,2),
  (.present 37,2),(.upper 38,1),(.present 39,1),(.present 45,2),(.present 46,1),
  (.present 47,3),(.present 52,2),(.present 53,1),(.present 54,1),(.present 55,3),
  (.present 60,1),(.present 61,3),(.present 62,3),(.present 63,5),(.absent 64,5),
  (.absent 65,3),(.present 66,1),(.present 67,1),(.upper 70,1),(.present 71,1),
  (.present 74,1),(.present 75,1),(.present 78,1),(.present 79,3),(.present 83,1),
  (.lower 84,1),(.present 86,1),(.present 87,3),(.present 90,3),(.present 91,3),
  (.present 94,3),(.present 95,5),(.present 102,1),(.present 103,3),(.lower 109,1),
  (.present 110,3),(.present 111,5),(.present 118,3),(.present 119,5),(.lower 121,1),
  (.present 123,5),(.present 125,5),(.present 126,5),(.present 127,7)
]
private theorem reg14C1K5OrdL1Valid : checkReg14Valid 1 5 reg14C1K5OrdL1Yes reg14C1K5OrdL1No reg14C1K5OrdL1Rows = true := by decide
private theorem reg14C1K5OrdL1Off : reg14CertOffset reg14C1K5OrdL1Rows<(1:ℤ) := by decide
private theorem reg14C1K5OrdL1Coeff : checkReg14Coeff reg14C1K5OrdL1Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C1K5OrdL2Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,63,68,69,70,71,76,77,78,79,84,85,86,87,92,93,94,95,100,101,102,103,108,109,110,111,116,117,118,119,123,124,125,126,127]
private def reg14C1K5OrdL2No : List ℕ := [32,64,65,66]
private def reg14C1K5OrdL2Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 34,1),(.join 2 72,1),(.join 2 112,1),(.join 3 80,1),(.join 9 80,1),
  (.join 9 82,1),(.join 9 98,1),(.join 17 74,2),(.join 17 104,1),(.join 24 33,1),
  (.join 24 35,2),(.join 26 96,2),(.join 33 80,1),(.join 34 73,1),(.join 40 81,1),
  (.join 40 88,1),(.join 41 72,1),(.join 48 67,1),(.join 49 72,1),(.join 50 97,1),
  (.nxy45 2 1,1),(.upper 0,7),(.upper 1,4),(.upper 2,3),(.upper 3,2),
  (.upper 4,5),(.upper 5,3),(.upper 6,3),(.upper 7,1),(.upper 8,5),
  (.upper 10,3),(.upper 11,1),(.upper 12,3),(.upper 13,1),(.upper 14,1),
  (.present 15,1),(.upper 16,5),(.upper 18,3),(.upper 19,1),(.upper 20,3),
  (.upper 21,1),(.upper 22,1),(.present 23,1),(.upper 25,1),(.present 26,1),
  (.upper 28,1),(.present 29,1),(.present 30,1),(.present 31,3),(.absent 32,5),
  (.upper 33,1),(.upper 34,1),(.upper 36,3),(.upper 37,1),(.upper 38,1),
  (.present 39,1),(.upper 40,1),(.upper 42,1),(.upper 44,1),(.present 45,1),
  (.present 46,1),(.present 47,3),(.upper 48,2),(.upper 52,1),(.present 53,1),
  (.present 54,1),(.present 55,3),(.upper 56,1),(.present 60,1),(.present 61,3),
  (.present 62,3),(.present 63,5),(.absent 64,5),(.absent 65,3),(.absent 66,3),
  (.upper 68,3),(.upper 69,1),(.upper 70,1),(.present 71,1),(.upper 76,1),
  (.present 77,1),(.present 78,1),(.present 79,3),(.upper 83,1),(.upper 84,1),
  (.present 85,1),(.present 86,1),(.present 87,3),(.upper 91,1),(.present 92,1),
  (.present 93,3),(.present 94,3),(.present 95,5),(.upper 96,1),(.upper 100,1),
  (.present 101,1),(.present 102,1),(.present 103,3),(.present 108,1),(.present 109,3),
  (.present 110,3),(.present 111,5),(.upper 114,1),(.present 116,1),(.present 117,3),
  (.present 118,3),(.present 119,5),(.present 123,5),(.present 124,3),(.present 125,5),
  (.present 126,5),(.present 127,7)
]
private theorem reg14C1K5OrdL2Valid : checkReg14Valid 1 5 reg14C1K5OrdL2Yes reg14C1K5OrdL2No reg14C1K5OrdL2Rows = true := by decide
private theorem reg14C1K5OrdL2Off : reg14CertOffset reg14C1K5OrdL2Rows<(1:ℤ) := by decide
private theorem reg14C1K5OrdL2Coeff : checkReg14Coeff reg14C1K5OrdL2Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C1K5OrdL3Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,63,72,73,74,75,76,77,78,79,88,89,90,91,92,93,94,95,108,109,110,111,119,123,124,125,126,127]
private def reg14C1K5OrdL3No : List ℕ := [32,64,65,66,68]
private def reg14C1K5OrdL3Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 56,1),(.join 2 41,1),(.join 2 49,1),(.join 2 81,1),(.join 2 84,1),
  (.join 3 96,1),(.join 3 112,1),(.join 4 67,1),(.join 4 83,1),(.join 4 97,1),
  (.join 7 80,1),(.join 7 96,2),(.join 11 48,3),(.join 16 42,1),(.join 16 98,1),
  (.join 16 104,1),(.join 17 100,1),(.join 33 72,1),(.join 33 74,2),(.join 34 72,1),
  (.join 34 88,2),(.join 35 72,1),(.join 36 70,1),(.join 36 80,1),(.join 36 82,1),
  (.join 38 80,1),(.join 40 89,3),(.join 50 72,1),(.join 52 69,1),(.upper 0,7),
  (.upper 1,4),(.upper 2,1),(.upper 3,1),(.upper 4,2),(.upper 5,3),
  (.upper 6,3),(.present 7,2),(.upper 8,5),(.upper 9,3),(.upper 10,3),
  (.present 11,2),(.upper 12,3),(.upper 13,1),(.upper 14,1),(.present 15,1),
  (.upper 16,2),(.upper 17,2),(.upper 18,3),(.upper 19,1),(.upper 20,3),
  (.upper 21,1),(.upper 22,1),(.present 23,1),(.upper 24,3),(.upper 25,1),
  (.upper 26,1),(.present 27,1),(.upper 28,1),(.present 29,1),(.present 30,1),
  (.present 31,3),(.absent 32,5),(.upper 37,1),(.present 39,1),(.upper 44,1),
  (.present 45,1),(.present 46,1),(.present 47,3),(.present 53,1),(.present 54,1),
  (.present 55,3),(.present 60,1),(.present 61,3),(.present 62,3),(.present 63,5),
  (.absent 64,5),(.absent 65,3),(.absent 66,3),(.absent 68,3),(.present 72,1),
  (.upper 73,1),(.present 74,1),(.present 75,1),(.upper 76,1),(.present 77,1),
  (.present 78,1),(.present 79,3),(.lower 83,1),(.lower 85,1),(.lower 87,1),
  (.present 88,1),(.present 89,4),(.present 90,1),(.present 91,3),(.present 92,1),
  (.present 93,3),(.present 94,3),(.present 95,5),(.lower 103,1),(.present 108,1),
  (.present 109,3),(.present 110,3),(.present 111,5),(.lower 113,1),(.lower 115,2),
  (.lower 117,1),(.lower 118,1),(.present 119,5),(.present 123,5),(.present 124,3),
  (.present 125,5),(.present 126,5),(.present 127,7)
]
private theorem reg14C1K5OrdL3Valid : checkReg14Valid 1 5 reg14C1K5OrdL3Yes reg14C1K5OrdL3No reg14C1K5OrdL3Rows = true := by decide
private theorem reg14C1K5OrdL3Off : reg14CertOffset reg14C1K5OrdL3Rows<(1:ℤ) := by decide
private theorem reg14C1K5OrdL3Coeff : checkReg14Coeff reg14C1K5OrdL3Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C1K5OrdL4Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,63,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,111,116,117,118,119,123,124,125,126,127]
private def reg14C1K5OrdL4No : List ℕ := [32,64,65,66,68,72]
private def reg14C1K5OrdL4Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 104,1),(.join 2 101,1),(.join 3 48,1),(.join 4 73,1),(.join 4 105,1),
  (.join 5 74,1),(.join 5 96,1),(.join 8 49,1),(.join 8 70,1),(.join 8 97,1),
  (.join 8 100,1),(.join 10 112,1),(.join 11 96,2),(.join 12 67,1),(.join 12 98,1),
  (.join 18 40,1),(.join 19 40,1),(.join 25 34,2),(.join 33 80,1),(.join 33 82,1),
  (.join 33 88,1),(.join 34 81,1),(.join 35 80,1),(.join 36 78,1),(.join 38 69,1),
  (.join 40 80,1),(.join 41 76,1),(.join 42 80,1),(.join 48 89,2),(.join 50 80,1),
  (.join 56 82,1),(.nxy45 4 1,1),(.upper 0,7),(.upper 1,4),(.upper 2,4),
  (.upper 3,2),(.upper 4,3),(.upper 5,1),(.upper 6,3),(.upper 7,1),
  (.upper 8,1),(.upper 9,3),(.upper 10,2),(.present 11,1),(.upper 12,1),
  (.upper 13,1),(.upper 14,1),(.upper 16,5),(.upper 17,3),(.upper 18,2),
  (.upper 20,3),(.upper 21,1),(.upper 22,1),(.present 23,1),(.upper 24,3),
  (.present 25,1),(.upper 26,1),(.present 27,1),(.upper 28,1),(.present 29,1),
  (.present 30,1),(.present 31,3),(.absent 32,5),(.upper 36,2),(.upper 37,1),
  (.upper 44,1),(.present 45,1),(.present 47,2),(.upper 52,1),(.present 53,1),
  (.present 54,1),(.present 55,3),(.present 60,1),(.present 61,3),(.present 62,3),
  (.present 63,5),(.absent 64,5),(.absent 65,3),(.absent 66,3),(.absent 68,3),
  (.absent 72,3),(.present 80,2),(.present 82,1),(.present 83,1),(.upper 84,1),
  (.present 85,1),(.present 86,1),(.present 87,3),(.present 89,3),(.present 90,1),
  (.present 91,3),(.present 92,1),(.present 93,3),(.present 94,3),(.present 95,5),
  (.lower 101,1),(.lower 109,1),(.present 111,5),(.present 116,1),(.present 117,3),
  (.present 118,3),(.present 119,5),(.present 123,5),(.present 124,3),(.present 125,5),
  (.present 126,5),(.present 127,7)
]
private theorem reg14C1K5OrdL4Valid : checkReg14Valid 1 5 reg14C1K5OrdL4Yes reg14C1K5OrdL4No reg14C1K5OrdL4Rows = true := by decide
private theorem reg14C1K5OrdL4Off : reg14CertOffset reg14C1K5OrdL4Rows<(1:ℤ) := by decide
private theorem reg14C1K5OrdL4Coeff : checkReg14Coeff reg14C1K5OrdL4Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C1K5OrdL5Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,63,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127]
private def reg14C1K5OrdL5No : List ℕ := [32,64,65,66,68,72,80]
private def reg14C1K5OrdL5Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 78,1),(.join 1 88,1),(.join 2 69,1),(.join 2 76,1),(.join 4 89,1),
  (.join 6 81,1),(.join 9 70,1),(.join 11 48,2),(.join 16 35,1),(.join 17 74,1),
  (.join 18 73,1),(.join 24 33,1),(.join 34 41,1),(.join 42 49,1),(.join 50 56,1),
  (.upper 0,7),(.upper 1,3),(.upper 2,3),(.upper 3,3),(.upper 4,4),
  (.upper 5,3),(.upper 6,2),(.upper 7,1),(.upper 8,5),(.upper 9,2),
  (.upper 10,3),(.present 11,1),(.upper 12,3),(.upper 13,1),(.upper 14,1),
  (.present 15,1),(.upper 16,4),(.upper 17,2),(.upper 18,2),(.upper 19,1),
  (.upper 20,3),(.upper 21,1),(.upper 22,1),(.present 23,1),(.upper 24,2),
  (.upper 25,1),(.upper 26,1),(.present 27,1),(.upper 28,1),(.present 29,1),
  (.present 30,1),(.present 31,3),(.absent 32,5),(.upper 33,2),(.upper 34,2),
  (.upper 36,3),(.upper 37,1),(.upper 38,1),(.present 39,1),(.upper 40,3),
  (.upper 44,1),(.present 45,1),(.present 46,1),(.present 47,3),(.upper 48,1),
  (.upper 52,1),(.present 53,1),(.present 54,1),(.present 55,3),(.present 60,1),
  (.present 61,3),(.present 62,3),(.present 63,5),(.absent 64,5),(.absent 65,3),
  (.absent 66,3),(.upper 67,1),(.absent 68,3),(.absent 72,3),(.lower 75,1),
  (.lower 77,1),(.lower 78,1),(.lower 79,1),(.absent 80,3),(.upper 82,1),
  (.lower 83,1),(.upper 84,1),(.lower 85,1),(.lower 86,1),(.lower 87,2),
  (.lower 89,1),(.lower 90,1),(.lower 91,1),(.lower 92,1),(.lower 93,2),
  (.lower 94,3),(.present 95,5),(.upper 96,3),(.upper 97,1),(.upper 98,1),
  (.present 99,1),(.upper 100,1),(.present 101,1),(.present 102,1),(.present 103,3),
  (.upper 104,1),(.present 105,1),(.present 106,1),(.present 107,3),(.present 108,1),
  (.present 109,3),(.present 110,3),(.present 111,5),(.upper 112,1),(.present 113,1),
  (.present 114,1),(.present 115,3),(.present 116,1),(.present 117,3),(.present 118,3),
  (.present 119,5),(.present 120,1),(.present 121,3),(.present 122,3),(.present 123,5),
  (.present 124,3),(.present 125,5),(.present 126,5),(.present 127,7)
]
private theorem reg14C1K5OrdL5Valid : checkReg14Valid 1 5 reg14C1K5OrdL5Yes reg14C1K5OrdL5No reg14C1K5OrdL5Rows = true := by decide
private theorem reg14C1K5OrdL5Off : reg14CertOffset reg14C1K5OrdL5Rows<(1:ℤ) := by decide
private theorem reg14C1K5OrdL5Coeff : checkReg14Coeff reg14C1K5OrdL5Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C1K5OrdL6Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,63,67,71,75,79,83,87,91,95,103,111,119,123,125,126,127]
private def reg14C1K5OrdL6No : List ℕ := [32,64,65,66,68,72,80,96]
private def reg14C1K5OrdL6Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 50,1),(.join 2 92,1),(.join 5 88,1),(.join 8 35,1),(.join 8 49,1),
  (.join 9 112,1),(.join 16 42,1),(.join 18 104,1),(.join 19 40,2),(.join 33 67,1),
  (.join 33 75,1),(.join 33 100,1),(.join 34 83,2),(.join 36 73,1),(.join 36 74,1),
  (.join 36 81,1),(.join 36 82,1),(.join 38 84,1),(.join 41 67,1),(.join 44 69,1),
  (.join 44 70,1),(.join 56 76,1),(.xy45 6 3,1),(.xy45 6 4,1),(.upper 0,7),
  (.upper 1,4),(.upper 2,4),(.upper 3,3),(.upper 4,5),(.upper 5,2),
  (.upper 6,3),(.upper 7,1),(.upper 8,3),(.upper 9,2),(.upper 10,3),
  (.upper 11,1),(.upper 12,3),(.upper 13,1),(.upper 14,1),(.present 15,1),
  (.upper 16,4),(.upper 17,3),(.upper 18,2),(.present 19,1),(.upper 20,3),
  (.upper 21,1),(.upper 22,1),(.present 23,1),(.upper 24,3),(.upper 25,1),
  (.upper 26,1),(.present 27,1),(.upper 28,1),(.present 29,1),(.present 30,1),
  (.present 31,3),(.absent 32,5),(.upper 34,1),(.present 36,1),(.upper 37,1),
  (.present 39,1),(.upper 40,1),(.present 44,1),(.present 45,1),(.present 46,1),
  (.present 47,3),(.upper 48,3),(.upper 52,1),(.present 53,1),(.present 54,1),
  (.present 55,3),(.lower 59,1),(.present 60,1),(.present 61,3),(.present 62,3),
  (.present 63,5),(.absent 64,5),(.absent 65,3),(.absent 66,3),(.present 67,1),
  (.absent 68,3),(.present 71,1),(.absent 72,3),(.present 75,1),(.present 79,2),
  (.absent 80,3),(.present 83,2),(.present 87,2),(.upper 89,1),(.upper 90,1),
  (.present 91,1),(.present 95,5),(.absent 96,3),(.upper 97,1),(.upper 98,1),
  (.lower 102,1),(.present 103,3),(.present 111,5),(.lower 117,1),(.present 119,5),
  (.upper 120,1),(.present 123,5),(.present 125,5),(.present 126,5),(.present 127,7)
]
private theorem reg14C1K5OrdL6Valid : checkReg14Valid 1 5 reg14C1K5OrdL6Yes reg14C1K5OrdL6No reg14C1K5OrdL6Rows = true := by decide
private theorem reg14C1K5OrdL6Off : reg14CertOffset reg14C1K5OrdL6Rows<(1:ℤ) := by decide
private theorem reg14C1K5OrdL6Coeff : checkReg14Coeff reg14C1K5OrdL6Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C1K5OrdL7Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,63,69,71,77,79,85,87,93,95,101,103,109,111,117,119,123,125,126,127]
private def reg14C1K5OrdL7No : List ℕ := [32,64,65,66,67,68,72,80,96]
private def reg14C1K5OrdL7Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 34,1),(.join 1 42,1),(.join 1 56,1),(.join 2 49,1),(.join 2 56,1),
  (.join 2 89,1),(.join 8 70,1),(.join 8 97,1),(.join 11 48,3),(.join 16 40,1),
  (.join 16 73,1),(.join 18 76,1),(.join 33 88,1),(.join 35 81,1),(.join 35 104,1),
  (.join 36 74,1),(.join 36 78,1),(.join 40 100,1),(.join 41 112,1),(.join 44 84,1),
  (.join 50 90,1),(.xy45 6 1,1),(.xy45 6 4,1),(.upper 0,7),(.upper 1,2),
  (.upper 2,2),(.upper 3,3),(.upper 4,5),(.upper 5,3),(.upper 6,3),
  (.upper 7,1),(.upper 8,3),(.upper 9,3),(.upper 10,3),(.present 11,2),
  (.upper 12,3),(.upper 13,1),(.upper 14,1),(.present 15,1),(.upper 16,3),
  (.upper 17,3),(.upper 18,2),(.upper 19,1),(.upper 20,3),(.upper 21,1),
  (.upper 22,1),(.present 23,1),(.upper 24,3),(.upper 25,1),(.upper 26,1),
  (.present 27,1),(.upper 28,1),(.present 29,1),(.present 30,1),(.present 31,3),
  (.absent 32,5),(.upper 33,2),(.upper 34,2),(.upper 36,1),(.upper 37,1),
  (.upper 38,1),(.present 39,1),(.upper 40,1),(.present 45,1),(.present 46,1),
  (.present 47,3),(.upper 52,1),(.present 53,1),(.present 54,1),(.present 55,3),
  (.present 60,1),(.present 61,3),(.present 62,3),(.present 63,5),(.absent 64,5),
  (.absent 65,3),(.absent 66,3),(.absent 67,1),(.absent 68,3),(.upper 69,1),
  (.absent 72,3),(.present 77,1),(.present 79,2),(.absent 80,3),(.upper 82,1),
  (.upper 83,1),(.upper 86,1),(.present 87,1),(.present 93,2),(.present 95,5),
  (.absent 96,3),(.upper 98,1),(.present 101,1),(.present 103,2),(.lower 107,1),
  (.present 109,3),(.present 111,5),(.upper 114,1),(.present 117,2),(.lower 118,1),
  (.present 119,5),(.present 123,5),(.lower 124,1),(.present 125,5),(.present 126,5),
  (.present 127,7)
]
private theorem reg14C1K5OrdL7Valid : checkReg14Valid 1 5 reg14C1K5OrdL7Yes reg14C1K5OrdL7No reg14C1K5OrdL7Rows = true := by decide
private theorem reg14C1K5OrdL7Off : reg14CertOffset reg14C1K5OrdL7Rows<(1:ℤ) := by decide
private theorem reg14C1K5OrdL7Coeff : checkReg14Coeff reg14C1K5OrdL7Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C1K5OrdL8Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,63,70,71,78,79,86,87,94,95,102,103,110,111,118,119,123,125,126,127]
private def reg14C1K5OrdL8No : List ℕ := [32,64,65,66,67,68,69,72,80,96]
private def reg14C1K5OrdL8Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 40,1),(.join 1 42,2),(.join 2 120,2),(.join 3 112,2),(.join 4 89,2),
  (.join 4 104,1),(.join 4 105,1),(.join 8 98,1),(.join 8 113,1),(.join 9 50,2),
  (.join 9 82,2),(.join 11 48,3),(.join 12 97,1),(.join 16 100,1),(.join 17 40,1),
  (.join 17 100,1),(.join 18 40,2),(.join 18 104,1),(.join 24 33,1),(.join 24 35,1),
  (.join 33 75,1),(.join 33 85,1),(.join 34 49,2),(.join 36 73,1),(.join 36 81,1),
  (.join 40 88,2),(.join 41 74,2),(.join 41 77,1),(.join 44 84,2),(.join 48 73,1),
  (.join 48 83,1),(.join 48 98,1),(.join 56 76,2),(.xy45 6 0,2),(.xy45 6 3,1),
  (.xy45 6 4,1),(.upper 0,14),(.upper 1,7),(.upper 2,8),(.upper 3,4),
  (.upper 4,6),(.upper 5,6),(.upper 6,6),(.upper 7,2),(.upper 8,8),
  (.upper 9,2),(.upper 10,6),(.present 11,1),(.upper 12,5),(.upper 13,2),
  (.upper 14,2),(.present 15,2),(.upper 16,9),(.upper 17,4),(.upper 18,3),
  (.upper 19,2),(.upper 20,6),(.upper 21,2),(.upper 22,2),(.present 23,2),
  (.upper 24,4),(.upper 25,2),(.upper 26,2),(.present 27,2),(.upper 28,2),
  (.present 29,2),(.present 30,2),(.present 31,6),(.absent 32,10),(.upper 33,3),
  (.upper 34,4),(.upper 35,1),(.upper 36,4),(.upper 37,2),(.upper 38,2),
  (.present 39,2),(.present 45,2),(.present 46,2),(.present 47,6),(.upper 52,2),
  (.present 53,2),(.present 54,2),(.present 55,6),(.present 60,2),(.present 61,6),
  (.present 62,6),(.present 63,10),(.absent 64,10),(.absent 65,6),(.absent 66,6),
  (.absent 67,2),(.absent 68,6),(.absent 69,2),(.upper 70,2),(.absent 72,6),
  (.present 78,1),(.present 79,3),(.absent 80,6),(.upper 81,1),(.present 86,1),
  (.present 87,3),(.present 94,4),(.present 95,10),(.absent 96,6),(.upper 97,1),
  (.present 102,2),(.present 103,4),(.upper 109,1),(.present 110,5),(.present 111,10),
  (.present 118,5),(.present 119,10),(.lower 122,1),(.present 123,10),(.present 125,10),
  (.present 126,10),(.present 127,14)
]
private theorem reg14C1K5OrdL8Valid : checkReg14Valid 1 5 reg14C1K5OrdL8Yes reg14C1K5OrdL8No reg14C1K5OrdL8Rows = true := by decide
private theorem reg14C1K5OrdL8Off : reg14CertOffset reg14C1K5OrdL8Rows<(2:ℤ) := by decide
private theorem reg14C1K5OrdL8Coeff : checkReg14Coeff reg14C1K5OrdL8Rows 2 reg14OrdScore 128 = true := by decide
private def reg14C1K5OrdL9Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,63,73,75,77,79,89,91,93,95,109,111,119,123,125,126,127]
private def reg14C1K5OrdL9No : List ℕ := [32,64,65,66,67,68,69,70,72,80,96]
private def reg14C1K5OrdL9Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 100,1),(.join 3 84,1),(.join 4 104,1),(.join 5 98,1),(.join 8 49,1),
  (.join 8 86,1),(.join 17 34,1),(.join 18 40,1),(.join 20 97,1),(.join 26 33,2),
  (.join 34 83,1),(.join 35 41,1),(.join 36 74,1),(.join 36 81,1),(.join 36 82,1),
  (.join 36 88,1),(.join 40 73,1),(.join 40 75,1),(.join 42 73,1),(.join 48 73,2),
  (.join 48 90,1),(.join 52 76,1),(.join 56 114,1),(.xy45 6 1,1),(.xy45 6 4,1),
  (.upper 0,7),(.upper 1,4),(.upper 2,5),(.upper 3,2),(.upper 4,4),
  (.upper 5,2),(.upper 6,3),(.upper 7,1),(.upper 8,3),(.upper 9,3),
  (.upper 10,3),(.upper 11,1),(.upper 12,3),(.upper 13,1),(.upper 14,1),
  (.present 15,1),(.upper 16,5),(.upper 17,2),(.upper 18,2),(.upper 19,1),
  (.upper 20,2),(.upper 21,1),(.upper 22,1),(.present 23,1),(.upper 24,3),
  (.upper 25,1),(.present 26,1),(.present 27,1),(.upper 28,1),(.present 29,1),
  (.present 30,1),(.present 31,3),(.absent 32,5),(.upper 33,1),(.upper 34,1),
  (.present 36,1),(.upper 37,1),(.upper 38,1),(.present 39,1),(.upper 44,1),
  (.present 45,1),(.present 46,1),(.present 47,3),(.upper 50,1),(.present 53,1),
  (.present 54,1),(.present 55,3),(.lower 59,1),(.present 60,1),(.present 61,3),
  (.present 62,3),(.present 63,5),(.absent 64,5),(.absent 65,3),(.absent 66,3),
  (.absent 67,1),(.absent 68,3),(.absent 69,1),(.absent 70,1),(.absent 72,3),
  (.present 73,3),(.present 75,1),(.present 77,1),(.present 79,2),(.absent 80,3),
  (.present 91,1),(.present 93,2),(.present 95,5),(.absent 96,3),(.lower 103,1),
  (.present 109,3),(.lower 110,1),(.present 111,5),(.upper 112,1),(.present 119,5),
  (.upper 122,1),(.present 123,5),(.present 125,5),(.present 126,5),(.present 127,7)
]
private theorem reg14C1K5OrdL9Valid : checkReg14Valid 1 5 reg14C1K5OrdL9Yes reg14C1K5OrdL9No reg14C1K5OrdL9Rows = true := by decide
private theorem reg14C1K5OrdL9Off : reg14CertOffset reg14C1K5OrdL9Rows<(1:ℤ) := by decide
private theorem reg14C1K5OrdL9Coeff : checkReg14Coeff reg14C1K5OrdL9Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C1K5OrdL10Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,63,74,75,78,79,90,91,94,95,110,111,119,123,125,126,127]
private def reg14C1K5OrdL10No : List ℕ := [32,64,65,66,67,68,69,70,72,73,80,96]
private def reg14C1K5OrdL10Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 42,1),(.join 1 56,1),(.join 2 101,1),(.join 2 112,1),(.join 5 88,1),
  (.join 9 50,1),(.join 10 49,1),(.join 16 97,1),(.join 17 34,1),(.join 17 98,1),
  (.join 17 104,1),(.join 18 40,1),(.join 18 41,1),(.join 33 74,1),(.join 33 85,1),
  (.join 34 74,1),(.join 34 113,1),(.join 35 74,1),(.join 36 77,1),(.join 36 82,1),
  (.join 40 81,1),(.join 44 84,1),(.join 48 74,3),(.xy45 6 0,1),(.xy45 6 2,1),
  (.upper 0,7),(.upper 1,3),(.upper 2,3),(.upper 3,3),(.upper 4,5),
  (.upper 5,2),(.upper 6,3),(.upper 7,1),(.upper 8,5),(.upper 9,2),
  (.upper 10,2),(.upper 11,1),(.upper 12,3),(.upper 13,1),(.upper 14,1),
  (.present 15,1),(.upper 16,4),(.upper 18,1),(.upper 19,1),(.upper 20,3),
  (.upper 21,1),(.upper 22,1),(.present 23,1),(.upper 24,3),(.upper 25,1),
  (.upper 26,1),(.present 27,1),(.upper 28,1),(.present 29,1),(.present 30,1),
  (.present 31,3),(.absent 32,5),(.upper 33,1),(.upper 36,1),(.upper 37,1),
  (.upper 38,1),(.present 39,1),(.upper 40,1),(.present 45,1),(.present 46,1),
  (.present 47,3),(.upper 52,1),(.present 53,1),(.present 54,1),(.present 55,3),
  (.present 60,1),(.present 61,3),(.present 62,3),(.present 63,5),(.absent 64,5),
  (.absent 65,3),(.absent 66,3),(.absent 67,1),(.absent 68,3),(.absent 69,1),
  (.absent 70,1),(.upper 71,1),(.absent 72,3),(.absent 73,1),(.present 74,5),
  (.upper 76,1),(.present 79,1),(.absent 80,3),(.lower 87,1),(.present 90,1),
  (.present 91,2),(.present 94,2),(.present 95,5),(.absent 96,3),(.upper 100,1),
  (.present 110,2),(.present 111,5),(.lower 118,1),(.present 119,5),(.lower 120,1),
  (.present 123,5),(.lower 124,1),(.present 125,5),(.present 126,5),(.present 127,7)
]
private theorem reg14C1K5OrdL10Valid : checkReg14Valid 1 5 reg14C1K5OrdL10Yes reg14C1K5OrdL10No reg14C1K5OrdL10Rows = true := by decide
private theorem reg14C1K5OrdL10Off : reg14CertOffset reg14C1K5OrdL10Rows<(1:ℤ) := by decide
private theorem reg14C1K5OrdL10Coeff : checkReg14Coeff reg14C1K5OrdL10Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C1K5OrdL11Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,63,95,111,119,123,125,126,127]
private def reg14C1K5OrdL11No : List ℕ := [32,64,65,66,67,68,69,70,72,73,74,80,96]
private def reg14C1K5OrdL11Rows : List (Reg14MaskRow×ℕ) := [
  (.join 2 92,7),(.join 2 113,2),(.join 2 116,2),(.join 3 56,8),(.join 3 76,1),
  (.join 3 84,8),(.join 3 88,2),(.join 3 100,12),(.join 3 112,11),(.join 4 89,3),
  (.join 4 114,2),(.join 5 98,3),(.join 5 104,4),(.join 6 104,8),(.join 8 71,9),
  (.join 8 83,8),(.join 8 85,6),(.join 8 102,2),(.join 9 50,12),(.join 9 84,1),
  (.join 9 98,9),(.join 9 112,1),(.join 10 48,12),(.join 10 49,12),(.join 10 84,3),
  (.join 16 99,1),(.join 17 34,12),(.join 17 42,4),(.join 20 97,12),(.join 33 76,4),
  (.join 33 83,1),(.join 34 78,7),(.join 34 90,7),(.join 35 40,12),(.join 36 77,7),
  (.join 36 82,2),(.join 36 88,10),(.join 40 81,12),(.join 40 82,10),(.join 40 101,2),
  (.join 41 48,12),(.join 42 75,7),(.join 42 99,1),(.join 48 85,3),(.join 48 86,9),
  (.join 52 76,7),(.join 56 89,4),(.xy45 6 0,7),(.xy45 6 1,7),(.xy45 6 2,7),
  (.xy45 6 3,5),(.xy45 6 4,7),(.upper 0,84),(.upper 1,60),(.upper 2,49),
  (.present 3,6),(.upper 4,55),(.upper 5,29),(.upper 6,28),(.upper 7,12),
  (.upper 8,35),(.upper 9,13),(.upper 10,9),(.upper 11,12),(.upper 12,36),
  (.upper 13,12),(.upper 14,12),(.present 15,12),(.upper 16,59),(.upper 17,20),
  (.upper 18,36),(.upper 19,12),(.upper 20,24),(.upper 21,12),(.upper 22,12),
  (.present 23,12),(.upper 24,36),(.upper 25,12),(.upper 26,12),(.present 27,12),
  (.upper 28,12),(.present 29,12),(.present 30,12),(.present 31,36),(.absent 32,60),
  (.upper 33,31),(.upper 34,10),(.upper 36,17),(.upper 37,12),(.upper 38,12),
  (.present 39,12),(.upper 44,12),(.present 45,12),(.present 46,12),(.present 47,36),
  (.upper 52,5),(.present 53,12),(.present 54,12),(.present 55,36),(.present 60,12),
  (.present 61,36),(.present 62,36),(.present 63,60),(.absent 64,60),(.absent 65,36),
  (.absent 66,36),(.absent 67,12),(.absent 68,36),(.absent 69,12),(.absent 70,12),
  (.absent 72,36),(.absent 73,12),(.absent 74,12),(.absent 80,36),(.present 95,60),
  (.absent 96,36),(.present 111,60),(.present 119,60),(.present 123,60),(.present 125,60),
  (.present 126,60),(.present 127,84)
]
private theorem reg14C1K5OrdL11Valid : checkReg14Valid 1 5 reg14C1K5OrdL11Yes reg14C1K5OrdL11No reg14C1K5OrdL11Rows = true := by decide
private theorem reg14C1K5OrdL11Off : reg14CertOffset reg14C1K5OrdL11Rows<(12:ℤ) := by decide
private theorem reg14C1K5OrdL11Coeff : checkReg14Coeff reg14C1K5OrdL11Rows 12 reg14OrdScore 128 = true := by decide
private def reg14C1K5OrdL12Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,63,95,111,119,123,125,126,127]
private def reg14C1K5OrdL12No : List ℕ := [32,33,34,36,40,48,64,65,66,68,72,80]
private def reg14C1K5OrdL12Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 42,1),(.join 1 54,2),(.join 1 58,2),(.join 1 60,5),(.join 1 70,1),
  (.join 2 44,1),(.join 2 77,1),(.join 2 84,2),(.join 2 101,2),(.join 2 108,1),
  (.join 2 120,5),(.join 3 44,2),(.join 3 56,2),(.join 3 88,4),(.join 3 100,4),
  (.join 3 104,3),(.join 4 35,1),(.join 4 51,2),(.join 4 57,1),(.join 4 74,1),
  (.join 4 89,1),(.join 4 99,1),(.join 4 105,2),(.join 4 106,1),(.join 4 113,2),
  (.join 4 114,3),(.join 5 56,1),(.join 6 41,4),(.join 6 49,4),(.join 6 73,4),
  (.join 6 112,3),(.join 7 96,1),(.join 8 37,2),(.join 8 52,4),(.join 8 53,1),
  (.join 8 82,1),(.join 8 113,3),(.join 8 116,4),(.join 9 50,4),(.join 9 70,2),
  (.join 9 84,2),(.join 9 98,4),(.join 9 112,1),(.join 10 37,2),(.join 10 81,3),
  (.join 12 35,2),(.join 12 82,3),(.join 12 97,2),(.join 13 96,3),(.join 14 96,5),
  (.join 16 67,1),(.join 16 104,1),(.join 17 76,3),(.join 18 44,1),(.join 18 69,4),
  (.join 19 96,4),(.join 20 42,3),(.join 20 67,3),(.join 20 74,3),(.join 20 97,2),
  (.join 24 38,4),(.join 24 70,2),(.join 35 81,1),(.join 56 76,1),(.c4Ge 5 8,2),
  (.xy45 6 0,2),(.xy45 5 1,1),(.xy45 6 2,1),(.xy45 6 3,2),(.xy45 5 4,3),
  (.xy45 6 4,1),(.upper 0,28),(.upper 1,9),(.upper 2,8),(.present 3,3),
  (.upper 4,5),(.upper 5,11),(.present 6,3),(.upper 7,3),(.upper 8,5),
  (.present 9,1),(.upper 10,7),(.upper 11,4),(.upper 12,5),(.upper 13,1),
  (.present 14,1),(.present 15,4),(.upper 16,18),(.upper 17,9),(.upper 18,7),
  (.upper 20,1),(.upper 21,4),(.upper 22,4),(.present 23,4),(.upper 24,6),
  (.upper 25,4),(.upper 26,4),(.present 27,4),(.upper 28,4),(.present 29,4),
  (.present 30,4),(.present 31,12),(.absent 32,20),(.absent 33,12),(.absent 34,12),
  (.absent 36,12),(.absent 40,12),(.lower 47,1),(.absent 48,12),(.lower 61,1),
  (.present 63,20),(.absent 64,20),(.absent 65,12),(.absent 66,12),(.absent 68,12),
  (.lower 70,1),(.absent 72,12),(.absent 80,12),(.lower 87,1),(.present 95,20),
  (.lower 96,1),(.lower 101,1),(.lower 110,1),(.present 111,20),(.lower 113,1),
  (.lower 116,1),(.lower 117,1),(.present 119,20),(.present 123,20),(.present 125,20),
  (.present 126,20),(.present 127,28)
]
private theorem reg14C1K5OrdL12Valid : checkReg14Valid 1 5 reg14C1K5OrdL12Yes reg14C1K5OrdL12No reg14C1K5OrdL12Rows = true := by decide
private theorem reg14C1K5OrdL12Off : reg14CertOffset reg14C1K5OrdL12Rows<(4:ℤ) := by decide
private theorem reg14C1K5OrdL12Coeff : checkReg14Coeff reg14C1K5OrdL12Rows 4 reg14OrdScore 128 = true := by decide
theorem reg14_c1_k5_ord
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 1 5 S)
    (hYes0 : ∀ S, P S → reg14C1K5OrdYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C1K5OrdNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 5 ↔ i.val < 5) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14OrdScore a) = ∑ a ∈ S, reg14OrdScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14OrdScore a := by
  have _ := hSym
  by_cases h_orb0 : ∃ x ∈ reg14C1K5OrdOrb0, x ∈ S
  · obtain ⟨x, hxOrb, hxS⟩ := h_orb0
    have hxSpec := reg14C1K5OrdOrb0_spec x hxOrb
    have hbSpec : 36 < 128 ∧ popIn 5 36 = 1 ∧ popOut 5 36 = 1 := by decide
    obtain ⟨p, hp, hpx⟩ := exists_block_perm 5 x 36 hxSpec.1 hbSpec.1 (hxSpec.2.1.trans hbSpec.2.1.symm) (hxSpec.2.2.trans hbSpec.2.2.symm)
    obtain ⟨hP_o0, hEqSum⟩ := hSym S p hp hP
    rw [← hEqSum]
    let S_o0 := S.image (maskPerm7 p)
    change 0 ≤ ∑ a ∈ S_o0, reg14OrdScore a
    have h_36_in : 36 ∈ S_o0 := hpx ▸ mem_image_of_mem (maskPerm7 p) hxS
    have h_u_0_37 : 37 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 36 h_36_in
    have h_u_0_38 : 38 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 36 h_36_in
    have h_u_0_39 : 39 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 3 (hYes0 S_o0 hP_o0 (by decide)) 36 h_36_in
    have h_u_0_44 : 44 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 36 h_36_in
    have h_u_0_45 : 45 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 9 (hYes0 S_o0 hP_o0 (by decide)) 36 h_36_in
    have h_u_0_46 : 46 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 (hYes0 S_o0 hP_o0 (by decide)) 36 h_36_in
    have h_u_0_47 : 47 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 11 (hYes0 S_o0 hP_o0 (by decide)) 36 h_36_in
    have h_u_0_52 : 52 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 16 (hYes0 S_o0 hP_o0 (by decide)) 36 h_36_in
    have h_u_0_53 : 53 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 17 (hYes0 S_o0 hP_o0 (by decide)) 36 h_36_in
    have h_u_0_54 : 54 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 18 (hYes0 S_o0 hP_o0 (by decide)) 36 h_36_in
    have h_u_0_55 : 55 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 19 (hYes0 S_o0 hP_o0 (by decide)) 36 h_36_in
    have h_u_0_60 : 60 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 24 (hYes0 S_o0 hP_o0 (by decide)) 36 h_36_in
    have h_u_0_61 : 61 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 25 (hYes0 S_o0 hP_o0 (by decide)) 36 h_36_in
    have h_u_0_62 : 62 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 26 (hYes0 S_o0 hP_o0 (by decide)) 36 h_36_in
    by_cases h_S_o0_65 : 65 ∈ S_o0
    ·
      have h_S_o0_u_65_67 : 67 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_69 : 69 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_71 : 71 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_73 : 73 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_75 : 75 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_77 : 77 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_79 : 79 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 14 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_81 : 81 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 16 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_83 : 83 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 18 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_85 : 85 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 20 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_87 : 87 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 22 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_89 : 89 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 24 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_91 : 91 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 26 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_93 : 93 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 28 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_101 : 101 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 36 h_36_in 65 h_S_o0_65
      have h_S_o0_u_65_103 : 103 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 38 h_u_0_38 65 h_S_o0_65
      have h_S_o0_u_65_109 : 109 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 44 h_u_0_44 65 h_S_o0_65
      have h_S_o0_u_65_117 : 117 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 52 h_u_0_52 65 h_S_o0_65
      refine reg14_linear_certificate 1 5 S_o0 reg14C1K5OrdL0Yes reg14C1K5OrdL0No reg14OrdScore reg14C1K5OrdL0Rows 1
        (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K5OrdL0Valid (by decide) reg14C1K5OrdL0Off reg14C1K5OrdL0Coeff
      · intro a ha
        by_cases hy0 : a ∈ reg14C1K5OrdYes0
        · exact hYes0 S_o0 hP_o0 hy0
        · have hcov : ∀ x ∈ reg14C1K5OrdL0Yes, x ∈ reg14C1K5OrdYes0 ∨ x ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,65,67,69,71,73,75,77,79,81,83,85,87,89,91,93,101,103,109,117] : List ℕ) := by decide
          have hex : a ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,65,67,69,71,73,75,77,79,81,83,85,87,89,91,93,101,103,109,117] : List ℕ) := (hcov a ha).resolve_left hy0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
          rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact h_36_in
          · exact h_u_0_37
          · exact h_u_0_38
          · exact h_u_0_39
          · exact h_u_0_44
          · exact h_u_0_45
          · exact h_u_0_46
          · exact h_u_0_47
          · exact h_u_0_52
          · exact h_u_0_53
          · exact h_u_0_54
          · exact h_u_0_55
          · exact h_u_0_60
          · exact h_u_0_61
          · exact h_u_0_62
          · exact h_S_o0_65
          · exact h_S_o0_u_65_67
          · exact h_S_o0_u_65_69
          · exact h_S_o0_u_65_71
          · exact h_S_o0_u_65_73
          · exact h_S_o0_u_65_75
          · exact h_S_o0_u_65_77
          · exact h_S_o0_u_65_79
          · exact h_S_o0_u_65_81
          · exact h_S_o0_u_65_83
          · exact h_S_o0_u_65_85
          · exact h_S_o0_u_65_87
          · exact h_S_o0_u_65_89
          · exact h_S_o0_u_65_91
          · exact h_S_o0_u_65_93
          · exact h_S_o0_u_65_101
          · exact h_S_o0_u_65_103
          · exact h_S_o0_u_65_109
          · exact h_S_o0_u_65_117
      · intro a ha aS
        have hsub : ∀ x ∈ reg14C1K5OrdL0No, x ∈ reg14C1K5OrdNo0 := by decide
        exact disjoint_left.mp (hNo0 S_o0 hP_o0) (hsub a ha) aS
    ·
      by_cases h_S_o0_66 : 66 ∈ S_o0
      ·
        have h_S_o0_u_66_67 : 67 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_70 : 70 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_71 : 71 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 5 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_74 : 74 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_75 : 75 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 9 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_78 : 78 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_79 : 79 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 13 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_82 : 82 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 16 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_83 : 83 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 17 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_86 : 86 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 20 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_87 : 87 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 21 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_90 : 90 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 24 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_91 : 91 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 25 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_94 : 94 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 28 (hYes0 S_o0 hP_o0 (by decide)) 66 h_S_o0_66
        have h_S_o0_u_66_102 : 102 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 36 h_36_in 66 h_S_o0_66
        have h_S_o0_u_66_103 : 103 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 37 h_u_0_37 66 h_S_o0_66
        have h_S_o0_u_66_110 : 110 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 44 h_u_0_44 66 h_S_o0_66
        have h_S_o0_u_66_118 : 118 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 52 h_u_0_52 66 h_S_o0_66
        refine reg14_linear_certificate 1 5 S_o0 reg14C1K5OrdL1Yes reg14C1K5OrdL1No reg14OrdScore reg14C1K5OrdL1Rows 1
          (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K5OrdL1Valid (by decide) reg14C1K5OrdL1Off reg14C1K5OrdL1Coeff
        · intro a ha
          by_cases hy0 : a ∈ reg14C1K5OrdYes0
          · exact hYes0 S_o0 hP_o0 hy0
          · have hcov : ∀ x ∈ reg14C1K5OrdL1Yes, x ∈ reg14C1K5OrdYes0 ∨ x ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,66,67,70,71,74,75,78,79,82,83,86,87,90,91,94,102,103,110,118] : List ℕ) := by decide
            have hex : a ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,66,67,70,71,74,75,78,79,82,83,86,87,90,91,94,102,103,110,118] : List ℕ) := (hcov a ha).resolve_left hy0
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
            rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact h_36_in
            · exact h_u_0_37
            · exact h_u_0_38
            · exact h_u_0_39
            · exact h_u_0_44
            · exact h_u_0_45
            · exact h_u_0_46
            · exact h_u_0_47
            · exact h_u_0_52
            · exact h_u_0_53
            · exact h_u_0_54
            · exact h_u_0_55
            · exact h_u_0_60
            · exact h_u_0_61
            · exact h_u_0_62
            · exact h_S_o0_66
            · exact h_S_o0_u_66_67
            · exact h_S_o0_u_66_70
            · exact h_S_o0_u_66_71
            · exact h_S_o0_u_66_74
            · exact h_S_o0_u_66_75
            · exact h_S_o0_u_66_78
            · exact h_S_o0_u_66_79
            · exact h_S_o0_u_66_82
            · exact h_S_o0_u_66_83
            · exact h_S_o0_u_66_86
            · exact h_S_o0_u_66_87
            · exact h_S_o0_u_66_90
            · exact h_S_o0_u_66_91
            · exact h_S_o0_u_66_94
            · exact h_S_o0_u_66_102
            · exact h_S_o0_u_66_103
            · exact h_S_o0_u_66_110
            · exact h_S_o0_u_66_118
        · intro a ha aS
          by_cases hn0 : a ∈ reg14C1K5OrdNo0
          · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
          · have hcov : ∀ x ∈ reg14C1K5OrdL1No, x ∈ reg14C1K5OrdNo0 ∨ x ∈ ([65] : List ℕ) := by decide
            have hrem : a ∈ ([65] : List ℕ) := by have hm := hcov a ha; tauto
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
            subst a; exact h_S_o0_65 aS
      ·
        by_cases h_S_o0_68 : 68 ∈ S_o0
        ·
          have h_S_o0_u_68_69 : 69 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_70 : 70 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_71 : 71 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 3 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_76 : 76 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_77 : 77 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 9 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_78 : 78 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_79 : 79 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 11 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_84 : 84 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 16 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_85 : 85 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 17 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_86 : 86 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 18 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_87 : 87 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 19 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_92 : 92 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 24 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_93 : 93 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 25 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_94 : 94 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 26 (hYes0 S_o0 hP_o0 (by decide)) 68 h_S_o0_68
          have h_S_o0_u_68_100 : 100 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 36 h_36_in 68 h_S_o0_68
          have h_S_o0_u_68_101 : 101 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 37 h_u_0_37 68 h_S_o0_68
          have h_S_o0_u_68_102 : 102 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 38 h_u_0_38 68 h_S_o0_68
          have h_S_o0_u_68_103 : 103 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 39 h_u_0_39 68 h_S_o0_68
          have h_S_o0_u_68_108 : 108 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 44 h_u_0_44 68 h_S_o0_68
          have h_S_o0_u_68_109 : 109 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 45 h_u_0_45 68 h_S_o0_68
          have h_S_o0_u_68_110 : 110 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 46 h_u_0_46 68 h_S_o0_68
          have h_S_o0_u_68_116 : 116 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 52 h_u_0_52 68 h_S_o0_68
          have h_S_o0_u_68_117 : 117 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 53 h_u_0_53 68 h_S_o0_68
          have h_S_o0_u_68_118 : 118 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 54 h_u_0_54 68 h_S_o0_68
          have h_S_o0_u_68_124 : 124 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 60 h_u_0_60 68 h_S_o0_68
          refine reg14_linear_certificate 1 5 S_o0 reg14C1K5OrdL2Yes reg14C1K5OrdL2No reg14OrdScore reg14C1K5OrdL2Rows 1
            (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K5OrdL2Valid (by decide) reg14C1K5OrdL2Off reg14C1K5OrdL2Coeff
          · intro a ha
            by_cases hy0 : a ∈ reg14C1K5OrdYes0
            · exact hYes0 S_o0 hP_o0 hy0
            · have hcov : ∀ x ∈ reg14C1K5OrdL2Yes, x ∈ reg14C1K5OrdYes0 ∨ x ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,68,69,70,71,76,77,78,79,84,85,86,87,92,93,94,100,101,102,103,108,109,110,116,117,118,124] : List ℕ) := by decide
              have hex : a ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,68,69,70,71,76,77,78,79,84,85,86,87,92,93,94,100,101,102,103,108,109,110,116,117,118,124] : List ℕ) := (hcov a ha).resolve_left hy0
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
              rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
              · exact h_36_in
              · exact h_u_0_37
              · exact h_u_0_38
              · exact h_u_0_39
              · exact h_u_0_44
              · exact h_u_0_45
              · exact h_u_0_46
              · exact h_u_0_47
              · exact h_u_0_52
              · exact h_u_0_53
              · exact h_u_0_54
              · exact h_u_0_55
              · exact h_u_0_60
              · exact h_u_0_61
              · exact h_u_0_62
              · exact h_S_o0_68
              · exact h_S_o0_u_68_69
              · exact h_S_o0_u_68_70
              · exact h_S_o0_u_68_71
              · exact h_S_o0_u_68_76
              · exact h_S_o0_u_68_77
              · exact h_S_o0_u_68_78
              · exact h_S_o0_u_68_79
              · exact h_S_o0_u_68_84
              · exact h_S_o0_u_68_85
              · exact h_S_o0_u_68_86
              · exact h_S_o0_u_68_87
              · exact h_S_o0_u_68_92
              · exact h_S_o0_u_68_93
              · exact h_S_o0_u_68_94
              · exact h_S_o0_u_68_100
              · exact h_S_o0_u_68_101
              · exact h_S_o0_u_68_102
              · exact h_S_o0_u_68_103
              · exact h_S_o0_u_68_108
              · exact h_S_o0_u_68_109
              · exact h_S_o0_u_68_110
              · exact h_S_o0_u_68_116
              · exact h_S_o0_u_68_117
              · exact h_S_o0_u_68_118
              · exact h_S_o0_u_68_124
          · intro a ha aS
            by_cases hn0 : a ∈ reg14C1K5OrdNo0
            · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
            · have hcov : ∀ x ∈ reg14C1K5OrdL2No, x ∈ reg14C1K5OrdNo0 ∨ x ∈ ([65,66] : List ℕ) := by decide
              have hrem : a ∈ ([65,66] : List ℕ) := by have hm := hcov a ha; tauto
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
              rcases hrem with rfl|rfl
              · exact h_S_o0_65 aS
              · exact h_S_o0_66 aS
        ·
          by_cases h_S_o0_72 : 72 ∈ S_o0
          ·
            have h_S_o0_u_72_73 : 73 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_74 : 74 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_75 : 75 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 3 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_76 : 76 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_77 : 77 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 5 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_78 : 78 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_79 : 79 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 7 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_88 : 88 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 16 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_89 : 89 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 17 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_90 : 90 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 18 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_91 : 91 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 19 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_92 : 92 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 20 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_93 : 93 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 21 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_94 : 94 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 22 (hYes0 S_o0 hP_o0 (by decide)) 72 h_S_o0_72
            have h_S_o0_u_72_108 : 108 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 36 h_36_in 72 h_S_o0_72
            have h_S_o0_u_72_109 : 109 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 37 h_u_0_37 72 h_S_o0_72
            have h_S_o0_u_72_110 : 110 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 38 h_u_0_38 72 h_S_o0_72
            have h_S_o0_u_72_124 : 124 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 52 h_u_0_52 72 h_S_o0_72
            refine reg14_linear_certificate 1 5 S_o0 reg14C1K5OrdL3Yes reg14C1K5OrdL3No reg14OrdScore reg14C1K5OrdL3Rows 1
              (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K5OrdL3Valid (by decide) reg14C1K5OrdL3Off reg14C1K5OrdL3Coeff
            · intro a ha
              by_cases hy0 : a ∈ reg14C1K5OrdYes0
              · exact hYes0 S_o0 hP_o0 hy0
              · have hcov : ∀ x ∈ reg14C1K5OrdL3Yes, x ∈ reg14C1K5OrdYes0 ∨ x ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,72,73,74,75,76,77,78,79,88,89,90,91,92,93,94,108,109,110,124] : List ℕ) := by decide
                have hex : a ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,72,73,74,75,76,77,78,79,88,89,90,91,92,93,94,108,109,110,124] : List ℕ) := (hcov a ha).resolve_left hy0
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h_36_in
                · exact h_u_0_37
                · exact h_u_0_38
                · exact h_u_0_39
                · exact h_u_0_44
                · exact h_u_0_45
                · exact h_u_0_46
                · exact h_u_0_47
                · exact h_u_0_52
                · exact h_u_0_53
                · exact h_u_0_54
                · exact h_u_0_55
                · exact h_u_0_60
                · exact h_u_0_61
                · exact h_u_0_62
                · exact h_S_o0_72
                · exact h_S_o0_u_72_73
                · exact h_S_o0_u_72_74
                · exact h_S_o0_u_72_75
                · exact h_S_o0_u_72_76
                · exact h_S_o0_u_72_77
                · exact h_S_o0_u_72_78
                · exact h_S_o0_u_72_79
                · exact h_S_o0_u_72_88
                · exact h_S_o0_u_72_89
                · exact h_S_o0_u_72_90
                · exact h_S_o0_u_72_91
                · exact h_S_o0_u_72_92
                · exact h_S_o0_u_72_93
                · exact h_S_o0_u_72_94
                · exact h_S_o0_u_72_108
                · exact h_S_o0_u_72_109
                · exact h_S_o0_u_72_110
                · exact h_S_o0_u_72_124
            · intro a ha aS
              by_cases hn0 : a ∈ reg14C1K5OrdNo0
              · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
              · have hcov : ∀ x ∈ reg14C1K5OrdL3No, x ∈ reg14C1K5OrdNo0 ∨ x ∈ ([65,66,68] : List ℕ) := by decide
                have hrem : a ∈ ([65,66,68] : List ℕ) := by have hm := hcov a ha; tauto
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                rcases hrem with rfl|rfl|rfl
                · exact h_S_o0_65 aS
                · exact h_S_o0_66 aS
                · exact h_S_o0_68 aS
          ·
            by_cases h_S_o0_80 : 80 ∈ S_o0
            ·
              have h_S_o0_u_80_81 : 81 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
              have h_S_o0_u_80_82 : 82 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
              have h_S_o0_u_80_83 : 83 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 3 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
              have h_S_o0_u_80_84 : 84 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
              have h_S_o0_u_80_85 : 85 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 5 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
              have h_S_o0_u_80_86 : 86 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
              have h_S_o0_u_80_87 : 87 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 7 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
              have h_S_o0_u_80_88 : 88 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
              have h_S_o0_u_80_89 : 89 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 9 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
              have h_S_o0_u_80_90 : 90 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
              have h_S_o0_u_80_91 : 91 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 11 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
              have h_S_o0_u_80_92 : 92 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
              have h_S_o0_u_80_93 : 93 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 13 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
              have h_S_o0_u_80_94 : 94 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 14 (hYes0 S_o0 hP_o0 (by decide)) 80 h_S_o0_80
              have h_S_o0_u_80_116 : 116 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 36 h_36_in 80 h_S_o0_80
              have h_S_o0_u_80_117 : 117 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 37 h_u_0_37 80 h_S_o0_80
              have h_S_o0_u_80_118 : 118 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 38 h_u_0_38 80 h_S_o0_80
              have h_S_o0_u_80_124 : 124 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 44 h_u_0_44 80 h_S_o0_80
              refine reg14_linear_certificate 1 5 S_o0 reg14C1K5OrdL4Yes reg14C1K5OrdL4No reg14OrdScore reg14C1K5OrdL4Rows 1
                (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K5OrdL4Valid (by decide) reg14C1K5OrdL4Off reg14C1K5OrdL4Coeff
              · intro a ha
                by_cases hy0 : a ∈ reg14C1K5OrdYes0
                · exact hYes0 S_o0 hP_o0 hy0
                · have hcov : ∀ x ∈ reg14C1K5OrdL4Yes, x ∈ reg14C1K5OrdYes0 ∨ x ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,116,117,118,124] : List ℕ) := by decide
                  have hex : a ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,116,117,118,124] : List ℕ) := (hcov a ha).resolve_left hy0
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                  rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                  · exact h_36_in
                  · exact h_u_0_37
                  · exact h_u_0_38
                  · exact h_u_0_39
                  · exact h_u_0_44
                  · exact h_u_0_45
                  · exact h_u_0_46
                  · exact h_u_0_47
                  · exact h_u_0_52
                  · exact h_u_0_53
                  · exact h_u_0_54
                  · exact h_u_0_55
                  · exact h_u_0_60
                  · exact h_u_0_61
                  · exact h_u_0_62
                  · exact h_S_o0_80
                  · exact h_S_o0_u_80_81
                  · exact h_S_o0_u_80_82
                  · exact h_S_o0_u_80_83
                  · exact h_S_o0_u_80_84
                  · exact h_S_o0_u_80_85
                  · exact h_S_o0_u_80_86
                  · exact h_S_o0_u_80_87
                  · exact h_S_o0_u_80_88
                  · exact h_S_o0_u_80_89
                  · exact h_S_o0_u_80_90
                  · exact h_S_o0_u_80_91
                  · exact h_S_o0_u_80_92
                  · exact h_S_o0_u_80_93
                  · exact h_S_o0_u_80_94
                  · exact h_S_o0_u_80_116
                  · exact h_S_o0_u_80_117
                  · exact h_S_o0_u_80_118
                  · exact h_S_o0_u_80_124
              · intro a ha aS
                by_cases hn0 : a ∈ reg14C1K5OrdNo0
                · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
                · have hcov : ∀ x ∈ reg14C1K5OrdL4No, x ∈ reg14C1K5OrdNo0 ∨ x ∈ ([65,66,68,72] : List ℕ) := by decide
                  have hrem : a ∈ ([65,66,68,72] : List ℕ) := by have hm := hcov a ha; tauto
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                  rcases hrem with rfl|rfl|rfl|rfl
                  · exact h_S_o0_65 aS
                  · exact h_S_o0_66 aS
                  · exact h_S_o0_68 aS
                  · exact h_S_o0_72 aS
            ·
              by_cases h_S_o0_96 : 96 ∈ S_o0
              ·
                have h_S_o0_u_96_97 : 97 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_98 : 98 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_99 : 99 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 3 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_100 : 100 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_101 : 101 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 5 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_102 : 102 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_103 : 103 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 7 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_104 : 104 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_105 : 105 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 9 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_106 : 106 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_107 : 107 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 11 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_108 : 108 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_109 : 109 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 13 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_110 : 110 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 14 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_112 : 112 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 16 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_113 : 113 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 17 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_114 : 114 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 18 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_115 : 115 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 19 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_116 : 116 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 20 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_117 : 117 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 21 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_118 : 118 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 22 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_120 : 120 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 24 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_121 : 121 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 25 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_122 : 122 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 26 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                have h_S_o0_u_96_124 : 124 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 28 (hYes0 S_o0 hP_o0 (by decide)) 96 h_S_o0_96
                refine reg14_linear_certificate 1 5 S_o0 reg14C1K5OrdL5Yes reg14C1K5OrdL5No reg14OrdScore reg14C1K5OrdL5Rows 1
                  (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K5OrdL5Valid (by decide) reg14C1K5OrdL5Off reg14C1K5OrdL5Coeff
                · intro a ha
                  by_cases hy0 : a ∈ reg14C1K5OrdYes0
                  · exact hYes0 S_o0 hP_o0 hy0
                  · have hcov : ∀ x ∈ reg14C1K5OrdL5Yes, x ∈ reg14C1K5OrdYes0 ∨ x ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,112,113,114,115,116,117,118,120,121,122,124] : List ℕ) := by decide
                    have hex : a ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,112,113,114,115,116,117,118,120,121,122,124] : List ℕ) := (hcov a ha).resolve_left hy0
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                    rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                    · exact h_36_in
                    · exact h_u_0_37
                    · exact h_u_0_38
                    · exact h_u_0_39
                    · exact h_u_0_44
                    · exact h_u_0_45
                    · exact h_u_0_46
                    · exact h_u_0_47
                    · exact h_u_0_52
                    · exact h_u_0_53
                    · exact h_u_0_54
                    · exact h_u_0_55
                    · exact h_u_0_60
                    · exact h_u_0_61
                    · exact h_u_0_62
                    · exact h_S_o0_96
                    · exact h_S_o0_u_96_97
                    · exact h_S_o0_u_96_98
                    · exact h_S_o0_u_96_99
                    · exact h_S_o0_u_96_100
                    · exact h_S_o0_u_96_101
                    · exact h_S_o0_u_96_102
                    · exact h_S_o0_u_96_103
                    · exact h_S_o0_u_96_104
                    · exact h_S_o0_u_96_105
                    · exact h_S_o0_u_96_106
                    · exact h_S_o0_u_96_107
                    · exact h_S_o0_u_96_108
                    · exact h_S_o0_u_96_109
                    · exact h_S_o0_u_96_110
                    · exact h_S_o0_u_96_112
                    · exact h_S_o0_u_96_113
                    · exact h_S_o0_u_96_114
                    · exact h_S_o0_u_96_115
                    · exact h_S_o0_u_96_116
                    · exact h_S_o0_u_96_117
                    · exact h_S_o0_u_96_118
                    · exact h_S_o0_u_96_120
                    · exact h_S_o0_u_96_121
                    · exact h_S_o0_u_96_122
                    · exact h_S_o0_u_96_124
                · intro a ha aS
                  by_cases hn0 : a ∈ reg14C1K5OrdNo0
                  · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
                  · have hcov : ∀ x ∈ reg14C1K5OrdL5No, x ∈ reg14C1K5OrdNo0 ∨ x ∈ ([65,66,68,72,80] : List ℕ) := by decide
                    have hrem : a ∈ ([65,66,68,72,80] : List ℕ) := by have hm := hcov a ha; tauto
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                    rcases hrem with rfl|rfl|rfl|rfl|rfl
                    · exact h_S_o0_65 aS
                    · exact h_S_o0_66 aS
                    · exact h_S_o0_68 aS
                    · exact h_S_o0_72 aS
                    · exact h_S_o0_80 aS
              ·
                by_cases h_S_o0_67 : 67 ∈ S_o0
                ·
                  have h_S_o0_u_67_71 : 71 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 67 h_S_o0_67
                  have h_S_o0_u_67_75 : 75 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 67 h_S_o0_67
                  have h_S_o0_u_67_79 : 79 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 (hYes0 S_o0 hP_o0 (by decide)) 67 h_S_o0_67
                  have h_S_o0_u_67_83 : 83 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 16 (hYes0 S_o0 hP_o0 (by decide)) 67 h_S_o0_67
                  have h_S_o0_u_67_87 : 87 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 20 (hYes0 S_o0 hP_o0 (by decide)) 67 h_S_o0_67
                  have h_S_o0_u_67_91 : 91 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 24 (hYes0 S_o0 hP_o0 (by decide)) 67 h_S_o0_67
                  have h_S_o0_u_67_103 : 103 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 36 h_36_in 67 h_S_o0_67
                  refine reg14_linear_certificate 1 5 S_o0 reg14C1K5OrdL6Yes reg14C1K5OrdL6No reg14OrdScore reg14C1K5OrdL6Rows 1
                    (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K5OrdL6Valid (by decide) reg14C1K5OrdL6Off reg14C1K5OrdL6Coeff
                  · intro a ha
                    by_cases hy0 : a ∈ reg14C1K5OrdYes0
                    · exact hYes0 S_o0 hP_o0 hy0
                    · have hcov : ∀ x ∈ reg14C1K5OrdL6Yes, x ∈ reg14C1K5OrdYes0 ∨ x ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,67,71,75,79,83,87,91,103] : List ℕ) := by decide
                      have hex : a ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,67,71,75,79,83,87,91,103] : List ℕ) := (hcov a ha).resolve_left hy0
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                      rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                      · exact h_36_in
                      · exact h_u_0_37
                      · exact h_u_0_38
                      · exact h_u_0_39
                      · exact h_u_0_44
                      · exact h_u_0_45
                      · exact h_u_0_46
                      · exact h_u_0_47
                      · exact h_u_0_52
                      · exact h_u_0_53
                      · exact h_u_0_54
                      · exact h_u_0_55
                      · exact h_u_0_60
                      · exact h_u_0_61
                      · exact h_u_0_62
                      · exact h_S_o0_67
                      · exact h_S_o0_u_67_71
                      · exact h_S_o0_u_67_75
                      · exact h_S_o0_u_67_79
                      · exact h_S_o0_u_67_83
                      · exact h_S_o0_u_67_87
                      · exact h_S_o0_u_67_91
                      · exact h_S_o0_u_67_103
                  · intro a ha aS
                    by_cases hn0 : a ∈ reg14C1K5OrdNo0
                    · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
                    · have hcov : ∀ x ∈ reg14C1K5OrdL6No, x ∈ reg14C1K5OrdNo0 ∨ x ∈ ([65,66,68,72,80,96] : List ℕ) := by decide
                      have hrem : a ∈ ([65,66,68,72,80,96] : List ℕ) := by have hm := hcov a ha; tauto
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                      rcases hrem with rfl|rfl|rfl|rfl|rfl|rfl
                      · exact h_S_o0_65 aS
                      · exact h_S_o0_66 aS
                      · exact h_S_o0_68 aS
                      · exact h_S_o0_72 aS
                      · exact h_S_o0_80 aS
                      · exact h_S_o0_96 aS
                ·
                  by_cases h_S_o0_69 : 69 ∈ S_o0
                  ·
                    have h_S_o0_u_69_71 : 71 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 69 h_S_o0_69
                    have h_S_o0_u_69_77 : 77 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 69 h_S_o0_69
                    have h_S_o0_u_69_79 : 79 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 (hYes0 S_o0 hP_o0 (by decide)) 69 h_S_o0_69
                    have h_S_o0_u_69_85 : 85 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 16 (hYes0 S_o0 hP_o0 (by decide)) 69 h_S_o0_69
                    have h_S_o0_u_69_87 : 87 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 18 (hYes0 S_o0 hP_o0 (by decide)) 69 h_S_o0_69
                    have h_S_o0_u_69_93 : 93 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 24 (hYes0 S_o0 hP_o0 (by decide)) 69 h_S_o0_69
                    have h_S_o0_u_69_101 : 101 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 36 h_36_in 69 h_S_o0_69
                    have h_S_o0_u_69_103 : 103 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 38 h_u_0_38 69 h_S_o0_69
                    have h_S_o0_u_69_109 : 109 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 44 h_u_0_44 69 h_S_o0_69
                    have h_S_o0_u_69_117 : 117 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 52 h_u_0_52 69 h_S_o0_69
                    refine reg14_linear_certificate 1 5 S_o0 reg14C1K5OrdL7Yes reg14C1K5OrdL7No reg14OrdScore reg14C1K5OrdL7Rows 1
                      (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K5OrdL7Valid (by decide) reg14C1K5OrdL7Off reg14C1K5OrdL7Coeff
                    · intro a ha
                      by_cases hy0 : a ∈ reg14C1K5OrdYes0
                      · exact hYes0 S_o0 hP_o0 hy0
                      · have hcov : ∀ x ∈ reg14C1K5OrdL7Yes, x ∈ reg14C1K5OrdYes0 ∨ x ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,69,71,77,79,85,87,93,101,103,109,117] : List ℕ) := by decide
                        have hex : a ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,69,71,77,79,85,87,93,101,103,109,117] : List ℕ) := (hcov a ha).resolve_left hy0
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                        rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                        · exact h_36_in
                        · exact h_u_0_37
                        · exact h_u_0_38
                        · exact h_u_0_39
                        · exact h_u_0_44
                        · exact h_u_0_45
                        · exact h_u_0_46
                        · exact h_u_0_47
                        · exact h_u_0_52
                        · exact h_u_0_53
                        · exact h_u_0_54
                        · exact h_u_0_55
                        · exact h_u_0_60
                        · exact h_u_0_61
                        · exact h_u_0_62
                        · exact h_S_o0_69
                        · exact h_S_o0_u_69_71
                        · exact h_S_o0_u_69_77
                        · exact h_S_o0_u_69_79
                        · exact h_S_o0_u_69_85
                        · exact h_S_o0_u_69_87
                        · exact h_S_o0_u_69_93
                        · exact h_S_o0_u_69_101
                        · exact h_S_o0_u_69_103
                        · exact h_S_o0_u_69_109
                        · exact h_S_o0_u_69_117
                    · intro a ha aS
                      by_cases hn0 : a ∈ reg14C1K5OrdNo0
                      · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
                      · have hcov : ∀ x ∈ reg14C1K5OrdL7No, x ∈ reg14C1K5OrdNo0 ∨ x ∈ ([65,66,67,68,72,80,96] : List ℕ) := by decide
                        have hrem : a ∈ ([65,66,67,68,72,80,96] : List ℕ) := by have hm := hcov a ha; tauto
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                        rcases hrem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                        · exact h_S_o0_65 aS
                        · exact h_S_o0_66 aS
                        · exact h_S_o0_67 aS
                        · exact h_S_o0_68 aS
                        · exact h_S_o0_72 aS
                        · exact h_S_o0_80 aS
                        · exact h_S_o0_96 aS
                  ·
                    by_cases h_S_o0_70 : 70 ∈ S_o0
                    ·
                      have h_S_o0_u_70_71 : 71 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 70 h_S_o0_70
                      have h_S_o0_u_70_78 : 78 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 70 h_S_o0_70
                      have h_S_o0_u_70_79 : 79 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 9 (hYes0 S_o0 hP_o0 (by decide)) 70 h_S_o0_70
                      have h_S_o0_u_70_86 : 86 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 16 (hYes0 S_o0 hP_o0 (by decide)) 70 h_S_o0_70
                      have h_S_o0_u_70_87 : 87 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 17 (hYes0 S_o0 hP_o0 (by decide)) 70 h_S_o0_70
                      have h_S_o0_u_70_94 : 94 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 24 (hYes0 S_o0 hP_o0 (by decide)) 70 h_S_o0_70
                      have h_S_o0_u_70_102 : 102 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 36 h_36_in 70 h_S_o0_70
                      have h_S_o0_u_70_103 : 103 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 37 h_u_0_37 70 h_S_o0_70
                      have h_S_o0_u_70_110 : 110 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 44 h_u_0_44 70 h_S_o0_70
                      have h_S_o0_u_70_118 : 118 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 52 h_u_0_52 70 h_S_o0_70
                      refine reg14_linear_certificate 1 5 S_o0 reg14C1K5OrdL8Yes reg14C1K5OrdL8No reg14OrdScore reg14C1K5OrdL8Rows 2
                        (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K5OrdL8Valid (by decide) reg14C1K5OrdL8Off reg14C1K5OrdL8Coeff
                      · intro a ha
                        by_cases hy0 : a ∈ reg14C1K5OrdYes0
                        · exact hYes0 S_o0 hP_o0 hy0
                        · have hcov : ∀ x ∈ reg14C1K5OrdL8Yes, x ∈ reg14C1K5OrdYes0 ∨ x ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,70,71,78,79,86,87,94,102,103,110,118] : List ℕ) := by decide
                          have hex : a ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,70,71,78,79,86,87,94,102,103,110,118] : List ℕ) := (hcov a ha).resolve_left hy0
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                          rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                          · exact h_36_in
                          · exact h_u_0_37
                          · exact h_u_0_38
                          · exact h_u_0_39
                          · exact h_u_0_44
                          · exact h_u_0_45
                          · exact h_u_0_46
                          · exact h_u_0_47
                          · exact h_u_0_52
                          · exact h_u_0_53
                          · exact h_u_0_54
                          · exact h_u_0_55
                          · exact h_u_0_60
                          · exact h_u_0_61
                          · exact h_u_0_62
                          · exact h_S_o0_70
                          · exact h_S_o0_u_70_71
                          · exact h_S_o0_u_70_78
                          · exact h_S_o0_u_70_79
                          · exact h_S_o0_u_70_86
                          · exact h_S_o0_u_70_87
                          · exact h_S_o0_u_70_94
                          · exact h_S_o0_u_70_102
                          · exact h_S_o0_u_70_103
                          · exact h_S_o0_u_70_110
                          · exact h_S_o0_u_70_118
                      · intro a ha aS
                        by_cases hn0 : a ∈ reg14C1K5OrdNo0
                        · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
                        · have hcov : ∀ x ∈ reg14C1K5OrdL8No, x ∈ reg14C1K5OrdNo0 ∨ x ∈ ([65,66,67,68,69,72,80,96] : List ℕ) := by decide
                          have hrem : a ∈ ([65,66,67,68,69,72,80,96] : List ℕ) := by have hm := hcov a ha; tauto
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                          rcases hrem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                          · exact h_S_o0_65 aS
                          · exact h_S_o0_66 aS
                          · exact h_S_o0_67 aS
                          · exact h_S_o0_68 aS
                          · exact h_S_o0_69 aS
                          · exact h_S_o0_72 aS
                          · exact h_S_o0_80 aS
                          · exact h_S_o0_96 aS
                    ·
                      by_cases h_S_o0_73 : 73 ∈ S_o0
                      ·
                        have h_S_o0_u_73_75 : 75 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 73 h_S_o0_73
                        have h_S_o0_u_73_77 : 77 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 73 h_S_o0_73
                        have h_S_o0_u_73_79 : 79 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 73 h_S_o0_73
                        have h_S_o0_u_73_89 : 89 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 16 (hYes0 S_o0 hP_o0 (by decide)) 73 h_S_o0_73
                        have h_S_o0_u_73_91 : 91 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 18 (hYes0 S_o0 hP_o0 (by decide)) 73 h_S_o0_73
                        have h_S_o0_u_73_93 : 93 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 20 (hYes0 S_o0 hP_o0 (by decide)) 73 h_S_o0_73
                        have h_S_o0_u_73_109 : 109 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 36 h_36_in 73 h_S_o0_73
                        refine reg14_linear_certificate 1 5 S_o0 reg14C1K5OrdL9Yes reg14C1K5OrdL9No reg14OrdScore reg14C1K5OrdL9Rows 1
                          (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K5OrdL9Valid (by decide) reg14C1K5OrdL9Off reg14C1K5OrdL9Coeff
                        · intro a ha
                          by_cases hy0 : a ∈ reg14C1K5OrdYes0
                          · exact hYes0 S_o0 hP_o0 hy0
                          · have hcov : ∀ x ∈ reg14C1K5OrdL9Yes, x ∈ reg14C1K5OrdYes0 ∨ x ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,73,75,77,79,89,91,93,109] : List ℕ) := by decide
                            have hex : a ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,73,75,77,79,89,91,93,109] : List ℕ) := (hcov a ha).resolve_left hy0
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                            rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                            · exact h_36_in
                            · exact h_u_0_37
                            · exact h_u_0_38
                            · exact h_u_0_39
                            · exact h_u_0_44
                            · exact h_u_0_45
                            · exact h_u_0_46
                            · exact h_u_0_47
                            · exact h_u_0_52
                            · exact h_u_0_53
                            · exact h_u_0_54
                            · exact h_u_0_55
                            · exact h_u_0_60
                            · exact h_u_0_61
                            · exact h_u_0_62
                            · exact h_S_o0_73
                            · exact h_S_o0_u_73_75
                            · exact h_S_o0_u_73_77
                            · exact h_S_o0_u_73_79
                            · exact h_S_o0_u_73_89
                            · exact h_S_o0_u_73_91
                            · exact h_S_o0_u_73_93
                            · exact h_S_o0_u_73_109
                        · intro a ha aS
                          by_cases hn0 : a ∈ reg14C1K5OrdNo0
                          · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
                          · have hcov : ∀ x ∈ reg14C1K5OrdL9No, x ∈ reg14C1K5OrdNo0 ∨ x ∈ ([65,66,67,68,69,70,72,80,96] : List ℕ) := by decide
                            have hrem : a ∈ ([65,66,67,68,69,70,72,80,96] : List ℕ) := by have hm := hcov a ha; tauto
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                            rcases hrem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                            · exact h_S_o0_65 aS
                            · exact h_S_o0_66 aS
                            · exact h_S_o0_67 aS
                            · exact h_S_o0_68 aS
                            · exact h_S_o0_69 aS
                            · exact h_S_o0_70 aS
                            · exact h_S_o0_72 aS
                            · exact h_S_o0_80 aS
                            · exact h_S_o0_96 aS
                      ·
                        by_cases h_S_o0_74 : 74 ∈ S_o0
                        ·
                          have h_S_o0_u_74_75 : 75 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 74 h_S_o0_74
                          have h_S_o0_u_74_78 : 78 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 74 h_S_o0_74
                          have h_S_o0_u_74_79 : 79 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 5 (hYes0 S_o0 hP_o0 (by decide)) 74 h_S_o0_74
                          have h_S_o0_u_74_90 : 90 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 16 (hYes0 S_o0 hP_o0 (by decide)) 74 h_S_o0_74
                          have h_S_o0_u_74_91 : 91 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 17 (hYes0 S_o0 hP_o0 (by decide)) 74 h_S_o0_74
                          have h_S_o0_u_74_94 : 94 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 20 (hYes0 S_o0 hP_o0 (by decide)) 74 h_S_o0_74
                          have h_S_o0_u_74_110 : 110 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 36 h_36_in 74 h_S_o0_74
                          refine reg14_linear_certificate 1 5 S_o0 reg14C1K5OrdL10Yes reg14C1K5OrdL10No reg14OrdScore reg14C1K5OrdL10Rows 1
                            (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K5OrdL10Valid (by decide) reg14C1K5OrdL10Off reg14C1K5OrdL10Coeff
                          · intro a ha
                            by_cases hy0 : a ∈ reg14C1K5OrdYes0
                            · exact hYes0 S_o0 hP_o0 hy0
                            · have hcov : ∀ x ∈ reg14C1K5OrdL10Yes, x ∈ reg14C1K5OrdYes0 ∨ x ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,74,75,78,79,90,91,94,110] : List ℕ) := by decide
                              have hex : a ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62,74,75,78,79,90,91,94,110] : List ℕ) := (hcov a ha).resolve_left hy0
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                              rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                              · exact h_36_in
                              · exact h_u_0_37
                              · exact h_u_0_38
                              · exact h_u_0_39
                              · exact h_u_0_44
                              · exact h_u_0_45
                              · exact h_u_0_46
                              · exact h_u_0_47
                              · exact h_u_0_52
                              · exact h_u_0_53
                              · exact h_u_0_54
                              · exact h_u_0_55
                              · exact h_u_0_60
                              · exact h_u_0_61
                              · exact h_u_0_62
                              · exact h_S_o0_74
                              · exact h_S_o0_u_74_75
                              · exact h_S_o0_u_74_78
                              · exact h_S_o0_u_74_79
                              · exact h_S_o0_u_74_90
                              · exact h_S_o0_u_74_91
                              · exact h_S_o0_u_74_94
                              · exact h_S_o0_u_74_110
                          · intro a ha aS
                            by_cases hn0 : a ∈ reg14C1K5OrdNo0
                            · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
                            · have hcov : ∀ x ∈ reg14C1K5OrdL10No, x ∈ reg14C1K5OrdNo0 ∨ x ∈ ([65,66,67,68,69,70,72,73,80,96] : List ℕ) := by decide
                              have hrem : a ∈ ([65,66,67,68,69,70,72,73,80,96] : List ℕ) := by have hm := hcov a ha; tauto
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                              rcases hrem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                              · exact h_S_o0_65 aS
                              · exact h_S_o0_66 aS
                              · exact h_S_o0_67 aS
                              · exact h_S_o0_68 aS
                              · exact h_S_o0_69 aS
                              · exact h_S_o0_70 aS
                              · exact h_S_o0_72 aS
                              · exact h_S_o0_73 aS
                              · exact h_S_o0_80 aS
                              · exact h_S_o0_96 aS
                        ·
                          refine reg14_linear_certificate 1 5 S_o0 reg14C1K5OrdL11Yes reg14C1K5OrdL11No reg14OrdScore reg14C1K5OrdL11Rows 12
                            (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K5OrdL11Valid (by decide) reg14C1K5OrdL11Off reg14C1K5OrdL11Coeff
                          · intro a ha
                            by_cases hy0 : a ∈ reg14C1K5OrdYes0
                            · exact hYes0 S_o0 hP_o0 hy0
                            · have hcov : ∀ x ∈ reg14C1K5OrdL11Yes, x ∈ reg14C1K5OrdYes0 ∨ x ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62] : List ℕ) := by decide
                              have hex : a ∈ ([36,37,38,39,44,45,46,47,52,53,54,55,60,61,62] : List ℕ) := (hcov a ha).resolve_left hy0
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
                              rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                              · exact h_36_in
                              · exact h_u_0_37
                              · exact h_u_0_38
                              · exact h_u_0_39
                              · exact h_u_0_44
                              · exact h_u_0_45
                              · exact h_u_0_46
                              · exact h_u_0_47
                              · exact h_u_0_52
                              · exact h_u_0_53
                              · exact h_u_0_54
                              · exact h_u_0_55
                              · exact h_u_0_60
                              · exact h_u_0_61
                              · exact h_u_0_62
                          · intro a ha aS
                            by_cases hn0 : a ∈ reg14C1K5OrdNo0
                            · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
                            · have hcov : ∀ x ∈ reg14C1K5OrdL11No, x ∈ reg14C1K5OrdNo0 ∨ x ∈ ([65,66,67,68,69,70,72,73,74,80,96] : List ℕ) := by decide
                              have hrem : a ∈ ([65,66,67,68,69,70,72,73,74,80,96] : List ℕ) := by have hm := hcov a ha; tauto
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
                              rcases hrem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                              · exact h_S_o0_65 aS
                              · exact h_S_o0_66 aS
                              · exact h_S_o0_67 aS
                              · exact h_S_o0_68 aS
                              · exact h_S_o0_69 aS
                              · exact h_S_o0_70 aS
                              · exact h_S_o0_72 aS
                              · exact h_S_o0_73 aS
                              · exact h_S_o0_74 aS
                              · exact h_S_o0_80 aS
                              · exact h_S_o0_96 aS
  · have hDisjOrb0 : Disjoint reg14C1K5OrdOrb0 S := by
      refine disjoint_left.mpr (fun x hx hS => h_orb0 ⟨x, hx, hS⟩)
    refine reg14_linear_certificate 1 5 S reg14C1K5OrdL12Yes reg14C1K5OrdL12No reg14OrdScore reg14C1K5OrdL12Rows 4
      (hHyp S hP) ?_ ?_ reg14C1K5OrdL12Valid (by decide) reg14C1K5OrdL12Off reg14C1K5OrdL12Coeff
    · intro a ha
      have hsub : ∀ x ∈ reg14C1K5OrdL12Yes, x ∈ reg14C1K5OrdYes0 := by decide
      exact hYes0 S hP (hsub a ha)
    · intro a ha aS
      by_cases hn0 : a ∈ reg14C1K5OrdNo0
      · exact disjoint_left.mp (hNo0 S hP) hn0 aS
      · by_cases horb0 : a ∈ reg14C1K5OrdOrb0
        · exact disjoint_left.mp hDisjOrb0 horb0 aS
        · exfalso
          have hcov : ∀ x ∈ reg14C1K5OrdL12No, x ∈ reg14C1K5OrdNo0 ∨ x ∈ reg14C1K5OrdOrb0 := by decide
          have hm := hcov a ha; tauto

def reg14C1K5IntYes0 : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,63,95,111,119,123,125,126,127}
def reg14C1K5IntNo0 : Finset ℕ := {32,64}
private def reg14C1K5IntOrb0 : Finset ℕ := {33,34,36,40,48,65,66,68,72,80}
private theorem reg14C1K5IntOrb0_spec :
    ∀ x ∈ reg14C1K5IntOrb0, x < 128 ∧ popIn 5 x = 1 ∧ popOut 5 x = 1 := by decide
private def reg14C1K5IntL0Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69,71,73,75,77,79,81,83,85,87,89,91,93,95,97,99,101,103,105,107,109,111,113,115,117,119,121,123,125,126,127]
private def reg14C1K5IntL0No : List ℕ := [32,64]
private def reg14C1K5IntL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 2 52,1),(.join 6 56,7),(.join 10 48,1),(.join 10 112,8),(.join 12 48,1),
  (.join 12 82,1),(.join 12 112,3),(.join 14 48,3),(.join 14 80,11),(.join 16 70,1),
  (.join 16 96,4),(.join 16 104,1),(.join 20 96,1),(.join 24 66,1),(.join 24 70,1),
  (.join 34 72,1),(.join 34 76,7),(.join 36 72,1),(.join 36 74,6),(.join 36 88,4),
  (.join 38 40,1),(.join 42 88,2),(.join 44 50,3),(.join 50 66,1),(.join 50 72,3),
  (.join 52 72,6),(.join 66 100,1),(.join 68 74,1),(.join 68 88,1),(.join 82 100,6),
  (.join 84 98,7),(.upper 0,7),(.upper 1,11),(.upper 2,10),(.upper 3,11),
  (.upper 4,11),(.upper 5,11),(.upper 6,4),(.upper 7,7),(.upper 8,11),
  (.upper 9,11),(.upper 10,2),(.upper 11,7),(.upper 12,6),(.upper 13,7),
  (.present 14,7),(.present 15,1),(.upper 16,5),(.upper 17,11),(.upper 18,11),
  (.upper 19,7),(.upper 20,10),(.upper 21,7),(.upper 22,7),(.present 23,1),
  (.upper 24,9),(.upper 25,7),(.upper 26,7),(.present 27,1),(.upper 28,7),
  (.present 29,1),(.present 30,1),(.present 31,13),(.absent 32,11),(.upper 33,11),
  (.upper 34,3),(.upper 35,7),(.upper 37,7),(.upper 38,6),(.present 39,1),
  (.upper 40,10),(.upper 41,7),(.upper 42,5),(.present 43,1),(.upper 44,4),
  (.present 45,1),(.present 47,13),(.upper 48,6),(.upper 49,7),(.present 51,1),
  (.present 53,1),(.present 55,13),(.present 57,1),(.present 59,13),(.present 61,13),
  (.present 63,29),(.absent 64,11),(.upper 65,11),(.upper 66,8),(.upper 67,7),
  (.upper 68,9),(.upper 69,7),(.upper 70,5),(.present 71,1),(.upper 73,7),
  (.present 75,1),(.present 77,1),(.present 79,13),(.upper 81,7),(.present 83,1),
  (.present 85,1),(.present 87,13),(.present 89,1),(.present 91,13),(.present 93,13),
  (.present 95,29),(.upper 96,6),(.upper 97,7),(.present 99,1),(.present 101,1),
  (.present 103,13),(.upper 104,6),(.present 105,1),(.present 107,13),(.present 109,13),
  (.present 111,29),(.present 113,1),(.present 115,13),(.present 117,13),(.present 119,29),
  (.present 121,13),(.present 123,29),(.present 125,29),(.present 126,29),(.present 127,49)
]
private theorem reg14C1K5IntL0Valid : checkReg14Valid 1 5 reg14C1K5IntL0Yes reg14C1K5IntL0No reg14C1K5IntL0Rows = true := by decide
private theorem reg14C1K5IntL0Off : reg14CertOffset reg14C1K5IntL0Rows<(1:ℤ) := by decide
private theorem reg14C1K5IntL0Coeff : checkReg14Coeff reg14C1K5IntL0Rows 1 reg14IntScore 128 = true := by decide
private def reg14C1K5IntL1Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,95,111,119,123,125,126,127]
private def reg14C1K5IntL1No : List ℕ := [32,64,65]
private def reg14C1K5IntL1Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 98,5),(.join 1 116,8),(.join 2 104,5),(.join 3 76,30),(.join 3 84,56),
  (.join 3 104,51),(.join 3 112,56),(.join 5 88,56),(.join 6 73,56),(.join 6 97,54),
  (.join 8 50,5),(.join 8 67,2),(.join 8 71,1),(.join 8 86,8),(.join 8 97,2),
  (.join 8 102,3),(.join 9 98,47),(.join 10 48,3),(.join 10 52,56),(.join 12 48,8),
  (.join 12 50,48),(.join 14 80,77),(.join 14 96,30),(.join 16 101,6),(.join 16 108,6),
  (.join 17 74,3),(.join 17 76,26),(.join 18 100,56),(.join 19 68,29),(.join 19 72,15),
  (.join 21 96,1),(.join 25 66,75),(.join 28 96,57),(.join 33 71,5),(.join 33 89,3),
  (.join 35 81,17),(.join 36 42,8),(.join 36 82,27),(.join 36 92,11),(.join 37 67,31),
  (.join 37 72,22),(.join 38 48,8),(.join 40 69,56),(.join 40 78,6),(.join 40 82,26),
  (.join 42 70,48),(.join 44 70,3),(.join 44 77,9),(.join 44 80,11),(.join 48 70,5),
  (.join 48 74,53),(.join 48 85,11),(.join 49 67,23),(.join 49 68,59),(.join 49 72,51),
  (.join 50 82,3),(.join 56 66,13),(.join 56 81,39),(.join 56 98,4),(.xy45 6 0,3),
  (.xy45 6 2,11),(.xy45 6 3,3),(.xy45 6 4,5),(.upper 0,56),(.upper 1,75),
  (.upper 2,83),(.present 3,105),(.upper 4,88),(.upper 5,32),(.present 6,22),
  (.upper 7,56),(.upper 8,67),(.upper 9,41),(.upper 10,29),(.upper 11,56),
  (.upper 12,32),(.upper 13,56),(.present 14,51),(.present 15,8),(.upper 16,76),
  (.upper 17,59),(.upper 18,32),(.upper 19,12),(.upper 20,88),(.upper 21,55),
  (.upper 22,56),(.present 23,8),(.upper 24,88),(.present 25,19),(.upper 26,56),
  (.present 27,8),(.present 28,1),(.present 29,8),(.present 30,8),(.present 31,104),
  (.absent 32,88),(.upper 33,80),(.upper 34,88),(.upper 35,39),(.upper 36,42),
  (.upper 37,3),(.upper 38,48),(.present 39,8),(.upper 41,56),(.present 43,8),
  (.upper 44,33),(.present 45,8),(.present 47,104),(.present 49,77),(.present 51,8),
  (.present 53,8),(.present 55,104),(.present 57,8),(.present 59,104),(.present 61,104),
  (.present 63,232),(.absent 64,88),(.absent 65,88),(.present 95,232),(.present 111,232),
  (.present 119,232),(.present 123,232),(.present 125,232),(.present 126,232),(.present 127,392)
]
private theorem reg14C1K5IntL1Valid : checkReg14Valid 1 5 reg14C1K5IntL1Yes reg14C1K5IntL1No reg14C1K5IntL1Rows = true := by decide
private theorem reg14C1K5IntL1Off : reg14CertOffset reg14C1K5IntL1Rows<(8:ℤ) := by decide
private theorem reg14C1K5IntL1Coeff : checkReg14Coeff reg14C1K5IntL1Rows 8 reg14IntScore 128 = true := by decide
private def reg14C1K5IntL2Yes : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,63,95,111,119,123,125,126,127]
private def reg14C1K5IntL2No : List ℕ := [32,33,34,36,40,48,64,65,66,68,72,80]
private def reg14C1K5IntL2Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 42,1),(.join 1 120,6),(.join 2 53,2),(.join 2 77,1),(.join 2 105,1),
  (.join 2 108,1),(.join 2 113,3),(.join 2 116,3),(.join 3 44,7),(.join 3 52,5),
  (.join 3 56,5),(.join 3 76,5),(.join 3 84,4),(.join 3 100,7),(.join 3 104,3),
  (.join 4 58,1),(.join 4 75,1),(.join 4 89,2),(.join 4 90,1),(.join 5 74,3),
  (.join 5 104,1),(.join 5 112,1),(.join 6 41,1),(.join 6 81,7),(.join 8 101,1),
  (.join 8 114,2),(.join 9 50,6),(.join 9 82,7),(.join 9 98,7),(.join 10 112,6),
  (.join 12 35,4),(.join 12 49,1),(.join 12 50,1),(.join 12 67,1),(.join 12 97,7),
  (.join 14 96,5),(.join 18 76,2),(.join 19 96,4),(.join 20 35,3),(.join 20 41,6),
  (.join 20 42,6),(.join 20 73,6),(.join 20 104,3),(.join 22 96,2),(.join 24 37,3),
  (.join 24 38,2),(.join 24 67,3),(.join 24 69,1),(.join 24 70,7),(.join 37 67,3),
  (.join 37 85,1),(.join 38 74,4),(.join 38 84,1),(.join 49 69,6),(.join 49 73,1),
  (.join 51 83,1),(.join 52 88,2),(.join 54 84,2),(.join 56 88,2),(.join 57 88,1),
  (.join 60 88,1),(.join 60 92,1),(.xy45 6 0,1),(.xy45 5 2,1),(.xy45 6 3,1),
  (.xy45 5 4,2),(.xy45 6 4,1),(.upper 0,7),(.upper 1,4),(.present 3,25),
  (.upper 4,6),(.upper 5,6),(.upper 6,3),(.upper 7,7),(.upper 8,8),
  (.present 9,9),(.upper 10,5),(.upper 11,7),(.present 12,3),(.upper 13,7),
  (.upper 14,2),(.present 15,1),(.upper 16,11),(.upper 17,11),(.upper 18,9),
  (.upper 19,3),(.present 20,13),(.upper 21,7),(.upper 22,5),(.present 23,1),
  (.present 24,5),(.upper 25,7),(.upper 26,7),(.present 27,1),(.upper 28,7),
  (.present 29,1),(.present 30,1),(.present 31,13),(.absent 32,11),(.absent 33,11),
  (.absent 34,11),(.absent 36,11),(.absent 40,11),(.absent 48,11),(.lower 49,1),
  (.present 63,29),(.absent 64,11),(.absent 65,11),(.absent 66,11),(.absent 68,11),
  (.absent 72,11),(.absent 80,11),(.upper 88,1),(.lower 93,1),(.lower 94,1),
  (.present 95,29),(.lower 103,1),(.lower 109,1),(.lower 110,1),(.present 111,29),
  (.lower 115,1),(.lower 118,1),(.present 119,29),(.lower 120,1),(.lower 122,1),
  (.present 123,29),(.lower 124,1),(.present 125,29),(.present 126,29),(.present 127,49)
]
private theorem reg14C1K5IntL2Valid : checkReg14Valid 1 5 reg14C1K5IntL2Yes reg14C1K5IntL2No reg14C1K5IntL2Rows = true := by decide
private theorem reg14C1K5IntL2Off : reg14CertOffset reg14C1K5IntL2Rows<(1:ℤ) := by decide
private theorem reg14C1K5IntL2Coeff : checkReg14Coeff reg14C1K5IntL2Rows 1 reg14IntScore 128 = true := by decide
theorem reg14_c1_k5_int
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 1 5 S)
    (hYes0 : ∀ S, P S → reg14C1K5IntYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C1K5IntNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 5 ↔ i.val < 5) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14IntScore a) = ∑ a ∈ S, reg14IntScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14IntScore a := by
  have _ := hSym
  by_cases h_orb0 : ∃ x ∈ reg14C1K5IntOrb0, x ∈ S
  · obtain ⟨x, hxOrb, hxS⟩ := h_orb0
    have hxSpec := reg14C1K5IntOrb0_spec x hxOrb
    have hbSpec : 33 < 128 ∧ popIn 5 33 = 1 ∧ popOut 5 33 = 1 := by decide
    obtain ⟨p, hp, hpx⟩ := exists_block_perm 5 x 33 hxSpec.1 hbSpec.1 (hxSpec.2.1.trans hbSpec.2.1.symm) (hxSpec.2.2.trans hbSpec.2.2.symm)
    obtain ⟨hP_o0, hEqSum⟩ := hSym S p hp hP
    rw [← hEqSum]
    let S_o0 := S.image (maskPerm7 p)
    change 0 ≤ ∑ a ∈ S_o0, reg14IntScore a
    have h_33_in : 33 ∈ S_o0 := hpx ▸ mem_image_of_mem (maskPerm7 p) hxS
    have h_u_0_35 : 35 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 33 h_33_in
    have h_u_0_37 : 37 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 33 h_33_in
    have h_u_0_39 : 39 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 33 h_33_in
    have h_u_0_41 : 41 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 33 h_33_in
    have h_u_0_43 : 43 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 (hYes0 S_o0 hP_o0 (by decide)) 33 h_33_in
    have h_u_0_45 : 45 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 (hYes0 S_o0 hP_o0 (by decide)) 33 h_33_in
    have h_u_0_47 : 47 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 14 (hYes0 S_o0 hP_o0 (by decide)) 33 h_33_in
    have h_u_0_49 : 49 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 16 (hYes0 S_o0 hP_o0 (by decide)) 33 h_33_in
    have h_u_0_51 : 51 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 18 (hYes0 S_o0 hP_o0 (by decide)) 33 h_33_in
    have h_u_0_53 : 53 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 20 (hYes0 S_o0 hP_o0 (by decide)) 33 h_33_in
    have h_u_0_55 : 55 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 22 (hYes0 S_o0 hP_o0 (by decide)) 33 h_33_in
    have h_u_0_57 : 57 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 24 (hYes0 S_o0 hP_o0 (by decide)) 33 h_33_in
    have h_u_0_59 : 59 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 26 (hYes0 S_o0 hP_o0 (by decide)) 33 h_33_in
    have h_u_0_61 : 61 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 28 (hYes0 S_o0 hP_o0 (by decide)) 33 h_33_in
    by_cases h_S_o0_65 : 65 ∈ S_o0
    ·
      have h_S_o0_u_65_67 : 67 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_69 : 69 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_71 : 71 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_73 : 73 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_75 : 75 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_77 : 77 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_79 : 79 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 14 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_81 : 81 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 16 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_83 : 83 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 18 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_85 : 85 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 20 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_87 : 87 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 22 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_89 : 89 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 24 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_91 : 91 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 26 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_93 : 93 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 28 (hYes0 S_o0 hP_o0 (by decide)) 65 h_S_o0_65
      have h_S_o0_u_65_97 : 97 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 33 h_33_in 65 h_S_o0_65
      have h_S_o0_u_65_99 : 99 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 35 h_u_0_35 65 h_S_o0_65
      have h_S_o0_u_65_101 : 101 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 37 h_u_0_37 65 h_S_o0_65
      have h_S_o0_u_65_103 : 103 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 39 h_u_0_39 65 h_S_o0_65
      have h_S_o0_u_65_105 : 105 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 41 h_u_0_41 65 h_S_o0_65
      have h_S_o0_u_65_107 : 107 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 43 h_u_0_43 65 h_S_o0_65
      have h_S_o0_u_65_109 : 109 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 45 h_u_0_45 65 h_S_o0_65
      have h_S_o0_u_65_113 : 113 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 49 h_u_0_49 65 h_S_o0_65
      have h_S_o0_u_65_115 : 115 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 51 h_u_0_51 65 h_S_o0_65
      have h_S_o0_u_65_117 : 117 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 53 h_u_0_53 65 h_S_o0_65
      have h_S_o0_u_65_121 : 121 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 57 h_u_0_57 65 h_S_o0_65
      refine reg14_linear_certificate 1 5 S_o0 reg14C1K5IntL0Yes reg14C1K5IntL0No reg14IntScore reg14C1K5IntL0Rows 1
        (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K5IntL0Valid (by decide) reg14C1K5IntL0Off reg14C1K5IntL0Coeff
      · intro a ha
        by_cases hy0 : a ∈ reg14C1K5IntYes0
        · exact hYes0 S_o0 hP_o0 hy0
        · have hcov : ∀ x ∈ reg14C1K5IntL0Yes, x ∈ reg14C1K5IntYes0 ∨ x ∈ ([33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,65,67,69,71,73,75,77,79,81,83,85,87,89,91,93,97,99,101,103,105,107,109,113,115,117,121] : List ℕ) := by decide
          have hex : a ∈ ([33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,65,67,69,71,73,75,77,79,81,83,85,87,89,91,93,97,99,101,103,105,107,109,113,115,117,121] : List ℕ) := (hcov a ha).resolve_left hy0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
          rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact h_33_in
          · exact h_u_0_35
          · exact h_u_0_37
          · exact h_u_0_39
          · exact h_u_0_41
          · exact h_u_0_43
          · exact h_u_0_45
          · exact h_u_0_47
          · exact h_u_0_49
          · exact h_u_0_51
          · exact h_u_0_53
          · exact h_u_0_55
          · exact h_u_0_57
          · exact h_u_0_59
          · exact h_u_0_61
          · exact h_S_o0_65
          · exact h_S_o0_u_65_67
          · exact h_S_o0_u_65_69
          · exact h_S_o0_u_65_71
          · exact h_S_o0_u_65_73
          · exact h_S_o0_u_65_75
          · exact h_S_o0_u_65_77
          · exact h_S_o0_u_65_79
          · exact h_S_o0_u_65_81
          · exact h_S_o0_u_65_83
          · exact h_S_o0_u_65_85
          · exact h_S_o0_u_65_87
          · exact h_S_o0_u_65_89
          · exact h_S_o0_u_65_91
          · exact h_S_o0_u_65_93
          · exact h_S_o0_u_65_97
          · exact h_S_o0_u_65_99
          · exact h_S_o0_u_65_101
          · exact h_S_o0_u_65_103
          · exact h_S_o0_u_65_105
          · exact h_S_o0_u_65_107
          · exact h_S_o0_u_65_109
          · exact h_S_o0_u_65_113
          · exact h_S_o0_u_65_115
          · exact h_S_o0_u_65_117
          · exact h_S_o0_u_65_121
      · intro a ha aS
        have hsub : ∀ x ∈ reg14C1K5IntL0No, x ∈ reg14C1K5IntNo0 := by decide
        exact disjoint_left.mp (hNo0 S_o0 hP_o0) (hsub a ha) aS
    ·
      refine reg14_linear_certificate 1 5 S_o0 reg14C1K5IntL1Yes reg14C1K5IntL1No reg14IntScore reg14C1K5IntL1Rows 8
        (hHyp S_o0 hP_o0) ?_ ?_ reg14C1K5IntL1Valid (by decide) reg14C1K5IntL1Off reg14C1K5IntL1Coeff
      · intro a ha
        by_cases hy0 : a ∈ reg14C1K5IntYes0
        · exact hYes0 S_o0 hP_o0 hy0
        · have hcov : ∀ x ∈ reg14C1K5IntL1Yes, x ∈ reg14C1K5IntYes0 ∨ x ∈ ([33,35,37,39,41,43,45,47,49,51,53,55,57,59,61] : List ℕ) := by decide
          have hex : a ∈ ([33,35,37,39,41,43,45,47,49,51,53,55,57,59,61] : List ℕ) := (hcov a ha).resolve_left hy0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
          rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · exact h_33_in
          · exact h_u_0_35
          · exact h_u_0_37
          · exact h_u_0_39
          · exact h_u_0_41
          · exact h_u_0_43
          · exact h_u_0_45
          · exact h_u_0_47
          · exact h_u_0_49
          · exact h_u_0_51
          · exact h_u_0_53
          · exact h_u_0_55
          · exact h_u_0_57
          · exact h_u_0_59
          · exact h_u_0_61
      · intro a ha aS
        by_cases hn0 : a ∈ reg14C1K5IntNo0
        · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
        · have hcov : ∀ x ∈ reg14C1K5IntL1No, x ∈ reg14C1K5IntNo0 ∨ x ∈ ([65] : List ℕ) := by decide
          have hrem : a ∈ ([65] : List ℕ) := by have hm := hcov a ha; tauto
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
          subst a; exact h_S_o0_65 aS
  · have hDisjOrb0 : Disjoint reg14C1K5IntOrb0 S := by
      refine disjoint_left.mpr (fun x hx hS => h_orb0 ⟨x, hx, hS⟩)
    refine reg14_linear_certificate 1 5 S reg14C1K5IntL2Yes reg14C1K5IntL2No reg14IntScore reg14C1K5IntL2Rows 1
      (hHyp S hP) ?_ ?_ reg14C1K5IntL2Valid (by decide) reg14C1K5IntL2Off reg14C1K5IntL2Coeff
    · intro a ha
      have hsub : ∀ x ∈ reg14C1K5IntL2Yes, x ∈ reg14C1K5IntYes0 := by decide
      exact hYes0 S hP (hsub a ha)
    · intro a ha aS
      by_cases hn0 : a ∈ reg14C1K5IntNo0
      · exact disjoint_left.mp (hNo0 S hP) hn0 aS
      · by_cases horb0 : a ∈ reg14C1K5IntOrb0
        · exact disjoint_left.mp hDisjOrb0 horb0 aS
        · exfalso
          have hcov : ∀ x ∈ reg14C1K5IntL2No, x ∈ reg14C1K5IntNo0 ∨ x ∈ reg14C1K5IntOrb0 := by decide
          have hm := hcov a ha; tauto

#print axioms reg14_c1_k0_ord
#print axioms reg14_c1_k0_int
#print axioms reg14_c1_k1_ord
#print axioms reg14_c1_k1_int
#print axioms reg14_c1_k2_ord
#print axioms reg14_c1_k2_int
#print axioms reg14_c1_k3_ord
#print axioms reg14_c1_k3_int
#print axioms reg14_c1_k4_ord
#print axioms reg14_c1_k4_int
#print axioms reg14_c1_k5_ord
#print axioms reg14_c1_k5_int
end UnionClosedBoundary
