import CardinalityRegularFourteenSymmetry

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def reg14C0K0OrdYes0 : Finset ℕ := {63,95,111,119,123,125,126,127}
def reg14C0K0OrdNo0 : Finset ℕ := {0,1,2,4,8,16,32,64}
private def reg14C0K0OrdL0Yes : List ℕ := [63,95,111,119,123,125,126,127]
private def reg14C0K0OrdL0No : List ℕ := [0,1,2,4,8,16,32,64]
private def reg14C0K0OrdL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 3 100,2),(.join 3 112,3),(.join 5 26,2),(.join 5 56,3),(.join 6 49,1),
  (.join 6 97,1),(.join 6 104,1),(.join 7 40,2),(.join 7 48,1),(.join 9 50,3),
  (.join 9 70,1),(.join 10 69,2),(.join 10 84,3),(.join 11 44,1),(.join 11 68,2),
  (.join 12 19,3),(.join 12 35,1),(.join 12 49,1),(.join 13 80,3),(.join 14 48,2),
  (.join 17 38,1),(.join 17 74,2),(.join 18 44,1),(.join 18 69,1),(.join 18 76,2),
  (.join 20 98,3),(.join 20 104,2),(.join 21 66,2),(.join 21 72,1),(.join 22 33,1),
  (.join 22 65,2),(.join 24 38,2),(.join 24 67,2),(.join 24 97,1),(.join 25 35,1),
  (.join 25 36,1),(.join 25 68,1),(.join 26 96,1),(.join 28 96,3),(.join 33 82,2),
  (.join 33 88,2),(.join 34 73,3),(.join 34 76,1),(.join 36 67,1),(.join 36 74,1),
  (.join 36 81,3),(.join 37 72,3),(.join 40 70,2),(.join 40 82,1),(.join 41 66,1),
  (.join 41 68,1),(.join 42 80,2),(.join 49 72,1),(.join 52 65,2),(.join 52 66,1),
  (.join 88 97,1),(.dc245,1),(.absent 0,21),(.absent 1,15),(.absent 2,15),
  (.absent 4,15),(.upper 6,2),(.absent 8,15),(.upper 9,1),(.upper 14,1),
  (.absent 16,15),(.upper 17,2),(.upper 18,1),(.upper 31,1),(.absent 32,15),
  (.upper 34,1),(.upper 35,1),(.lower 36,1),(.upper 41,1),(.upper 42,1),
  (.upper 44,1),(.upper 48,2),(.upper 61,1),(.upper 62,1),(.present 63,15),
  (.absent 64,15),(.upper 65,1),(.upper 66,1),(.upper 68,1),(.upper 79,1),
  (.upper 87,1),(.upper 93,1),(.upper 94,1),(.present 95,15),(.upper 96,1),
  (.upper 100,1),(.upper 110,1),(.present 111,15),(.upper 115,1),(.upper 117,1),
  (.present 119,15),(.upper 121,1),(.present 123,15),(.upper 124,1),(.present 125,15),
  (.present 126,15),(.present 127,21)
]
private theorem reg14C0K0OrdL0Valid : checkReg14Valid 0 0 reg14C0K0OrdL0Yes reg14C0K0OrdL0No reg14C0K0OrdL0Rows = true := by decide
private theorem reg14C0K0OrdL0Off : reg14CertOffset reg14C0K0OrdL0Rows<(3:ℤ) := by decide
private theorem reg14C0K0OrdL0Coeff : checkReg14Coeff reg14C0K0OrdL0Rows 3 reg14OrdScore 128 = true := by decide
theorem reg14_c0_k0_ord
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 0 0 S)
    (hYes0 : ∀ S, P S → reg14C0K0OrdYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C0K0OrdNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 0 ↔ i.val < 0) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14OrdScore a) = ∑ a ∈ S, reg14OrdScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14OrdScore a := by
  have _ := hSym
  refine reg14_linear_certificate 0 0 S reg14C0K0OrdL0Yes reg14C0K0OrdL0No reg14OrdScore reg14C0K0OrdL0Rows 3
    (hHyp S hP) ?_ ?_ reg14C0K0OrdL0Valid (by decide) reg14C0K0OrdL0Off reg14C0K0OrdL0Coeff
  · intro a ha
    have hsub : ∀ x ∈ reg14C0K0OrdL0Yes, x ∈ reg14C0K0OrdYes0 := by decide
    exact hYes0 S hP (hsub a ha)
  · intro a ha aS
    have hsub : ∀ x ∈ reg14C0K0OrdL0No, x ∈ reg14C0K0OrdNo0 := by decide
    exact disjoint_left.mp (hNo0 S hP) (hsub a ha) aS

def reg14C0K0IntYes0 : Finset ℕ := {63,95,111,119,123,125,126,127}
def reg14C0K0IntNo0 : Finset ℕ := {0,1,2,4,8,16,32,64}
private def reg14C0K0IntL0Yes : List ℕ := [63,95,111,119,123,125,126,127]
private def reg14C0K0IntL0No : List ℕ := [0,1,2,4,8,16,32,64]
private def reg14C0K0IntL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 3 44,1),(.join 3 76,7),(.join 3 84,2),(.join 3 100,1),(.join 5 26,3),
  (.join 5 82,1),(.join 5 98,6),(.join 6 56,6),(.join 6 88,2),(.join 6 112,3),
  (.join 7 48,7),(.join 9 22,4),(.join 9 100,4),(.join 9 112,2),(.join 10 81,5),
  (.join 10 84,5),(.join 10 100,1),(.join 11 20,3),(.join 11 80,4),(.join 12 35,5),
  (.join 12 50,4),(.join 12 97,1),(.join 12 112,1),(.join 13 35,1),(.join 13 66,4),
  (.join 13 80,2),(.join 14 33,4),(.join 14 56,1),(.join 14 80,1),(.join 14 100,1),
  (.join 17 42,4),(.join 17 44,3),(.join 17 104,3),(.join 18 41,6),(.join 18 104,4),
  (.join 19 96,7),(.join 20 67,7),(.join 20 97,1),(.join 21 34,4),(.join 21 40,3),
  (.join 22 65,1),(.join 22 112,1),(.join 24 69,7),(.join 24 97,4),(.join 25 36,4),
  (.join 25 66,2),(.join 26 68,3),(.join 28 65,3),(.join 28 96,4),(.join 33 70,2),
  (.join 33 74,4),(.join 34 73,7),(.join 35 70,1),(.join 36 74,1),(.join 36 88,5),
  (.join 37 72,6),(.join 37 80,1),(.join 38 72,5),(.join 38 80,2),(.join 40 81,2),
  (.join 40 82,5),(.join 42 68,2),(.join 44 80,1),(.join 44 98,1),(.join 48 70,2),
  (.join 48 74,1),(.join 49 66,4),(.join 49 68,2),(.join 50 68,3),(.join 52 65,7),
  (.join 70 97,1),(.absent 0,7),(.absent 1,11),(.absent 2,11),(.absent 4,11),
  (.upper 5,1),(.absent 8,11),(.upper 9,1),(.lower 15,1),(.absent 16,11),
  (.upper 17,1),(.upper 18,1),(.upper 22,1),(.lower 23,1),(.upper 25,1),
  (.upper 26,1),(.lower 27,1),(.lower 29,1),(.lower 30,1),(.lower 31,3),
  (.absent 32,11),(.upper 33,1),(.upper 36,1),(.lower 39,1),(.upper 40,1),
  (.upper 41,1),(.upper 42,1),(.lower 43,1),(.upper 44,1),(.lower 45,1),
  (.lower 46,1),(.lower 47,2),(.upper 48,1),(.upper 49,1),(.lower 51,1),
  (.lower 53,1),(.lower 54,1),(.lower 55,2),(.lower 57,1),(.lower 58,1),
  (.lower 59,3),(.lower 60,1),(.lower 61,3),(.lower 62,2),(.present 63,29),
  (.absent 64,11),(.upper 66,1),(.upper 68,1),(.upper 70,1),(.lower 71,1),
  (.upper 74,1),(.lower 75,1),(.lower 77,1),(.lower 78,1),(.lower 79,2),
  (.upper 82,1),(.lower 83,1),(.lower 85,1),(.lower 86,1),(.lower 87,2),
  (.lower 89,1),(.lower 90,1),(.lower 91,2),(.lower 92,1),(.lower 93,1),
  (.lower 94,2),(.present 95,29),(.lower 99,1),(.lower 101,1),(.lower 102,1),
  (.lower 103,2),(.lower 105,1),(.lower 106,1),(.lower 107,2),(.lower 108,1),
  (.lower 109,2),(.lower 110,2),(.present 111,29),(.lower 113,1),(.lower 114,1),
  (.lower 115,2),(.lower 116,1),(.lower 117,2),(.lower 118,2),(.present 119,29),
  (.lower 120,1),(.lower 121,2),(.lower 122,3),(.present 123,29),(.lower 124,2),
  (.present 125,29),(.present 126,29),(.present 127,49)
]
private theorem reg14C0K0IntL0Valid : checkReg14Valid 0 0 reg14C0K0IntL0Yes reg14C0K0IntL0No reg14C0K0IntL0Rows = true := by decide
private theorem reg14C0K0IntL0Off : reg14CertOffset reg14C0K0IntL0Rows<(1:ℤ) := by decide
private theorem reg14C0K0IntL0Coeff : checkReg14Coeff reg14C0K0IntL0Rows 1 reg14IntScore 128 = true := by decide
theorem reg14_c0_k0_int
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 0 0 S)
    (hYes0 : ∀ S, P S → reg14C0K0IntYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C0K0IntNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 0 ↔ i.val < 0) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14IntScore a) = ∑ a ∈ S, reg14IntScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14IntScore a := by
  have _ := hSym
  refine reg14_linear_certificate 0 0 S reg14C0K0IntL0Yes reg14C0K0IntL0No reg14IntScore reg14C0K0IntL0Rows 1
    (hHyp S hP) ?_ ?_ reg14C0K0IntL0Valid (by decide) reg14C0K0IntL0Off reg14C0K0IntL0Coeff
  · intro a ha
    have hsub : ∀ x ∈ reg14C0K0IntL0Yes, x ∈ reg14C0K0IntYes0 := by decide
    exact hYes0 S hP (hsub a ha)
  · intro a ha aS
    have hsub : ∀ x ∈ reg14C0K0IntL0No, x ∈ reg14C0K0IntNo0 := by decide
    exact disjoint_left.mp (hNo0 S hP) (hsub a ha) aS

def reg14C0K1OrdYes0 : Finset ℕ := {1,63,95,111,119,123,125,126,127}
def reg14C0K1OrdNo0 : Finset ℕ := {0,2,4,8,16,32,64}
private def reg14C0K1OrdL0Yes : List ℕ := [1,63,95,111,119,123,125,126,127]
private def reg14C0K1OrdL0No : List ℕ := [0,2,4,8,16,32,64]
private def reg14C0K1OrdL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 22,1),(.join 1 44,1),(.join 1 82,1),(.join 1 104,1),(.join 3 13,1),
  (.join 3 41,1),(.join 3 49,1),(.join 5 67,1),(.join 5 73,1),(.join 5 97,1),
  (.join 6 24,1),(.join 6 48,1),(.join 6 72,1),(.join 7 33,1),(.join 9 19,1),
  (.join 9 21,1),(.join 9 81,1),(.join 10 36,1),(.join 10 52,1),(.join 10 112,1),
  (.join 11 65,1),(.join 12 50,1),(.join 12 80,1),(.join 12 96,1),(.join 14 80,1),
  (.join 17 37,1),(.join 17 69,1),(.join 17 97,1),(.join 18 40,1),(.join 18 72,1),
  (.join 18 76,1),(.join 20 40,1),(.join 20 66,1),(.join 20 74,1),(.join 24 98,1),
  (.join 24 100,1),(.join 25 33,1),(.join 26 96,1),(.join 28 96,1),(.join 33 65,1),
  (.join 34 68,1),(.join 34 80,1),(.join 34 84,1),(.join 35 65,1),(.join 36 88,1),
  (.join 38 72,1),(.join 40 66,1),(.join 42 68,1),(.join 48 68,1),(.join 48 70,1),
  (.join 48 72,1),(.join 56 66,1),(.c5Ge 0 6,3),(.absent 0,7),(.upper 1,1),
  (.absent 2,5),(.absent 4,5),(.absent 8,5),(.absent 16,5),(.absent 32,5),
  (.upper 36,1),(.lower 48,1),(.lower 62,1),(.present 63,5),(.absent 64,5),
  (.lower 72,1),(.present 95,5),(.lower 110,1),(.present 111,5),(.lower 118,1),
  (.present 119,5),(.upper 122,1),(.present 123,5),(.present 125,5),(.present 126,5),
  (.present 127,7)
]
private theorem reg14C0K1OrdL0Valid : checkReg14Valid 0 1 reg14C0K1OrdL0Yes reg14C0K1OrdL0No reg14C0K1OrdL0Rows = true := by decide
private theorem reg14C0K1OrdL0Off : reg14CertOffset reg14C0K1OrdL0Rows<(1:ℤ) := by decide
private theorem reg14C0K1OrdL0Coeff : checkReg14Coeff reg14C0K1OrdL0Rows 1 reg14OrdScore 128 = true := by decide
theorem reg14_c0_k1_ord
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 0 1 S)
    (hYes0 : ∀ S, P S → reg14C0K1OrdYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C0K1OrdNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 1 ↔ i.val < 1) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14OrdScore a) = ∑ a ∈ S, reg14OrdScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14OrdScore a := by
  have _ := hSym
  refine reg14_linear_certificate 0 1 S reg14C0K1OrdL0Yes reg14C0K1OrdL0No reg14OrdScore reg14C0K1OrdL0Rows 1
    (hHyp S hP) ?_ ?_ reg14C0K1OrdL0Valid (by decide) reg14C0K1OrdL0Off reg14C0K1OrdL0Coeff
  · intro a ha
    have hsub : ∀ x ∈ reg14C0K1OrdL0Yes, x ∈ reg14C0K1OrdYes0 := by decide
    exact hYes0 S hP (hsub a ha)
  · intro a ha aS
    have hsub : ∀ x ∈ reg14C0K1OrdL0No, x ∈ reg14C0K1OrdNo0 := by decide
    exact disjoint_left.mp (hNo0 S hP) (hsub a ha) aS

def reg14C0K1IntYes0 : Finset ℕ := {1,63,95,111,119,123,125,126,127}
def reg14C0K1IntNo0 : Finset ℕ := {0,2,4,8,16,32,64}
private def reg14C0K1IntL0Yes : List ℕ := [1,63,95,111,119,123,125,126,127]
private def reg14C0K1IntL0No : List ℕ := [0,2,4,8,16,32,64]
private def reg14C0K1IntL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 22,1),(.join 1 42,1),(.join 1 50,1),(.join 1 70,1),(.join 1 76,1),
  (.join 1 82,1),(.join 1 84,1),(.join 1 104,1),(.join 3 28,2),(.join 3 84,5),
  (.join 3 88,3),(.join 3 112,2),(.join 5 11,1),(.join 5 56,2),(.join 5 82,4),
  (.join 5 104,3),(.join 6 25,1),(.join 6 40,1),(.join 6 73,5),(.join 6 80,1),
  (.join 6 88,4),(.join 7 33,1),(.join 7 40,6),(.join 9 21,1),(.join 9 22,6),
  (.join 9 52,1),(.join 9 82,2),(.join 9 112,1),(.join 10 20,1),(.join 10 37,3),
  (.join 10 68,1),(.join 10 69,4),(.join 10 112,3),(.join 11 17,1),(.join 11 65,1),
  (.join 11 97,4),(.join 12 33,1),(.join 12 50,6),(.join 12 98,2),(.join 12 112,1),
  (.join 13 49,4),(.join 13 97,3),(.join 14 48,3),(.join 14 96,4),(.join 17 41,1),
  (.join 17 42,3),(.join 17 76,5),(.join 18 36,1),(.join 18 37,2),(.join 18 40,1),
  (.join 18 100,7),(.join 19 37,1),(.join 19 96,6),(.join 20 33,1),(.join 20 74,6),
  (.join 20 104,3),(.join 21 34,6),(.join 24 36,1),(.join 24 37,2),(.join 24 65,1),
  (.join 24 66,1),(.join 24 68,1),(.join 24 69,2),(.join 24 98,5),(.join 25 67,4),
  (.join 25 68,2),(.join 25 96,1),(.join 26 33,5),(.join 26 36,2),(.join 28 34,2),
  (.join 28 66,3),(.join 33 66,1),(.join 33 76,1),(.join 33 80,1),(.join 34 72,1),
  (.join 34 80,1),(.join 34 81,1),(.join 35 68,5),(.join 35 73,2),(.join 36 65,1),
  (.join 36 66,1),(.join 36 67,3),(.join 36 72,1),(.join 36 80,1),(.join 38 72,7),
  (.join 40 69,2),(.join 40 84,1),(.join 41 81,6),(.join 42 65,3),(.join 44 80,7),
  (.join 48 70,6),(.join 48 72,1),(.join 48 74,1),(.join 49 68,3),(.join 52 65,6),
  (.join 52 72,1),(.join 56 66,5),(.c5Ge 0 6,4),(.absent 0,7),(.upper 1,3),
  (.absent 2,11),(.lower 3,1),(.absent 4,11),(.upper 5,1),(.lower 6,1),
  (.absent 8,11),(.lower 10,1),(.upper 12,1),(.absent 16,11),(.upper 17,1),
  (.lower 24,2),(.lower 25,1),(.absent 32,11),(.lower 37,1),(.lower 52,1),
  (.lower 59,1),(.present 63,29),(.absent 64,11),(.lower 65,1),(.lower 68,1),
  (.lower 69,1),(.present 95,29),(.lower 103,1),(.present 111,29),(.present 119,29),
  (.lower 121,1),(.upper 122,1),(.present 123,29),(.present 125,29),(.present 126,29),
  (.present 127,49)
]
private theorem reg14C0K1IntL0Valid : checkReg14Valid 0 1 reg14C0K1IntL0Yes reg14C0K1IntL0No reg14C0K1IntL0Rows = true := by decide
private theorem reg14C0K1IntL0Off : reg14CertOffset reg14C0K1IntL0Rows<(1:ℤ) := by decide
private theorem reg14C0K1IntL0Coeff : checkReg14Coeff reg14C0K1IntL0Rows 1 reg14IntScore 128 = true := by decide
theorem reg14_c0_k1_int
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 0 1 S)
    (hYes0 : ∀ S, P S → reg14C0K1IntYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C0K1IntNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 1 ↔ i.val < 1) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14IntScore a) = ∑ a ∈ S, reg14IntScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14IntScore a := by
  have _ := hSym
  refine reg14_linear_certificate 0 1 S reg14C0K1IntL0Yes reg14C0K1IntL0No reg14IntScore reg14C0K1IntL0Rows 1
    (hHyp S hP) ?_ ?_ reg14C0K1IntL0Valid (by decide) reg14C0K1IntL0Off reg14C0K1IntL0Coeff
  · intro a ha
    have hsub : ∀ x ∈ reg14C0K1IntL0Yes, x ∈ reg14C0K1IntYes0 := by decide
    exact hYes0 S hP (hsub a ha)
  · intro a ha aS
    have hsub : ∀ x ∈ reg14C0K1IntL0No, x ∈ reg14C0K1IntNo0 := by decide
    exact disjoint_left.mp (hNo0 S hP) (hsub a ha) aS

def reg14C0K2OrdYes0 : Finset ℕ := {1,2,3,63,95,111,119,123,125,126,127}
def reg14C0K2OrdNo0 : Finset ℕ := {0,4,8,16,32,64}
private def reg14C0K2OrdL0Yes : List ℕ := [1,2,3,63,95,111,119,123,125,126,127]
private def reg14C0K2OrdL0No : List ℕ := [0,4,8,16,32,64]
private def reg14C0K2OrdL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 28,1),(.join 1 38,1),(.join 1 76,1),(.join 2 73,1),(.join 3 12,2),
  (.join 3 40,2),(.join 3 76,1),(.join 3 100,1),(.join 5 40,1),(.join 5 56,1),
  (.join 5 66,2),(.join 5 82,2),(.join 6 17,2),(.join 6 33,1),(.join 6 104,2),
  (.join 7 25,2),(.join 9 18,2),(.join 9 48,1),(.join 9 81,1),(.join 9 84,1),
  (.join 10 52,1),(.join 10 84,1),(.join 10 100,1),(.join 10 102,1),(.join 10 112,2),
  (.join 11 38,1),(.join 11 65,1),(.join 12 50,2),(.join 12 96,2),(.join 13 34,1),
  (.join 13 67,1),(.join 14 80,2),(.join 17 34,2),(.join 17 68,1),(.join 17 97,1),
  (.join 18 41,1),(.join 18 65,2),(.join 18 97,1),(.join 19 36,2),(.join 20 40,2),
  (.join 20 41,1),(.join 20 98,2),(.join 21 33,1),(.join 21 73,1),(.join 22 96,2),
  (.join 24 35,1),(.join 24 67,1),(.join 24 68,2),(.join 24 96,2),(.join 26 65,1),
  (.join 26 70,1),(.join 28 34,1),(.join 33 66,2),(.join 33 72,1),(.join 33 74,1),
  (.join 34 81,1),(.join 35 70,1),(.join 36 65,1),(.join 36 66,1),(.join 36 88,2),
  (.join 37 72,2),(.join 40 67,1),(.join 42 80,2),(.join 44 80,2),(.join 48 68,2),
  (.join 48 69,2),(.join 49 72,2),(.join 52 72,1),(.join 56 68,1),(.c5Ge 0 6,3),
  (.c5Ge 1 6,1),(.nxy45 1 0,1),(.nxy45 0 1,2),(.absent 0,14),(.upper 1,7),
  (.upper 2,9),(.absent 4,10),(.upper 6,1),(.absent 8,10),(.upper 9,1),
  (.absent 16,10),(.upper 20,1),(.absent 32,10),(.upper 34,1),(.upper 48,1),
  (.upper 62,1),(.present 63,10),(.absent 64,10),(.upper 65,1),(.upper 66,1),
  (.lower 67,1),(.upper 74,1),(.upper 94,1),(.present 95,10),(.upper 110,1),
  (.present 111,10),(.upper 118,1),(.present 119,10),(.upper 122,1),(.present 123,10),
  (.present 125,10),(.present 126,10),(.present 127,14)
]
private theorem reg14C0K2OrdL0Valid : checkReg14Valid 0 2 reg14C0K2OrdL0Yes reg14C0K2OrdL0No reg14C0K2OrdL0Rows = true := by decide
private theorem reg14C0K2OrdL0Off : reg14CertOffset reg14C0K2OrdL0Rows<(2:ℤ) := by decide
private theorem reg14C0K2OrdL0Coeff : checkReg14Coeff reg14C0K2OrdL0Rows 2 reg14OrdScore 128 = true := by decide
theorem reg14_c0_k2_ord
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 0 2 S)
    (hYes0 : ∀ S, P S → reg14C0K2OrdYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C0K2OrdNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 2 ↔ i.val < 2) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14OrdScore a) = ∑ a ∈ S, reg14OrdScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14OrdScore a := by
  have _ := hSym
  refine reg14_linear_certificate 0 2 S reg14C0K2OrdL0Yes reg14C0K2OrdL0No reg14OrdScore reg14C0K2OrdL0Rows 2
    (hHyp S hP) ?_ ?_ reg14C0K2OrdL0Valid (by decide) reg14C0K2OrdL0Off reg14C0K2OrdL0Coeff
  · intro a ha
    have hsub : ∀ x ∈ reg14C0K2OrdL0Yes, x ∈ reg14C0K2OrdYes0 := by decide
    exact hYes0 S hP (hsub a ha)
  · intro a ha aS
    have hsub : ∀ x ∈ reg14C0K2OrdL0No, x ∈ reg14C0K2OrdNo0 := by decide
    exact disjoint_left.mp (hNo0 S hP) (hsub a ha) aS

def reg14C0K2IntYes0 : Finset ℕ := {1,2,3,63,95,111,119,123,125,126,127}
def reg14C0K2IntNo0 : Finset ℕ := {0,4,8,16,32,64}
private def reg14C0K2IntL0Yes : List ℕ := [1,2,3,63,95,111,119,123,125,126,127]
private def reg14C0K2IntL0No : List ℕ := [0,4,8,16,32,64]
private def reg14C0K2IntL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 84,1),(.join 2 25,1),(.join 3 12,1),(.join 3 28,7),(.join 3 48,1),
  (.join 3 72,1),(.join 3 100,4),(.join 3 104,3),(.join 3 112,1),(.join 5 18,1),
  (.join 5 42,7),(.join 5 56,1),(.join 5 65,1),(.join 5 72,1),(.join 6 56,1),
  (.join 6 65,1),(.join 6 81,2),(.join 6 88,7),(.join 7 24,2),(.join 7 35,1),
  (.join 7 41,1),(.join 7 82,3),(.join 9 20,1),(.join 9 36,1),(.join 9 38,1),
  (.join 9 50,5),(.join 9 98,3),(.join 10 52,3),(.join 10 69,7),(.join 10 84,1),
  (.join 11 33,1),(.join 11 48,2),(.join 11 80,4),(.join 12 48,1),(.join 12 67,2),
  (.join 12 112,6),(.join 13 19,1),(.join 13 80,6),(.join 14 50,1),(.join 14 96,6),
  (.join 17 41,1),(.join 17 44,7),(.join 17 72,1),(.join 17 98,2),(.join 18 37,4),
  (.join 18 100,2),(.join 18 104,4),(.join 19 37,1),(.join 19 65,1),(.join 19 72,4),
  (.join 20 35,5),(.join 20 72,1),(.join 20 74,1),(.join 20 96,1),(.join 20 98,2),
  (.join 21 33,1),(.join 21 41,2),(.join 21 66,4),(.join 22 40,7),(.join 24 96,1),
  (.join 24 97,7),(.join 24 100,1),(.join 25 34,3),(.join 25 68,3),(.join 26 65,2),
  (.join 26 70,3),(.join 26 96,3),(.join 33 73,1),(.join 33 76,7),(.join 33 80,1),
  (.join 34 65,1),(.join 34 73,3),(.join 34 84,4),(.join 35 69,1),(.join 36 72,1),
  (.join 36 74,4),(.join 36 81,5),(.join 37 65,1),(.join 37 73,1),(.join 37 80,1),
  (.join 38 67,4),(.join 38 74,2),(.join 40 82,4),(.join 41 68,3),(.join 48 70,4),
  (.join 48 73,3),(.join 49 66,7),(.join 50 72,2),(.join 52 65,4),(.join 56 68,5),
  (.c5Ge 0 6,3),(.nxy45 0 1,1),(.absent 0,7),(.upper 1,10),(.upper 2,10),
  (.present 3,7),(.absent 4,11),(.absent 8,11),(.upper 12,1),(.absent 16,11),
  (.lower 26,1),(.absent 32,11),(.lower 37,1),(.lower 47,1),(.lower 50,1),
  (.present 63,29),(.absent 64,11),(.upper 67,1),(.lower 73,1),(.lower 79,1),
  (.lower 80,1),(.upper 84,1),(.lower 87,1),(.lower 93,1),(.present 95,29),
  (.lower 103,1),(.lower 107,1),(.upper 109,1),(.present 111,29),(.present 119,29),
  (.upper 122,1),(.present 123,29),(.lower 124,1),(.present 125,29),(.present 126,29),
  (.present 127,49)
]
private theorem reg14C0K2IntL0Valid : checkReg14Valid 0 2 reg14C0K2IntL0Yes reg14C0K2IntL0No reg14C0K2IntL0Rows = true := by decide
private theorem reg14C0K2IntL0Off : reg14CertOffset reg14C0K2IntL0Rows<(1:ℤ) := by decide
private theorem reg14C0K2IntL0Coeff : checkReg14Coeff reg14C0K2IntL0Rows 1 reg14IntScore 128 = true := by decide
theorem reg14_c0_k2_int
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 0 2 S)
    (hYes0 : ∀ S, P S → reg14C0K2IntYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C0K2IntNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 2 ↔ i.val < 2) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14IntScore a) = ∑ a ∈ S, reg14IntScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14IntScore a := by
  have _ := hSym
  refine reg14_linear_certificate 0 2 S reg14C0K2IntL0Yes reg14C0K2IntL0No reg14IntScore reg14C0K2IntL0Rows 1
    (hHyp S hP) ?_ ?_ reg14C0K2IntL0Valid (by decide) reg14C0K2IntL0Off reg14C0K2IntL0Coeff
  · intro a ha
    have hsub : ∀ x ∈ reg14C0K2IntL0Yes, x ∈ reg14C0K2IntYes0 := by decide
    exact hYes0 S hP (hsub a ha)
  · intro a ha aS
    have hsub : ∀ x ∈ reg14C0K2IntL0No, x ∈ reg14C0K2IntNo0 := by decide
    exact disjoint_left.mp (hNo0 S hP) (hsub a ha) aS

def reg14C0K3OrdYes0 : Finset ℕ := {1,2,3,4,5,6,7,63,95,111,119,123,125,126,127}
def reg14C0K3OrdNo0 : Finset ℕ := {0,8,16,32,64}
private def reg14C0K3OrdOrb0 : Finset ℕ := {24,40,48,72,80,96}
private theorem reg14C0K3OrdOrb0_spec :
    ∀ x ∈ reg14C0K3OrdOrb0, x < 128 ∧ popIn 3 x = 0 ∧ popOut 3 x = 2 := by decide
private def reg14C0K3OrdL0Yes : List ℕ := [1,2,3,4,5,6,7,40,41,42,43,44,45,46,47,63,95,111,119,123,125,126,127]
private def reg14C0K3OrdL0No : List ℕ := [0,8,16,32,64]
private def reg14C0K3OrdL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 48,1),(.join 1 52,3),(.join 1 112,1),(.join 3 28,3),(.join 4 35,3),
  (.join 4 104,1),(.join 5 10,3),(.join 5 88,3),(.join 6 56,1),(.join 6 81,3),
  (.join 7 24,3),(.join 7 72,3),(.join 9 50,6),(.join 9 100,3),(.join 10 65,2),
  (.join 10 83,1),(.join 10 98,2),(.join 10 114,1),(.join 11 90,1),(.join 11 96,2),
  (.join 12 17,3),(.join 12 65,1),(.join 13 66,3),(.join 14 86,3),(.join 17 44,3),
  (.join 17 72,2),(.join 17 98,1),(.join 18 34,3),(.join 18 37,2),(.join 18 40,1),
  (.join 18 97,3),(.join 19 36,2),(.join 19 96,1),(.join 20 41,4),(.join 20 72,1),
  (.join 20 73,3),(.join 20 104,1),(.join 21 34,2),(.join 21 96,1),(.join 22 40,3),
  (.join 24 33,3),(.join 24 36,3),(.join 24 38,1),(.join 25 66,3),(.join 26 36,1),
  (.join 26 104,2),(.join 33 66,2),(.join 33 70,3),(.join 33 74,1),(.join 36 82,3),
  (.join 37 68,1),(.join 38 65,2),(.join 40 65,3),(.join 40 67,3),(.join 40 84,3),
  (.join 41 74,2),(.join 41 80,7),(.join 41 112,2),(.join 42 68,6),(.join 42 80,2),
  (.join 45 48,1),(.join 45 96,4),(.join 48 69,3),(.join 48 72,1),(.join 48 76,3),
  (.join 49 65,1),(.join 49 68,2),(.join 56 72,2),(.join 58 66,1),(.xy45 4 1,3),
  (.xy45 6 1,1),(.xy45 6 2,2),(.absent 0,21),(.upper 1,10),(.upper 2,15),
  (.upper 3,6),(.upper 4,11),(.upper 5,3),(.upper 6,5),(.present 7,3),
  (.absent 8,15),(.upper 12,5),(.absent 16,15),(.lower 24,1),(.absent 32,15),
  (.upper 34,4),(.present 40,4),(.present 41,12),(.present 42,5),(.present 43,3),
  (.present 45,8),(.present 46,3),(.present 47,9),(.upper 49,1),(.lower 61,1),
  (.present 63,15),(.absent 64,15),(.lower 85,1),(.lower 89,1),(.lower 93,1),
  (.present 95,15),(.upper 96,1),(.lower 103,1),(.lower 104,1),(.present 111,15),
  (.lower 113,1),(.lower 116,1),(.lower 117,1),(.present 119,15),(.upper 122,1),
  (.present 123,15),(.present 125,15),(.present 126,15),(.present 127,21)
]
private theorem reg14C0K3OrdL0Valid : checkReg14Valid 0 3 reg14C0K3OrdL0Yes reg14C0K3OrdL0No reg14C0K3OrdL0Rows = true := by decide
private theorem reg14C0K3OrdL0Off : reg14CertOffset reg14C0K3OrdL0Rows<(3:ℤ) := by decide
private theorem reg14C0K3OrdL0Coeff : checkReg14Coeff reg14C0K3OrdL0Rows 3 reg14OrdScore 128 = true := by decide
private def reg14C0K3OrdL1Yes : List ℕ := [1,2,3,4,5,6,7,63,95,111,119,123,125,126,127]
private def reg14C0K3OrdL1No : List ℕ := [0,8,16,24,32,40,48,64,72,80,96]
private def reg14C0K3OrdL1Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 10,1),(.join 1 22,1),(.join 1 112,1),(.join 2 69,1),(.join 2 84,1),
  (.join 3 28,1),(.join 3 44,1),(.join 4 26,1),(.join 5 34,1),(.join 6 9,1),
  (.join 9 50,1),(.join 9 81,1),(.join 9 97,1),(.join 10 36,1),(.join 10 97,1),
  (.join 11 82,2),(.join 12 68,1),(.join 13 66,1),(.join 14 68,1),(.join 17 41,1),
  (.join 17 98,1),(.join 17 104,1),(.join 18 36,1),(.join 18 66,1),(.join 19 98,1),
  (.join 20 35,1),(.join 20 67,1),(.join 25 34,1),(.join 33 74,1),(.join 33 88,1),
  (.join 36 70,1),(.join 38 65,1),(.join 42 82,1),(.join 49 73,1),(.join 56 66,1),
  (.c5Ge 2 6,2),(.nxy45 2 1,1),(.nxy45 1 2,1),(.absent 0,7),(.upper 1,2),
  (.upper 2,3),(.upper 3,1),(.upper 4,4),(.upper 5,2),(.upper 6,2),
  (.upper 7,1),(.absent 8,5),(.lower 9,1),(.upper 12,2),(.absent 16,5),
  (.upper 18,1),(.upper 20,1),(.upper 21,1),(.absent 24,3),(.absent 32,5),
  (.upper 33,1),(.upper 34,1),(.upper 37,1),(.absent 40,3),(.absent 48,3),
  (.upper 52,1),(.lower 62,1),(.present 63,5),(.absent 64,5),(.upper 65,2),
  (.upper 68,1),(.absent 72,3),(.upper 76,2),(.absent 80,3),(.lower 82,1),
  (.lower 94,1),(.present 95,5),(.absent 96,3),(.lower 97,1),(.lower 98,1),
  (.upper 100,1),(.lower 110,1),(.present 111,5),(.lower 118,1),(.present 119,5),
  (.lower 120,1),(.present 123,5),(.present 125,5),(.present 126,5),(.present 127,7)
]
private theorem reg14C0K3OrdL1Valid : checkReg14Valid 0 3 reg14C0K3OrdL1Yes reg14C0K3OrdL1No reg14C0K3OrdL1Rows = true := by decide
private theorem reg14C0K3OrdL1Off : reg14CertOffset reg14C0K3OrdL1Rows<(1:ℤ) := by decide
private theorem reg14C0K3OrdL1Coeff : checkReg14Coeff reg14C0K3OrdL1Rows 1 reg14OrdScore 128 = true := by decide
theorem reg14_c0_k3_ord
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 0 3 S)
    (hYes0 : ∀ S, P S → reg14C0K3OrdYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C0K3OrdNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 3 ↔ i.val < 3) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14OrdScore a) = ∑ a ∈ S, reg14OrdScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14OrdScore a := by
  have _ := hSym
  by_cases h_orb0 : ∃ x ∈ reg14C0K3OrdOrb0, x ∈ S
  · obtain ⟨x, hxOrb, hxS⟩ := h_orb0
    have hxSpec := reg14C0K3OrdOrb0_spec x hxOrb
    have hbSpec : 40 < 128 ∧ popIn 3 40 = 0 ∧ popOut 3 40 = 2 := by decide
    obtain ⟨p, hp, hpx⟩ := exists_block_perm 3 x 40 hxSpec.1 hbSpec.1 (hxSpec.2.1.trans hbSpec.2.1.symm) (hxSpec.2.2.trans hbSpec.2.2.symm)
    obtain ⟨hP_o0, hEqSum⟩ := hSym S p hp hP
    rw [← hEqSum]
    let S_o0 := S.image (maskPerm7 p)
    change 0 ≤ ∑ a ∈ S_o0, reg14OrdScore a
    have h_40_in : 40 ∈ S_o0 := hpx ▸ mem_image_of_mem (maskPerm7 p) hxS
    have h_u_0_41 : 41 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 1 (hYes0 S_o0 hP_o0 (by decide)) 40 h_40_in
    have h_u_0_42 : 42 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 40 h_40_in
    have h_u_0_43 : 43 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 3 (hYes0 S_o0 hP_o0 (by decide)) 40 h_40_in
    have h_u_0_44 : 44 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 40 h_40_in
    have h_u_0_45 : 45 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 5 (hYes0 S_o0 hP_o0 (by decide)) 40 h_40_in
    have h_u_0_46 : 46 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 40 h_40_in
    have h_u_0_47 : 47 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 7 (hYes0 S_o0 hP_o0 (by decide)) 40 h_40_in
    refine reg14_linear_certificate 0 3 S_o0 reg14C0K3OrdL0Yes reg14C0K3OrdL0No reg14OrdScore reg14C0K3OrdL0Rows 3
      (hHyp S_o0 hP_o0) ?_ ?_ reg14C0K3OrdL0Valid (by decide) reg14C0K3OrdL0Off reg14C0K3OrdL0Coeff
    · intro a ha
      by_cases hy0 : a ∈ reg14C0K3OrdYes0
      · exact hYes0 S_o0 hP_o0 hy0
      · have hcov : ∀ x ∈ reg14C0K3OrdL0Yes, x ∈ reg14C0K3OrdYes0 ∨ x ∈ ([40,41,42,43,44,45,46,47] : List ℕ) := by decide
        have hex : a ∈ ([40,41,42,43,44,45,46,47] : List ℕ) := (hcov a ha).resolve_left hy0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
        rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact h_40_in
        · exact h_u_0_41
        · exact h_u_0_42
        · exact h_u_0_43
        · exact h_u_0_44
        · exact h_u_0_45
        · exact h_u_0_46
        · exact h_u_0_47
    · intro a ha aS
      have hsub : ∀ x ∈ reg14C0K3OrdL0No, x ∈ reg14C0K3OrdNo0 := by decide
      exact disjoint_left.mp (hNo0 S_o0 hP_o0) (hsub a ha) aS
  · have hDisjOrb0 : Disjoint reg14C0K3OrdOrb0 S := by
      refine disjoint_left.mpr (fun x hx hS => h_orb0 ⟨x, hx, hS⟩)
    refine reg14_linear_certificate 0 3 S reg14C0K3OrdL1Yes reg14C0K3OrdL1No reg14OrdScore reg14C0K3OrdL1Rows 1
      (hHyp S hP) ?_ ?_ reg14C0K3OrdL1Valid (by decide) reg14C0K3OrdL1Off reg14C0K3OrdL1Coeff
    · intro a ha
      have hsub : ∀ x ∈ reg14C0K3OrdL1Yes, x ∈ reg14C0K3OrdYes0 := by decide
      exact hYes0 S hP (hsub a ha)
    · intro a ha aS
      by_cases hn0 : a ∈ reg14C0K3OrdNo0
      · exact disjoint_left.mp (hNo0 S hP) hn0 aS
      · by_cases horb0 : a ∈ reg14C0K3OrdOrb0
        · exact disjoint_left.mp hDisjOrb0 horb0 aS
        · exfalso
          have hcov : ∀ x ∈ reg14C0K3OrdL1No, x ∈ reg14C0K3OrdNo0 ∨ x ∈ reg14C0K3OrdOrb0 := by decide
          have hm := hcov a ha; tauto

def reg14C0K3IntYes0 : Finset ℕ := {1,2,3,4,5,6,7,63,95,111,119,123,125,126,127}
def reg14C0K3IntNo0 : Finset ℕ := {0,8,16,32,64}
private def reg14C0K3IntL0Yes : List ℕ := [1,2,3,4,5,6,7,63,95,111,119,123,125,126,127]
private def reg14C0K3IntL0No : List ℕ := [0,8,16,32,64]
private def reg14C0K3IntL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 2 28,1),(.join 2 84,1),(.join 3 20,1),(.join 3 44,7),(.join 3 52,2),
  (.join 3 68,1),(.join 3 76,7),(.join 4 11,1),(.join 5 26,2),(.join 5 34,1),
  (.join 5 50,4),(.join 5 98,1),(.join 6 56,5),(.join 6 88,5),(.join 6 104,5),
  (.join 7 80,5),(.join 9 82,4),(.join 9 112,7),(.join 10 68,1),(.join 10 81,3),
  (.join 10 97,5),(.join 10 114,2),(.join 11 20,6),(.join 12 48,1),(.join 12 49,7),
  (.join 12 98,2),(.join 12 100,1),(.join 13 34,4),(.join 13 66,3),(.join 14 17,2),
  (.join 14 34,1),(.join 14 98,4),(.join 17 70,1),(.join 17 74,5),(.join 17 104,2),
  (.join 18 36,1),(.join 18 37,1),(.join 18 96,2),(.join 18 97,2),(.join 18 100,5),
  (.join 19 40,7),(.join 20 35,2),(.join 20 74,2),(.join 21 72,7),(.join 22 65,4),
  (.join 22 96,3),(.join 24 38,5),(.join 24 68,1),(.join 24 70,3),(.join 24 100,1),
  (.join 25 36,3),(.join 25 69,4),(.join 26 33,5),(.join 28 96,6),(.join 33 84,6),
  (.join 34 68,1),(.join 34 69,2),(.join 34 88,2),(.join 35 73,2),(.join 35 80,2),
  (.join 36 73,3),(.join 36 81,4),(.join 37 66,6),(.join 38 65,2),(.join 40 80,1),
  (.join 40 82,3),(.join 41 68,5),(.join 41 69,2),(.join 42 65,4),(.join 42 80,3),
  (.join 48 67,7),(.join 48 73,3),(.join 50 68,1),(.join 50 70,2),(.join 52 68,1),
  (.join 52 72,4),(.join 56 66,2),(.c5Ge 1 6,1),(.c5Ge 2 6,2),(.nxy45 1 0,1),
  (.nxy45 2 1,1),(.absent 0,7),(.upper 1,11),(.upper 2,9),(.present 3,7),
  (.upper 4,10),(.upper 5,3),(.present 6,4),(.upper 7,2),(.absent 8,11),
  (.absent 16,11),(.upper 17,1),(.upper 24,1),(.absent 32,11),(.upper 35,1),
  (.upper 47,1),(.lower 55,1),(.upper 59,1),(.present 63,29),(.absent 64,11),
  (.upper 65,1),(.lower 69,1),(.upper 70,1),(.lower 73,1),(.upper 91,1),
  (.upper 93,1),(.present 95,29),(.upper 103,1),(.upper 110,1),(.present 111,29),
  (.upper 118,1),(.present 119,29),(.upper 122,1),(.present 123,29),(.present 125,29),
  (.present 126,29),(.present 127,49)
]
private theorem reg14C0K3IntL0Valid : checkReg14Valid 0 3 reg14C0K3IntL0Yes reg14C0K3IntL0No reg14C0K3IntL0Rows = true := by decide
private theorem reg14C0K3IntL0Off : reg14CertOffset reg14C0K3IntL0Rows<(1:ℤ) := by decide
private theorem reg14C0K3IntL0Coeff : checkReg14Coeff reg14C0K3IntL0Rows 1 reg14IntScore 128 = true := by decide
theorem reg14_c0_k3_int
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 0 3 S)
    (hYes0 : ∀ S, P S → reg14C0K3IntYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C0K3IntNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 3 ↔ i.val < 3) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14IntScore a) = ∑ a ∈ S, reg14IntScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14IntScore a := by
  have _ := hSym
  refine reg14_linear_certificate 0 3 S reg14C0K3IntL0Yes reg14C0K3IntL0No reg14IntScore reg14C0K3IntL0Rows 1
    (hHyp S hP) ?_ ?_ reg14C0K3IntL0Valid (by decide) reg14C0K3IntL0Off reg14C0K3IntL0Coeff
  · intro a ha
    have hsub : ∀ x ∈ reg14C0K3IntL0Yes, x ∈ reg14C0K3IntYes0 := by decide
    exact hYes0 S hP (hsub a ha)
  · intro a ha aS
    have hsub : ∀ x ∈ reg14C0K3IntL0No, x ∈ reg14C0K3IntNo0 := by decide
    exact disjoint_left.mp (hNo0 S hP) (hsub a ha) aS

def reg14C0K4OrdYes0 : Finset ℕ := {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,63,95,111,119,123,125,126,127}
def reg14C0K4OrdNo0 : Finset ℕ := {0,16,32,64}
private def reg14C0K4OrdOrb0 : Finset ℕ := {48,80,96}
private theorem reg14C0K4OrdOrb0_spec :
    ∀ x ∈ reg14C0K4OrdOrb0, x < 128 ∧ popIn 4 x = 0 ∧ popOut 4 x = 2 := by decide
private def reg14C0K4OrdL0Yes : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,95,111,119,123,125,126,127]
private def reg14C0K4OrdL0No : List ℕ := [0,16,32,64]
private def reg14C0K4OrdL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 22,2),(.join 1 44,1),(.join 2 88,1),(.join 3 24,2),(.join 3 28,2),
  (.join 3 36,2),(.join 3 40,2),(.join 3 88,1),(.join 3 112,2),(.join 5 24,2),
  (.join 5 26,2),(.join 5 40,1),(.join 5 42,2),(.join 5 82,2),(.join 6 24,2),
  (.join 7 72,3),(.join 7 80,1),(.join 9 38,2),(.join 10 21,2),(.join 10 81,2),
  (.join 11 36,2),(.join 12 34,2),(.join 14 80,4),(.join 14 96,3),(.join 17 66,1),
  (.join 17 77,1),(.join 17 96,1),(.join 18 73,1),(.join 18 96,2),(.join 18 97,2),
  (.join 18 104,2),(.join 19 73,1),(.join 20 98,2),(.join 25 68,2),(.join 33 70,2),
  (.join 33 84,2),(.join 34 65,1),(.join 34 69,2),(.join 36 80,1),(.join 36 88,1),
  (.join 37 72,2),(.join 40 66,1),(.join 40 67,2),(.join 41 66,2),(.join 44 65,1),
  (.join 48 72,1),(.join 48 74,2),(.join 48 76,2),(.join 49 66,1),(.join 49 100,2),
  (.join 50 68,3),(.join 56 65,4),(.join 56 66,1),(.join 56 68,1),(.xy45 6 0,1),
  (.xy45 6 2,1),(.xy45 6 3,1),(.absent 0,14),(.upper 1,7),(.upper 2,9),
  (.present 3,5),(.upper 4,10),(.present 5,3),(.upper 6,4),(.present 7,2),
  (.upper 8,10),(.upper 9,4),(.upper 10,2),(.upper 12,4),(.upper 13,2),
  (.present 14,5),(.present 15,2),(.absent 16,10),(.upper 17,3),(.lower 18,1),
  (.upper 19,1),(.upper 20,4),(.absent 32,10),(.upper 33,2),(.upper 34,1),
  (.upper 35,2),(.upper 48,1),(.present 49,1),(.present 50,1),(.present 51,2),
  (.upper 52,2),(.present 53,2),(.present 54,2),(.present 55,6),(.present 56,4),
  (.present 57,2),(.present 58,2),(.present 59,6),(.present 60,2),(.present 61,6),
  (.present 62,6),(.present 63,10),(.absent 64,10),(.lower 86,1),(.lower 87,1),
  (.lower 88,1),(.upper 91,1),(.present 95,10),(.lower 102,1),(.lower 110,1),
  (.present 111,10),(.present 119,10),(.present 123,10),(.present 125,10),(.present 126,10),
  (.present 127,14)
]
private theorem reg14C0K4OrdL0Valid : checkReg14Valid 0 4 reg14C0K4OrdL0Yes reg14C0K4OrdL0No reg14C0K4OrdL0Rows = true := by decide
private theorem reg14C0K4OrdL0Off : reg14CertOffset reg14C0K4OrdL0Rows<(2:ℤ) := by decide
private theorem reg14C0K4OrdL0Coeff : checkReg14Coeff reg14C0K4OrdL0Rows 2 reg14OrdScore 128 = true := by decide
private def reg14C0K4OrdOrb1 : Finset ℕ := {17,18,20,24,33,34,36,40,65,66,68,72}
private theorem reg14C0K4OrdOrb1_spec :
    ∀ x ∈ reg14C0K4OrdOrb1, x < 128 ∧ popIn 4 x = 1 ∧ popOut 4 x = 1 := by decide
private def reg14C0K4OrdL1Yes : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,21,23,25,27,29,31,63,95,111,119,123,125,126,127]
private def reg14C0K4OrdL1No : List ℕ := [0,16,32,48,64,80,96]
private def reg14C0K4OrdL1Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 50,4),(.join 1 112,2),(.join 2 101,2),(.join 2 112,1),(.join 3 36,2),
  (.join 3 76,8),(.join 4 26,8),(.join 4 99,3),(.join 4 105,3),(.join 4 106,1),
  (.join 5 72,2),(.join 5 112,2),(.join 6 41,8),(.join 6 112,1),(.join 8 67,1),
  (.join 8 70,3),(.join 8 102,5),(.join 8 112,2),(.join 9 84,5),(.join 10 37,5),
  (.join 10 52,6),(.join 10 97,1),(.join 12 35,2),(.join 12 98,1),(.join 14 65,6),
  (.join 17 36,5),(.join 17 69,1),(.join 17 71,2),(.join 17 72,3),(.join 17 74,8),
  (.join 17 100,3),(.join 17 104,8),(.join 18 20,3),(.join 18 38,6),(.join 18 44,2),
  (.join 18 73,8),(.join 18 106,2),(.join 19 36,15),(.join 19 69,7),(.join 20 35,1),
  (.join 20 42,8),(.join 20 66,3),(.join 20 98,7),(.join 20 108,2),(.join 21 35,4),
  (.join 21 40,17),(.join 21 66,5),(.join 22 72,11),(.join 24 33,2),(.join 24 66,5),
  (.join 24 68,6),(.join 24 97,6),(.join 24 100,5),(.join 25 34,6),(.join 25 97,1),
  (.join 27 33,11),(.join 28 66,8),(.join 29 65,12),(.join 33 70,4),(.join 33 77,1),
  (.join 33 82,6),(.join 34 70,2),(.join 34 81,8),(.join 34 88,8),(.join 35 75,1),
  (.join 36 82,2),(.join 37 84,3),(.join 38 72,2),(.join 40 67,7),(.join 44 65,6),
  (.join 46 72,2),(.join 49 68,8),(.join 50 72,4),(.join 52 68,2),(.join 54 66,4),
  (.join 56 68,8),(.c4Ge 5 8,1),(.xy45 6 0,5),(.xy45 5 1,2),(.xy45 6 1,3),
  (.xy45 5 2,2),(.xy45 6 2,2),(.xy45 5 3,5),(.absent 0,56),(.upper 1,34),
  (.upper 2,37),(.upper 3,14),(.upper 4,25),(.upper 5,20),(.upper 6,15),
  (.upper 7,8),(.upper 8,29),(.upper 9,19),(.upper 10,12),(.upper 11,8),
  (.upper 12,21),(.upper 13,8),(.upper 14,2),(.present 15,8),(.absent 16,40),
  (.present 17,6),(.upper 18,3),(.present 19,14),(.present 21,18),(.present 23,8),
  (.upper 25,1),(.present 27,19),(.present 29,20),(.present 31,24),(.absent 32,40),
  (.lower 39,1),(.absent 48,24),(.lower 51,1),(.lower 54,1),(.upper 62,1),
  (.present 63,40),(.absent 64,40),(.lower 66,1),(.lower 70,1),(.absent 80,24),
  (.present 95,40),(.absent 96,24),(.lower 102,1),(.lower 103,1),(.upper 110,1),
  (.present 111,40),(.lower 114,1),(.lower 116,1),(.upper 117,1),(.lower 118,1),
  (.present 119,40),(.upper 121,1),(.present 123,40),(.present 125,40),(.present 126,40),
  (.present 127,56)
]
private theorem reg14C0K4OrdL1Valid : checkReg14Valid 0 4 reg14C0K4OrdL1Yes reg14C0K4OrdL1No reg14C0K4OrdL1Rows = true := by decide
private theorem reg14C0K4OrdL1Off : reg14CertOffset reg14C0K4OrdL1Rows<(8:ℤ) := by decide
private theorem reg14C0K4OrdL1Coeff : checkReg14Coeff reg14C0K4OrdL1Rows 8 reg14OrdScore 128 = true := by decide
private def reg14C0K4OrdL2Yes : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,63,95,111,119,123,125,126,127]
private def reg14C0K4OrdL2No : List ℕ := [0,16,17,18,20,24,32,33,34,36,40,48,64,65,66,68,72,80,96]
private def reg14C0K4OrdL2Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 42,1),(.join 1 52,1),(.join 1 54,1),(.join 2 21,1),(.join 2 25,1),
  (.join 2 73,1),(.join 2 76,1),(.join 3 52,1),(.join 3 88,1),(.join 3 100,1),
  (.join 4 35,1),(.join 4 41,1),(.join 4 58,1),(.join 4 67,1),(.join 4 114,1),
  (.join 5 26,2),(.join 5 82,1),(.join 5 98,1),(.join 6 56,2),(.join 6 73,1),
  (.join 9 38,1),(.join 10 84,2),(.join 10 100,1),(.join 10 112,2),(.join 12 49,1),
  (.join 19 69,1),(.join 19 97,1),(.join 21 67,1),(.join 22 74,1),(.join 22 98,1),
  (.join 28 104,2),(.join 35 82,1),(.join 37 81,2),(.join 38 82,1),(.join 42 76,1),
  (.join 44 74,1),(.join 44 88,1),(.join 49 69,1),(.join 50 70,2),(.c4Ge 4 8,1),
  (.c5Ge 0 6,2),(.c5Ge 3 6,2),(.xy45 6 0,1),(.nxy45 0 1,1),(.xy45 5 1,1),
  (.nxy45 1 3,1),(.absent 0,14),(.upper 1,7),(.upper 2,6),(.upper 3,3),
  (.upper 4,5),(.upper 5,2),(.upper 6,3),(.upper 7,2),(.upper 8,10),
  (.upper 9,5),(.upper 10,1),(.upper 11,2),(.upper 12,5),(.upper 13,2),
  (.upper 14,2),(.present 15,2),(.absent 16,10),(.absent 17,6),(.absent 18,6),
  (.absent 20,6),(.absent 24,6),(.upper 25,1),(.absent 32,10),(.absent 33,6),
  (.absent 34,6),(.absent 36,6),(.absent 40,6),(.upper 41,1),(.absent 48,6),
  (.lower 55,1),(.lower 59,1),(.upper 62,1),(.present 63,10),(.absent 64,10),
  (.absent 65,6),(.absent 66,6),(.absent 68,6),(.absent 72,6),(.absent 80,6),
  (.lower 82,1),(.upper 89,1),(.present 95,10),(.absent 96,6),(.upper 97,1),
  (.lower 101,1),(.lower 108,1),(.upper 110,1),(.present 111,10),(.lower 116,1),
  (.upper 118,1),(.present 119,10),(.present 123,10),(.present 125,10),(.present 126,10),
  (.present 127,14)
]
private theorem reg14C0K4OrdL2Valid : checkReg14Valid 0 4 reg14C0K4OrdL2Yes reg14C0K4OrdL2No reg14C0K4OrdL2Rows = true := by decide
private theorem reg14C0K4OrdL2Off : reg14CertOffset reg14C0K4OrdL2Rows<(2:ℤ) := by decide
private theorem reg14C0K4OrdL2Coeff : checkReg14Coeff reg14C0K4OrdL2Rows 2 reg14OrdScore 128 = true := by decide
theorem reg14_c0_k4_ord
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 0 4 S)
    (hYes0 : ∀ S, P S → reg14C0K4OrdYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C0K4OrdNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 4 ↔ i.val < 4) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14OrdScore a) = ∑ a ∈ S, reg14OrdScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14OrdScore a := by
  have _ := hSym
  by_cases h_orb0 : ∃ x ∈ reg14C0K4OrdOrb0, x ∈ S
  · obtain ⟨x, hxOrb, hxS⟩ := h_orb0
    have hxSpec := reg14C0K4OrdOrb0_spec x hxOrb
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
    refine reg14_linear_certificate 0 4 S_o0 reg14C0K4OrdL0Yes reg14C0K4OrdL0No reg14OrdScore reg14C0K4OrdL0Rows 2
      (hHyp S_o0 hP_o0) ?_ ?_ reg14C0K4OrdL0Valid (by decide) reg14C0K4OrdL0Off reg14C0K4OrdL0Coeff
    · intro a ha
      by_cases hy0 : a ∈ reg14C0K4OrdYes0
      · exact hYes0 S_o0 hP_o0 hy0
      · have hcov : ∀ x ∈ reg14C0K4OrdL0Yes, x ∈ reg14C0K4OrdYes0 ∨ x ∈ ([48,49,50,51,52,53,54,55,56,57,58,59,60,61,62] : List ℕ) := by decide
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
      have hsub : ∀ x ∈ reg14C0K4OrdL0No, x ∈ reg14C0K4OrdNo0 := by decide
      exact disjoint_left.mp (hNo0 S_o0 hP_o0) (hsub a ha) aS
  · have hDisjOrb0 : Disjoint reg14C0K4OrdOrb0 S := by
      refine disjoint_left.mpr (fun x hx hS => h_orb0 ⟨x, hx, hS⟩)
    by_cases h_orb1 : ∃ x ∈ reg14C0K4OrdOrb1, x ∈ S
    · obtain ⟨x, hxOrb, hxS⟩ := h_orb1
      have hxSpec := reg14C0K4OrdOrb1_spec x hxOrb
      have hbSpec : 17 < 128 ∧ popIn 4 17 = 1 ∧ popOut 4 17 = 1 := by decide
      obtain ⟨p, hp, hpx⟩ := exists_block_perm 4 x 17 hxSpec.1 hbSpec.1 (hxSpec.2.1.trans hbSpec.2.1.symm) (hxSpec.2.2.trans hbSpec.2.2.symm)
      obtain ⟨hP_o1, hEqSum⟩ := hSym S p hp hP
      rw [← hEqSum]
      let S_o1 := S.image (maskPerm7 p)
      change 0 ≤ ∑ a ∈ S_o1, reg14OrdScore a
      have h_17_in : 17 ∈ S_o1 := hpx ▸ mem_image_of_mem (maskPerm7 p) hxS
      have hNoOrb_1_0 : Disjoint reg14C0K4OrdOrb0 S_o1 := by
        refine disjoint_image_maskPerm7_of_orbit 4 p hp reg14C0K4OrdOrb0 S (hHyp S hP).sub ?_ hDisjOrb0
        exact orbit_closed_of_spec 4 reg14C0K4OrdOrb0 0 2 (by decide)
      have h_u_1_19 : 19 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 2 (hYes0 S_o1 hP_o1 (by decide)) 17 h_17_in
      have h_u_1_21 : 21 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 4 (hYes0 S_o1 hP_o1 (by decide)) 17 h_17_in
      have h_u_1_23 : 23 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 6 (hYes0 S_o1 hP_o1 (by decide)) 17 h_17_in
      have h_u_1_25 : 25 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 8 (hYes0 S_o1 hP_o1 (by decide)) 17 h_17_in
      have h_u_1_27 : 27 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 10 (hYes0 S_o1 hP_o1 (by decide)) 17 h_17_in
      have h_u_1_29 : 29 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 12 (hYes0 S_o1 hP_o1 (by decide)) 17 h_17_in
      have h_u_1_31 : 31 ∈ S_o1 := (hHyp S_o1 hP_o1).cl 14 (hYes0 S_o1 hP_o1 (by decide)) 17 h_17_in
      refine reg14_linear_certificate 0 4 S_o1 reg14C0K4OrdL1Yes reg14C0K4OrdL1No reg14OrdScore reg14C0K4OrdL1Rows 8
        (hHyp S_o1 hP_o1) ?_ ?_ reg14C0K4OrdL1Valid (by decide) reg14C0K4OrdL1Off reg14C0K4OrdL1Coeff
      · intro a ha
        by_cases hy0 : a ∈ reg14C0K4OrdYes0
        · exact hYes0 S_o1 hP_o1 hy0
        · have hcov : ∀ x ∈ reg14C0K4OrdL1Yes, x ∈ reg14C0K4OrdYes0 ∨ x ∈ ([17,19,21,23,25,27,29,31] : List ℕ) := by decide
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
        by_cases hn0 : a ∈ reg14C0K4OrdNo0
        · exact disjoint_left.mp (hNo0 S_o1 hP_o1) hn0 aS
        · by_cases horb0 : a ∈ reg14C0K4OrdOrb0
          · exact disjoint_left.mp hNoOrb_1_0 horb0 aS
          · exfalso
            have hcov : ∀ x ∈ reg14C0K4OrdL1No, x ∈ reg14C0K4OrdNo0 ∨ x ∈ reg14C0K4OrdOrb0 := by decide
            have hm := hcov a ha; tauto
    · have hDisjOrb1 : Disjoint reg14C0K4OrdOrb1 S := by
        refine disjoint_left.mpr (fun x hx hS => h_orb1 ⟨x, hx, hS⟩)
      refine reg14_linear_certificate 0 4 S reg14C0K4OrdL2Yes reg14C0K4OrdL2No reg14OrdScore reg14C0K4OrdL2Rows 2
        (hHyp S hP) ?_ ?_ reg14C0K4OrdL2Valid (by decide) reg14C0K4OrdL2Off reg14C0K4OrdL2Coeff
      · intro a ha
        have hsub : ∀ x ∈ reg14C0K4OrdL2Yes, x ∈ reg14C0K4OrdYes0 := by decide
        exact hYes0 S hP (hsub a ha)
      · intro a ha aS
        by_cases hn0 : a ∈ reg14C0K4OrdNo0
        · exact disjoint_left.mp (hNo0 S hP) hn0 aS
        · by_cases horb0 : a ∈ reg14C0K4OrdOrb0
          · exact disjoint_left.mp hDisjOrb0 horb0 aS
          · by_cases horb1 : a ∈ reg14C0K4OrdOrb1
            · exact disjoint_left.mp hDisjOrb1 horb1 aS
            · exfalso
              have hcov : ∀ x ∈ reg14C0K4OrdL2No, x ∈ reg14C0K4OrdNo0 ∨ x ∈ reg14C0K4OrdOrb0 ∨ x ∈ reg14C0K4OrdOrb1 := by decide
              have hm := hcov a ha; tauto

def reg14C0K4IntYes0 : Finset ℕ := {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,63,95,111,119,123,125,126,127}
def reg14C0K4IntNo0 : Finset ℕ := {0,16,32,64}
private def reg14C0K4IntL0Yes : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,63,95,111,119,123,125,126,127]
private def reg14C0K4IntL0No : List ℕ := [0,16,32,64]
private def reg14C0K4IntL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 22,4),(.join 1 56,2),(.join 1 70,3),(.join 2 20,1),(.join 3 24,3),
  (.join 3 40,3),(.join 3 44,6),(.join 3 56,26),(.join 3 84,2),(.join 5 26,28),
  (.join 5 40,3),(.join 5 88,14),(.join 5 112,28),(.join 6 33,3),(.join 6 40,4),
  (.join 6 49,6),(.join 6 72,3),(.join 6 73,13),(.join 6 80,3),(.join 7 48,23),
  (.join 7 72,24),(.join 7 96,8),(.join 8 69,5),(.join 9 20,3),(.join 9 66,3),
  (.join 9 82,28),(.join 9 98,22),(.join 10 20,3),(.join 10 49,22),(.join 10 52,21),
  (.join 10 81,16),(.join 10 84,15),(.join 12 35,17),(.join 12 81,12),(.join 13 18,9),
  (.join 13 34,14),(.join 14 48,2),(.join 14 96,30),(.join 17 36,3),(.join 17 42,2),
  (.join 17 68,4),(.join 17 70,4),(.join 17 96,3),(.join 17 104,28),(.join 18 97,7),
  (.join 18 100,28),(.join 19 33,3),(.join 19 41,1),(.join 19 65,3),(.join 19 97,21),
  (.join 20 34,4),(.join 20 36,6),(.join 20 76,21),(.join 20 77,1),(.join 20 98,6),
  (.join 21 34,8),(.join 21 66,20),(.join 22 40,14),(.join 22 65,11),(.join 24 34,3),
  (.join 24 65,3),(.join 24 66,2),(.join 24 68,8),(.join 24 70,21),(.join 24 96,3),
  (.join 25 44,11),(.join 25 66,6),(.join 25 69,10),(.join 28 36,3),(.join 28 37,25),
  (.join 33 66,2),(.join 33 74,28),(.join 33 88,7),(.join 34 76,7),(.join 34 88,7),
  (.join 35 80,11),(.join 36 67,6),(.join 36 92,26),(.join 37 65,3),(.join 38 66,3),
  (.join 38 67,22),(.join 38 80,3),(.join 40 66,3),(.join 40 68,4),(.join 40 69,13),
  (.join 41 65,3),(.join 41 68,24),(.join 42 80,26),(.join 44 84,11),(.join 48 66,3),
  (.join 48 73,15),(.join 50 65,11),(.join 50 72,17),(.join 52 65,9),(.join 52 68,4),
  (.c5Ge 2 6,14),(.xy45 5 0,1),(.xy45 6 1,1),(.xy45 4 3,1),(.absent 0,28),
  (.upper 1,35),(.upper 2,43),(.upper 3,4),(.upper 4,44),(.present 5,29),
  (.upper 6,12),(.present 7,27),(.upper 8,39),(.present 9,12),(.present 10,33),
  (.upper 11,28),(.upper 12,15),(.upper 13,5),(.present 14,4),(.present 15,4),
  (.absent 16,44),(.lower 20,1),(.upper 24,1),(.upper 25,1),(.absent 32,44),
  (.upper 33,1),(.upper 34,1),(.upper 48,1),(.upper 59,1),(.present 63,116),
  (.absent 64,44),(.upper 65,1),(.upper 66,2),(.upper 80,1),(.present 95,116),
  (.present 111,116),(.present 119,116),(.present 123,116),(.present 125,116),(.present 126,116),
  (.present 127,196)
]
private theorem reg14C0K4IntL0Valid : checkReg14Valid 0 4 reg14C0K4IntL0Yes reg14C0K4IntL0No reg14C0K4IntL0Rows = true := by decide
private theorem reg14C0K4IntL0Off : reg14CertOffset reg14C0K4IntL0Rows<(4:ℤ) := by decide
private theorem reg14C0K4IntL0Coeff : checkReg14Coeff reg14C0K4IntL0Rows 4 reg14IntScore 128 = true := by decide
theorem reg14_c0_k4_int
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 0 4 S)
    (hYes0 : ∀ S, P S → reg14C0K4IntYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C0K4IntNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 4 ↔ i.val < 4) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14IntScore a) = ∑ a ∈ S, reg14IntScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14IntScore a := by
  have _ := hSym
  refine reg14_linear_certificate 0 4 S reg14C0K4IntL0Yes reg14C0K4IntL0No reg14IntScore reg14C0K4IntL0Rows 4
    (hHyp S hP) ?_ ?_ reg14C0K4IntL0Valid (by decide) reg14C0K4IntL0Off reg14C0K4IntL0Coeff
  · intro a ha
    have hsub : ∀ x ∈ reg14C0K4IntL0Yes, x ∈ reg14C0K4IntYes0 := by decide
    exact hYes0 S hP (hsub a ha)
  · intro a ha aS
    have hsub : ∀ x ∈ reg14C0K4IntL0No, x ∈ reg14C0K4IntNo0 := by decide
    exact disjoint_left.mp (hNo0 S hP) (hsub a ha) aS

def reg14C0K5OrdYes0 : Finset ℕ := {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,63,95,111,119,123,125,126,127}
def reg14C0K5OrdNo0 : Finset ℕ := {0,32,64}
private def reg14C0K5OrdOrb0 : Finset ℕ := {33,34,36,40,48,65,66,68,72,80}
private theorem reg14C0K5OrdOrb0_spec :
    ∀ x ∈ reg14C0K5OrdOrb0, x < 128 ∧ popIn 5 x = 1 ∧ popOut 5 x = 1 := by decide
private def reg14C0K5OrdL0Yes : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,69,71,73,75,77,79,81,83,85,87,89,91,93,95,97,99,101,103,105,107,109,111,113,115,117,119,121,123,125,126,127]
private def reg14C0K5OrdL0No : List ℕ := [0,32,64]
private def reg14C0K5OrdL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 2 44,1),(.join 2 48,1),(.join 2 88,1),(.join 2 100,1),(.join 4 56,1),
  (.join 4 66,1),(.join 6 48,1),(.join 6 72,1),(.join 6 104,1),(.join 12 80,1),
  (.join 12 82,1),(.join 12 112,1),(.join 14 80,1),(.join 14 96,1),(.join 16 40,1),
  (.join 16 70,1),(.join 18 36,1),(.join 18 96,1),(.join 20 98,1),(.join 24 34,1),
  (.join 24 38,1),(.join 24 70,1),(.join 24 96,1),(.join 26 36,1),(.join 28 34,1),
  (.join 34 84,1),(.join 36 74,1),(.join 40 66,1),(.join 40 68,1),(.join 42 80,1),
  (.join 48 76,1),(.join 50 72,2),(.join 52 68,1),(.join 54 66,1),(.join 56 68,1),
  (.absent 0,7),(.upper 1,5),(.upper 2,1),(.upper 3,3),(.upper 4,3),
  (.upper 5,3),(.upper 7,1),(.upper 8,5),(.upper 9,3),(.upper 10,3),
  (.upper 11,1),(.upper 13,1),(.present 14,1),(.present 15,1),(.upper 16,3),
  (.upper 17,3),(.upper 18,1),(.upper 19,1),(.upper 20,2),(.upper 21,1),
  (.upper 22,1),(.present 23,1),(.present 24,1),(.upper 25,1),(.present 27,1),
  (.present 29,1),(.present 30,1),(.present 31,3),(.absent 32,5),(.upper 33,3),
  (.upper 35,1),(.upper 37,1),(.present 39,1),(.upper 41,1),(.present 43,1),
  (.present 45,1),(.present 47,3),(.upper 49,1),(.present 51,1),(.present 53,1),
  (.present 55,3),(.present 57,1),(.present 59,3),(.present 61,3),(.present 63,5),
  (.absent 64,5),(.upper 65,3),(.upper 67,1),(.upper 69,1),(.present 71,1),
  (.upper 73,1),(.present 75,1),(.present 77,1),(.present 79,3),(.upper 81,1),
  (.present 83,1),(.present 85,1),(.present 87,3),(.present 89,1),(.present 91,3),
  (.present 93,3),(.present 95,5),(.upper 97,1),(.present 99,1),(.present 101,1),
  (.present 103,3),(.present 105,1),(.present 107,3),(.present 109,3),(.present 111,5),
  (.present 113,1),(.present 115,3),(.present 117,3),(.present 119,5),(.present 121,3),
  (.present 123,5),(.present 125,5),(.present 126,5),(.present 127,7)
]
private theorem reg14C0K5OrdL0Valid : checkReg14Valid 0 5 reg14C0K5OrdL0Yes reg14C0K5OrdL0No reg14C0K5OrdL0Rows = true := by decide
private theorem reg14C0K5OrdL0Off : reg14CertOffset reg14C0K5OrdL0Rows<(1:ℤ) := by decide
private theorem reg14C0K5OrdL0Coeff : checkReg14Coeff reg14C0K5OrdL0Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C0K5OrdL1Yes : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,66,67,70,71,74,75,78,79,82,83,86,87,90,91,94,95,99,103,107,111,115,119,123,125,126,127]
private def reg14C0K5OrdL1No : List ℕ := [0,32,64,65]
private def reg14C0K5OrdL1Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 76,1),(.join 1 88,1),(.join 2 44,1),(.join 8 52,1),(.join 8 84,1),
  (.join 8 97,1),(.join 8 98,1),(.join 8 112,1),(.join 12 81,1),(.join 12 96,1),
  (.join 16 42,1),(.join 17 100,1),(.join 20 34,1),(.join 20 73,1),(.join 20 104,1),
  (.join 22 40,1),(.join 28 34,2),(.join 28 96,2),(.join 33 80,1),(.join 36 74,3),
  (.join 37 80,2),(.join 38 66,1),(.join 40 82,2),(.join 41 68,3),(.join 48 70,3),
  (.join 49 72,3),(.join 50 66,1),(.join 56 66,1),(.absent 0,7),(.upper 1,3),
  (.upper 2,4),(.upper 3,3),(.upper 4,5),(.upper 5,3),(.upper 6,3),
  (.upper 7,1),(.upper 9,3),(.upper 10,3),(.upper 11,1),(.upper 12,1),
  (.upper 13,1),(.upper 14,1),(.present 15,1),(.upper 16,4),(.upper 17,2),
  (.upper 18,3),(.upper 19,1),(.upper 21,1),(.present 23,1),(.upper 24,3),
  (.upper 25,1),(.upper 26,1),(.present 27,1),(.present 28,3),(.present 29,1),
  (.present 30,1),(.present 31,3),(.absent 32,5),(.upper 33,2),(.upper 35,1),
  (.present 37,1),(.present 39,1),(.present 41,2),(.present 43,1),(.present 45,1),
  (.present 47,3),(.present 49,2),(.present 51,1),(.present 53,1),(.present 55,3),
  (.present 57,1),(.present 59,3),(.present 61,3),(.present 63,5),(.absent 64,5),
  (.absent 65,3),(.upper 67,1),(.upper 69,1),(.present 70,2),(.present 71,1),
  (.present 74,2),(.present 75,1),(.present 78,1),(.present 79,3),(.present 82,1),
  (.present 83,1),(.lower 85,1),(.present 86,1),(.present 87,3),(.present 90,1),
  (.present 91,3),(.lower 93,1),(.present 94,3),(.present 95,5),(.present 99,1),
  (.lower 101,1),(.present 103,3),(.present 107,3),(.present 111,5),(.present 115,3),
  (.lower 116,1),(.present 119,5),(.present 123,5),(.present 125,5),(.present 126,5),
  (.present 127,7)
]
private theorem reg14C0K5OrdL1Valid : checkReg14Valid 0 5 reg14C0K5OrdL1Yes reg14C0K5OrdL1No reg14C0K5OrdL1Rows = true := by decide
private theorem reg14C0K5OrdL1Off : reg14CertOffset reg14C0K5OrdL1Rows<(1:ℤ) := by decide
private theorem reg14C0K5OrdL1Coeff : checkReg14Coeff reg14C0K5OrdL1Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C0K5OrdL2Yes : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,95,111,119,123,125,126,127]
private def reg14C0K5OrdL2No : List ℕ := [0,32,64,65,66]
private def reg14C0K5OrdL2Rows : List (Reg14MaskRow×ℕ) := [
  (.join 2 44,16),(.join 2 89,4),(.join 3 84,16),(.join 3 100,8),(.join 3 104,14),
  (.join 3 112,16),(.join 4 104,2),(.join 5 74,10),(.join 6 48,16),(.join 6 88,9),
  (.join 6 104,1),(.join 7 72,13),(.join 8 97,2),(.join 10 81,16),(.join 10 100,5),
  (.join 12 97,11),(.join 12 98,15),(.join 14 48,29),(.join 16 42,16),(.join 16 98,1),
  (.join 18 76,16),(.join 18 96,6),(.join 19 68,9),(.join 20 40,16),(.join 20 73,16),
  (.join 20 97,3),(.join 21 96,19),(.join 22 96,23),(.join 24 38,16),(.join 24 67,5),
  (.join 25 68,5),(.join 26 36,3),(.join 33 67,6),(.join 33 68,2),(.join 33 75,1),
  (.join 33 80,4),(.join 34 69,16),(.join 34 70,6),(.join 34 71,1),(.join 34 88,7),
  (.join 35 72,15),(.join 35 80,16),(.join 36 67,6),(.join 36 77,6),(.join 36 92,4),
  (.join 36 113,1),(.join 40 70,9),(.join 40 74,6),(.join 40 78,1),(.join 40 82,16),
  (.join 41 68,10),(.join 41 80,28),(.join 48 72,3),(.join 50 68,7),(.join 50 72,9),
  (.join 52 70,1),(.join 52 72,7),(.join 52 85,4),(.join 52 100,3),(.join 56 68,16),
  (.xy45 6 0,7),(.xy45 6 1,3),(.xy45 6 2,7),(.xy45 6 3,7),(.xy45 6 4,6),
  (.absent 0,112),(.upper 1,80),(.upper 2,60),(.present 3,6),(.upper 4,78),
  (.upper 5,38),(.upper 6,22),(.upper 7,3),(.upper 8,78),(.upper 9,48),
  (.upper 10,27),(.upper 11,16),(.upper 12,22),(.upper 13,16),(.present 14,13),
  (.present 15,16),(.upper 16,63),(.upper 17,48),(.upper 18,26),(.upper 19,7),
  (.upper 20,13),(.present 21,3),(.present 22,7),(.present 23,16),(.upper 24,27),
  (.upper 25,11),(.upper 26,13),(.present 27,16),(.upper 28,16),(.present 29,16),
  (.present 30,16),(.present 31,48),(.absent 32,80),(.upper 33,35),(.upper 34,18),
  (.present 35,15),(.upper 36,28),(.upper 37,16),(.present 39,16),(.present 41,22),
  (.present 43,16),(.present 45,16),(.present 47,48),(.upper 49,16),(.present 51,16),
  (.upper 52,1),(.present 53,16),(.present 55,48),(.present 57,16),(.present 59,48),
  (.present 61,48),(.present 63,80),(.absent 64,80),(.absent 65,48),(.absent 66,48),
  (.lower 67,1),(.lower 68,1),(.upper 72,1),(.lower 77,1),(.lower 79,1),
  (.present 95,80),(.lower 104,1),(.lower 107,1),(.present 111,80),(.lower 117,1),
  (.lower 118,1),(.present 119,80),(.present 123,80),(.lower 124,1),(.present 125,80),
  (.present 126,80),(.present 127,112)
]
private theorem reg14C0K5OrdL2Valid : checkReg14Valid 0 5 reg14C0K5OrdL2Yes reg14C0K5OrdL2No reg14C0K5OrdL2Rows = true := by decide
private theorem reg14C0K5OrdL2Off : reg14CertOffset reg14C0K5OrdL2Rows<(16:ℤ) := by decide
private theorem reg14C0K5OrdL2Coeff : checkReg14Coeff reg14C0K5OrdL2Rows 16 reg14OrdScore 128 = true := by decide
private def reg14C0K5OrdL3Yes : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,63,95,111,119,123,125,126,127]
private def reg14C0K5OrdL3No : List ℕ := [0,32,33,34,36,40,48,64,65,66,68,72,80]
private def reg14C0K5OrdL3Rows : List (Reg14MaskRow×ℕ) := [
  (.join 2 41,1),(.join 2 101,1),(.join 2 116,1),(.join 3 44,1),(.join 5 42,1),
  (.join 5 82,1),(.join 6 56,1),(.join 9 50,1),(.join 9 52,1),(.join 9 70,1),
  (.join 9 100,1),(.join 10 49,1),(.join 10 84,1),(.join 10 97,1),(.join 10 112,1),
  (.join 12 98,1),(.join 17 38,1),(.join 17 76,1),(.join 17 104,1),(.join 18 37,1),
  (.join 19 96,1),(.join 20 74,1),(.join 24 67,1),(.join 24 69,1),(.join 25 96,1),
  (.join 28 96,1),(.join 35 73,1),(.xy45 6 0,1),(.xy45 5 2,1),(.xy45 5 4,1),
  (.absent 0,7),(.upper 1,5),(.upper 2,2),(.upper 3,2),(.upper 4,5),
  (.upper 5,1),(.upper 6,2),(.upper 7,1),(.upper 8,5),(.present 9,1),
  (.present 10,1),(.upper 11,1),(.upper 12,2),(.upper 13,1),(.upper 14,1),
  (.present 15,1),(.upper 16,5),(.upper 18,2),(.upper 20,2),(.upper 21,1),
  (.upper 22,1),(.present 23,1),(.upper 24,1),(.upper 26,1),(.present 27,1),
  (.present 29,1),(.present 30,1),(.present 31,3),(.absent 32,5),(.absent 33,3),
  (.absent 34,3),(.absent 36,3),(.absent 40,3),(.absent 48,3),(.upper 53,1),
  (.upper 54,1),(.upper 55,1),(.upper 60,1),(.present 63,5),(.absent 64,5),
  (.absent 65,3),(.absent 66,3),(.absent 68,3),(.absent 72,3),(.lower 78,1),
  (.lower 79,1),(.absent 80,3),(.upper 81,1),(.lower 86,1),(.lower 87,1),
  (.upper 88,1),(.lower 90,1),(.lower 91,1),(.lower 92,1),(.lower 94,1),
  (.present 95,5),(.lower 106,1),(.lower 110,1),(.present 111,5),(.upper 113,1),
  (.present 119,5),(.upper 121,1),(.lower 122,1),(.present 123,5),(.present 125,5),
  (.present 126,5),(.present 127,7)
]
private theorem reg14C0K5OrdL3Valid : checkReg14Valid 0 5 reg14C0K5OrdL3Yes reg14C0K5OrdL3No reg14C0K5OrdL3Rows = true := by decide
private theorem reg14C0K5OrdL3Off : reg14CertOffset reg14C0K5OrdL3Rows<(1:ℤ) := by decide
private theorem reg14C0K5OrdL3Coeff : checkReg14Coeff reg14C0K5OrdL3Rows 1 reg14OrdScore 128 = true := by decide
theorem reg14_c0_k5_ord
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 0 5 S)
    (hYes0 : ∀ S, P S → reg14C0K5OrdYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C0K5OrdNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 5 ↔ i.val < 5) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14OrdScore a) = ∑ a ∈ S, reg14OrdScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14OrdScore a := by
  have _ := hSym
  by_cases h_orb0 : ∃ x ∈ reg14C0K5OrdOrb0, x ∈ S
  · obtain ⟨x, hxOrb, hxS⟩ := h_orb0
    have hxSpec := reg14C0K5OrdOrb0_spec x hxOrb
    have hbSpec : 33 < 128 ∧ popIn 5 33 = 1 ∧ popOut 5 33 = 1 := by decide
    obtain ⟨p, hp, hpx⟩ := exists_block_perm 5 x 33 hxSpec.1 hbSpec.1 (hxSpec.2.1.trans hbSpec.2.1.symm) (hxSpec.2.2.trans hbSpec.2.2.symm)
    obtain ⟨hP_o0, hEqSum⟩ := hSym S p hp hP
    rw [← hEqSum]
    let S_o0 := S.image (maskPerm7 p)
    change 0 ≤ ∑ a ∈ S_o0, reg14OrdScore a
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
      refine reg14_linear_certificate 0 5 S_o0 reg14C0K5OrdL0Yes reg14C0K5OrdL0No reg14OrdScore reg14C0K5OrdL0Rows 1
        (hHyp S_o0 hP_o0) ?_ ?_ reg14C0K5OrdL0Valid (by decide) reg14C0K5OrdL0Off reg14C0K5OrdL0Coeff
      · intro a ha
        by_cases hy0 : a ∈ reg14C0K5OrdYes0
        · exact hYes0 S_o0 hP_o0 hy0
        · have hcov : ∀ x ∈ reg14C0K5OrdL0Yes, x ∈ reg14C0K5OrdYes0 ∨ x ∈ ([33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,65,67,69,71,73,75,77,79,81,83,85,87,89,91,93,97,99,101,103,105,107,109,113,115,117,121] : List ℕ) := by decide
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
        have hsub : ∀ x ∈ reg14C0K5OrdL0No, x ∈ reg14C0K5OrdNo0 := by decide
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
        have h_S_o0_u_66_99 : 99 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 33 h_33_in 66 h_S_o0_66
        have h_S_o0_u_66_103 : 103 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 37 h_u_0_37 66 h_S_o0_66
        have h_S_o0_u_66_107 : 107 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 41 h_u_0_41 66 h_S_o0_66
        have h_S_o0_u_66_115 : 115 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 49 h_u_0_49 66 h_S_o0_66
        refine reg14_linear_certificate 0 5 S_o0 reg14C0K5OrdL1Yes reg14C0K5OrdL1No reg14OrdScore reg14C0K5OrdL1Rows 1
          (hHyp S_o0 hP_o0) ?_ ?_ reg14C0K5OrdL1Valid (by decide) reg14C0K5OrdL1Off reg14C0K5OrdL1Coeff
        · intro a ha
          by_cases hy0 : a ∈ reg14C0K5OrdYes0
          · exact hYes0 S_o0 hP_o0 hy0
          · have hcov : ∀ x ∈ reg14C0K5OrdL1Yes, x ∈ reg14C0K5OrdYes0 ∨ x ∈ ([33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,66,67,70,71,74,75,78,79,82,83,86,87,90,91,94,99,103,107,115] : List ℕ) := by decide
            have hex : a ∈ ([33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,66,67,70,71,74,75,78,79,82,83,86,87,90,91,94,99,103,107,115] : List ℕ) := (hcov a ha).resolve_left hy0
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
            rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
            · exact h_S_o0_u_66_99
            · exact h_S_o0_u_66_103
            · exact h_S_o0_u_66_107
            · exact h_S_o0_u_66_115
        · intro a ha aS
          by_cases hn0 : a ∈ reg14C0K5OrdNo0
          · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
          · have hcov : ∀ x ∈ reg14C0K5OrdL1No, x ∈ reg14C0K5OrdNo0 ∨ x ∈ ([65] : List ℕ) := by decide
            have hrem : a ∈ ([65] : List ℕ) := by have hm := hcov a ha; tauto
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
            subst a; exact h_S_o0_65 aS
      ·
        refine reg14_linear_certificate 0 5 S_o0 reg14C0K5OrdL2Yes reg14C0K5OrdL2No reg14OrdScore reg14C0K5OrdL2Rows 16
          (hHyp S_o0 hP_o0) ?_ ?_ reg14C0K5OrdL2Valid (by decide) reg14C0K5OrdL2Off reg14C0K5OrdL2Coeff
        · intro a ha
          by_cases hy0 : a ∈ reg14C0K5OrdYes0
          · exact hYes0 S_o0 hP_o0 hy0
          · have hcov : ∀ x ∈ reg14C0K5OrdL2Yes, x ∈ reg14C0K5OrdYes0 ∨ x ∈ ([33,35,37,39,41,43,45,47,49,51,53,55,57,59,61] : List ℕ) := by decide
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
          by_cases hn0 : a ∈ reg14C0K5OrdNo0
          · exact disjoint_left.mp (hNo0 S_o0 hP_o0) hn0 aS
          · have hcov : ∀ x ∈ reg14C0K5OrdL2No, x ∈ reg14C0K5OrdNo0 ∨ x ∈ ([65,66] : List ℕ) := by decide
            have hrem : a ∈ ([65,66] : List ℕ) := by have hm := hcov a ha; tauto
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrem
            rcases hrem with rfl|rfl
            · exact h_S_o0_65 aS
            · exact h_S_o0_66 aS
  · have hDisjOrb0 : Disjoint reg14C0K5OrdOrb0 S := by
      refine disjoint_left.mpr (fun x hx hS => h_orb0 ⟨x, hx, hS⟩)
    refine reg14_linear_certificate 0 5 S reg14C0K5OrdL3Yes reg14C0K5OrdL3No reg14OrdScore reg14C0K5OrdL3Rows 1
      (hHyp S hP) ?_ ?_ reg14C0K5OrdL3Valid (by decide) reg14C0K5OrdL3Off reg14C0K5OrdL3Coeff
    · intro a ha
      have hsub : ∀ x ∈ reg14C0K5OrdL3Yes, x ∈ reg14C0K5OrdYes0 := by decide
      exact hYes0 S hP (hsub a ha)
    · intro a ha aS
      by_cases hn0 : a ∈ reg14C0K5OrdNo0
      · exact disjoint_left.mp (hNo0 S hP) hn0 aS
      · by_cases horb0 : a ∈ reg14C0K5OrdOrb0
        · exact disjoint_left.mp hDisjOrb0 horb0 aS
        · exfalso
          have hcov : ∀ x ∈ reg14C0K5OrdL3No, x ∈ reg14C0K5OrdNo0 ∨ x ∈ reg14C0K5OrdOrb0 := by decide
          have hm := hcov a ha; tauto

def reg14C0K5IntYes0 : Finset ℕ := {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,63,95,111,119,123,125,126,127}
def reg14C0K5IntNo0 : Finset ℕ := {0,32,64}
private def reg14C0K5IntOrb0 : Finset ℕ := {33,34,36,40,48,65,66,68,72,80}
private theorem reg14C0K5IntOrb0_spec :
    ∀ x ∈ reg14C0K5IntOrb0, x < 128 ∧ popIn 5 x = 1 ∧ popOut 5 x = 1 := by decide
private def reg14C0K5IntL0Yes : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,35,37,39,41,43,45,47,49,51,53,55,57,59,61,63,95,111,119,123,125,126,127]
private def reg14C0K5IntL0No : List ℕ := [0,32,64]
private def reg14C0K5IntL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 78,1),(.join 2 52,3),(.join 2 89,1),(.join 3 76,11),(.join 3 84,19),
  (.join 3 104,21),(.join 5 98,16),(.join 5 112,5),(.join 6 40,3),(.join 6 88,21),
  (.join 6 112,16),(.join 8 52,3),(.join 8 83,1),(.join 8 101,1),(.join 9 82,21),
  (.join 10 81,7),(.join 11 96,12),(.join 12 67,7),(.join 12 81,13),(.join 12 97,21),
  (.join 13 66,13),(.join 14 80,14),(.join 16 71,2),(.join 16 75,3),(.join 16 98,2),
  (.join 16 99,1),(.join 17 100,5),(.join 18 40,3),(.join 18 44,18),(.join 20 66,1),
  (.join 20 67,14),(.join 20 73,21),(.join 24 100,16),(.join 26 96,1),(.join 28 96,20),
  (.join 33 77,2),(.join 34 76,10),(.join 34 81,1),(.join 36 66,1),(.join 36 74,1),
  (.join 36 84,2),(.join 36 105,1),(.join 37 66,18),(.join 38 56,21),(.join 40 69,8),
  (.join 40 70,16),(.join 40 80,1),(.join 41 80,2),(.join 42 70,5),(.join 42 80,16),
  (.join 44 98,3),(.join 48 69,13),(.join 48 74,20),(.join 48 85,1),(.join 49 68,12),
  (.join 49 72,33),(.join 50 68,21),(.join 51 65,33),(.xy45 6 0,3),(.xy45 6 1,1),
  (.xy45 6 2,1),(.xy45 6 3,2),(.absent 0,21),(.upper 1,32),(.upper 2,29),
  (.present 3,18),(.upper 4,33),(.upper 5,12),(.present 6,7),(.upper 7,21),
  (.upper 8,28),(.upper 9,12),(.upper 10,26),(.upper 11,9),(.present 12,8),
  (.upper 13,8),(.upper 14,7),(.present 15,3),(.upper 16,25),(.upper 17,28),
  (.upper 18,12),(.upper 19,21),(.present 20,3),(.upper 21,21),(.upper 22,21),
  (.present 23,3),(.upper 24,17),(.upper 25,21),(.upper 26,20),(.present 27,3),
  (.upper 28,1),(.present 29,3),(.present 30,3),(.present 31,39),(.absent 32,33),
  (.upper 33,31),(.upper 34,22),(.upper 35,21),(.upper 36,28),(.upper 37,3),
  (.present 39,3),(.upper 40,2),(.upper 41,19),(.present 43,3),(.present 45,3),
  (.present 47,39),(.lower 48,1),(.present 49,24),(.present 51,36),(.upper 52,15),
  (.present 53,3),(.present 55,39),(.present 57,3),(.present 59,39),(.present 61,39),
  (.present 63,87),(.absent 64,33),(.upper 77,1),(.upper 87,1),(.upper 89,1),
  (.upper 93,1),(.present 95,87),(.upper 105,1),(.present 111,87),(.upper 117,1),
  (.present 119,87),(.upper 121,1),(.upper 122,1),(.present 123,87),(.present 125,87),
  (.present 126,87),(.present 127,147)
]
private theorem reg14C0K5IntL0Valid : checkReg14Valid 0 5 reg14C0K5IntL0Yes reg14C0K5IntL0No reg14C0K5IntL0Rows = true := by decide
private theorem reg14C0K5IntL0Off : reg14CertOffset reg14C0K5IntL0Rows<(3:ℤ) := by decide
private theorem reg14C0K5IntL0Coeff : checkReg14Coeff reg14C0K5IntL0Rows 3 reg14IntScore 128 = true := by decide
private def reg14C0K5IntL1Yes : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,63,95,111,119,123,125,126,127]
private def reg14C0K5IntL1No : List ℕ := [0,32,33,34,36,40,48,64,65,66,68,72,80]
private def reg14C0K5IntL1Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 46,1),(.join 1 86,2),(.join 1 92,2),(.join 2 85,2),(.join 2 89,1),
  (.join 2 120,1),(.join 3 76,7),(.join 3 84,5),(.join 4 51,2),(.join 4 58,1),
  (.join 4 90,1),(.join 4 106,1),(.join 4 114,3),(.join 5 42,2),(.join 5 56,5),
  (.join 5 74,2),(.join 5 88,7),(.join 6 49,5),(.join 6 104,7),(.join 6 112,4),
  (.join 8 54,1),(.join 8 67,2),(.join 8 99,2),(.join 8 102,2),(.join 8 113,2),
  (.join 8 116,2),(.join 9 38,6),(.join 9 50,7),(.join 9 82,6),(.join 9 98,2),
  (.join 9 100,7),(.join 9 112,1),(.join 10 52,7),(.join 10 69,3),(.join 10 81,4),
  (.join 12 112,2),(.join 16 39,2),(.join 16 43,2),(.join 16 44,1),(.join 16 101,1),
  (.join 17 98,5),(.join 18 44,2),(.join 20 41,4),(.join 20 74,5),(.join 20 97,7),
  (.join 24 37,3),(.join 24 70,3),(.join 26 96,7),(.join 28 96,4),(.join 35 70,4),
  (.join 35 75,1),(.join 35 82,1),(.join 35 83,1),(.join 37 67,4),(.join 38 67,1),
  (.join 41 81,3),(.join 42 73,4),(.join 44 69,4),(.join 49 73,2),(.join 56 84,2),
  (.xy45 5 0,1),(.xy45 5 1,2),(.xy45 6 2,1),(.xy45 6 4,2),(.absent 0,7),
  (.upper 1,6),(.upper 2,7),(.present 3,1),(.upper 4,3),(.present 5,5),
  (.present 6,5),(.upper 7,7),(.present 9,18),(.present 10,3),(.upper 11,7),
  (.upper 12,9),(.upper 13,7),(.upper 14,7),(.present 15,1),(.upper 16,5),
  (.upper 17,6),(.upper 18,9),(.upper 19,7),(.present 20,5),(.upper 21,7),
  (.upper 22,7),(.present 23,1),(.upper 24,5),(.upper 25,7),(.present 27,1),
  (.upper 28,3),(.present 29,1),(.present 30,1),(.present 31,13),(.absent 32,11),
  (.absent 33,11),(.absent 34,11),(.absent 36,11),(.absent 40,11),(.upper 42,1),
  (.lower 47,1),(.absent 48,11),(.lower 55,1),(.lower 59,1),(.present 63,29),
  (.absent 64,11),(.absent 65,11),(.absent 66,11),(.absent 68,11),(.absent 72,11),
  (.upper 73,1),(.absent 80,11),(.lower 87,1),(.lower 93,1),(.lower 94,1),
  (.present 95,29),(.lower 107,1),(.present 111,29),(.lower 115,1),(.lower 117,1),
  (.lower 118,1),(.present 119,29),(.lower 121,2),(.lower 122,1),(.present 123,29),
  (.present 125,29),(.present 126,29),(.present 127,49)
]
private theorem reg14C0K5IntL1Valid : checkReg14Valid 0 5 reg14C0K5IntL1Yes reg14C0K5IntL1No reg14C0K5IntL1Rows = true := by decide
private theorem reg14C0K5IntL1Off : reg14CertOffset reg14C0K5IntL1Rows<(1:ℤ) := by decide
private theorem reg14C0K5IntL1Coeff : checkReg14Coeff reg14C0K5IntL1Rows 1 reg14IntScore 128 = true := by decide
theorem reg14_c0_k5_int
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 0 5 S)
    (hYes0 : ∀ S, P S → reg14C0K5IntYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C0K5IntNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 5 ↔ i.val < 5) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14IntScore a) = ∑ a ∈ S, reg14IntScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14IntScore a := by
  have _ := hSym
  by_cases h_orb0 : ∃ x ∈ reg14C0K5IntOrb0, x ∈ S
  · obtain ⟨x, hxOrb, hxS⟩ := h_orb0
    have hxSpec := reg14C0K5IntOrb0_spec x hxOrb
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
    refine reg14_linear_certificate 0 5 S_o0 reg14C0K5IntL0Yes reg14C0K5IntL0No reg14IntScore reg14C0K5IntL0Rows 3
      (hHyp S_o0 hP_o0) ?_ ?_ reg14C0K5IntL0Valid (by decide) reg14C0K5IntL0Off reg14C0K5IntL0Coeff
    · intro a ha
      by_cases hy0 : a ∈ reg14C0K5IntYes0
      · exact hYes0 S_o0 hP_o0 hy0
      · have hcov : ∀ x ∈ reg14C0K5IntL0Yes, x ∈ reg14C0K5IntYes0 ∨ x ∈ ([33,35,37,39,41,43,45,47,49,51,53,55,57,59,61] : List ℕ) := by decide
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
      have hsub : ∀ x ∈ reg14C0K5IntL0No, x ∈ reg14C0K5IntNo0 := by decide
      exact disjoint_left.mp (hNo0 S_o0 hP_o0) (hsub a ha) aS
  · have hDisjOrb0 : Disjoint reg14C0K5IntOrb0 S := by
      refine disjoint_left.mpr (fun x hx hS => h_orb0 ⟨x, hx, hS⟩)
    refine reg14_linear_certificate 0 5 S reg14C0K5IntL1Yes reg14C0K5IntL1No reg14IntScore reg14C0K5IntL1Rows 1
      (hHyp S hP) ?_ ?_ reg14C0K5IntL1Valid (by decide) reg14C0K5IntL1Off reg14C0K5IntL1Coeff
    · intro a ha
      have hsub : ∀ x ∈ reg14C0K5IntL1Yes, x ∈ reg14C0K5IntYes0 := by decide
      exact hYes0 S hP (hsub a ha)
    · intro a ha aS
      by_cases hn0 : a ∈ reg14C0K5IntNo0
      · exact disjoint_left.mp (hNo0 S hP) hn0 aS
      · by_cases horb0 : a ∈ reg14C0K5IntOrb0
        · exact disjoint_left.mp hDisjOrb0 horb0 aS
        · exfalso
          have hcov : ∀ x ∈ reg14C0K5IntL1No, x ∈ reg14C0K5IntNo0 ∨ x ∈ reg14C0K5IntOrb0 := by decide
          have hm := hcov a ha; tauto

def reg14C0K6OrdYes0 : Finset ℕ := {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,95,111,119,123,125,126,127}
def reg14C0K6OrdNo0 : Finset ℕ := {0,64}
private def reg14C0K6OrdOrb0 : Finset ℕ := {65,66,68,72,80,96}
private theorem reg14C0K6OrdOrb0_spec :
    ∀ x ∈ reg14C0K6OrdOrb0, x < 128 ∧ popIn 6 x = 1 ∧ popOut 6 x = 1 := by decide
private def reg14C0K6OrdL0Yes : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,69,71,73,75,77,79,81,83,85,87,89,91,93,95,97,99,101,103,105,107,109,111,113,115,117,119,121,123,125,126,127]
private def reg14C0K6OrdL0No : List ℕ := [0,64]
private def reg14C0K6OrdL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 2 76,1),(.join 2 88,1),(.join 10 112,1),(.join 12 80,1),(.join 16 98,1),
  (.join 16 104,1),(.join 18 68,1),(.join 18 100,1),(.join 22 96,2),(.join 28 66,3),
  (.join 28 96,1),(.join 32 70,1),(.join 32 84,1),(.join 34 72,1),(.join 36 72,1),
  (.join 38 72,1),(.join 40 82,1),(.join 42 68,2),(.join 44 80,2),(.join 48 74,1),
  (.absent 0,7),(.upper 1,5),(.upper 2,3),(.upper 3,3),(.upper 4,5),
  (.upper 5,3),(.upper 6,3),(.upper 7,1),(.upper 8,5),(.upper 9,3),
  (.upper 10,2),(.upper 11,1),(.upper 12,2),(.upper 13,1),(.upper 14,1),
  (.present 15,1),(.upper 16,3),(.upper 17,3),(.upper 18,1),(.upper 19,1),
  (.upper 20,3),(.upper 21,1),(.present 22,1),(.present 23,1),(.upper 24,3),
  (.upper 25,1),(.upper 26,1),(.present 27,1),(.present 28,3),(.present 29,1),
  (.present 30,1),(.present 31,3),(.upper 32,3),(.upper 33,3),(.upper 34,2),
  (.upper 35,1),(.upper 36,2),(.upper 37,1),(.present 39,1),(.upper 40,2),
  (.upper 41,1),(.present 42,1),(.present 43,1),(.present 44,1),(.present 45,1),
  (.present 46,1),(.present 47,3),(.upper 48,2),(.upper 49,1),(.upper 50,1),
  (.present 51,1),(.upper 52,1),(.present 53,1),(.present 54,1),(.present 55,3),
  (.upper 56,1),(.present 57,1),(.present 58,1),(.present 59,3),(.present 60,1),
  (.present 61,3),(.present 62,3),(.present 63,5),(.absent 64,5),(.upper 65,3),
  (.upper 67,1),(.upper 69,1),(.present 71,1),(.upper 73,1),(.present 75,1),
  (.present 77,1),(.present 79,3),(.upper 81,1),(.present 83,1),(.present 85,1),
  (.present 87,3),(.present 89,1),(.present 91,3),(.present 93,3),(.present 95,5),
  (.upper 97,1),(.present 99,1),(.present 101,1),(.present 103,3),(.present 105,1),
  (.present 107,3),(.present 109,3),(.present 111,5),(.present 113,1),(.present 115,3),
  (.present 117,3),(.present 119,5),(.present 121,3),(.present 123,5),(.present 125,5),
  (.present 126,5),(.present 127,7)
]
private theorem reg14C0K6OrdL0Valid : checkReg14Valid 0 6 reg14C0K6OrdL0Yes reg14C0K6OrdL0No reg14C0K6OrdL0Rows = true := by decide
private theorem reg14C0K6OrdL0Off : reg14CertOffset reg14C0K6OrdL0Rows<(1:ℤ) := by decide
private theorem reg14C0K6OrdL0Coeff : checkReg14Coeff reg14C0K6OrdL0Rows 1 reg14OrdScore 128 = true := by decide
private def reg14C0K6OrdL1Yes : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,95,111,119,123,125,126,127]
private def reg14C0K6OrdL1No : List ℕ := [0,64,65,66,68,72,80,96]
private def reg14C0K6OrdL1Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 92,10),(.join 2 116,1),(.join 3 76,16),(.join 3 84,20),(.join 3 104,20),
  (.join 3 112,20),(.join 4 75,9),(.join 4 83,3),(.join 4 97,5),(.join 4 114,6),
  (.join 4 120,8),(.join 5 74,1),(.join 5 98,15),(.join 6 97,7),(.join 8 83,6),
  (.join 8 113,1),(.join 9 82,14),(.join 10 97,8),(.join 16 71,2),(.join 16 77,4),
  (.join 16 105,1),(.join 16 106,6),(.join 16 108,1),(.join 17 70,1),(.join 17 76,4),
  (.join 17 100,9),(.join 20 74,19),(.join 20 98,5),(.join 24 69,7),(.join 24 100,11),
  (.join 32 78,9),(.join 32 85,4),(.join 32 86,9),(.join 32 89,10),(.join 32 90,15),
  (.join 33 88,14),(.join 36 67,12),(.join 36 73,20),(.join 36 81,20),(.join 36 82,6),
  (.join 36 88,6),(.join 40 69,13),(.join 40 70,19),(.join 48 67,8),(.xy45 6 0,6),
  (.xy45 6 1,11),(.xy45 6 2,6),(.xy45 6 3,12),(.xy45 6 4,12),(.xy45 6 5,4),
  (.absent 0,140),(.upper 1,90),(.upper 2,99),(.present 3,16),(.upper 4,69),
  (.upper 5,44),(.upper 6,53),(.upper 7,20),(.upper 8,93),(.upper 9,46),
  (.upper 10,52),(.upper 11,20),(.upper 12,60),(.upper 13,20),(.upper 14,20),
  (.present 15,20),(.upper 16,86),(.upper 17,46),(.upper 18,60),(.upper 19,20),
  (.upper 20,36),(.upper 21,20),(.upper 22,20),(.present 23,20),(.upper 24,42),
  (.upper 25,20),(.upper 26,20),(.present 27,20),(.upper 28,20),(.present 29,20),
  (.present 30,20),(.present 31,60),(.upper 32,53),(.upper 33,46),(.upper 34,60),
  (.upper 35,20),(.present 36,4),(.upper 37,20),(.upper 38,20),(.present 39,20),
  (.upper 40,28),(.upper 41,20),(.upper 42,20),(.present 43,20),(.upper 44,20),
  (.present 45,20),(.present 46,20),(.present 47,60),(.upper 48,52),(.upper 49,20),
  (.upper 50,20),(.present 51,20),(.upper 52,20),(.present 53,20),(.present 54,20),
  (.present 55,60),(.upper 56,20),(.present 57,20),(.present 58,20),(.present 59,60),
  (.present 60,20),(.present 61,60),(.present 62,60),(.present 63,100),(.absent 64,100),
  (.absent 65,60),(.absent 66,60),(.absent 68,60),(.upper 71,1),(.absent 72,60),
  (.upper 79,1),(.absent 80,60),(.upper 87,1),(.upper 91,1),(.upper 93,1),
  (.present 95,100),(.absent 96,60),(.upper 99,1),(.upper 101,1),(.upper 102,1),
  (.upper 103,1),(.upper 105,1),(.upper 106,1),(.upper 107,1),(.upper 108,1),
  (.upper 109,1),(.upper 110,1),(.present 111,100),(.upper 113,1),(.upper 114,1),
  (.upper 115,1),(.upper 116,1),(.upper 117,1),(.present 119,100),(.present 123,100),
  (.present 125,100),(.present 126,100),(.present 127,140)
]
private theorem reg14C0K6OrdL1Valid : checkReg14Valid 0 6 reg14C0K6OrdL1Yes reg14C0K6OrdL1No reg14C0K6OrdL1Rows = true := by decide
private theorem reg14C0K6OrdL1Off : reg14CertOffset reg14C0K6OrdL1Rows<(20:ℤ) := by decide
private theorem reg14C0K6OrdL1Coeff : checkReg14Coeff reg14C0K6OrdL1Rows 20 reg14OrdScore 128 = true := by decide
theorem reg14_c0_k6_ord
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 0 6 S)
    (hYes0 : ∀ S, P S → reg14C0K6OrdYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C0K6OrdNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 6 ↔ i.val < 6) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14OrdScore a) = ∑ a ∈ S, reg14OrdScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14OrdScore a := by
  have _ := hSym
  by_cases h_orb0 : ∃ x ∈ reg14C0K6OrdOrb0, x ∈ S
  · obtain ⟨x, hxOrb, hxS⟩ := h_orb0
    have hxSpec := reg14C0K6OrdOrb0_spec x hxOrb
    have hbSpec : 65 < 128 ∧ popIn 6 65 = 1 ∧ popOut 6 65 = 1 := by decide
    obtain ⟨p, hp, hpx⟩ := exists_block_perm 6 x 65 hxSpec.1 hbSpec.1 (hxSpec.2.1.trans hbSpec.2.1.symm) (hxSpec.2.2.trans hbSpec.2.2.symm)
    obtain ⟨hP_o0, hEqSum⟩ := hSym S p hp hP
    rw [← hEqSum]
    let S_o0 := S.image (maskPerm7 p)
    change 0 ≤ ∑ a ∈ S_o0, reg14OrdScore a
    have h_65_in : 65 ∈ S_o0 := hpx ▸ mem_image_of_mem (maskPerm7 p) hxS
    have h_u_0_67 : 67 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_69 : 69 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_71 : 71 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_73 : 73 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_75 : 75 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_77 : 77 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_79 : 79 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 14 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_81 : 81 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 16 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_83 : 83 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 18 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_85 : 85 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 20 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_87 : 87 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 22 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_89 : 89 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 24 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_91 : 91 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 26 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_93 : 93 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 28 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_97 : 97 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 32 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_99 : 99 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 34 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_101 : 101 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 36 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_103 : 103 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 38 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_105 : 105 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 40 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_107 : 107 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 42 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_109 : 109 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 44 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_113 : 113 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 48 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_115 : 115 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 50 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_117 : 117 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 52 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_121 : 121 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 56 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    refine reg14_linear_certificate 0 6 S_o0 reg14C0K6OrdL0Yes reg14C0K6OrdL0No reg14OrdScore reg14C0K6OrdL0Rows 1
      (hHyp S_o0 hP_o0) ?_ ?_ reg14C0K6OrdL0Valid (by decide) reg14C0K6OrdL0Off reg14C0K6OrdL0Coeff
    · intro a ha
      by_cases hy0 : a ∈ reg14C0K6OrdYes0
      · exact hYes0 S_o0 hP_o0 hy0
      · have hcov : ∀ x ∈ reg14C0K6OrdL0Yes, x ∈ reg14C0K6OrdYes0 ∨ x ∈ ([65,67,69,71,73,75,77,79,81,83,85,87,89,91,93,97,99,101,103,105,107,109,113,115,117,121] : List ℕ) := by decide
        have hex : a ∈ ([65,67,69,71,73,75,77,79,81,83,85,87,89,91,93,97,99,101,103,105,107,109,113,115,117,121] : List ℕ) := (hcov a ha).resolve_left hy0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
        rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact h_65_in
        · exact h_u_0_67
        · exact h_u_0_69
        · exact h_u_0_71
        · exact h_u_0_73
        · exact h_u_0_75
        · exact h_u_0_77
        · exact h_u_0_79
        · exact h_u_0_81
        · exact h_u_0_83
        · exact h_u_0_85
        · exact h_u_0_87
        · exact h_u_0_89
        · exact h_u_0_91
        · exact h_u_0_93
        · exact h_u_0_97
        · exact h_u_0_99
        · exact h_u_0_101
        · exact h_u_0_103
        · exact h_u_0_105
        · exact h_u_0_107
        · exact h_u_0_109
        · exact h_u_0_113
        · exact h_u_0_115
        · exact h_u_0_117
        · exact h_u_0_121
    · intro a ha aS
      have hsub : ∀ x ∈ reg14C0K6OrdL0No, x ∈ reg14C0K6OrdNo0 := by decide
      exact disjoint_left.mp (hNo0 S_o0 hP_o0) (hsub a ha) aS
  · have hDisjOrb0 : Disjoint reg14C0K6OrdOrb0 S := by
      refine disjoint_left.mpr (fun x hx hS => h_orb0 ⟨x, hx, hS⟩)
    refine reg14_linear_certificate 0 6 S reg14C0K6OrdL1Yes reg14C0K6OrdL1No reg14OrdScore reg14C0K6OrdL1Rows 20
      (hHyp S hP) ?_ ?_ reg14C0K6OrdL1Valid (by decide) reg14C0K6OrdL1Off reg14C0K6OrdL1Coeff
    · intro a ha
      have hsub : ∀ x ∈ reg14C0K6OrdL1Yes, x ∈ reg14C0K6OrdYes0 := by decide
      exact hYes0 S hP (hsub a ha)
    · intro a ha aS
      by_cases hn0 : a ∈ reg14C0K6OrdNo0
      · exact disjoint_left.mp (hNo0 S hP) hn0 aS
      · by_cases horb0 : a ∈ reg14C0K6OrdOrb0
        · exact disjoint_left.mp hDisjOrb0 horb0 aS
        · exfalso
          have hcov : ∀ x ∈ reg14C0K6OrdL1No, x ∈ reg14C0K6OrdNo0 ∨ x ∈ reg14C0K6OrdOrb0 := by decide
          have hm := hcov a ha; tauto

def reg14C0K6IntYes0 : Finset ℕ := {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,95,111,119,123,125,126,127}
def reg14C0K6IntNo0 : Finset ℕ := {0,64}
private def reg14C0K6IntOrb0 : Finset ℕ := {65,66,68,72,80,96}
private theorem reg14C0K6IntOrb0_spec :
    ∀ x ∈ reg14C0K6IntOrb0, x < 128 ∧ popIn 6 x = 1 ∧ popOut 6 x = 1 := by decide
private def reg14C0K6IntL0Yes : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,69,71,73,75,77,79,81,83,85,87,89,91,93,95,97,99,101,103,105,107,109,111,113,115,117,119,121,123,125,126,127]
private def reg14C0K6IntL0No : List ℕ := [0,64]
private def reg14C0K6IntL0Rows : List (Reg14MaskRow×ℕ) := [
  (.join 2 88,1),(.join 2 104,1),(.join 6 88,2),(.join 6 104,6),(.join 10 112,1),
  (.join 18 68,1),(.join 18 100,7),(.join 22 96,6),(.join 24 98,4),(.join 28 66,11),
  (.join 28 96,3),(.join 34 68,1),(.join 34 76,6),(.join 36 80,1),(.join 40 70,1),
  (.join 40 84,7),(.join 44 80,3),(.join 68 74,1),(.join 68 88,1),(.join 74 112,6),
  (.join 76 96,1),(.join 80 98,1),(.join 88 96,1),(.join 88 98,2),(.absent 0,7),
  (.upper 1,11),(.upper 2,9),(.upper 3,11),(.upper 4,11),(.upper 5,11),
  (.upper 6,3),(.upper 7,7),(.upper 8,11),(.upper 9,11),(.upper 10,10),
  (.upper 11,7),(.upper 12,11),(.upper 13,7),(.upper 14,7),(.present 15,1),
  (.upper 16,11),(.upper 17,11),(.upper 18,3),(.upper 19,7),(.upper 20,11),
  (.upper 21,7),(.upper 22,1),(.present 23,1),(.upper 24,7),(.upper 25,7),
  (.upper 26,7),(.present 27,1),(.present 28,7),(.present 29,1),(.present 30,1),
  (.present 31,13),(.upper 32,11),(.upper 33,11),(.upper 34,4),(.upper 35,7),
  (.upper 36,10),(.upper 37,7),(.upper 38,7),(.present 39,1),(.upper 40,3),
  (.upper 41,7),(.upper 42,7),(.present 43,1),(.upper 44,4),(.present 45,1),
  (.present 46,1),(.present 47,13),(.upper 48,11),(.upper 49,7),(.upper 50,7),
  (.present 51,1),(.upper 52,7),(.present 53,1),(.present 54,1),(.present 55,13),
  (.upper 56,7),(.present 57,1),(.present 58,1),(.present 59,13),(.present 60,1),
  (.present 61,13),(.present 62,13),(.present 63,29),(.absent 64,11),(.upper 65,11),
  (.upper 67,7),(.upper 68,7),(.upper 69,7),(.upper 70,6),(.present 71,1),
  (.upper 72,11),(.upper 73,7),(.present 75,1),(.present 77,1),(.present 79,13),
  (.upper 80,6),(.upper 81,7),(.upper 82,7),(.present 83,1),(.present 85,1),
  (.present 87,13),(.present 89,1),(.present 91,13),(.present 93,13),(.present 95,29),
  (.upper 97,7),(.present 99,1),(.present 101,1),(.present 103,13),(.present 105,1),
  (.present 107,13),(.present 109,13),(.present 111,29),(.present 113,1),(.present 115,13),
  (.present 117,13),(.present 119,29),(.present 121,13),(.present 123,29),(.present 125,29),
  (.present 126,29),(.present 127,49)
]
private theorem reg14C0K6IntL0Valid : checkReg14Valid 0 6 reg14C0K6IntL0Yes reg14C0K6IntL0No reg14C0K6IntL0Rows = true := by decide
private theorem reg14C0K6IntL0Off : reg14CertOffset reg14C0K6IntL0Rows<(1:ℤ) := by decide
private theorem reg14C0K6IntL0Coeff : checkReg14Coeff reg14C0K6IntL0Rows 1 reg14IntScore 128 = true := by decide
private def reg14C0K6IntL1Yes : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,95,111,119,123,125,126,127]
private def reg14C0K6IntL1No : List ℕ := [0,64,65,66,68,72,80,96]
private def reg14C0K6IntL1Rows : List (Reg14MaskRow×ℕ) := [
  (.join 1 114,1),(.join 2 105,1),(.join 2 120,1),(.join 3 76,7),(.join 3 84,7),
  (.join 3 100,3),(.join 3 104,7),(.join 3 112,4),(.join 8 85,2),(.join 8 102,2),
  (.join 8 116,1),(.join 12 67,1),(.join 12 81,7),(.join 12 82,3),(.join 12 97,7),
  (.join 12 98,3),(.join 12 112,3),(.join 16 99,1),(.join 16 101,1),(.join 16 106,2),
  (.join 16 108,2),(.join 17 70,2),(.join 17 74,7),(.join 17 100,2),(.join 18 100,2),
  (.join 20 98,4),(.join 24 67,2),(.join 24 70,5),(.join 32 71,3),(.join 32 75,2),
  (.join 32 77,3),(.join 32 78,4),(.join 32 83,1),(.join 32 86,3),(.join 32 89,1),
  (.join 32 90,2),(.join 32 92,3),(.join 33 82,4),(.join 33 88,2),(.join 34 88,5),
  (.join 36 67,4),(.join 48 69,7),(.join 48 70,1),(.join 48 73,7),(.xy45 6 1,1),
  (.xy45 6 2,2),(.xy45 6 3,1),(.xy45 6 4,1),(.absent 0,7),(.upper 1,10),
  (.upper 2,9),(.present 3,17),(.upper 4,11),(.upper 5,11),(.upper 6,11),
  (.upper 7,7),(.upper 8,6),(.upper 9,11),(.upper 10,11),(.upper 11,7),
  (.present 12,13),(.upper 13,7),(.upper 14,7),(.present 15,1),(.upper 16,5),
  (.upper 18,9),(.upper 19,7),(.upper 20,7),(.upper 21,7),(.upper 22,7),
  (.present 23,1),(.upper 24,4),(.upper 25,7),(.upper 26,7),(.present 27,1),
  (.upper 28,7),(.present 29,1),(.present 30,1),(.present 31,13),(.present 32,11),
  (.upper 33,5),(.upper 34,6),(.upper 35,7),(.upper 36,7),(.upper 37,7),
  (.upper 38,7),(.present 39,1),(.upper 40,11),(.upper 41,7),(.upper 42,7),
  (.present 43,1),(.upper 44,7),(.present 45,1),(.present 46,1),(.present 47,13),
  (.present 48,4),(.upper 49,7),(.upper 50,7),(.present 51,1),(.upper 52,7),
  (.present 53,1),(.present 54,1),(.present 55,13),(.upper 56,7),(.present 57,1),
  (.present 58,1),(.present 59,13),(.present 60,1),(.present 61,13),(.present 62,13),
  (.present 63,29),(.absent 64,11),(.absent 65,11),(.absent 66,11),(.absent 68,11),
  (.lower 70,1),(.lower 71,1),(.absent 72,11),(.lower 75,1),(.lower 77,1),
  (.lower 78,1),(.lower 79,1),(.absent 80,11),(.lower 91,1),(.present 95,29),
  (.absent 96,11),(.lower 99,1),(.lower 105,1),(.lower 106,1),(.lower 107,1),
  (.present 111,29),(.upper 116,1),(.upper 118,1),(.present 119,29),(.lower 121,1),
  (.present 123,29),(.present 125,29),(.present 126,29),(.present 127,49)
]
private theorem reg14C0K6IntL1Valid : checkReg14Valid 0 6 reg14C0K6IntL1Yes reg14C0K6IntL1No reg14C0K6IntL1Rows = true := by decide
private theorem reg14C0K6IntL1Off : reg14CertOffset reg14C0K6IntL1Rows<(1:ℤ) := by decide
private theorem reg14C0K6IntL1Coeff : checkReg14Coeff reg14C0K6IntL1Rows 1 reg14IntScore 128 = true := by decide
theorem reg14_c0_k6_int
    (P : Finset ℕ → Prop)
    (hHyp : ∀ S, P S → Reg14MaskHyp 0 6 S)
    (hYes0 : ∀ S, P S → reg14C0K6IntYes0 ⊆ S)
    (hNo0 : ∀ S, P S → Disjoint reg14C0K6IntNo0 S)
    (hSym : ∀ (S : Finset ℕ) (p : Equiv.Perm (Fin 7)),
      (∀ i : Fin 7, (p i).val < 6 ↔ i.val < 6) →
      P S → P (S.image (maskPerm7 p)) ∧
        (∑ a ∈ S.image (maskPerm7 p), reg14IntScore a) = ∑ a ∈ S, reg14IntScore a)
    (S : Finset ℕ) (hP : P S) :
    0 ≤ ∑ a ∈ S, reg14IntScore a := by
  have _ := hSym
  by_cases h_orb0 : ∃ x ∈ reg14C0K6IntOrb0, x ∈ S
  · obtain ⟨x, hxOrb, hxS⟩ := h_orb0
    have hxSpec := reg14C0K6IntOrb0_spec x hxOrb
    have hbSpec : 65 < 128 ∧ popIn 6 65 = 1 ∧ popOut 6 65 = 1 := by decide
    obtain ⟨p, hp, hpx⟩ := exists_block_perm 6 x 65 hxSpec.1 hbSpec.1 (hxSpec.2.1.trans hbSpec.2.1.symm) (hxSpec.2.2.trans hbSpec.2.2.symm)
    obtain ⟨hP_o0, hEqSum⟩ := hSym S p hp hP
    rw [← hEqSum]
    let S_o0 := S.image (maskPerm7 p)
    change 0 ≤ ∑ a ∈ S_o0, reg14IntScore a
    have h_65_in : 65 ∈ S_o0 := hpx ▸ mem_image_of_mem (maskPerm7 p) hxS
    have h_u_0_67 : 67 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 2 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_69 : 69 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 4 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_71 : 71 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 6 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_73 : 73 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 8 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_75 : 75 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 10 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_77 : 77 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 12 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_79 : 79 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 14 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_81 : 81 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 16 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_83 : 83 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 18 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_85 : 85 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 20 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_87 : 87 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 22 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_89 : 89 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 24 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_91 : 91 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 26 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_93 : 93 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 28 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_97 : 97 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 32 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_99 : 99 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 34 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_101 : 101 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 36 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_103 : 103 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 38 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_105 : 105 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 40 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_107 : 107 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 42 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_109 : 109 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 44 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_113 : 113 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 48 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_115 : 115 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 50 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_117 : 117 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 52 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    have h_u_0_121 : 121 ∈ S_o0 := (hHyp S_o0 hP_o0).cl 56 (hYes0 S_o0 hP_o0 (by decide)) 65 h_65_in
    refine reg14_linear_certificate 0 6 S_o0 reg14C0K6IntL0Yes reg14C0K6IntL0No reg14IntScore reg14C0K6IntL0Rows 1
      (hHyp S_o0 hP_o0) ?_ ?_ reg14C0K6IntL0Valid (by decide) reg14C0K6IntL0Off reg14C0K6IntL0Coeff
    · intro a ha
      by_cases hy0 : a ∈ reg14C0K6IntYes0
      · exact hYes0 S_o0 hP_o0 hy0
      · have hcov : ∀ x ∈ reg14C0K6IntL0Yes, x ∈ reg14C0K6IntYes0 ∨ x ∈ ([65,67,69,71,73,75,77,79,81,83,85,87,89,91,93,97,99,101,103,105,107,109,113,115,117,121] : List ℕ) := by decide
        have hex : a ∈ ([65,67,69,71,73,75,77,79,81,83,85,87,89,91,93,97,99,101,103,105,107,109,113,115,117,121] : List ℕ) := (hcov a ha).resolve_left hy0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hex
        rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact h_65_in
        · exact h_u_0_67
        · exact h_u_0_69
        · exact h_u_0_71
        · exact h_u_0_73
        · exact h_u_0_75
        · exact h_u_0_77
        · exact h_u_0_79
        · exact h_u_0_81
        · exact h_u_0_83
        · exact h_u_0_85
        · exact h_u_0_87
        · exact h_u_0_89
        · exact h_u_0_91
        · exact h_u_0_93
        · exact h_u_0_97
        · exact h_u_0_99
        · exact h_u_0_101
        · exact h_u_0_103
        · exact h_u_0_105
        · exact h_u_0_107
        · exact h_u_0_109
        · exact h_u_0_113
        · exact h_u_0_115
        · exact h_u_0_117
        · exact h_u_0_121
    · intro a ha aS
      have hsub : ∀ x ∈ reg14C0K6IntL0No, x ∈ reg14C0K6IntNo0 := by decide
      exact disjoint_left.mp (hNo0 S_o0 hP_o0) (hsub a ha) aS
  · have hDisjOrb0 : Disjoint reg14C0K6IntOrb0 S := by
      refine disjoint_left.mpr (fun x hx hS => h_orb0 ⟨x, hx, hS⟩)
    refine reg14_linear_certificate 0 6 S reg14C0K6IntL1Yes reg14C0K6IntL1No reg14IntScore reg14C0K6IntL1Rows 1
      (hHyp S hP) ?_ ?_ reg14C0K6IntL1Valid (by decide) reg14C0K6IntL1Off reg14C0K6IntL1Coeff
    · intro a ha
      have hsub : ∀ x ∈ reg14C0K6IntL1Yes, x ∈ reg14C0K6IntYes0 := by decide
      exact hYes0 S hP (hsub a ha)
    · intro a ha aS
      by_cases hn0 : a ∈ reg14C0K6IntNo0
      · exact disjoint_left.mp (hNo0 S hP) hn0 aS
      · by_cases horb0 : a ∈ reg14C0K6IntOrb0
        · exact disjoint_left.mp hDisjOrb0 horb0 aS
        · exfalso
          have hcov : ∀ x ∈ reg14C0K6IntL1No, x ∈ reg14C0K6IntNo0 ∨ x ∈ reg14C0K6IntOrb0 := by decide
          have hm := hcov a ha; tauto

#print axioms reg14_c0_k0_ord
#print axioms reg14_c0_k0_int
#print axioms reg14_c0_k1_ord
#print axioms reg14_c0_k1_int
#print axioms reg14_c0_k2_ord
#print axioms reg14_c0_k2_int
#print axioms reg14_c0_k3_ord
#print axioms reg14_c0_k3_int
#print axioms reg14_c0_k4_ord
#print axioms reg14_c0_k4_int
#print axioms reg14_c0_k5_ord
#print axioms reg14_c0_k5_int
#print axioms reg14_c0_k6_ord
#print axioms reg14_c0_k6_int
end UnionClosedBoundary
