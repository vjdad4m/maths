import CardinalityEightOneSevenBoard
import CardinalityCliqueAudit

namespace UnionClosedBoundary.EightOneSeven
open Finset

def highSets (c : ℕ) : Finset ℕ := {159, c, 127, 255}

def admitted (c a : ℕ) : Prop :=
  a = 0 ∨ a ∈ highSets c ∨
    (a < 256 ∧ 3 ≤ width a ∧ width a ≤ 5 ∧ canMeet {c} a 159 = true ∧ canMeet {c} a c = true)

instance admittedDecidable (c a : ℕ) : Decidable (admitted c a) := by
  unfold admitted
  infer_instance

def forcedMembers (c : ℕ) (T : Finset ℕ) : Finset ℕ :=
  highSets c ∪ T ∪ (T ×ˢ T).image (fun p => p.1 ||| p.2)

def optionalMembers (c : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (range 256).filter (fun a =>
    (width a = 4 ∨ width a = 5) ∧ a ∉ P ∧ ∀ b ∈ P, admitted c (a ||| b))

def bitContribution (x : Fin 8) (a : ℕ) : ℤ :=
  if a.testBit x.val then width a else -(width a : ℤ)-1

def guaranteedScore (c : ℕ) (T : Finset ℕ) (x : Fin 8) : ℤ :=
  let P := forcedMembers c T
  (∑ a ∈ P, bitContribution x a) +
    (∑ a ∈ optionalMembers c P, min 0 (bitContribution x a)) - 1

def tripleAudit (c : ℕ) (T : Finset ℕ) : Bool :=
  decide ((∀ a ∈ forcedMembers c T, admitted c a) →
    ∃ x : Fin 8, 0 ≤ guaranteedScore c T x)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem leaf13_111 :
    auditCliques (canMeet {111}) (tripleAudit 111) 256 13 (lowBoard {111} 3) ∅ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem leaf13_119 :
    auditCliques (canMeet {119}) (tripleAudit 119) 256 13 (lowBoard {119} 3) ∅ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem leaf13_123 :
    auditCliques (canMeet {123}) (tripleAudit 123) 256 13 (lowBoard {123} 3) ∅ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem leaf13_125 :
    auditCliques (canMeet {125}) (tripleAudit 125) 256 13 (lowBoard {125} 3) ∅ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem leaf13_126 :
    auditCliques (canMeet {126}) (tripleAudit 126) 256 13 (lowBoard {126} 3) ∅ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem leaves13 (c : ℕ) (hc : c ∈ highBoard)
    (h : c ≠ 111 ∧ c ≠ 119 ∧ c ≠ 123 ∧ c ≠ 125 ∧ c ≠ 126) :
    auditCliques (canMeet {c}) (tripleAudit c) 256 13 (lowBoard {c} 3) ∅ = true := by
  have hdec : ∀ c ∈ highBoard, c ≠ 111 ∧ c ≠ 119 ∧ c ≠ 123 ∧ c ≠ 125 ∧ c ≠ 126 →
      auditCliques (canMeet {c}) (tripleAudit c) 256 13 (lowBoard {c} 3) ∅ = true := by
    decide +kernel
  exact hdec c hc h

theorem auditThirteen : ∀ c ∈ highBoard,
    auditCliques (canMeet {c}) (tripleAudit c) 256 13 (lowBoard {c} 3) ∅ = true := by
  intro c hc
  by_cases h111 : c = 111
  · subst c; exact leaf13_111
  by_cases h119 : c = 119
  · subst c; exact leaf13_119
  by_cases h123 : c = 123
  · subst c; exact leaf13_123
  by_cases h125 : c = 125
  · subst c; exact leaf13_125
  by_cases h126 : c = 126
  · subst c; exact leaf13_126
  exact leaves13 c hc ⟨h111,h119,h123,h125,h126⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem leaf14_111 :
    auditCliques (canMeet {111}) (tripleAudit 111) 256 14 (lowBoard {111} 3) ∅ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem leaf14_119 :
    auditCliques (canMeet {119}) (tripleAudit 119) 256 14 (lowBoard {119} 3) ∅ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem leaf14_123 :
    auditCliques (canMeet {123}) (tripleAudit 123) 256 14 (lowBoard {123} 3) ∅ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem leaf14_125 :
    auditCliques (canMeet {125}) (tripleAudit 125) 256 14 (lowBoard {125} 3) ∅ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem leaf14_126 :
    auditCliques (canMeet {126}) (tripleAudit 126) 256 14 (lowBoard {126} 3) ∅ = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem leaves14 (c : ℕ) (hc : c ∈ highBoard)
    (h : c ≠ 111 ∧ c ≠ 119 ∧ c ≠ 123 ∧ c ≠ 125 ∧ c ≠ 126) :
    auditCliques (canMeet {c}) (tripleAudit c) 256 14 (lowBoard {c} 3) ∅ = true := by
  have hdec : ∀ c ∈ highBoard, c ≠ 111 ∧ c ≠ 119 ∧ c ≠ 123 ∧ c ≠ 125 ∧ c ≠ 126 →
      auditCliques (canMeet {c}) (tripleAudit c) 256 14 (lowBoard {c} 3) ∅ = true := by
    decide +kernel
  exact hdec c hc h

theorem auditFourteen : ∀ c ∈ highBoard,
    auditCliques (canMeet {c}) (tripleAudit c) 256 14 (lowBoard {c} 3) ∅ = true := by
  intro c hc
  by_cases h111 : c = 111
  · subst c; exact leaf14_111
  by_cases h119 : c = 119
  · subst c; exact leaf14_119
  by_cases h123 : c = 123
  · subst c; exact leaf14_123
  by_cases h125 : c = 125
  · subst c; exact leaf14_125
  by_cases h126 : c = 126
  · subst c; exact leaf14_126
  exact leaves14 c hc ⟨h111,h119,h123,h125,h126⟩

#print axioms auditThirteen
#print axioms auditFourteen
end UnionClosedBoundary.EightOneSeven
