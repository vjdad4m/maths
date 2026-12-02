import EightTwoExitOriginFacts
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace CubicAttachment.EightTwoExit
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false
theorem originSat40 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 40)=true := by
  by_contra bad
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have dv := h.2.2.2.2.2.1
  have E : (d5 w).toNat=2 ∨ (d5 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN5] at E
  simp only [bitN, e5, e9, e12, e15, e16, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  omega

theorem originSat41 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 41)=true := by
  by_contra bad
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=80070#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat42 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 42)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e3, e4, e5, e8, e9, e10, e14, e15, e16, e17, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  omega

theorem originSat43 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 43)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e3, e4, e5, e7, e8, e9, e10, e14, e15, e17, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat44 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 44)=true := by
  by_contra bad
  have e8 : x w 8=true := bit_fixed w 8 true bad (by decide)
  have e9 : x w 9=true := bit_fixed w 9 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have dv := h.2.2.2.1
  have E : (d3 w).toNat=2 ∨ (d3 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN3] at E
  simp only [bitN, e8, e9, e10, if_true, if_false] at E
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  omega

theorem originSat45 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 45)=true := by
  by_contra bad
  have e9 : x w 9=true := bit_fixed w 9 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have dv := h.2.2.2.1
  have E : (d3 w).toNat=2 ∨ (d3 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN3] at E
  simp only [bitN, e9, e10, e11, if_true, if_false] at E
  have q8 : (if x w 8 then (1:ℕ) else 0)≤1 := bitN_le w 8
  omega

theorem originSat46 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 46)=true := by
  by_contra bad
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e9 : x w 9=true := bit_fixed w 9 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.2.1
  simp [k5,k6, e1, e2, e5, e6, e9, e10] at S

theorem originSat47 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 47)=true := by
  by_contra bad
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e11 : x w 11=false := bit_fixed w 11 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.2.2.1
  simp [k6,k7, e2, e3, e6, e7, e10, e11] at S

theorem originSat48 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 48)=true := by
  by_contra bad
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e11 : x w 11=false := bit_fixed w 11 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.2.2.1
  simp [k6,k7, e2, e3, e6, e7, e10, e11] at S

theorem originSat49 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 49)=true := by
  by_contra bad
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e9 : x w 9=true := bit_fixed w 9 true bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.2.1
  simp [k5,k6, e1, e2, e5, e6, e9, e10] at S

theorem originSat50 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 50)=true := by
  by_contra bad
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e9 : x w 9=true := bit_fixed w 9 true bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.2.1
  simp [k5,k6, e1, e2, e5, e6, e9, e10] at S

theorem originSat51 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 51)=true := by
  by_contra bad
  have e4 : x w 4=true := bit_fixed w 4 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨e4, e5, e12⟩

theorem originSat52 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 52)=true := by
  by_contra bad
  have e4 : x w 4=true := bit_fixed w 4 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have dv := h.2.2.1
  have E : (d2 w).toNat=2 ∨ (d2 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN2] at E
  simp only [bitN, e4, e5, e7, if_true, if_false] at E
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  omega

theorem originSat53 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 53)=true := by
  by_contra bad
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e4 : x w 4=true := bit_fixed w 4 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e8 : x w 8=true := bit_fixed w 8 true bad (by decide)
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.1
  simp [k4,k5, e0, e1, e4, e5, e8, e9] at S

theorem originSat54 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 54)=true := by
  by_contra bad
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.2.2.1
  simp [k6,k7, e2, e3, e6, e7, e10, e11] at S

theorem originSat55 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 55)=true := by
  by_contra bad
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.2.1
  simp [k5,k6, e1, e2, e5, e6, e9, e10] at S

theorem originSat56 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 56)=true := by
  by_contra bad
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨e5, e7, e16⟩

theorem originSat57 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 57)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e11 : x w 11=false := bit_fixed w 11 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e3, e4, e5, e6, e8, e9, e11, e12, e15, e17, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat58 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 58)=true := by
  by_contra bad
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e17 : x w 17=true := bit_fixed w 17 true bad (by decide)
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨e10, e11, e17⟩

theorem originSat59 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 59)=true := by
  by_contra bad
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e2, e5, e7, e10, e11, e12, e13, e14, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q4 : (if x w 4 then (1:ℕ) else 0)≤1 := bitN_le w 4
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q8 : (if x w 8 then (1:ℕ) else 0)≤1 := bitN_le w 8
  have q9 : (if x w 9 then (1:ℕ) else 0)≤1 := bitN_le w 9
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  have q17 : (if x w 17 then (1:ℕ) else 0)≤1 := bitN_le w 17
  omega


end CubicAttachment.EightTwoExit
