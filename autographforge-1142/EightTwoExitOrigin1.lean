import EightTwoExitOriginFacts
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace CubicAttachment.EightTwoExit
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false
theorem originSat20 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 20)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e3, e4, e7, e8, e9, e10, e12, e15, e16, e17, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  omega

theorem originSat21 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 21)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have dv := h.2.2.2.2.1
  have E : (d4 w).toNat=2 ∨ (d4 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN4] at E
  simp only [bitN, e0, e4, e8, e12, e13, if_true, if_false] at E
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  omega

theorem originSat22 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 22)=true := by
  by_contra bad
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have dv := h.2.2.2.2.2.1
  have E : (d5 w).toNat=2 ∨ (d5 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN5] at E
  simp only [bitN, e1, e5, e12, e16, if_true, if_false] at E
  have q9 : (if x w 9 then (1:ℕ) else 0)≤1 := bitN_le w 9
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  omega

theorem originSat23 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 23)=true := by
  by_contra bad
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e17 : x w 17=true := bit_fixed w 17 true bad (by decide)
  have dv := h.2.2.2.2.2.2.1
  have E : (d6 w).toNat=2 ∨ (d6 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN6] at E
  simp only [bitN, e2, e6, e13, e17, if_true, if_false] at E
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  omega

theorem originSat24 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 24)=true := by
  by_contra bad
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have dv := h.2.2.2.2.2.2.2.1
  have E : (d7 w).toNat=2 ∨ (d7 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN7] at E
  simp only [bitN, e3, e7, e14, e16, e17, if_true, if_false] at E
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  omega

theorem originSat25 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 25)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have dv := h.2.2.2.2.1
  have E : (d4 w).toNat=2 ∨ (d4 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN4] at E
  simp only [bitN, e0, e4, e8, e13, e14, if_true, if_false] at E
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  omega

theorem originSat26 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 26)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have dv := h.2.2.2.2.1
  have E : (d4 w).toNat=2 ∨ (d4 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN4] at E
  simp only [bitN, e0, e4, e8, e12, e14, if_true, if_false] at E
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  omega

theorem originSat27 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 27)=true := by
  by_contra bad
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e11 : x w 11=false := bit_fixed w 11 false bad (by decide)
  have dv := h.2.2.2.1
  have E : (d3 w).toNat=2 ∨ (d3 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN3] at E
  simp only [bitN, e8, e9, e10, e11, if_true, if_false] at E
  omega

theorem originSat28 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 28)=true := by
  by_contra bad
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e9 : x w 9=true := bit_fixed w 9 true bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.2.1
  simp [k5,k6, e1, e2, e5, e6, e9, e10] at S

theorem originSat29 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 29)=true := by
  by_contra bad
  have e4 : x w 4=true := bit_fixed w 4 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨e4, e6, e13⟩

theorem originSat30 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 30)=true := by
  by_contra bad
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e4 : x w 4=true := bit_fixed w 4 true bad (by decide)
  have e8 : x w 8=true := bit_fixed w 8 true bad (by decide)
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.1
  simp [k4,k5, e0, e1, e4, e5, e8, e9] at S

theorem originSat31 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 31)=true := by
  by_contra bad
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e4 : x w 4=true := bit_fixed w 4 true bad (by decide)
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.1
  simp [k4,k5, e0, e1, e4, e5, e8, e9] at S

theorem originSat32 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 32)=true := by
  by_contra bad
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e8 : x w 8=true := bit_fixed w 8 true bad (by decide)
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.1
  simp [k4,k5, e0, e1, e4, e5, e8, e9] at S

theorem originSat33 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 33)=true := by
  by_contra bad
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e17 : x w 17=true := bit_fixed w 17 true bad (by decide)
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨e6, e7, e17⟩

theorem originSat34 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 34)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e3, e4, e5, e7, e8, e9, e10, e13, e15, e16, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q17 : (if x w 17 then (1:ℕ) else 0)≤1 := bitN_le w 17
  omega

theorem originSat35 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 35)=true := by
  by_contra bad
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=30918#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat36 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 36)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e3, e4, e5, e8, e9, e10, e13, e15, e16, e17, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  omega

theorem originSat37 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 37)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e3, e4, e5, e7, e8, e9, e10, e15, e16, e17, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  omega

theorem originSat38 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 38)=true := by
  by_contra bad
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have dv := h.2.2.2.2.2.2.2.1
  have E : (d7 w).toNat=2 ∨ (d7 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN7] at E
  simp only [bitN, e7, e11, e14, e16, if_true, if_false] at E
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q17 : (if x w 17 then (1:ℕ) else 0)≤1 := bitN_le w 17
  omega

theorem originSat39 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 39)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e3, e4, e5, e7, e8, e9, e10, e12, e15, e17, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega


end CubicAttachment.EightTwoExit
