import EightTwoExitOriginFacts
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace CubicAttachment.EightTwoExit
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false
theorem originSat240 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 240)=true := by
  by_contra bad
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e9 : x w 9=true := bit_fixed w 9 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.2.1
  simp [k5,k6, e1, e2, e5, e6, e9, e10] at S

theorem originSat241 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 241)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have dv := h.2.2.2.2.1
  have E : (d4 w).toNat=2 ∨ (d4 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN4] at E
  simp only [bitN, e0, e12, e13, e14, if_true, if_false] at E
  have q4 : (if x w 4 then (1:ℕ) else 0)≤1 := bitN_le w 4
  have q8 : (if x w 8 then (1:ℕ) else 0)≤1 := bitN_le w 8
  omega

theorem originSat242 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 242)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e2, e3, e4, e7, e8, e9, e10, e13, e15, e16, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q17 : (if x w 17 then (1:ℕ) else 0)≤1 := bitN_le w 17
  omega

theorem originSat243 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 243)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e2, e3, e4, e7, e8, e9, e10, e12, e15, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat244 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 244)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e1, e2, e4, e7, e8, e9, e10, e15, e16, e17, if_true, if_false] at E
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  omega

theorem originSat245 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 245)=true := by
  by_contra bad
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have e17 : x w 17=true := bit_fixed w 17 true bad (by decide)
  have dv := h.2.2.2.2.2.2.2.1
  have E : (d7 w).toNat=2 ∨ (d7 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN7] at E
  simp only [bitN, e3, e11, e16, e17, if_true, if_false] at E
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  omega

theorem originSat246 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 246)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e17 : x w 17=true := bit_fixed w 17 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have eq : w=145513#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat247 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 247)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e2, e4, e7, e8, e9, e10, e13, e14, e15, e16, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q17 : (if x w 17 then (1:ℕ) else 0)≤1 := bitN_le w 17
  omega

theorem originSat248 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 248)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have e17 : x w 17=true := bit_fixed w 17 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have eq : w=211041#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat249 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 249)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e2, e3, e4, e7, e8, e9, e10, e14, e15, e16, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q17 : (if x w 17 then (1:ℕ) else 0)≤1 := bitN_le w 17
  omega

theorem originSat250 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 250)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e2, e3, e4, e7, e8, e9, e10, e13, e14, e15, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  have q17 : (if x w 17 then (1:ℕ) else 0)≤1 := bitN_le w 17
  omega

theorem originSat251 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 251)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=79977#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat252 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 252)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e2, e4, e7, e8, e9, e10, e14, e15, e16, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  omega

theorem originSat253 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 253)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e2, e3, e4, e7, e8, e9, e10, e14, e15, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat254 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 254)=true := by
  by_contra bad
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have dv := h.2.2.2.2.2.2.1
  have E : (d6 w).toNat=2 ∨ (d6 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN6] at E
  simp only [bitN, e2, e10, e13, e15, e17, if_true, if_false] at E
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  omega

theorem originSat255 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 255)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e2, e4, e7, e8, e9, e10, e12, e14, e15, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat256 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 256)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e2, e3, e4, e7, e8, e9, e10, e12, e14, e15, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  have q17 : (if x w 17 then (1:ℕ) else 0)≤1 := bitN_le w 17
  omega

theorem originSat257 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 257)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e1, e2, e4, e7, e8, e9, e10, e14, e15, e17, if_true, if_false] at E
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat258 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 258)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e1, e2, e4, e7, e8, e9, e10, e14, e15, e16, if_true, if_false] at E
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q17 : (if x w 17 then (1:ℕ) else 0)≤1 := bitN_le w 17
  omega

theorem originSat259 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 259)=true := by
  by_contra bad
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e9 : x w 9=true := bit_fixed w 9 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.2.1
  simp [k5,k6, e1, e2, e5, e6, e9, e10] at S


end CubicAttachment.EightTwoExit
