import EightTwoExitOriginFacts
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace CubicAttachment.EightTwoExit
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false
theorem originSat320 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 320)=true := by
  by_contra bad
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have dv := h.2.2.2.2.2.2.2.1
  have E : (d7 w).toNat=2 ∨ (d7 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN7] at E
  simp only [bitN, e3, e7, e14, e16, if_true, if_false] at E
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q17 : (if x w 17 then (1:ℕ) else 0)≤1 := bitN_le w 17
  omega

theorem originSat321 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 321)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e1, e3, e4, e5, e6, e8, e9, e10, e12, e17, if_true, if_false] at E
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat322 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 322)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e1, e3, e4, e5, e6, e8, e9, e13, e16, e17, if_true, if_false] at E
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  omega

theorem originSat323 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 323)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e11 : x w 11=false := bit_fixed w 11 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e1, e4, e5, e6, e8, e9, e11, e13, e16, e17, if_true, if_false] at E
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  omega

theorem originSat324 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 324)=true := by
  by_contra bad
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=15532#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat325 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 325)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e1, e3, e4, e6, e8, e9, e14, e15, e16, e17, if_true, if_false] at E
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  omega

theorem originSat326 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 326)=true := by
  by_contra bad
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=80940#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat327 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 327)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e1, e4, e6, e7, e8, e9, e14, e15, e16, e17, if_true, if_false] at E
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  omega

theorem originSat328 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 328)=true := by
  by_contra bad
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e4 : x w 4=true := bit_fixed w 4 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=76860#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat329 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 329)=true := by
  by_contra bad
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e11 : x w 11=false := bit_fixed w 11 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have dv := h.2.2.2.2.2.2.2.1
  have E : (d7 w).toNat=2 ∨ (d7 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN7] at E
  simp only [bitN, e3, e7, e11, e14, e17, if_true, if_false] at E
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat330 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 330)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e15 : x w 15=true := bit_fixed w 15 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=40101#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat331 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 331)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e3, e4, e6, e8, e9, e13, e14, e15, e16, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  omega

theorem originSat332 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 332)=true := by
  by_contra bad
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e4 : x w 4=true := bit_fixed w 4 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e15 : x w 15=true := bit_fixed w 15 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=109624#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat333 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 333)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e1, e2, e6, e7, e8, e9, e12, e14, e16, e17, if_true, if_false] at E
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q4 : (if x w 4 then (1:ℕ) else 0)≤1 := bitN_le w 4
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  omega

theorem originSat334 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 334)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e1, e2, e6, e7, e8, e9, e12, e14, e15, e17, if_true, if_false] at E
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q4 : (if x w 4 then (1:ℕ) else 0)≤1 := bitN_le w 4
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat335 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 335)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=15529#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat336 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 336)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e1, e2, e4, e6, e8, e9, e14, e15, e16, e17, if_true, if_false] at E
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  omega

theorem originSat337 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 337)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e15 : x w 15=true := bit_fixed w 15 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=40105#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat338 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 338)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e15 : x w 15=true := bit_fixed w 15 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=44201#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat339 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 339)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=80937#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto


end CubicAttachment.EightTwoExit
