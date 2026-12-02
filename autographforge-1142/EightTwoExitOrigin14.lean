import EightTwoExitOriginFacts
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace CubicAttachment.EightTwoExit
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false
theorem originSat280 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 280)=true := by
  by_contra bad
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e9 : x w 9=true := bit_fixed w 9 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.2.1
  simp [k5,k6, e1, e2, e5, e6, e9, e10] at S

theorem originSat281 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 281)=true := by
  by_contra bad
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e9 : x w 9=true := bit_fixed w 9 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.2.1
  simp [k5,k6, e1, e2, e5, e6, e9, e10] at S

theorem originSat282 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 282)=true := by
  by_contra bad
  have e9 : x w 9=true := bit_fixed w 9 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.2.1
  simp [k5,k6, e1, e2, e5, e6, e9, e10] at S

theorem originSat283 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 283)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e4 : x w 4=true := bit_fixed w 4 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have dv := h.2.2.2.2.1
  have E : (d4 w).toNat=2 ∨ (d4 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN4] at E
  simp only [bitN, e0, e4, e12, e14, if_true, if_false] at E
  have q8 : (if x w 8 then (1:ℕ) else 0)≤1 := bitN_le w 8
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  omega

theorem originSat284 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 284)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e4 : x w 4=true := bit_fixed w 4 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.1
  simp [k4,k5, e0, e1, e4, e5, e8, e9] at S

theorem originSat285 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 285)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e8 : x w 8=true := bit_fixed w 8 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have dv := h.2.2.2.2.1
  have E : (d4 w).toNat=2 ∨ (d4 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN4] at E
  simp only [bitN, e0, e8, e12, e14, if_true, if_false] at E
  have q4 : (if x w 4 then (1:ℕ) else 0)≤1 := bitN_le w 4
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  omega

theorem originSat286 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 286)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e8 : x w 8=true := bit_fixed w 8 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have dv := h.2.2.2.2.1
  have E : (d4 w).toNat=2 ∨ (d4 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN4] at E
  simp only [bitN, e0, e8, e13, e14, if_true, if_false] at E
  have q4 : (if x w 4 then (1:ℕ) else 0)≤1 := bitN_le w 4
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  omega

theorem originSat287 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 287)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have e15 : x w 15=true := bit_fixed w 15 true bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e2, e5, e7, e10, e11, e12, e14, e15, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q4 : (if x w 4 then (1:ℕ) else 0)≤1 := bitN_le w 4
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q8 : (if x w 8 then (1:ℕ) else 0)≤1 := bitN_le w 8
  have q9 : (if x w 9 then (1:ℕ) else 0)≤1 := bitN_le w 9
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  have q17 : (if x w 17 then (1:ℕ) else 0)≤1 := bitN_le w 17
  omega

theorem originSat288 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 288)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=23717#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat289 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 289)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have e15 : x w 15=true := bit_fixed w 15 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=52389#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat290 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 290)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have e15 : x w 15=true := bit_fixed w 15 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=56481#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat291 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 291)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have e15 : x w 15=true := bit_fixed w 15 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=60577#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat292 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 292)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e2, e3, e4, e6, e8, e9, e12, e13, e16, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  omega

theorem originSat293 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 293)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e2, e3, e4, e6, e7, e8, e9, e13, e16, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  omega

theorem originSat294 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 294)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have e15 : x w 15=true := bit_fixed w 15 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=125985#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat295 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 295)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e2, e3, e4, e6, e7, e8, e9, e12, e16, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  omega

theorem originSat296 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 296)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e2, e3, e4, e6, e7, e8, e9, e12, e13, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat297 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 297)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e2, e3, e4, e6, e7, e8, e9, e12, e15, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat298 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 298)=true := by
  by_contra bad
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.2.1
  simp [k5,k6, e1, e2, e5, e6, e9, e10] at S

theorem originSat299 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 299)=true := by
  by_contra bad
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.2.1
  simp [k5,k6, e1, e2, e5, e6, e9, e10] at S


end CubicAttachment.EightTwoExit
