import EightTwoExitOriginFacts
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace CubicAttachment.EightTwoExit
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false
theorem originSat180 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 180)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e2, e3, e4, e5, e7, e8, e9, e10, e12, e17, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat181 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 181)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e2, e3, e4, e5, e8, e9, e10, e12, e16, e17, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  omega

theorem originSat182 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 182)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e2, e3, e4, e5, e6, e8, e9, e15, e16, e17, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  omega

theorem originSat183 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 183)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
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
  simp only [bitN, e0, e2, e3, e4, e5, e6, e8, e9, e13, e16, e17, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  omega

theorem originSat184 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 184)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e2, e3, e4, e5, e6, e8, e9, e12, e16, e17, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  omega

theorem originSat185 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 185)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=76995#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat186 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 186)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e15 : x w 15=true := bit_fixed w 15 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=108739#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat187 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 187)=true := by
  by_contra bad
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e2, e3, e4, e5, e8, e9, e10, e12, e14, e16, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  omega

theorem originSat188 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 188)=true := by
  by_contra bad
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e2, e3, e4, e5, e8, e9, e10, e12, e14, e15, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat189 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 189)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e4 : x w 4=true := bit_fixed w 4 true bad (by decide)
  have e8 : x w 8=true := bit_fixed w 8 true bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.1
  simp [k4,k5, e0, e1, e4, e5, e8, e9] at S

theorem originSat190 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 190)=true := by
  by_contra bad
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e15 : x w 15=true := bit_fixed w 15 true bad (by decide)
  have e17 : x w 17=true := bit_fixed w 17 true bad (by decide)
  have dv := h.2.2.2.2.2.2.1
  have E : (d6 w).toNat=2 ∨ (d6 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN6] at E
  simp only [bitN, e6, e13, e15, e17, if_true, if_false] at E
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  omega

theorem originSat191 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 191)=true := by
  by_contra bad
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e2, e3, e4, e5, e7, e8, e9, e10, e12, e14, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat192 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 192)=true := by
  by_contra bad
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e2, e3, e4, e5, e7, e8, e9, e10, e12, e14, e15, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  have q17 : (if x w 17 then (1:ℕ) else 0)≤1 := bitN_le w 17
  omega

theorem originSat193 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 193)=true := by
  by_contra bad
  have e15 : x w 15=true := bit_fixed w 15 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have e17 : x w 17=true := bit_fixed w 17 true bad (by decide)
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨e15, e16, e17⟩

theorem originSat194 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 194)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e15 : x w 15=true := bit_fixed w 15 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=109699#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat195 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 195)=true := by
  by_contra bad
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e2, e3, e4, e5, e6, e8, e9, e12, e14, e16, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q15 : (if x w 15 then (1:ℕ) else 0)≤1 := bitN_le w 15
  omega

theorem originSat196 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 196)=true := by
  by_contra bad
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e2, e3, e4, e5, e6, e8, e9, e12, e14, e15, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat197 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 197)=true := by
  by_contra bad
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=15562#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat198 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 198)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e6 : x w 6=false := bit_fixed w 6 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e2, e4, e5, e6, e8, e9, e14, e15, e16, e17, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q10 : (if x w 10 then (1:ℕ) else 0)≤1 := bitN_le w 10
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  omega

theorem originSat199 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 199)=true := by
  by_contra bad
  have e1 : x w 1=true := bit_fixed w 1 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e7 : x w 7=true := bit_fixed w 7 true bad (by decide)
  have e10 : x w 10=true := bit_fixed w 10 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e2 : x w 2=false := bit_fixed w 2 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e5 : x w 5=false := bit_fixed w 5 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=81090#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto


end CubicAttachment.EightTwoExit
