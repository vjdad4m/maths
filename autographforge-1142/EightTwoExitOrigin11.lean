import EightTwoExitOriginFacts
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace CubicAttachment.EightTwoExit
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false
theorem originSat220 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 220)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have dv := h.2.1
  have E : (d1 w).toNat=2 ∨ (d1 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN1] at E
  simp only [bitN, e0, e2, e3, if_true, if_false] at E
  have q1 : (if x w 1 then (1:ℕ) else 0)≤1 := bitN_le w 1
  omega

theorem originSat221 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 221)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e8 : x w 8=true := bit_fixed w 8 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.1
  simp [k4,k5, e0, e1, e4, e5, e8, e9] at S

theorem originSat222 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 222)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have e17 : x w 17=true := bit_fixed w 17 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have eq : w=153701#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat223 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 223)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e3, e4, e7, e8, e9, e10, e13, e15, e16, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  omega

theorem originSat224 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 224)=true := by
  by_contra bad
  have e0 : x w 0=true := bit_fixed w 0 true bad (by decide)
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have e17 : x w 17=true := bit_fixed w 17 true bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have eq : w=202853#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat225 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 225)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e3, e4, e7, e8, e9, e10, e13, e14, e15, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat226 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 226)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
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
  simp only [bitN, e1, e3, e4, e7, e8, e9, e10, e13, e14, e15, e16, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q17 : (if x w 17 then (1:ℕ) else 0)≤1 := bitN_le w 17
  omega

theorem originSat227 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 227)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e12 : x w 12=false := bit_fixed w 12 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e1, e3, e4, e7, e8, e9, e10, e12, e13, e15, e17, if_true, if_false] at E
  have q0 : (if x w 0 then (1:ℕ) else 0)≤1 := bitN_le w 0
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat228 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 228)=true := by
  by_contra bad
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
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
  simp only [bitN, e1, e9, e12, e15, e16, if_true, if_false] at E
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  omega

theorem originSat229 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 229)=true := by
  by_contra bad
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e8 : x w 8=true := bit_fixed w 8 true bad (by decide)
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have S := h.2.2.2.2.2.2.2.2.2.1
  simp [k4,k5, e0, e1, e4, e5, e8, e9] at S

theorem originSat230 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 230)=true := by
  by_contra bad
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e17 : x w 17=true := bit_fixed w 17 true bad (by decide)
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨e2, e3, e17⟩

theorem originSat231 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 231)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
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
  simp only [bitN, e0, e1, e3, e4, e7, e8, e9, e10, e13, e15, e16, if_true, if_false] at E
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q17 : (if x w 17 then (1:ℕ) else 0)≤1 := bitN_le w 17
  omega

theorem originSat232 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 232)=true := by
  by_contra bad
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=30828#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat233 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 233)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e13 : x w 13=false := bit_fixed w 13 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e1, e4, e7, e8, e9, e10, e13, e15, e16, e17, if_true, if_false] at E
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  omega

theorem originSat234 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 234)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e3 : x w 3=false := bit_fixed w 3 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e16 : x w 16=false := bit_fixed w 16 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have E := sumN w h.2.2.2.2.2.2.2.2.1
  simp only [bitN, e0, e1, e3, e4, e7, e8, e9, e10, e15, e16, e17, if_true, if_false] at E
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  omega

theorem originSat235 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 235)=true := by
  by_contra bad
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e14 : x w 14=true := bit_fixed w 14 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have dv := h.2.2.2.2.2.2.2.1
  have E : (d7 w).toNat=2 ∨ (d7 w).toNat=3 := by
    rcases dv with d|d
    · exact Or.inl (congrArg BitVec.toNat d)
    · exact Or.inr (congrArg BitVec.toNat d)
  rw [dN7] at E
  simp only [bitN, e3, e11, e14, e16, if_true, if_false] at E
  have q7 : (if x w 7 then (1:ℕ) else 0)≤1 := bitN_le w 7
  have q17 : (if x w 17 then (1:ℕ) else 0)≤1 := bitN_le w 17
  omega

theorem originSat236 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 236)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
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
  simp only [bitN, e0, e1, e3, e4, e7, e8, e9, e10, e12, e15, e17, if_true, if_false] at E
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q14 : (if x w 14 then (1:ℕ) else 0)≤1 := bitN_le w 14
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega

theorem originSat237 (w : Word) (_h : BoardOK w) (nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 237)=true := by
  by_contra bad
  have e2 : x w 2=true := bit_fixed w 2 true bad (by decide)
  have e3 : x w 3=true := bit_fixed w 3 true bad (by decide)
  have e5 : x w 5=true := bit_fixed w 5 true bad (by decide)
  have e6 : x w 6=true := bit_fixed w 6 true bad (by decide)
  have e11 : x w 11=true := bit_fixed w 11 true bad (by decide)
  have e12 : x w 12=true := bit_fixed w 12 true bad (by decide)
  have e13 : x w 13=true := bit_fixed w 13 true bad (by decide)
  have e16 : x w 16=true := bit_fixed w 16 true bad (by decide)
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
  have e4 : x w 4=false := bit_fixed w 4 false bad (by decide)
  have e7 : x w 7=false := bit_fixed w 7 false bad (by decide)
  have e8 : x w 8=false := bit_fixed w 8 false bad (by decide)
  have e9 : x w 9=false := bit_fixed w 9 false bad (by decide)
  have e10 : x w 10=false := bit_fixed w 10 false bad (by decide)
  have e14 : x w 14=false := bit_fixed w 14 false bad (by decide)
  have e15 : x w 15=false := bit_fixed w 15 false bad (by decide)
  have e17 : x w 17=false := bit_fixed w 17 false bad (by decide)
  have eq : w=79980#18 := BitVec.eq_of_getLsbD_eq_iff.mpr (by
    intro i hi
    interval_cases i <;> assumption)
  apply nb
  unfold BoardWords
  tauto

theorem originSat238 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 238)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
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
  simp only [bitN, e0, e1, e4, e7, e8, e9, e10, e14, e15, e16, e17, if_true, if_false] at E
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q3 : (if x w 3 then (1:ℕ) else 0)≤1 := bitN_le w 3
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  omega

theorem originSat239 (w : Word) (h : BoardOK w) (_nb : ¬BoardWords w) :
    CNF.Clause.eval (bitAssign w) (certProgram.input 239)=true := by
  by_contra bad
  have e0 : x w 0=false := bit_fixed w 0 false bad (by decide)
  have e1 : x w 1=false := bit_fixed w 1 false bad (by decide)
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
  simp only [bitN, e0, e1, e3, e4, e7, e8, e9, e10, e14, e15, e17, if_true, if_false] at E
  have q2 : (if x w 2 then (1:ℕ) else 0)≤1 := bitN_le w 2
  have q5 : (if x w 5 then (1:ℕ) else 0)≤1 := bitN_le w 5
  have q6 : (if x w 6 then (1:ℕ) else 0)≤1 := bitN_le w 6
  have q11 : (if x w 11 then (1:ℕ) else 0)≤1 := bitN_le w 11
  have q12 : (if x w 12 then (1:ℕ) else 0)≤1 := bitN_le w 12
  have q13 : (if x w 13 then (1:ℕ) else 0)≤1 := bitN_le w 13
  have q16 : (if x w 16 then (1:ℕ) else 0)≤1 := bitN_le w 16
  omega


end CubicAttachment.EightTwoExit
