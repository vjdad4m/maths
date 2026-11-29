import SmallOrderSpec

namespace UnionClosedBoundary.SmallOrder

/-- Combine like variables before taking a lower bound. Negative rows
can be added without changing the soundness of the contradiction. -/
def insertCoeff (i : Nat) (a : Int) : Row → Row
  | [] => [(i,a)]
  | (j,b) :: r =>
    if i = j then (i,a+b)::r else (j,b)::insertCoeff i a r

def addRows (a b : Row) : Row :=
  a.foldr (fun p r => insertCoeff p.1 p.2 r) b

def rowSum (p : Constraints) : List Nat → Row
  | [] => []
  | i::q => addRows (p.rows[i]?.getD []) (rowSum p q)

private theorem eval_insertCoeff (x : Nat → Bool) (i : Nat) (a : Int) (r : Row) :
    evalRow x (insertCoeff i a r) = (if x i then a else 0) + evalRow x r := by
  induction r with
  | nil => simp [insertCoeff,evalRow]
  | cons p tail ih =>
    rcases p with ⟨j,b⟩
    by_cases h : i = j
    · subst j
      cases w : x i <;> simp [insertCoeff,evalRow,w] ; omega
    · simp [insertCoeff,h,evalRow,ih]
      omega

theorem eval_addRows (x : Nat → Bool) (a b : Row) :
    evalRow x (addRows a b) = evalRow x a + evalRow x b := by
  induction a with
  | nil => simp [addRows,evalRow]
  | cons p tail ih =>
    rcases p with ⟨i,c⟩
    simp only [addRows,List.foldr_cons] at ih ⊢
    rw [eval_insertCoeff,ih,evalRow]
    omega

private theorem eval_sum_nonpos (x : Nat → Bool) (p : Constraints) (hh : Holds x p) (q : List Nat) :
    evalRow x (rowSum p q) ≤ 0 := by
  induction q with
  | nil => rfl
  | cons i q ih =>
    rw [rowSum,eval_addRows]
    cases e : p.rows[i]? with
    | none => simpa [e,evalRow] using ih
    | some r =>
      have hm : r ∈ p.rows.toList := by
        apply List.mem_of_getElem?
        simpa using e
      have h := hh.2 r hm
      simp only [e,Option.getD_some]
      omega

/-- This augmented certificate contains just the original Horn and
single-row checks, sums of rows, and ordinary binary splits. -/
inductive CombinedRefutation where
  | basic (r : Refutation)
  | sumRow (i : Nat) (rest : List Nat)
  | split (i : Nat) (whenFalse whenTrue : CombinedRefutation)

def checkCombined (p : Constraints) (q : Marks) : CombinedRefutation → Bool
  | .basic r => check p q r
  | .sumRow i rest => p.rows[i]?.isSome && decide (0 ≤ lower q (rowSum p (i::rest)))
  | .split i z o =>
    checkCombined p ((i,false)::q) z && checkCombined p ((i,true)::q) o

theorem check_combined_sound (p : Constraints) (r : CombinedRefutation) (q : Marks)
    (hc : checkCombined p q r = true) (x : Nat → Bool)
    (hh : Holds x p) (he : Extends x q) : False := by
  induction r generalizing q with
  | basic r => exact check_sound p r q hc x hh he
  | sumRow i rest =>
    simp only [checkCombined,Bool.and_eq_true,decide_eq_true_eq] at hc
    cases e : p.rows[i]? with
    | none => simp [e] at hc
    | some a =>
      have hm : a ∈ p.rows.toList := by
        apply List.mem_of_getElem?
        simpa using e
      have ha := hh.2 a hm
      have hrest := eval_sum_nonpos x p hh rest
      have hbound := hc.2.trans (lower_sound x q he (rowSum p (i::rest)))
      rw [rowSum,eval_addRows,e,Option.getD_some] at hbound
      omega
  | split i z o iz io =>
    simp only [checkCombined,Bool.and_eq_true] at hc
    have ext (b : Bool) (e : x i = b) : Extends x ((i,b)::q) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact e
      · exact he v hv
    cases e : x i
    · exact iz _ hc.1 (ext _ e)
    · exact io _ hc.2 (ext _ e)

#print axioms eval_addRows
#print axioms check_combined_sound
end UnionClosedBoundary.SmallOrder
