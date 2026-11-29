import SmallOrderComplete

namespace UnionClosedBoundary.SmallOrder

/-- All five-element windows, enumerated independently of the row formula. -/
def windowMasks (n : Nat) : List Nat :=
  (List.range (2^n)).filter fun t => order n t == 5

/-- One pattern's signed contribution when contained in a window that
contains the coordinate being scored. -/
def entry (i a t : Nat) : Int :=
  if used i t && submask a t then (if used i a then -1 else 1) else 0

def directRow (n : Nat) (masks : Array Nat) (i : Nat) : Row :=
  (List.range masks.size).filterMap fun j =>
    let a := masks[j]?.getD 0
    let c := ((windowMasks n).map (entry i a)).sum
    if c = 0 then none else some (j,c)

def directRows (n : Nat) (P : Profile) : Array Row :=
  ((List.range n).map (directRow n (eligibleMasks n P.coreMasks))).toArray

def auditDirect (n : Nat) : Bool :=
  (profiles n).all fun P => decide (directRows n P = (giveProblem n P.coreMasks).rows)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem auditDirect5 : auditDirect 5 = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem auditDirect6 : auditDirect 6 = true := by rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem auditDirect7 : auditDirect 7 = true := by rfl

/-- Every numerical row agrees with direct counting over five-element
windows, for every certified residual profile. -/
theorem directRows_eq (n : Nat) (lo : 5 ≤ n) (hi : n ≤ 7)
    (P : Profile) (hs : P.size = n) (ha : 1 ≤ P.oneDep + P.twoDep) :
    directRows n P = (giveProblem n P.coreMasks).rows := by
  have h : auditDirect n = true := by
    interval_cases n
    · exact auditDirect5
    · exact auditDirect6
    · exact auditDirect7
  exact of_decide_eq_true ((List.all_eq_true.mp h) P (mem_profiles n hi P hs ha))

/-- In every certified residual profile, some coordinate has nonnegative
direct window score, as long as the family assignment obeys the Horn
constraints and includes the mandated patterns. -/
theorem direct_nonnegative (n : Nat) (lo : 5 ≤ n) (hi : n ≤ 7)
    (P : Profile) (hs : P.size = n) (ha : 1 ≤ P.oneDep + P.twoDep)
    (x : Nat → Bool)
    (closed : ∀ h ∈ (giveProblem n P.coreMasks).horns.toList,
      x h.left = true → x h.right = true → x h.head = true)
    (marked : Extends x (giveMarks n P.coreMasks)) :
    ∃ i < n, 0 ≤ evalRow x (directRow n (eligibleMasks n P.coreMasks) i) := by
  by_contra! hn
  apply residual_profile_unsat n lo hi P hs ha x ⟨closed, ?_⟩ marked
  intro row hr
  rw [← directRows_eq n lo hi P hs ha] at hr
  simp only [directRows,List.toList_toArray,List.mem_map,List.mem_range] at hr
  obtain ⟨i,hi',rfl⟩ := hr
  exact hn i hi'

/-- Dropping zero coefficients preserves the explicit integer sum. -/
theorem evalRow_filterMap (x : Nat → Bool) (c : Nat → Int) (js : List Nat) :
    evalRow x (js.filterMap fun j => if c j = 0 then none else some (j,c j)) =
      (js.map fun j => if x j then c j else 0).sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases hz : c j = 0
    · simp [hz,ih]
    · simp [hz,evalRow,ih]

/-- A direct row is the sum of the signed scores of the selected masks,
not merely an equal vector of integer coefficients. -/
theorem evalRow_directRow (n : Nat) (masks : Array Nat) (x : Nat → Bool) (i : Nat) :
    evalRow x (directRow n masks i) =
      ((List.range masks.size).map fun j =>
        if x j then ((windowMasks n).map (entry i (masks[j]?.getD 0))).sum else 0).sum := by
  unfold directRow
  exact evalRow_filterMap x _ _

#print axioms evalRow_directRow
#print axioms directRows_eq
#print axioms direct_nonnegative

end UnionClosedBoundary.SmallOrder
