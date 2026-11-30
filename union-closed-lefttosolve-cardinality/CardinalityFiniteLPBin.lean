import CardinalityFiniteLPStrong

namespace UnionClosedBoundary.FiniteMask

inductive LPBin
  | empty
  | cell (v : ℤ)
  | fork (lo hi : LPBin)

def LPBin.low : LPBin → LPBin
  | .fork t _ => t
  | _ => .empty

def LPBin.high : LPBin → LPBin
  | .fork _ t => t
  | _ => .empty

def LPBin.entry : LPBin → ℤ
  | .cell v => v
  | _ => 0

def LPBin.get : (d : ℕ) → LPBin → ℕ → ℤ
  | 0, t, _ => t.entry
  | d+1, t, j => LPBin.get d (if j%2=0 then t.low else t.high) (j/2)

def LPBin.add : (d : ℕ) → LPBin → ℕ → ℤ → LPBin
  | 0, t, _, r => .cell (t.entry+r)
  | d+1, t, a, r =>
    if a%2=0 then .fork (LPBin.add d t.low (a/2) r) t.high
    else .fork t.low (LPBin.add d t.high (a/2) r)

theorem LPBin.get_add (d : ℕ) (t : LPBin) (a b : ℕ) (r : ℤ)
    (ha : a < 2^d) (hb : b < 2^d) :
    (t.add d a r).get d b = t.get d b + (if a=b then r else 0) := by
  induction d generalizing t a b with
  | zero =>
    have e : a=b := by
      simp at ha hb
      omega
    simp [LPBin.get, LPBin.add, LPBin.entry,e]
  | succ d ih =>
    simp only [pow_succ] at ha hb
    have ha' : a/2 < 2^d := by omega
    have hb' : b/2 < 2^d := by omega
    by_cases ae : a%2=0 <;> by_cases be : b%2=0
    · have ee : a=b ↔ a/2=b/2 := by omega
      simpa [LPBin.get,LPBin.add,LPBin.low,ae,be,ee] using ih t.low (a/2) (b/2) ha' hb'
    · have ne : a≠b := by omega
      simp [LPBin.get,LPBin.add,LPBin.high,ae,be,ne]
    · have ne : a≠b := by omega
      simp [LPBin.get,LPBin.add,LPBin.low,ae,be,ne]
    · have ee : a=b ↔ a/2=b/2 := by omega
      simpa [LPBin.get,LPBin.add,LPBin.high,ae,be,ee] using ih t.high (a/2) (b/2) ha' hb'

def LPBin.apply (d : ℕ) (t : LPBin) (p : ℕ×ℤ) : LPBin :=
  if p.1 < 2^d then t.add d p.1 p.2 else t

def LPBin.build (d : ℕ) (L : List (ℕ×ℤ)) : LPBin :=
  L.foldl (LPBin.apply d) .empty

def lpTerm (a : ℕ) (p : ℕ×ℤ) : ℤ := if p.1=a then p.2 else 0

theorem LPBin.get_apply (d : ℕ) (t : LPBin) (b : ℕ) (p : ℕ×ℤ) (hb : b<2^d) :
    (LPBin.apply d t p).get d b = t.get d b + lpTerm b p := by
  unfold LPBin.apply lpTerm
  split
  · exact LPBin.get_add d t p.1 b p.2 ‹_› hb
  · have ne : p.1≠b := by
      intro e
      exact ‹¬ p.1<2^d› (e ▸ hb)
    simp [ne]

theorem LPBin.get_fold (d : ℕ) (L : List (ℕ×ℤ)) (t : LPBin) (a : ℕ) (ha : a<2^d) :
    (L.foldl (LPBin.apply d) t).get d a = t.get d a + (L.map (lpTerm a)).sum := by
  induction L generalizing t with
  | nil => simp
  | cons p L ih =>
    rw [List.foldl_cons,ih,LPBin.get_apply _ _ _ _ ha]
    simp [add_assoc]

theorem LPBin.get_empty (d a : ℕ) : LPBin.get d .empty a = 0 := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => simpa [LPBin.get,LPBin.low,LPBin.high] using ih (a/2)

theorem LPBin.get_build (d : ℕ) (L : List (ℕ×ℤ)) (a : ℕ) (ha : a<2^d) :
    (LPBin.build d L).get d a = (L.map (lpTerm a)).sum := by
  unfold LPBin.build
  rw [LPBin.get_fold d L _ a ha,LPBin.get_empty,zero_add]

#print axioms LPBin.get_build
end UnionClosedBoundary.FiniteMask
