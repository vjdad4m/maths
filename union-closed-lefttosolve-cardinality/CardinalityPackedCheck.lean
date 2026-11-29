import CardinalityPackedState

namespace UnionClosedBoundary.Search

open Finset

/-- Concrete scan avoids reducing finite-set sum and the update chain in the
kernel on every certificate row. -/
def packedLower {n : Nat} (r : Fin n → Int) (s : Packed) : Int :=
  (List.finRange n).foldl (fun z i => z + lower (r i) (s.view i.val)) 0

theorem packedLower_eq {n : Nat} (r : Fin n → Int) (s : Packed) :
    packedLower r s = lowerRow r (fun i => s.view i.val) := by
  unfold packedLower lowerRow
  rw [← List.foldl_map, ← List.sum_eq_foldl, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange]

def packedClash {n : Nat} (S : System (Fin n)) (s : Packed) : Reason → Bool
  | .row i => match S.rows[i]? with
    | some (r,l) => decide (l < packedLower r s)
    | none => false
  | .lex i => clash S (fun j => s.view j.val) (.lex i)
  | .horn i => clash S (fun j => s.view j.val) (.horn i)

theorem packedClash_eq {n : Nat} (S : System (Fin n)) (s : Packed) (q : Reason) :
    packedClash S s q = clash S (fun j => s.view j.val) q := by
  cases q with
  | row i =>
    cases h : S.rows[i]? with
    | none => simp [packedClash, clash, h]
    | some pair =>
      obtain ⟨r,l⟩ := pair
      simp [packedClash, clash, h, packedLower_eq]
  | _ => rfl

theorem checkedPacked_unsat {n : Nat} (S : System (Fin n)) (s : Packed)
    (proof : Trace (Fin n)) (verified : replayPacked (packedClash S) s proof = true) :
    ¬ ∃ b, Agrees (fun i => s.view i.val) b ∧ Valid S b := by
  rintro ⟨b,ag,hv⟩
  have h := replayPacked_sound (packedClash S) b
    (fun p hp q => (packedClash_eq S p q).trans (clash_sound S _ b hp hv q)) proof s ag
  rw [verified] at h
  contradiction

#print axioms packedLower_eq
#print axioms checkedPacked_unsat

end UnionClosedBoundary.Search
