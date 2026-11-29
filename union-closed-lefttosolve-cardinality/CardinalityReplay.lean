import CardinalitySearch

namespace UnionClosedBoundary.Search

variable {I : Type*} [Fintype I] [DecidableEq I]

structure System (I : Type*) where
  horns : Array (I × I × I)
  rows : Array ((I → ℤ) × ℤ)
  actions : Array (I → I)
  order : List I

def Valid (S : System I) (b : I → Bool) : Prop :=
  (∀ (i : Nat) (h : I × I × I), S.horns[i]? = some h → b h.1 = true → b h.2.1 = true → b h.2.2 = true) ∧
  (∀ (i : Nat) (r : (I → ℤ) × ℤ), S.rows[i]? = some r → actualRow r.1 b ≤ r.2) ∧
  (∀ (i : Nat) (π : I → I), S.actions[i]? = some π → LexLE b (b ∘ π) S.order)

/-- Detect a forbidden lexicographic comparison using only known bits. -/
def lexClash (p : I → Option Bool) (π : I → I) : List I → Bool
  | [] => false
  | i :: is =>
    if i = π i then lexClash p π is
    else match p i, p (π i) with
      | some true, some false => true
      | some a, some c => a == c && lexClash p π is
      | _, _ => false

omit [Fintype I] in
theorem lexClash_sound (p : I → Option Bool) (b : I → Bool) (π : I → I)
    (agree : Agrees p b) (is : List I) (hl : LexLE b (b ∘ π) is) :
    lexClash p π is = false := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [lexClash]
    by_cases h : i = π i
    · rw [if_pos h]
      exact ih ((lex_cons_of_equal b (b ∘ π) (congrArg b h)).1 hl)
    · rw [if_neg h]
      cases ha : p i with
      | none => rfl
      | some a =>
        cases hc : p (π i) with
        | none => cases a <;> rfl
        | some c =>
          have ea := agree i a ha
          have ec := agree (π i) c hc
          cases a <;> cases c
          · exact ih ((lex_cons_of_equal b (b ∘ π) (ea.trans ec.symm)).1 hl)
          · rfl
          · have hh : b (π i) = true := lex_head b (b ∘ π) hl ea
            rw [ec] at hh
            contradiction
          · exact ih ((lex_cons_of_equal b (b ∘ π) (ea.trans ec.symm)).1 hl)

inductive Reason
  | lex (index : Nat)
  | horn (index : Nat)
  | row (index : Nat)

def clash (S : System I) (p : I → Option Bool) : Reason → Bool
  | .lex i => match S.actions[i]? with
    | some π => lexClash p π S.order
    | none => false
  | .horn i => match S.horns[i]? with
    | some (a,b,c) => decide (p a = some true ∧ p b = some true ∧ p c = some false)
    | none => false
  | .row i => match S.rows[i]? with
    | some (r,l) => decide (l < lowerRow r p)
    | none => false

theorem clash_sound (S : System I) (p : I → Option Bool) (b : I → Bool)
    (ag : Agrees p b) (valid : Valid S b) (q : Reason) :
    clash S p q = false := by
  cases q with
  | lex i =>
    rw [clash]
    split
    · rename_i π eq
      exact lexClash_sound p b π ag S.order (valid.2.2 i π eq)
    · rfl
  | horn i =>
    rw [clash]
    split
    · rename_i a c d eq
      apply decide_eq_false
      rintro ⟨ha,hc,hd⟩
      have ht := valid.1 i (a,c,d) eq (ag a true ha) (ag c true hc)
      exact Bool.noConfusion ((ag d false hd).symm.trans ht)
    · rfl
  | row i =>
    rw [clash]
    split
    · rename_i r l eq
      apply decide_eq_false
      exact not_lt_of_ge ((lower_valid r p b ag).trans (valid.2.1 i (r,l) eq))
    · rfl

/-- An untrusted certificate either closes a node, forces one value, or
branches exhaustively on one bit. -/
inductive Trace (I : Type*)
  | close (q : Reason)
  | force (i : I) (v : Bool) (q : Reason) (rest : Trace I)
  | split (i : I) (no yes : Trace I)

def replay (S : System I) (p : I → Option Bool) : Trace I → Bool
  | .close q => clash S p q
  | .force i v q rest => clash S (Function.update p i (some (!v))) q &&
      replay S (Function.update p i (some v)) rest
  | .split i no yes => replay S (Function.update p i (some false)) no &&
      replay S (Function.update p i (some true)) yes

theorem replay_sound (S : System I) (b : I → Bool) (valid : Valid S b)
    (proof : Trace I) (p : I → Option Bool)
    (ag : Agrees p b) : replay S p proof = false := by
  induction proof generalizing p with
  | close q => exact clash_sound S p b ag valid q
  | force i v q rest ih =>
    rw [replay]
    have h := agrees_update p b i ag
    by_cases hv : b i = v
    · rw [hv] at h
      simp [ih _ h]
    · have hh : b i = !v := by cases v <;> cases hb : b i <;> simp_all
      rw [hh] at h
      simp [clash_sound S _ b h valid q]
  | split i no yes ni yi =>
    rw [replay]
    have h := agrees_update p b i ag
    cases hc : b i
    · rw [hc] at h
      simp [ni _ h]
    · rw [hc] at h
      simp [yi _ h]

#print axioms replay_sound


/-- A checked certificate excludes every completion, regardless of the trust
placed in the generator that produced the certificate. -/
theorem unsat_of_replay (S : System I) (p : I → Option Bool)
    (proof : Trace I) (verified : replay S p proof = true) :
    ¬ ∃ b, Agrees p b ∧ Valid S b := by
  rintro ⟨b,ag,valid⟩
  have contra := replay_sound S b valid proof p ag
  rw [verified] at contra
  contradiction

#print axioms unsat_of_replay

end UnionClosedBoundary.Search
