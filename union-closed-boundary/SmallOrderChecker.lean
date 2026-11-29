import FifthProduct

namespace UnionClosedBoundary.SmallOrder

abbrev Marks := List (Nat × Bool)
abbrev Row := List (Nat × Int)

structure Horn where
  left : Nat
  right : Nat
  head : Nat
  deriving Repr

structure Constraints where
  horns : Array Horn
  rows : Array Row

/-- A row must be strictly negative. -/
def evalRow (x : Nat → Bool) : Row → Int
  | [] => 0
  | (i,a) :: row => (if x i then a else 0) + evalRow x row

def specified (i : Nat) : Marks → Option Bool
  | [] => none
  | (j,b) :: q => if i = j then some b else specified i q

def lower (q : Marks) : Row → Int
  | [] => 0
  | (i,a) :: row =>
    (match specified i q with
    | some true => a
    | some false => 0
    | none => min 0 a) + lower q row

def Extends (x : Nat → Bool) (q : Marks) : Prop :=
  ∀ p ∈ q, x p.1 = p.2

def Holds (x : Nat → Bool) (p : Constraints) : Prop :=
  (∀ h ∈ p.horns.toList, x h.left = true → x h.right = true → x h.head = true) ∧
  (∀ row ∈ p.rows.toList, evalRow x row < 0)

inductive Refutation where
  | horn (j : Nat)
  | row (j : Nat)
  | split (i : Nat) (whenFalse whenTrue : Refutation)

def check (p : Constraints) (q : Marks) : Refutation → Bool
  | .horn j =>
    match p.horns[j]? with
    | none => false
    | some h => specified h.left q == some true && specified h.right q == some true &&
        specified h.head q == some false
  | .row j =>
    match p.rows[j]? with
    | none => false
    | some row => decide (0 ≤ lower q row)
  | .split i z o => check p ((i,false) :: q) z && check p ((i,true) :: q) o

private theorem specified_sound (x : Nat → Bool) (q : Marks) (h : Extends x q)
    (i : Nat) (b : Bool) (s : specified i q = some b) : x i = b := by
  induction q with
  | nil => simp [specified] at s
  | cons pair tail ih =>
    obtain ⟨j,c⟩ := pair
    by_cases e : i = j
    · subst j
      have hc : c = b := by simpa [specified] using s
      exact (h (i,c) (by simp)).trans hc
    · exact ih (fun p hp => h p (by simp [hp])) (by simpa [specified,e] using s)

theorem lower_sound (x : Nat → Bool) (q : Marks) (h : Extends x q) (row : Row) :
    lower q row ≤ evalRow x row := by
  induction row with
  | nil => rfl
  | cons term row ih =>
    obtain ⟨i,a⟩ := term
    change _ + lower q row ≤ _ + evalRow x row
    apply add_le_add _ ih
    cases e : specified i q with
    | none =>
      cases w : x i
      · simp [w,min_le_left]
      · simp [w,min_le_right]
    | some b =>
      have w := specified_sound x q h i b e
      cases b <;> simp [w]

private theorem extends_cons (x : Nat → Bool) (q : Marks) (h : Extends x q)
    (i : Nat) (b : Bool) (e : x i = b) : Extends x ((i,b)::q) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact e
  · exact h p hp

/-- Every accepted refutation rules out every total assignment extending
the supplied initial marks. All certificate generation is untrusted. -/
theorem check_sound (p : Constraints) (r : Refutation) (q : Marks)
    (hc : check p q r = true) (x : Nat → Bool)
    (hh : Holds x p) (he : Extends x q) : False := by
  induction r generalizing q with
  | horn j =>
    cases e : p.horns[j]? with
    | none => simp [check,e] at hc
    | some h =>
      simp only [check,e,Bool.and_eq_true,beq_iff_eq] at hc
      have hmem : h ∈ p.horns.toList := by
        apply List.mem_of_getElem?
        simpa using e
      have h1 := specified_sound x q he _ _ hc.1.1
      have h2 := specified_sound x q he _ _ hc.1.2
      have h3 := specified_sound x q he _ _ hc.2
      rw [hh.1 h hmem h1 h2] at h3
      cases h3
  | row j =>
    cases e : p.rows[j]? with
    | none => simp [check,e] at hc
    | some row =>
      have h0 : 0 ≤ lower q row := by simpa [check,e] using hc
      have hmem : row ∈ p.rows.toList := by
        apply List.mem_of_getElem?
        simpa using e
      exact (not_lt_of_ge (h0.trans (lower_sound x q he row))) (hh.2 row hmem)
  | split i z o iz io =>
    simp only [check,Bool.and_eq_true] at hc
    cases e : x i
    · exact iz _ hc.1 (extends_cons x q he i false e)
    · exact io _ hc.2 (extends_cons x q he i true e)

#print axioms lower_sound
#print axioms check_sound
end UnionClosedBoundary.SmallOrder
