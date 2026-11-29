import CardinalityReplay

namespace UnionClosedBoundary.Search

/-- A partial assignment packed into two natural-number bitsets. -/
structure Packed where
  zero : Nat
  one : Nat

def Packed.view (s : Packed) (x : Nat) : Option Bool :=
  if s.one.testBit x then some true
  else if s.zero.testBit x then some false
  else none

def clearBit (a i : Nat) : Nat := a ^^^ (a &&& 2^i)

theorem testBit_clearBit (a i j : Nat) :
    (clearBit a i).testBit j = (a.testBit j && !(decide (i = j))) := by
  rw [clearBit, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
  cases a.testBit j <;> by_cases h : i = j <;> simp [h]

def Packed.write (s : Packed) (i : Nat) (v : Bool) : Packed :=
  if v then ⟨clearBit s.zero i, s.one ||| 2^i⟩
  else ⟨s.zero ||| 2^i, clearBit s.one i⟩

@[simp] theorem Packed.view_write_self (s : Packed) (i : Nat) (v : Bool) :
    (s.write i v).view i = some v := by
  cases v <;> simp [Packed.write, Packed.view, testBit_clearBit, Nat.testBit_two_pow_self]

theorem Packed.view_write_other (s : Packed) (i j : Nat) (hi : i ≠ j) (v : Bool) :
    (s.write i v).view j = s.view j := by
  cases v <;> simp [Packed.write, Packed.view, testBit_clearBit, hi, Nat.testBit_two_pow_of_ne hi]

theorem Packed.agrees_write {n : Nat} (s : Packed) (b : Fin n → Bool)
    (agree : Agrees (fun i => s.view i.val) b) (i : Fin n) :
    Agrees (fun j => (s.write i.val (b i)).view j.val) b := by
  intro j v h
  by_cases hj : i = j
  · subst j
    simpa using h
  · change (s.write i.val (b i)).view j.val = some v at h
    rw [Packed.view_write_other s i.val j.val (fun hv => hj (Fin.ext hv))] at h
    exact agree j v h

/-- A packed certificate needs only a sound reason checker, allowing a
specialized checker to use array lookup, grouped rows, or bit arithmetic. -/
def replayPacked {n : Nat} (check : Packed → Reason → Bool) (s : Packed) : Trace (Fin n) → Bool
  | .close q => check s q
  | .force i v q rest => check (s.write i.val (!v)) q &&
      replayPacked check (s.write i.val v) rest
  | .split i no yes => replayPacked check (s.write i.val false) no &&
      replayPacked check (s.write i.val true) yes

theorem replayPacked_sound {n : Nat} (check : Packed → Reason → Bool) (b : Fin n → Bool)
    (check_sound : ∀ s, Agrees (fun i => s.view i.val) b → ∀ q, check s q = false)
    (proof : Trace (Fin n)) (s : Packed) (ag : Agrees (fun i => s.view i.val) b) :
    replayPacked check s proof = false := by
  induction proof generalizing s with
  | close q => exact check_sound s ag q
  | force i v q rest ih =>
    rw [replayPacked]
    have h := s.agrees_write b ag i
    by_cases hv : b i = v
    · rw [hv] at h
      simp [ih _ h]
    · have hh : b i = !v := by cases v <;> cases hb : b i <;> simp_all
      rw [hh] at h
      simp [check_sound _ h q]
  | split i no yes ni yi =>
    rw [replayPacked]
    have h := s.agrees_write b ag i
    cases hc : b i
    · rw [hc] at h
      simp [ni _ h]
    · rw [hc] at h
      simp [yi _ h]

#print axioms Packed.agrees_write
#print axioms replayPacked_sound

end UnionClosedBoundary.Search
