import CardinalityEightTripleIncidence

namespace UnionClosedBoundary.EightDenseIncidence
open Finset

def direct (e s t q : ℤ) : ℤ := 63+22*s+41*e-11*t-4*q

def mixed (e s t q : ℤ) : ℤ :=
  375+289*e-8*e^2+18*s+2*(q-10-2*e)^2-99*t

def denseOK (e k t q : ℕ) : Prop :=
  let s := max (k : ℤ) ((t : ℤ)-28)
  let f := 10*(t : ℤ)-224
  0 ≤ 6*direct e s t q + 7*f ∨ 0 ≤ 6*mixed e s t q + 23*f

instance (e k t q : ℕ) : Decidable (denseOK e k t q) := by unfold denseOK; infer_instance

def wideOK (e t q : ℕ) : Prop :=
  let f := (t : ℤ)*((t : ℤ)-1) - 12*(q : ℤ)-80
  0 ≤ 30*direct e 4 t q + 7*f ∨ 0 ≤ 30*mixed e 4 t q + 23*f

instance (e t q : ℕ) : Decidable (wideOK e t q) := by unfold wideOK; infer_instance

end UnionClosedBoundary.EightDenseIncidence
