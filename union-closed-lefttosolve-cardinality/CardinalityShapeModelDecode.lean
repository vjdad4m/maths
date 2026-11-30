import CardinalityFiniteOmissionLP
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace UnionClosedBoundary.FiniteMask
open Finset

def modelMasks {n s H S} (M : ShapeLPModel n s H S) : Finset ℕ :=
  (range (2^n)).filter (fun a => M.v a=1)

def modelFamily {n s H S} (M : ShapeLPModel n s H S) : Finset (Finset (Fin n)) :=
  (modelMasks M).image (decode n)

theorem modelFamily_mem_decode {n s H S} (M : ShapeLPModel n s H S)
    (a : ℕ) (bound : a<2^n) : decode n a∈modelFamily M ↔ M.v a=1 := by
  classical
  constructor
  · intro af
    obtain ⟨x,xP,e⟩ := mem_image.mp af
    obtain ⟨lt,one⟩ := mem_filter.mp xP
    have xeq : x=a := by
      simpa only [code_decode n x (mem_range.mp lt),code_decode n a bound] using congrArg code e
    exact xeq ▸ one
  · intro one
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr bound,one⟩)

theorem modelFamily_closed {n s H S} (M : ShapeLPModel n s H S) :
    ∀ A∈modelFamily M,∀ B∈modelFamily M,A∪B∈modelFamily M := by
  classical
  intro A aF B bF
  obtain ⟨a,aP,rfl⟩ := mem_image.mp aF
  obtain ⟨b,bP,rfl⟩ := mem_image.mp bF
  obtain ⟨al,aa⟩ := mem_filter.mp aP
  obtain ⟨bl,bb⟩ := mem_filter.mp bP
  have aL := mem_range.mp al
  have bL := mem_range.mp bl
  have bU : a|||b<2^n := Nat.or_lt_two_pow aL bL
  rw [←decode_union]
  apply (modelFamily_mem_decode M _ bU).mpr
  have ge := M.closed a b aL bL
  rcases M.binary (a|||b) with r|r <;> omega

theorem modelFamily_score {n s H S} (M : ShapeLPModel n s H S) (i : Fin n) :
    score (modelFamily M) i=lpEval n M.v (singletonMaskScore i) := by
  classical
  unfold score modelFamily
  rw [sum_image (fun a ap b bp e => by
    have al := mem_range.mp (mem_filter.mp ap).1
    have bl := mem_range.mp (mem_filter.mp bp).1
    simpa only [code_decode n a al,code_decode n b bl] using congrArg code e)]
  unfold modelMasks
  simp only [show ∀ a : ℕ, contribution i (decode n a)=singletonMaskScore i a from by
    intro a
    unfold contribution singletonMaskScore rank decode
    by_cases t : a.testBit i.val=true
    · simp [t]
    · simp [Bool.eq_false_iff.mpr t]
      omega]
  rw [sum_filter]
  unfold lpEval
  apply sum_congr rfl
  intro a _
  rcases M.binary a with h|h <;> simp [h]

#print axioms modelFamily_score
end UnionClosedBoundary.FiniteMask
