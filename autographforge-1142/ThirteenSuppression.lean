import ThirteenDistinct

/-! On suppressing the port, the eleven certified planar witnesses have exactly
five mutually nonisomorphic simple cubic cores. -/
namespace CubicAttachment.ThirteenPort
open Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev CoreV := Fin 12

def suppressedRaw (m : Model) (a b : CoreV) : Bool :=
  bit m a.castSucc b.castSucc || decide ((a=0 ∧ b=1) ∨ (a=1 ∧ b=0))

def suppressedBit (m : Model) (a b : CoreV) : Bool :=
  (suppressedRaw m a b && suppressedRaw m b a) && decide (a≠b)

def suppressed (m : Model) : SimpleGraph CoreV where
  Adj a b := suppressedBit m a b=true
  symm := ⟨by intro a b h; simpa [suppressedBit,Bool.and_comm,ne_comm] using h⟩
  loopless := ⟨by intro a; simp [suppressedBit]⟩

instance (m : Model) : DecidableRel (suppressed m).Adj :=
  fun a b => inferInstanceAs (Decidable (suppressedBit m a b=true))

theorem suppressed_cubic (m : Model) : ∀ a : CoreV,(suppressed m).degree a=3 := by
  fin_cases m <;> decide

def coreIndex : Model → Fin 5 := ![0,0,1,0,1,0,2,2,3,3,4]
def coreRepresentative : Fin 5 → Model := ![0,2,6,8,10]
def core (i : Fin 5) : SimpleGraph CoreV := suppressed (coreRepresentative i)
instance (i : Fin 5) : DecidableRel (core i).Adj :=
  inferInstanceAs (DecidableRel (suppressed (coreRepresentative i)).Adj)

private def perm : Model → CoreV → CoreV := ![![0,1,2,3,4,5,6,7,8,9,10,11],![2,0,4,7,1,3,10,6,9,5,11,8],![0,1,2,3,4,5,6,7,8,9,10,11],![2,4,0,7,1,9,11,6,3,8,5,10],![0,2,1,3,4,8,11,7,9,5,6,10],![0,3,2,1,8,11,9,10,4,7,5,6],![0,1,2,3,4,5,6,7,8,9,10,11],![1,2,0,4,5,3,7,6,10,11,8,9],![0,1,2,3,4,5,6,7,8,9,10,11],![0,2,1,3,5,4,6,7,8,10,9,11],![0,1,2,3,4,9,10,7,8,5,6,11]]

private theorem perm_inj (m : Model) : ∀ a b,perm m a=perm m b→a=b := by
  fin_cases m <;> decide

private theorem perm_adj (m : Model) :
    ∀ a b,(core (coreIndex m)).Adj (perm m a) (perm m b)↔(suppressed m).Adj a b := by
  fin_cases m <;> decide

noncomputable def suppressionIso (m : Model) : suppressed m ≃g core (coreIndex m) where
  toEquiv := Equiv.ofBijective (perm m) ⟨perm_inj m,Finite.surjective_of_injective (perm_inj m)⟩
  map_rel_iff' := perm_adj m _ _

private def coreTrace (i : Fin 5) : ℕ×ℕ :=
  (∑ a,walkCount (core i) 3 a a,∑ a,walkCount (core i) 4 a a)

private theorem coreTrace_values (i : Fin 5) :
    coreTrace i=(![(0, 212),(0, 228),(6, 212),(6, 204),(12, 220)] : Fin 5 → ℕ×ℕ) i := by
  fin_cases i <;> decide

theorem distinct_cores {i j : Fin 5} (neq : i≠j) : IsEmpty (core i ≃g core j) := by
  constructor
  intro f
  have E (k : ℕ) : (∑ a,walkCount (core j) k a a)=(∑ a,walkCount (core i) k a a) := by
    calc
      (∑ a,walkCount (core j) k a a)=(∑ a,walkCount (core j) k (f a) (f a)) :=
        (f.toEquiv.sum_comp _).symm
      _ = _ := sum_congr rfl fun a _=>walkCount_iso f k a a
  have eq : coreTrace j=coreTrace i := by unfold coreTrace; rw [E 3,E 4]
  rw [coreTrace_values,coreTrace_values] at eq
  have inj : Function.Injective (![(0, 212),(0, 228),(6, 212),(6, 204),(12, 220)] : Fin 5 → ℕ×ℕ) := by decide
  exact neq (inj eq).symm

theorem same_core_iff (m n : Model) :
    Nonempty (suppressed m ≃g suppressed n) ↔ coreIndex m=coreIndex n := by
  constructor
  · rintro ⟨f⟩
    by_contra h
    exact (distinct_cores h).false ((suppressionIso m).symm.trans (f.trans (suppressionIso n)))
  · intro h
    refine ⟨(suppressionIso m).trans ?_⟩
    rw [h]
    exact (suppressionIso n).symm

theorem core_index_surjective : Function.Surjective coreIndex := by
  intro i
  exact ⟨coreRepresentative i, by fin_cases i <;> decide⟩

theorem suppression_unique_core (m : Model) :
    ∃! i : Fin 5,Nonempty (suppressed m ≃g core i) := by
  refine ⟨coreIndex m,⟨suppressionIso m⟩,?_⟩
  rintro j ⟨J⟩
  by_contra h
  exact (distinct_cores h).false (J.symm.trans (suppressionIso m))

#print axioms suppression_unique_core
#print axioms same_core_iff
#print axioms suppressed_cubic
end CubicAttachment.ThirteenPort
