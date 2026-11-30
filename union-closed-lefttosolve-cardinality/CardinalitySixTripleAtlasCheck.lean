import CardinalitySixUpperLP
import CardinalitySixUpperTotal

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 35000
set_option maxHeartbeats 20000000

def upperMark (m a : ℕ) : ℕ := m ||| 2^a

private theorem upperMark_hit (m a : ℕ) : (upperMark m a).testBit a=true := by
  simp [upperMark,Nat.testBit_or]

private theorem upperMark_of (m a b : ℕ) (h : (upperMark m a).testBit b=true) :
    m.testBit b=true ∨ b=a := by
  rw [upperMark,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
  exact h.imp id Eq.symm

structure UpperExtends (S : Finset ℕ) (on off : ℕ) : Prop where
  yes : ∀ a<32, on.testBit a=true → a∈S
  no : ∀ a<32, off.testBit a=true → a∉S

theorem UpperExtends.addYes {S : Finset ℕ} {on off a : ℕ}
    (h : UpperExtends S on off) (yes : a∈S) : UpperExtends S (upperMark on a) off := by
  refine ⟨fun b bnd m => ?_,h.no⟩
  rcases upperMark_of on a b m with q|r
  · exact h.yes _ bnd q
  · exact r.symm ▸ yes

theorem UpperExtends.addNo {S : Finset ℕ} {on off a : ℕ}
    (h : UpperExtends S on off) (no : a∉S) : UpperExtends S on (upperMark off a) := by
  refine ⟨h.yes,fun b bnd m => ?_⟩
  rcases upperMark_of off a b m with q|r
  · exact h.no _ bnd q
  · exact r.symm ▸ no

def sixTripleFloor (on off : ℕ) (i : Fin 3) : ℤ :=
  ∑ a∈range 32,
    if on.testBit a then sixUpperScore (i.val+2) a
    else if off.testBit a then 0 else min 0 (sixUpperScore (i.val+2) a)

theorem sixTripleFloor_le {S : Finset ℕ} {on off : ℕ}
    (lim : ∀ a∈S, a<32) (h : UpperExtends S on off) (i : Fin 3) :
    sixTripleFloor on off i ≤ ∑ a∈S, sixUpperScore (i.val+2) a := by
  classical
  have filt : (range 32).filter (fun a => a∈S)=S := by
    ext a
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun aS => ⟨lim a aS,aS⟩⟩
  unfold sixTripleFloor
  rw [←filt, sum_filter]
  apply sum_le_sum
  intro a ar
  have la := mem_range.mp ar
  by_cases y : on.testBit a=true
  · simp [y,h.yes _ la y]
  by_cases n : off.testBit a=true
  · simp [y,n,h.no _ la n]
  by_cases ha : a∈S
  · simp [y,n,ha]
  · simp [y,n,ha]

/-- Instructions for a bounded finite check over the 32 possible upper masks.
Each forcing step uses just one union or the signed score lower bound. -/
inductive SixTripleTrace
  | covered
  | clash (a : ℕ)
  | badScore (i : Fin 3)
  | forceUnion (a b : ℕ) (next : SixTripleTrace)
  | forbidUnion (a b : ℕ) (next : SixTripleTrace)
  | forceScore (i : Fin 3) (a : ℕ) (next : SixTripleTrace)
  | forbidScore (i : Fin 3) (a : ℕ) (next : SixTripleTrace)
  | split (a : ℕ) (off on : SixTripleTrace)

def SixTripleTrace.check (listed : List ℕ) : SixTripleTrace → ℕ → ℕ → Bool
  | .covered, on, off =>
      listed.contains on && (List.range 32).all (fun a => on.testBit a || off.testBit a)
  | .clash a, on, off =>
      decide (a<32) && on.testBit a && off.testBit a
  | .badScore i, on, off => decide (0≤sixTripleFloor on off i)
  | .forceUnion a b next, on, off =>
      decide (a<32 ∧ b<32) && on.testBit a && on.testBit b &&
        check listed next (upperMark on (a|||b)) off
  | .forbidUnion a b next, on, off =>
      decide (a<32 ∧ (a|||b)<32) && on.testBit a && off.testBit (a|||b) &&
        check listed next on (upperMark off b)
  | .forceScore i a next, on, off =>
      decide (0≤sixTripleFloor on (upperMark off a) i) &&
        check listed next (upperMark on a) off
  | .forbidScore i a next, on, off =>
      decide (0≤sixTripleFloor (upperMark on a) off i) &&
        check listed next on (upperMark off a)
  | .split a left right, on, off =>
      check listed left on (upperMark off a) && check listed right (upperMark on a) off

def UpperInAtlas (S : Finset ℕ) (listed : List ℕ) : Prop :=
  ∃ m∈listed, ∀ a<32, a∈S ↔ m.testBit a=true

theorem SixTripleTrace.sound {listed : List ℕ} {S : Finset ℕ} (T : SixTripleTrace)
    (lim : ∀ a∈S, a<32) (hu : ∀ a∈S, ∀ b∈S, a|||b∈S)
    (bad : ∀ i : Fin 3, (∑ a∈S, sixUpperScore (i.val+2) a)<0)
    {on off : ℕ} (ext : UpperExtends S on off)
    (checked : T.check listed on off=true) : UpperInAtlas S listed := by
  induction T generalizing on off with
  | covered =>
      simp only [SixTripleTrace.check,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at checked
      refine ⟨on,checked.1,fun a al => ⟨?_,ext.yes a al⟩⟩
      intro aS
      rcases Bool.or_eq_true_iff.mp (checked.2 a (List.mem_range.mpr al)) with y|n
      · exact y
      · exact (ext.no a al n aS).elim
  | clash a =>
      simp only [SixTripleTrace.check,Bool.and_eq_true,decide_eq_true_eq] at checked
      exact (ext.no a checked.1.1 checked.2 (ext.yes a checked.1.1 checked.1.2)).elim
  | badScore i =>
      have pos : 0≤sixTripleFloor on off i := of_decide_eq_true checked
      exact (not_le_of_gt (bad i)) (pos.trans (sixTripleFloor_le lim ext i)) |>.elim
  | forceUnion a b next ih =>
      simp only [SixTripleTrace.check,Bool.and_eq_true,decide_eq_true_eq] at checked
      have aS := ext.yes a checked.1.1.1.1 checked.1.1.2
      have bS := ext.yes b checked.1.1.1.2 checked.1.2
      exact ih (ext.addYes (hu a aS b bS)) checked.2
  | forbidUnion a b next ih =>
      simp only [SixTripleTrace.check,Bool.and_eq_true,decide_eq_true_eq] at checked
      have aS := ext.yes a checked.1.1.1.1 checked.1.1.2
      have no : b∉S := fun bS => ext.no _ checked.1.1.1.2 checked.1.2 (hu a aS b bS)
      exact ih (ext.addNo no) checked.2
  | forceScore i a next ih =>
      obtain ⟨pos,rest⟩ := Bool.and_eq_true_iff.mp checked
      have aS : a∈S := by
        by_contra n
        exact (not_le_of_gt (bad i))
          ((of_decide_eq_true pos).trans (sixTripleFloor_le lim (ext.addNo n) i))
      exact ih (ext.addYes aS) rest
  | forbidScore i a next ih =>
      obtain ⟨pos,rest⟩ := Bool.and_eq_true_iff.mp checked
      have nS : a∉S := fun yes =>
        (not_le_of_gt (bad i)) ((of_decide_eq_true pos).trans (sixTripleFloor_le lim (ext.addYes yes) i))
      exact ih (ext.addNo nS) rest
  | split a _ _ zero one =>
      obtain ⟨hz,ho⟩ := Bool.and_eq_true_iff.mp checked
      by_cases yes : a∈S
      · exact one (ext.addYes yes) ho
      · exact zero (ext.addNo yes) hz

def UpperAtlasSound (listed : List ℕ) (on off : ℕ) : Prop :=
  ∀ S : Finset ℕ, (∀ a∈S, a<32) → (∀ a∈S, ∀ b∈S, a|||b∈S) →
    (∀ i : Fin 3, (∑ a∈S, sixUpperScore (i.val+2) a)<0) →
    UpperExtends S on off → UpperInAtlas S listed

theorem upperAtlas_from_check (listed : List ℕ) (on off : ℕ)
    (T : SixTripleTrace) (ok : T.check listed on off=true) :
    UpperAtlasSound listed on off :=
  fun _ lim hu bad h => T.sound lim hu bad h ok

theorem upperAtlas_split {listed : List ℕ} {on off : ℕ} (a : ℕ)
    (zero : UpperAtlasSound listed on (upperMark off a))
    (one : UpperAtlasSound listed (upperMark on a) off) :
    UpperAtlasSound listed on off := by
  intro S lim hu bad h
  by_cases yes : a∈S
  · exact one S lim hu bad (h.addYes yes)
  · exact zero S lim hu bad (h.addNo yes)

#print axioms upperAtlas_from_check
#print axioms upperAtlas_split
#print axioms SixTripleTrace.sound
end UnionClosedBoundary.FiniteMask
