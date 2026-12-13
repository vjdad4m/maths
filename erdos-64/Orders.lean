import Order8
import Order10

/-!
# Kernel-checked exclusions through order ten

The two imported modules are generated and checked in the temporary
build directory by check-lean.sh. Their root statements refer to the
fixed order and to the original empty prefix with root label zero.
-/

namespace Erdos64.Prefix.Split

/- The root must have a fresh label and one child. Its only possible
parent set is the singleton containing the root. -/
private def initialEight : State 8 := start 0
example : initialEight.covers 0 1 [0] [[0]] [] = true := by decide +kernel
example : initialEight.covers 0 1 [0] [] [] = false := by decide +kernel
example : initialEight.covers 0 1 [0,1] [[0]] [] = false := by decide +kernel
example : initialEight.covers 0 0 [0] [[0]] [] = false := by decide +kernel

/- Reject repeated vertices and nonexistent edges even when the path
has the requested number of labels. -/
private def line : Erdos64.Prefix.Replay.Matrix 7 := fun i j =>
  decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)
example : onPath Finset.univ line {0,6} ⟨0,1,2,3,4,5,6⟩ = true := by decide +kernel
example : onPath Finset.univ line {0,4} ⟨0,1,2,3,4,5,4⟩ = false := by decide +kernel
example : onPath Finset.univ line {0,6} ⟨0,1,2,3,5,4,6⟩ = false := by decide +kernel

theorem certificates_ten : Certificates 10 := by
  intro n hn he hu
  by_cases hs : n ≤ 6
  · exact Replay.certificates_six n hn he hs
  have : n = 8 ∨ n = 10 := by omega
  rcases this with rfl | rfl
  · exact Order8.refutation
  · exact Order10.refutation

theorem labelled_ten : LabelledSearch 10 := certificates_labelled certificates_ten

/-- Only the twelve even orders 12, 14, ..., 34 remain on this route. -/
def Remaining34 : Prop :=
  ∀ n : ℕ, ∀ hn : 12 ≤ n, n % 2 = 0 → n ≤ 34 → RootRefuted n (by omega)

theorem finish (rest : Remaining34) : Certificates 34 := by
  intro n hn he hu
  by_cases hs : 12 ≤ n
  · exact rest n hs he hu
  · exact certificates_ten n hn he (by omega)

theorem remaining_bipartite_144 {V : Type} [Fintype V] [Nonempty V]
    (rest : Remaining34) (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree Finset.univ E v = 3)
    (hfree : ¬ HasPowerCycle Finset.univ E) : 144 ≤ Fintype.card V :=
  certificates_bipartite_144 (finish rest) E hs hbi hd hfree

#print axioms labelled_ten
#print axioms remaining_bipartite_144
end Erdos64.Prefix.Split
