import Twelve
import Order14

/-!
# Checked exclusions through fourteen and the power-of-two exception

The distance t is now 16. The divisibility condition used at t = 14
fails here, so use the full alternative and keep its equality case.
-/

namespace Erdos64.Prefix.Split

theorem certificates_fourteen : Certificates 14 := by
  intro n hn he hu
  by_cases hs : n ≤ 12
  · exact certificates_twelve n hn he hs
  have : n = 14 := by omega
  subst n
  exact Order14.refutation

theorem labelled_fourteen : LabelledSearch 14 := certificates_labelled certificates_fourteen

/-- Only the even roots 16, 18, ..., 34 remain on this route. -/
def AboveFourteen : Prop :=
  ∀ n : ℕ, ∀ hn : 16 ≤ n, n % 2 = 0 → n ≤ 34 → RootRefuted n (by omega)

theorem finish_fourteen (rest : AboveFourteen) : Certificates 34 := by
  intro n hn he hu
  by_cases hs : 16 ≤ n
  · exact rest n hs he hu
  · exact certificates_fourteen n hn he (by omega)

variable {V : Type} [Fintype V] [Nonempty V]

/-- Every cubic bipartite counterexample has at least 64 vertices,
or it has 62 vertices and the ordinary cubic exclusion through 16 fails. -/
theorem bipartite_62_or_64 (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree Finset.univ E v = 3)
    (hfree : ¬ HasPowerCycle Finset.univ E) :
    64 ≤ Fintype.card V ∨ (Fintype.card V = 62 ∧ ¬ Exclusion 0 16) := by
  rcases bipartite_alternative (t := 16) (by decide)
    (labelled_exclusion labelled_fourteen) E hs hbi hd hfree with h | ⟨h,_,hf⟩
  · exact Or.inl h
  · exact Or.inr ⟨by omega,hf⟩

theorem bipartite_62 (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree Finset.univ E v = 3)
    (hfree : ¬ HasPowerCycle Finset.univ E) : 62 ≤ Fintype.card V := by
  rcases bipartite_62_or_64 E hs hbi hd hfree with h | ⟨h,_⟩ <;> omega

theorem above_fourteen_bipartite_144 (rest : AboveFourteen)
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree Finset.univ E v = 3)
    (hfree : ¬ HasPowerCycle Finset.univ E) : 144 ≤ Fintype.card V :=
  certificates_bipartite_144 (finish_fourteen rest) E hs hbi hd hfree

#print axioms labelled_fourteen
#print axioms bipartite_62_or_64
#print axioms bipartite_62
#print axioms above_fourteen_bipartite_144
end Erdos64.Prefix.Split
