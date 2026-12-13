import Fourteen
import Order16

/-!
# Checked exclusions through sixteen

The order-16 proof uses the incompatible-set rule and checked
permutations. At t = 18 the sphere bound has no divisibility exception.
-/

namespace Erdos64.Prefix.Split

theorem certificates_sixteen : Certificates 16 := by
  intro n hn he hu
  by_cases hs : n ≤ 14
  · exact certificates_fourteen n hn he hs
  have : n = 16 := by omega
  subst n
  exact Order16.refutation

theorem labelled_sixteen : LabelledSearch 16 := certificates_labelled certificates_sixteen

def AboveSixteen : Prop :=
  ∀ n : ℕ, ∀ hn : 18 ≤ n, n % 2 = 0 → n ≤ 34 → RootRefuted n (by omega)

theorem finish_sixteen (rest : AboveSixteen) : Certificates 34 := by
  intro n hn he hu
  by_cases hs : 18 ≤ n
  · exact rest n hs he hu
  · exact certificates_sixteen n hn he (by omega)

variable {V : Type} [Fintype V] [Nonempty V]

theorem bipartite_72 (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree Finset.univ E v = 3)
    (hfree : ¬ HasPowerCycle Finset.univ E) : 72 ≤ Fintype.card V :=
  labelled_bipartite_bound (t := 18) (by decide) (by decide) labelled_sixteen E hs hbi hd hfree

theorem above_sixteen_bipartite_144 (rest : AboveSixteen)
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree Finset.univ E v = 3)
    (hfree : ¬ HasPowerCycle Finset.univ E) : 144 ≤ Fintype.card V :=
  certificates_bipartite_144 (finish_sixteen rest) E hs hbi hd hfree

#print axioms labelled_sixteen
#print axioms bipartite_72
#print axioms above_sixteen_bipartite_144
end Erdos64.Prefix.Split
