import Orders
import Order12

/-!
# Extension of the checked exclusions through order twelve

The optional replay imports all seven parts of the order-twelve tree via
Order12. The interface below only depends on their assembled root proof.
-/

namespace Erdos64.Prefix.Split

theorem certificates_twelve : Certificates 12 := by
  intro n hn he hu
  by_cases hs : n ≤ 10
  · exact certificates_ten n hn he hs
  have : n = 12 := by omega
  subst n
  exact Order12.refutation

theorem labelled_twelve : LabelledSearch 12 := certificates_labelled certificates_twelve

theorem bipartite_56 {V : Type} [Fintype V] [Nonempty V]
    (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree Finset.univ E v = 3)
    (hfree : ¬ HasPowerCycle Finset.univ E) : 56 ≤ Fintype.card V :=
  labelled_bipartite_bound (t := 14) (by decide) (by decide) labelled_twelve E hs hbi hd hfree

/-- The outstanding order range on the extended replay route. -/
def AboveTwelve : Prop :=
  ∀ n : ℕ, ∀ hn : 14 ≤ n, n % 2 = 0 → n ≤ 34 → RootRefuted n (by omega)

theorem finish_twelve (rest : AboveTwelve) : Certificates 34 := by
  intro n hn he hu
  by_cases hs : 14 ≤ n
  · exact rest n hs he hu
  · exact certificates_twelve n hn he (by omega)

theorem above_twelve_bipartite_144 {V : Type} [Fintype V] [Nonempty V]
    (rest : AboveTwelve) (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree Finset.univ E v = 3)
    (hfree : ¬ HasPowerCycle Finset.univ E) : 144 ≤ Fintype.card V :=
  certificates_bipartite_144 (finish_twelve rest) E hs hbi hd hfree

#print axioms labelled_twelve
#print axioms bipartite_56
#print axioms above_twelve_bipartite_144
end Erdos64.Prefix.Split
