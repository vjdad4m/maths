import PathOuterRoman
import RomanDiameter

open SimpleGraph Finset OuterDiameter
open scoped BigOperators

namespace PathOuterDoubleRoman
set_option maxHeartbeats 3000000

private instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b=>decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

theorem counterexample_family (k : ℕ) (hk : 6≤k) :
    (11/12 : ℚ)*RomanDiameter.doubleRomanNumber (pathGraph (3*k))-3/4<
      (gamma (pathGraph (3*k)) : ℚ) := by
  let G := pathGraph (3*k)
  have dr := (RomanDiameter.paths_multiple_three_sharp k (by omega)).2.2
  have o := ExactPathOuterMaximal.exact_outer G (by omega : 4≤3*k) Iso.refl
  change (11/12 : ℚ)*RomanDiameter.doubleRomanNumber G-3/4<(gamma G : ℚ)
  rw [o,show RomanDiameter.doubleRomanNumber G=3*k from dr]
  have sub : (((3*k-2 : ℕ) : ℚ))=3*(k:ℚ)-2 := by
    rw [Nat.cast_sub (by omega : 2≤3*k)]
    simp
  rw [sub]
  push_cast
  have kk : (6:ℚ)≤k := by exact_mod_cast hk
  linarith

theorem row2419_false :
    PathOuterRoman.P18.IsTree ∧ ClawFreeTree.ClawFree PathOuterRoman.P18 ∧
    (11/12 : ℚ)*RomanDiameter.doubleRomanNumber PathOuterRoman.P18-3/4<
      (gamma PathOuterRoman.P18:ℚ) :=
  ⟨PathOuterRoman.p18_tree,PathOuterRoman.p18_clawfree,counterexample_family 6 (by decide)⟩

#print axioms counterexample_family
#print axioms row2419_false
end PathOuterDoubleRoman
