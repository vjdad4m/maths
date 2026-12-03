import StarLapTransfer
import StarLapPolynomialRoots

open Matrix SimpleGraph Polynomial StarCographIso
namespace StarMatrixPolynomials

theorem cograph_tree_lap_greatest {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (hn : 2≤Fintype.card U)
    (tr : G.IsTree) (p4 : P4Free G) :
    IsGreatest {a : ℝ | ((G.lapMatrix ℝ).charpoly).IsRoot a} (Fintype.card U:ℝ) := by
  obtain ⟨m,sz,f⟩ := cograph_tree_lap_factor G hn tr p4
  have w : (Fintype.card U:ℝ)=(m:ℝ)+2 :=
    (congrArg (fun n : ℕ => (n:ℝ)) sz).trans (Nat.cast_add m 2)
  have two : (1:ℝ)≤2 := one_le_two
  have pos : (1:ℝ)≤(m:ℝ)+2 := two.trans (le_add_of_nonneg_left (Nat.cast_nonneg m))
  change (G.lapMatrix ℝ).charpoly=StarLapRoots.model ((m:ℝ)+2) m at f
  rw [f,w]
  exact StarLapRoots.greatest _ _ pos

#print axioms cograph_tree_lap_greatest
end StarMatrixPolynomials
