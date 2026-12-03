import SignlessLaplacianZero
import SignlessEqualityEnergy

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem connected_lap_bound_eq_neg_two_adj_root (con : G.Connected) {a : ℝ}
    (root : (G.adjMatrix ℝ).charpoly.IsRoot a)
    (bound : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤ -2*a) :
    ∃ d : ℕ,G.IsRegularOfDegree d ∧ a= -(d:ℝ) := by
  obtain ⟨f,act,ne⟩ := (root_iff_nonzero_vector (G.adjMatrix ℝ) a).mp root
  have en := signless_zero_from_exact_bound G f a act bound
  have alt := signless_zero_alternates G en
  have all := alternate_all_nonzero G con ne alt
  have deg (i : V) : a= -(G.degree i:ℝ) := by
    have e := alternate_adj_equals_degree G alt i
    rw [act] at e
    change a*f i= -(G.degree i:ℝ)*f i at e
    exact mul_right_cancel₀ (all i) e
  obtain ⟨v⟩ := con.nonempty
  refine ⟨G.degree v,fun i=>?_,deg v⟩
  have q : (G.degree i:ℝ)=(G.degree v:ℝ) := by linarith only [deg i,deg v]
  exact_mod_cast q

#print axioms connected_lap_bound_eq_neg_two_adj_root
end LapComplement
