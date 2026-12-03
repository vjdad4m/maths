import LapLargestRoot
import RankOneEigenShift
import Mathlib.Combinatorics.SimpleGraph.Clique

open Finset Matrix Polynomial SimpleGraph
namespace CographSpectrum
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem lap_has_zero : (G.lapMatrix ℝ).charpoly.IsRoot 0 := by
  refine (LapComplement.root_iff_nonzero_vector _ 0).mpr ⟨fun _=>1,?_,?_⟩
  · rw [lapMatrix_mulVec_const_eq_zero,zero_smul]
  · intro h
    obtain ⟨u⟩ := ‹Nonempty V›
    have hu := congrFun h u
    norm_num at hu

/-- Physical catalogue row 5012. -/
theorem row5012
    (upper : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a < 2*(G.cliqueNum:ℝ)-2) :
    ¬G.CliqueFree 3 := by
  intro tri
  obtain ⟨S,hS⟩ := G.exists_isNClique_cliqueNum
  have cap : G.cliqueNum≤2 := by
    by_contra! h
    exact (tri.mono (show 3≤G.cliqueNum by omega)) S hS
  by_cases lo : G.cliqueNum≤1
  · have cr : (G.cliqueNum:ℝ)≤1 := by exact_mod_cast lo
    have b := upper _ (lap_has_zero G)
    linarith
  · have nS : 1<S.card := by rw [hS.card_eq]; omega
    obtain ⟨u,v,hu,hv,uv⟩ := Finset.one_lt_card_iff.mp nS
    have deg := (G.degree_pos_iff_exists_adj u).mpr ⟨v,hS.isClique hu hv uv⟩
    obtain ⟨a,ha,low⟩ := LapComplement.exists_root_at_least_degree_succ G u deg
    have b := upper a ha
    have capr : (G.cliqueNum:ℝ)≤2 := by exact_mod_cast cap
    have pos : (1:ℝ)≤G.degree u := by exact_mod_cast (show 1≤G.degree u by omega)
    linarith only [b,low,pos,capr]

/-- Physical catalogue row 5016. -/
theorem row5016
    (upper : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a < (4/3)*(G.maxDegree:ℝ)) :
    ¬G.IsRegularOfDegree 3 := by
  intro reg
  obtain ⟨u⟩ := ‹Nonempty V›
  have deg : 0<G.degree u := by rw [reg u]; decide
  obtain ⟨a,ha,low⟩ := LapComplement.exists_root_at_least_degree_succ G u deg
  have b := upper a ha
  rw [reg.maxDegree_eq] at b
  rw [reg u] at low
  norm_num at b low
  linarith only [b,low]

#print axioms row5012
#print axioms row5016
end CographSpectrum
