import StarAdjCharpoly
import StarCographIso
import PathSpectralRows
import Mathlib.Algebra.Polynomial.RingDivision

open Finset SimpleGraph Matrix Polynomial StarCoordinates StarMatrixPolynomials StarCographIso
open scoped BigOperators

namespace StarAdjacencyRows
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem adjacency_zero_mult (m : ℕ) :
    ((graph m).adjMatrix ℝ).charpoly.rootMultiplicity 0=m := by
  let Q : ℝ[X] := X^2-C ((m:ℝ)+1)
  have nz : Q.eval 0≠0 := by
    simp [Q]
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hQ : Q≠0 := fun e=>nz (by rw [e]; simp)
  have notroot : ¬Q.IsRoot 0 := nz
  have rm : Q.rootMultiplicity 0=0 := rootMultiplicity_eq_zero notroot
  rw [adjacency_charpoly]
  change (Q*X^m).rootMultiplicity 0=m
  have eq := rootMultiplicity_mul_X_sub_C_pow (a:=(0:ℝ)) (n:=m) hQ
  simpa [rm] using eq

theorem row1432 {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) [DecidableRel G.Adj] (hn : 2≤Fintype.card U)
    (tr : G.IsTree) (p4 : P4Free G) :
    G.maxDegree-1=(G.adjMatrix ℝ).charpoly.rootMultiplicity 0 := by
  obtain ⟨m,sz,⟨F⟩⟩ := nontrivial_cograph_tree_iso hn tr p4
  have c : (graph m).degree none=m+1 := by
    rw [←card_neighborFinset_eq_degree]
    have e : (graph m).neighborFinset none=(univ : Finset (V m)).erase none := by
      ext v
      simp [graph,starGraph_adj,ne_comm]
    rw [e,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_option,Fintype.card_fin]
    omega
  have lb : m+1≤G.maxDegree := by
    have z := G.degree_le_maxDegree (F none)
    simpa only [F.degree_eq,c] using z
  have up : G.maxDegree≤m+1 := G.maxDegree_le_of_forall_degree_le _ (fun v=>by
    have e := G.degree_lt_card_verts v
    omega)
  rw [←PathSpectralRows.charpoly_iso F,adjacency_zero_mult]
  omega

#print axioms adjacency_zero_mult
#print axioms row1432
end StarAdjacencyRows
