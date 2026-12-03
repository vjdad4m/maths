import BipartiteSignedAdj

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem signed_eigen_scalar (r a f : ℝ) : -r*(a*f)=(-a)*(r*f) := by ring

theorem bipartite_adj_root_neg (c : G.Coloring (Fin 2)) {a : ℝ}
    (r : (G.adjMatrix ℝ).charpoly.IsRoot a) :
    (G.adjMatrix ℝ).charpoly.IsRoot (-a) := by
  obtain ⟨f,act,ne⟩ := (root_iff_nonzero_vector (G.adjMatrix ℝ) a).mp r
  let w : V→ℝ := fun i=>colorSign c i*f i
  refine (root_iff_nonzero_vector (G.adjMatrix ℝ) (-a)).mpr ⟨w,?_,signedAdj_nonzero c ne⟩
  funext i
  change (G.adjMatrix ℝ).mulVec (fun j=>colorSign c j*f j) i=(-a)*(colorSign c i*f i)
  have coord := congrFun act i
  change (G.adjMatrix ℝ).mulVec f i=a*f i at coord
  calc
    _ = -(colorSign c i)*((G.adjMatrix ℝ).mulVec f i) := signed_adj_action G c f i
    _ = -(colorSign c i)*(a*f i) := congrArg (fun q : ℝ=> -(colorSign c i)*q) coord
    _ = _ := signed_eigen_scalar _ _ _

#print axioms bipartite_adj_root_neg
end LapComplement
