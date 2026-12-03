import HoffmanSingletonGraph
import MooreSpectrumIdentity
import Mathlib.Combinatorics.SimpleGraph.Clique

open Finset Matrix Polynomial SimpleGraph
namespace HoffmanSingleton
set_option linter.unusedSimpArgs false

theorem hof_regular (checks : ∀ u v,common u v=expected u v) : graph.IsRegularOfDegree 7 := by
  intro u
  rw [←graph.card_neighborFinset_eq_degree u]
  have e : graph.neighborFinset u=univ.filter (fun v : Vertex=>edge u v && edge u v) := by
    ext v
    rw [graph.mem_neighborFinset]
    simp [graph]
  rw [e]
  change common u u=7
  rw [checks]
  simp [expected]

theorem hof_triangle_free (checks : ∀ u v,common u v=expected u v) : graph.CliqueFree 3 := by
  intro S h
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ :=
    Finset.two_lt_card_iff.mp (show 2<S.card by rw [h.card_eq]; decide)
  have exy : edge x y=true := h.isClique hx hy xy
  have exz : edge x z=true := h.isClique hx hz xz
  have eyz : edge y z=true := h.isClique hy hz yz
  have no : common x y=0 := by rw [checks]; simp [expected,xy,exy]
  have hit : z∈univ.filter (fun w : Vertex=>edge x w && edge y w) := by simp [exz,eyz]
  have empty : (univ.filter (fun w : Vertex=>edge x w && edge y w)) = ∅ := Finset.card_eq_zero.mp no
  rw [empty] at hit
  exact Finset.notMem_empty z hit

theorem hof_square_entry (u v : Vertex) :
    ((graph.adjMatrix ℝ)*(graph.adjMatrix ℝ)) u v = (common u v:ℝ) := by
  rw [Matrix.mul_apply]
  unfold common
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro w _
  rw [SimpleGraph.adjMatrix_apply,SimpleGraph.adjMatrix_apply]
  have eq := edge_symm w v
  change (if edge u w=true then (1:ℝ) else 0) *
    (if edge w v=true then 1 else 0) = if (edge u w && edge v w)=true then 1 else 0
  rw [eq]
  cases h : edge u w <;> cases k : edge v w <;> simp [h,k]

theorem hof_moore_matrix (checks : ∀ u v,common u v=expected u v) :
    (graph.adjMatrix ℝ)*(graph.adjMatrix ℝ)+(graph.adjMatrix ℝ) =
      (6:ℝ) • (1 : Matrix Vertex Vertex ℝ)+ones := by
  ext i j
  rw [Matrix.add_apply,Matrix.add_apply,hof_square_entry,checks]
  rw [SimpleGraph.adjMatrix_apply]
  change (expected i j:ℝ)+(if edge i j=true then 1 else 0) =
    (6:ℝ)*((1 : Matrix Vertex Vertex ℝ) i j)+1
  by_cases eq : i=j
  · subst j
    norm_num [expected,edge_loopless]
  · cases h : edge i j <;> simp [expected,eq,Matrix.one_apply,h]

#print axioms hof_moore_matrix
end HoffmanSingleton
