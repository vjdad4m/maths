import CubicMatchingObstruction
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! The bound for every maximal matching, hence for a smallest maximal matching. -/
namespace CubicMatchingIndependence
open Finset SimpleGraph CubicAttachment
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

theorem unmatched_independent (M : G.Subgraph) (hm : Maximal (fun N : G.Subgraph=>N.IsMatching) M) :
    ∀ x∉M.verts,∀ y∉M.verts,¬G.Adj x y := by
  intro x hx y hy xy
  let N := G.subgraphOfAdj xy
  have nmatch : N.IsMatching := Subgraph.IsMatching.subgraphOfAdj xy
  have sep : Disjoint M.support N.support := by
    rw [hm.1.support_eq_verts,nmatch.support_eq_verts,Set.disjoint_left]
    intro z hz zn
    change z∈(G.subgraphOfAdj xy).verts at zn
    rw [subgraphOfAdj_verts] at zn
    rcases Set.mem_insert_iff.mp zn with eq|eq
    · exact hx (eq ▸ hz)
    · exact hy ((Set.mem_singleton_iff.mp eq) ▸ hz)
  have matching := hm.1.sup nmatch sep
  have le : M⊔N≤M := hm.le_of_ge matching le_sup_left
  have nedges : N≤M := le_sup_right.trans le
  exact hx (nedges.1 (by simp [N,subgraphOfAdj_verts]))

theorem matching_size (M : G.Subgraph) [Fintype M.verts] [DecidableRel M.coe.Adj]
    (mat : M.IsMatching) : M.verts.toFinset.card=2*M.coe.edgeFinset.card := by
  have one (x : M.verts) : M.coe.degree x=1 := by
    apply degree_eq_one_iff_existsUnique_adj.mpr
    obtain ⟨y,hy,honly⟩ := mat x.prop
    refine ⟨⟨y,hy.snd_mem⟩,hy,?_⟩
    intro z hz
    exact Subtype.ext (honly z.val hz)
  calc
    M.verts.toFinset.card = Fintype.card M.verts := Set.toFinset_card _
    _ = ∑ _ : M.verts,(1:ℕ) := by simp
    _ = ∑ x : M.verts,M.coe.degree x := by
      apply sum_congr rfl
      intro x _
      exact (one x).symm
    _ = 2*M.coe.edgeFinset.card := M.coe.sum_degrees_eq_twice_card_edges

theorem indep_le_twice_maximal_matching_sub_two [Nonempty V] (cub : ∀ x,G.degree x=3)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    (M : G.Subgraph) [Fintype M.verts] [DecidableRel M.coe.Adj]
    (maximal : Maximal (fun N : G.Subgraph=>N.IsMatching) M) :
    G.indepNum≤2*M.coe.edgeFinset.card-2 := by
  classical
  obtain ⟨A,hA⟩ := G.exists_isNIndepSet_indepNum
  have ind (x) (hx : x∈A) (y) (hy : y∈A) : ¬G.Adj x y := by
    intro adj
    exact hA.isIndepSet hx hy adj.ne adj
  let S := M.verts.toFinset
  let m := M.coe.edgeFinset.card
  have sm : S.card=2*m := matching_size G M maximal.1
  have max' := unmatched_independent G M maximal
  have mm : ∀ x∉S,∀ y∉S,¬G.Adj x y := by simpa [S] using max'
  have inside : ∀ x∈S,∃ y∈S,G.Adj x y := by
    intro x hx
    obtain ⟨y,xy,_⟩ := maximal.1 (Set.mem_toFinset.mp hx)
    exact ⟨y,Set.mem_toFinset.mpr xy.snd_mem,M.adj_sub xy⟩
  have mn := matching_order_bound G cub S m sm mm inside
  have an := cubic_independent_half G cub A ind
  have even : Even (Fintype.card V) := by
    have odd3 : Odd (3:ℕ) := by decide
    simpa [cub,odd3] using G.even_card_odd_degree_vertices
  have n4 : 4≤Fintype.card V := by
    obtain ⟨x⟩ := ‹Nonempty V›
    have d := G.degree_lt_card_verts x
    rw [cub] at d
    omega
  have m2 : m≥2 := by omega
  change G.indepNum≤2*m-2
  rw [←hA.card_eq]
  by_contra bad
  rcases exceptions m (Fintype.card V) A.card m2 even mn an bad with h|h
  · have indB := full_half_bipartition G cub A ind (by omega)
    have tf (x y z) (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) : False := by
      by_cases xa : x∈A <;> by_cases ya : y∈A <;> by_cases za : z∈A
      all_goals solve
      | exact ind x xa y ya xy
      | exact ind x xa z za xz
      | exact ind y ya z za yz
      | exact indB x xa y ya xy
      | exact indB x xa z za xz
      | exact indB y ya z za yz
    have n8 := BridgeWeight.cubic_triangle_free_planar_min_order G cub tf plane
    omega
  · exact ten_exception_nonplanar G cub A ind h.2.2 h.2.1 M maximal.1 (by change S.card=6; omega) max' plane

#print axioms indep_le_twice_maximal_matching_sub_two
end CubicMatchingIndependence
