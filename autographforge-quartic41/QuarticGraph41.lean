import QuarticSumFree01
import QuarticSumFree04
import QuarticSumFree10
import QuarticSumFree16
import QuarticSumFree18
import QuarticSumFree23
import QuarticSumFree25
import QuarticSumFree31
import QuarticSumFree37
import QuarticSumFree40
import QuarticSupport41
import RegularAdjacencyRadius
import Mathlib.Combinatorics.SimpleGraph.Clique

open Finset Matrix Polynomial SimpleGraph
namespace Quartic41
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0

private theorem zero_not_mem : (0:V)∉S := by decide +kernel

private theorem negatives : ∀ a : V,a∈S → -a∈S := by decide +kernel

private theorem sum_free (a b : ↑S) : (a.val+b.val)∉S := by
  have ha := a.property
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with h|h|h|h|h|h|h|h|h|h <;> rw [h]
  · exact sum_free_1 b.val b.property
  · exact sum_free_4 b.val b.property
  · exact sum_free_10 b.val b.property
  · exact sum_free_16 b.val b.property
  · exact sum_free_18 b.val b.property
  · exact sum_free_23 b.val b.property
  · exact sum_free_25 b.val b.property
  · exact sum_free_31 b.val b.property
  · exact sum_free_37 b.val b.property
  · exact sum_free_40 b.val b.property

def graph : SimpleGraph V where
  Adj i j := j-i∈S
  symm := by
    constructor
    intro i j h
    rw [←neg_sub]
    exact negatives _ h
  loopless := by
    constructor
    intro i h
    change i-i∈S at h
    rw [sub_self] at h
    exact zero_not_mem h

instance : DecidableRel graph.Adj := fun i j=>inferInstanceAs (Decidable (j-i∈S))

theorem regular : graph.IsRegularOfDegree 10 := by
  intro i
  rw [←graph.card_neighborFinset_eq_degree i]
  let e : V↪V := ⟨fun d=>d+i,fun a b h=>add_right_cancel h⟩
  have E : graph.neighborFinset i = S.map e := by
    ext j
    rw [graph.mem_neighborFinset,Finset.mem_map]
    change j-i∈S ↔ ∃ d∈S,d+i=j
    constructor
    · intro h
      exact ⟨j-i,h,sub_add_cancel j i⟩
    · rintro ⟨d,h,rfl⟩
      rwa [add_sub_cancel_right]
  rw [E,Finset.card_map]
  decide

theorem triangle_free : graph.CliqueFree 3 := by
  intro T h
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ :=
    Finset.two_lt_card_iff.mp (show 2<T.card by rw [h.card_eq]; decide)
  have exy : y-x∈S := h.isClique hx hy xy
  have exz : z-x∈S := h.isClique hx hz xz
  have eyz : z-y∈S := h.isClique hy hz yz
  have no := sum_free ⟨y-x,exy⟩ ⟨z-y,eyz⟩
  change (y-x)+(z-y)∉S at no
  rw [show (y-x)+(z-y)=z-x by abel] at no
  exact no exz

theorem adjacency_radius :
    (graph.adjMatrix ℝ).charpoly.IsRoot 10 ∧
      ∀ a : ℝ,(graph.adjMatrix ℝ).charpoly.IsRoot a → |a|≤10 := by
  refine ⟨?_,fun a rt=>?_⟩
  · exact LapComplement.regular_degree_is_adj_root graph regular
  · exact LapComplement.adjacency_abs_le_degree_cap graph 10 (fun v=>(regular v).le) rt

#print axioms triangle_free
end Quartic41
