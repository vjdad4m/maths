import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

open Finset SimpleGraph
namespace LeafRing
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

abbrev Core := ZMod 40
abbrev Vertex := Core ⊕ (Core × Fin 4)
def center (i : Core) : Vertex := .inl i
def leaf (i : Core) (j : Fin 4) : Vertex := .inr (i,j)

def adj : Vertex→Vertex→Prop
  | .inl i,.inl j => j=i+1 ∨ i=j+1
  | .inl i,.inr j => i=j.1
  | .inr i,.inl j => j=i.1
  | .inr _,.inr _ => False

instance : DecidableRel adj := by
  intro u v
  cases u <;> cases v <;> unfold adj <;> infer_instance

def graph : SimpleGraph Vertex where
  Adj := adj
  symm := by
    constructor
    intro u v e
    cases u <;> cases v <;> simpa [adj,or_comm] using e
  loopless := by
    constructor
    intro u
    cases u with
    | inl i =>
      change ¬(i=i+1 ∨ i=i+1)
      have n : (0:Core)≠1 := by decide
      intro p
      apply n
      exact add_left_cancel (show i+0=i+1 by simpa using p.elim id id)
    | inr i => exact not_false

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel adj)

def fan (i : Core) : Finset Vertex :=
  univ.map ⟨leaf i,fun _ _ e=> (Prod.mk.inj (Sum.inr.inj e)).2⟩

theorem fan_card (i : Core) : (fan i).card=4 := by
  simp [fan]

theorem center_four_neighbors (i : Core) : fan i⊆graph.neighborFinset (center i) := by
  intro v hv
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
  exact (graph.mem_neighborFinset _ _).mpr rfl

theorem center_degree_le (i : Core) : graph.degree (center i)≤6 := by
  rw [←graph.card_neighborFinset_eq_degree]
  have sub : graph.neighborFinset (center i)⊆{center (i+1),center (i-1)} ∪ fan i := by
    intro v hv
    have e := (graph.mem_neighborFinset _ _).mp hv
    cases v with
    | inl j =>
      change j=i+1 ∨ i=j+1 at e
      rcases e with r|r
      · exact mem_union_left _ (by simp [r,center])
      · have z : j=i-1 := by rw [r,add_sub_cancel_right]
        exact mem_union_left _ (by simp [z,center])
    | inr j =>
      obtain ⟨m,k⟩ := j
      change i=m at e
      subst m
      exact mem_union_right _ (mem_map.mpr ⟨k,mem_univ _,rfl⟩)
  apply (card_le_card sub).trans
  exact (card_union_le _ _).trans (by
    rw [fan_card]
    have q : ({center (i+1),center (i-1)}:Finset Vertex).card≤2 := (card_insert_le _ _).trans_eq (by simp)
    omega)

theorem leaf_neighbor (i : Core) (j : Fin 4) :
    graph.neighborFinset (leaf i j)={center i} := by
  ext v
  rw [graph.mem_neighborFinset,mem_singleton]
  cases v <;> simp [graph,leaf,center,adj]

theorem degree_le_six (v : Vertex) : graph.degree v≤6 := by
  cases v with
  | inl i => exact center_degree_le i
  | inr p =>
    obtain ⟨i,j⟩ := p
    change graph.degree (leaf i j)≤6
    rw [←graph.card_neighborFinset_eq_degree,leaf_neighbor,card_singleton]
    decide

theorem not_subcubic : ¬graph.maxDegree≤3 := by
  intro cap
  have p := card_le_card (center_four_neighbors 0)
  rw [fan_card,graph.card_neighborFinset_eq_degree] at p
  linarith only [p,(graph.degree_le_maxDegree (center 0)).trans cap]

end LeafRing
