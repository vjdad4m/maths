import NonplanarRestrainedOrder
import RainbowExtension
import OuterConnectedBasis

namespace MaximumMatchingAugment.NonplanarOrderRowsFurther
open SimpleGraph Finset MatchingTotal
open SlaterNonplanarWitness (V graph parent connected no_independent_edge_drawing)
open NonplanarRestrainedOrder (number restrained_exact)
open private leaves leaf_neighbor leafCount from NonplanarRestrainedOrder
open private exists_min from RainbowExtension

theorem rainbow_two_lower : 18≤RainbowExtension.rainbowNumber graph 2 := by
  obtain ⟨r,R,e⟩ := exists_min graph 2
  have sub : leaves⊆univ.filter (fun v=>r v≠none) := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro emp
    obtain ⟨a,ga,ra⟩ := R v emp 0
    obtain ⟨b,gb,rb⟩ := R v emp 1
    have aeq := (leaf_neighbor v hv a).mp ga
    have beq := (leaf_neighbor v hv b).mp gb
    rw [aeq] at ra
    rw [beq] at rb
    exact (by decide : (0:Fin 2)≠1) (Option.some.inj (ra.symm.trans rb))
  have p := card_le_card sub
  change leaves.card≤RainbowExtension.weight r at p
  rwa [leafCount,e] at p

theorem row5314_witness :
    graph.Connected ∧ ¬CubicAttachment.PlanarTheorem.HasIndependentEdgeDrawing graph ∧
      2*Fintype.card V+2≤3*RainbowExtension.rainbowNumber graph 2 := by
  refine ⟨connected,no_independent_edge_drawing,?_⟩
  have h := rainbow_two_lower
  rw [Fintype.card_fin]
  omega

private abbrev Core := {v : V // v∉leaves}
private abbrev inside : SimpleGraph Core := graph.induce {v | v∉leaves}
private theorem core_paths : ∀ a b : Core,a=b ∨ inside.Adj a b ∨
    ∃ c,inside.Adj a c ∧ inside.Adj c b := by decide
private theorem outer_leaves : OuterConnected graph leaves := by
  refine ⟨?_,?_⟩
  · unfold Dominates
    decide
  · change inside.Connected
    refine {preconnected := fun a b=>?_,nonempty := ⟨⟨0,by decide⟩⟩}
    rcases core_paths a b with rfl|e|⟨c,e,f⟩
    · exact .rfl
    · exact e.reachable
    · exact e.reachable.trans f.reachable

theorem rows5333_5334_witness :
    graph.Connected ∧ ¬CubicAttachment.PlanarTheorem.HasIndependentEdgeDrawing graph ∧
      3*outerNumber graph+7<4*number graph := by
  have h : outerNumber graph≤18 :=
    Nat.sInf_le (s:={n | ∃ D : Finset V,D.card=n ∧ OuterConnected graph D}) ⟨leaves,leafCount,outer_leaves⟩
  rw [restrained_exact]
  exact ⟨connected,no_independent_edge_drawing,by omega⟩

#print axioms row5314_witness
#print axioms rows5333_5334_witness
end MaximumMatchingAugment.NonplanarOrderRowsFurther
