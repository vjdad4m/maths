import OrderPowerRows
import OuterConnectedBasis

namespace MaximumMatchingAugment.OuterTreePower
open SimpleGraph Finset MatchingTotal
open EulerianTrianglePower (V)
open OrderPowerRows.TreeTriples
open NonplanarOrderRowsFurther (OuterConnected outerNumber)
open TreeCherryZeroForcing (power)

private def leaves : Finset V := univ.filter (fun v=>5≤v.val)
private abbrev Core := {v : V // v∉leaves}
private abbrev inside : SimpleGraph Core := graph.induce {v | v∉leaves}
private def root : Core := ⟨0,by decide⟩
private theorem parent : ∀ a : Core,a=root ∨ ∃ b : Core,inside.Adj a b ∧ b.val.val<a.val.val := by decide
private theorem reach (v : Core) : inside.Reachable v root := by
  rcases parent v with rfl|⟨b,e,l⟩
  · exact .rfl
  · exact e.reachable.trans (reach b)
termination_by v.val.val

private theorem leaf_ok : OuterConnected graph leaves := by
  refine ⟨?_,?_⟩
  · unfold Dominates
    decide
  · change inside.Connected
    exact {preconnected := fun a b=>(reach a).trans (reach b).symm, nonempty := ⟨root⟩}

theorem row5343_counterexample : graph.IsTree ∧
    2*outerNumber graph+3<5*power graph := by
  have cap : outerNumber graph≤10 :=
    Nat.sInf_le (s:={n | ∃ D : Finset V,D.card=n ∧ OuterConnected graph D})
      ⟨leaves,by decide,leaf_ok⟩
  have lo := power_lower
  exact ⟨tree,by omega⟩

#print axioms row5343_counterexample
end MaximumMatchingAugment.OuterTreePower
