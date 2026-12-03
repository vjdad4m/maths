import TriangleFreeTriameter

namespace MaximumMatchingAugment.TriameterDisconnectedDegree
open SimpleGraph Finset
abbrev V := Fin 5

def E (a b : V) : Prop := a.val<4 ∧ b.val<4 ∧
  (a.val+1=b.val ∨ b.val+1=a.val)
instance (a b : V) : Decidable (E a b) := by unfold E; infer_instance

def graph : SimpleGraph V where
  Adj := E
  symm := ⟨fun _ _ h=>⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h=>by rcases h.2.2 with h|h <;> omega⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel E)

theorem max_degree : graph.maxDegree=2 := by decide
private theorem isolated : ∀ a, ¬graph.Adj a 4 := by decide

private theorem edge_bound {a b : V} (e : graph.Adj a b) : b.val≤a.val+1 := by
  change E a b at e
  rcases e.2.2 with h|h <;> omega

private theorem walk_bound {a b : V} (w : graph.Walk a b) : b.val≤a.val+w.length := by
  induction w with
  | nil => simp
  | cons e t ih =>
    have h := edge_bound e
    simp only [Walk.length_cons]
    omega

private theorem cannot_reach_four {a : V} (ha : a≠4) (p : graph.Walk a 4) : False := by
  have aux {a b : V} (p : graph.Walk a b) : b=4 → a=4 := by
    induction p with
    | nil => exact id
    | @cons a b c e p IH =>
      intro hc
      have hb := IH hc
      subst b
      exact False.elim (isolated a e)
  exact ha (aux p rfl)

theorem disconnected : ¬graph.Connected := by
  intro h
  obtain ⟨p⟩ := h (0:V) (4:V)
  exact cannot_reach_four (by decide) p

private theorem dist_bound {a b : V} (h : graph.Reachable a b) : b.val≤a.val+graph.dist a b := by
  obtain ⟨p,len⟩ := h.exists_walk_length_eq_dist
  rw [←len]
  exact walk_bound p

theorem triameter_lower : 6≤TriangleFreeTriameter.triameter graph := by
  have e01 : graph.Adj 0 1 := by decide
  have e12 : graph.Adj 1 2 := by decide
  have e23 : graph.Adj 2 3 := by decide
  have r13 := e12.reachable.trans e23.reachable
  have h01 := dist_bound e01.reachable
  have h03 := dist_bound (e01.reachable.trans r13)
  have h13 := dist_bound r13
  have L := TriangleFreeTriameter.le_triameter graph
    (show (0:V)≠1 by decide) (show (0:V)≠3 by decide) (show (1:V)≠3 by decide)
  change 1≤0+graph.dist 0 1 at h01
  change 3≤0+graph.dist 0 3 at h03
  change 3≤1+graph.dist 1 3 at h13
  omega

theorem row5159_counterexample :
    5*graph.maxDegree≤6*TriangleFreeTriameter.triameter graph ∧ ¬graph.Connected := by
  rw [max_degree]
  exact ⟨by have h := triameter_lower; omega,disconnected⟩

theorem row5160_counterexample :
    graph.maxDegree+2≤TriangleFreeTriameter.triameter graph ∧ ¬graph.Connected := by
  rw [max_degree]
  exact ⟨by have h := triameter_lower; omega,disconnected⟩

#print axioms row5159_counterexample
#print axioms row5160_counterexample
end MaximumMatchingAugment.TriameterDisconnectedDegree
