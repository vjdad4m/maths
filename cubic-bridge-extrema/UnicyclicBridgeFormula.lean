import BridgeQuotientExact
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! A connected graph that becomes a tree on deletion of one edge has
exactly the bridges outside the cycle formed by that edge and its tree path. -/
namespace CubicExtremalCut
open Finset SimpleGraph CubicOddDeficiency
open scoped Sym2
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (Q : SimpleGraph V) [DecidableRel Q.Adj]

theorem unicyclic_bridge_formula {a b : V} (ab : Q.Adj a b)
    (tree : (Q.deleteEdges {s(a,b)}).IsTree)
    {p : (Q.deleteEdges {s(a,b)}).Walk a b} (path : p.IsPath) :
    bridgeCount Q+(p.length+1)=Q.edgeFinset.card := by
  classical
  let T := Q.deleteEdges {s(a,b)}
  let w : Q.Walk a b := p.mapLe (deleteEdges_le _)
  have pathw : w.IsPath := (Walk.isPath_mapLe (deleteEdges_le _)).mpr path
  have E : w.edges=p.edges := by simp [w]
  have no : s(a,b)∉w.edges := by
    intro h
    have e := p.edges_subset_edgeSet (E ▸ h)
    rw [edgeSet_deleteEdges] at e
    exact e.2 (Set.mem_singleton _)
  let c : Q.Walk b b := .cons ab.symm w
  have cycle : c.IsCycle := by
    change (Walk.cons ab.symm w).IsCycle
    exact Path.cons_isCycle ⟨w,pathw⟩ ab.symm (by rw [Sym2.eq_swap]; exact no)
  have c_edges : c.edges=s(b,a)::w.edges := rfl
  have every (e : Sym2 V) (he : e∈Q.edgeSet) : ¬Q.IsBridge e ↔ e∈c.edges := by
    refine ⟨?_,fun C bridge=>bridge.notMem_edges_of_isCycle cycle C⟩
    intro notB
    by_contra notCycle
    have eab : e≠s(a,b) := by
      intro h
      exact notCycle (by simp [c_edges,h,Sym2.eq_swap])
    have eout : e∉w.edges := fun h=>notCycle (c_edges.symm ▸ List.mem_cons_of_mem _ h)
    have eT : e∈T.edgeSet := by
      change e∈(Q.deleteEdges {s(a,b)}).edgeSet
      rw [edgeSet_deleteEdges]
      exact ⟨he,by simpa using eab⟩
    have hT := (isAcyclic_iff_forall_isBridge (G:=T)).mp tree.isAcyclic eT
    have stepab : (T.deleteEdges {e}).Reachable a b := by
      refine ⟨p.toDeleteEdges {e} ?_⟩
      intro j jIn hm
      obtain rfl : j=e := Set.mem_singleton_iff.mp hm
      exact eout (E.symm ▸ jIn)
    have transfer {x y : V} (walk : (Q.deleteEdges {e}).Walk x y) :
        (T.deleteEdges {e}).Reachable x y := by
      induction walk with
      | nil => exact .rfl
      | @cons u v z adj _ ih =>
        obtain ⟨H,ne⟩ := deleteEdges_adj.mp adj
        by_cases eq : s(u,v)=s(a,b)
        · rcases (Sym2.mk_eq_mk_iff (p:=(u,v)) (q:=(a,b))).mp eq with l|r
          · have x : u=a := congrArg Prod.fst l
            have y : v=b := congrArg Prod.snd l
            exact (x.symm ▸ y.symm ▸ stepab : (T.deleteEdges {e}).Reachable u v).trans ih
          · have x : u=b := congrArg Prod.fst r
            have y : v=a := congrArg Prod.snd r
            exact (x.symm ▸ y.symm ▸ stepab.symm : (T.deleteEdges {e}).Reachable u v).trans ih
        · have eQ : T.Adj u v := deleteEdges_adj.mpr ⟨H,by simpa using eq⟩
          exact (deleteEdges_adj.mpr ⟨eQ,ne⟩ : (T.deleteEdges {e}).Adj u v).reachable.trans ih
    apply notB
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro r
      exact hT (transfer r.some)
  have U : (Q.edgeFinset.filter fun e=>¬Q.IsBridge e)=c.edges.toFinset := by
    ext e
    rw [mem_filter,List.mem_toFinset]
    exact ⟨fun ⟨he,h⟩=>(every _ (Q.mem_edgeFinset.mp he)).mp h,fun hc=>
      ⟨Q.mem_edgeFinset.mpr (c.edges_subset_edgeSet hc),(every _ (c.edges_subset_edgeSet hc)).mpr hc⟩⟩
  have c_card : c.edges.toFinset.card=p.length+1 := by
    rw [List.toFinset_card_of_nodup cycle.isTrail.edges_nodup,Walk.length_edges]
    simp [c,w,Walk.length_cons,Nat.add_comm]
  have H := card_filter_add_card_filter_not (s:=Q.edgeFinset) Q.IsBridge
  rw [U,c_card] at H
  exact H

#print axioms unicyclic_bridge_formula
end CubicExtremalCut
