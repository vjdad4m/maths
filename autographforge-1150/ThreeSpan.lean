import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Any three vertices in a tree span a path with one extra arm. -/
namespace TreeTriameter
open Finset SimpleGraph
open scoped Sym2
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

private theorem bridge_reach (H : G.Subgraph) (C : H.Connected)
    (x y : V) (hx : x∈H.verts) (hy : y∈H.verts)
    (e : Sym2 V) (no : e∉H.edgeSet) :
    (G.deleteEdges {e}).Reachable x y := by
  let f : H.coe →g G.deleteEdges {e} := {
    toFun := Subtype.val
    map_rel' := by
      intro a b ab
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨H.adj_sub ab,?_⟩
      intro p
      have E : s(a.val,b.val)=e := by simpa using p
      exact no (E ▸ H.mem_edgeSet.mpr ab)
  }
  exact Reachable.map f (C ⟨x,hx⟩ ⟨y,hy⟩)

theorem connected_subtree_induced (acy : G.IsAcyclic) {H : G.Subgraph} (C : H.Connected)
    {x y : V} (hx : x∈H.verts) (hy : y∈H.verts) (adj : G.Adj x y) : H.Adj x y := by
  by_contra no
  have E : s(x,y)∉H.edgeSet := fun h=>no (H.mem_edgeSet.mp h)
  have B := (isAcyclic_iff_forall_adj_isBridge.mp acy) adj
  exact (isBridge_iff.mp B) (bridge_reach H C x y hx hy _ E)

theorem outside_at_most_one (acy : G.IsAcyclic) {H : G.Subgraph} (C : H.Connected)
    {x y z : V} (hx : x∈H.verts) (hy : y∈H.verts) (hz : z∉H.verts)
    (xz : G.Adj x z) (yz : G.Adj y z) : x=y := by
  by_contra xy
  have no : s(x,z)∉H.edgeSet := fun h=>hz (H.edge_vert (H.mem_edgeSet.mp h).symm)
  have R := bridge_reach H C x y hx hy s(x,z) no
  have F : (G.deleteEdges {s(x,z)}).Adj y z := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨yz,?_⟩
    intro E
    have H : s(y,z)=s(x,z) := by simpa using E
    rcases (Sym2.mk_eq_mk_iff (p:=(y,z)) (q:=(x,z))).mp H with H|H
    · exact xy (congrArg Prod.fst H).symm
    · exact xz.ne (congrArg Prod.snd H).symm
  have B := (isAcyclic_iff_forall_adj_isBridge.mp acy) xz
  exact (isBridge_iff.mp B) (R.trans F.reachable)

private theorem path_neighbors {a b x : V} {p : G.Walk a b} (hp : p.IsPath) :
    ∃ T : Finset V,T.card≤2 ∧ ∀ y,p.toSubgraph.Adj x y → y∈T := by
  classical
  by_cases isnil : p.Nil
  · exact ⟨∅,by simp,fun _ e=>False.elim ((p.not_nil_of_adj_toSubgraph e) isnil)⟩
  by_cases xP : x∈p.support
  · obtain ⟨i,he,hi⟩ := Walk.mem_support_iff_exists_getVert.mp xP
    by_cases h0 : i=0
    · subst i
      have ex : x=a := by simpa using he.symm
      exact ⟨{p.snd},by simp,fun y e=>by
        have E : y∈p.toSubgraph.neighborSet a := ex ▸ e
        rw [hp.neighborSet_toSubgraph_startpoint isnil] at E
        simpa using E⟩
    · by_cases hi2 : i=p.length
      · subst i
        have ex : x=b := by simpa using he.symm
        exact ⟨{p.penultimate},by simp,fun y e=>by
          have E : y∈p.toSubgraph.neighborSet b := ex ▸ e
          rw [hp.neighborSet_toSubgraph_endpoint isnil] at E
          simpa using E⟩
      · have j : i<p.length := by omega
        exact ⟨{p.getVert (i-1),p.getVert (i+1)},card_le_two,fun y e=>by
          have E : y∈p.toSubgraph.neighborSet x := e
          rw [←he,hp.neighborSet_toSubgraph_internal h0 j] at E
          simpa using E⟩
  · exact ⟨∅,by simp,fun _ e=>False.elim (xP (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert e)))⟩

private theorem path_endpoint_neighbors {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    ∃ T : Finset V,T.card≤1 ∧ ∀ y,p.toSubgraph.Adj b y → y∈T := by
  classical
  by_cases isnil : p.Nil
  · exact ⟨∅,by simp,fun _ e=>False.elim ((p.not_nil_of_adj_toSubgraph e) isnil)⟩
  exact ⟨{p.penultimate},by simp,fun y e=>by
    have H : y∈p.toSubgraph.neighborSet b := e
    rw [hp.neighborSet_toSubgraph_endpoint isnil] at H
    simpa using H⟩

theorem span_budget [DecidableRel G.Adj] (acy : G.IsAcyclic) (a b c : V)
    (ab : G.Reachable a b) (ca : G.Reachable c a) :
    ∃ (H : G.Subgraph) (m : V) (S : Finset V),
      H.Connected ∧ (∀ x,x∈S ↔ x∈H.verts) ∧ m∈S ∧
      (∀ x∈S, ((G.neighborFinset x)∩S).card≤2+(if x=m then 1 else 0)) ∧
      G.dist a b+G.dist b c+G.dist c a≤2*(S.card-1) := by
  classical
  obtain ⟨p,hp,plen⟩ := ab.exists_path_of_dist
  let A := p.support.toFinset
  have Ane : A.Nonempty := ⟨a,by simp [A]⟩
  obtain ⟨m,hm,min⟩ := exists_min_image A (G.dist c) Ane
  have mp : m∈p.support := List.mem_toFinset.mp hm
  have cm := ca.trans (p.takeUntil m mp).reachable
  obtain ⟨q,hq,qlen⟩ := cm.exists_path_of_dist
  let B := q.support.toFinset
  have inter {x : V} (h1 : x∈p.support) (h2 : x∈q.support) : x=m := by
    by_contra ne
    have h := q.length_takeUntil_lt_length h2 ne
    have l := SimpleGraph.dist_le (q.takeUntil x h2)
    have n := min x (List.mem_toFinset.mpr h1)
    change q.length=G.dist c m at qlen
    omega
  let H := p.toSubgraph ⊔ q.toSubgraph
  have HC : H.Connected := Subgraph.connected_sup p.toSubgraph_connected.preconnected
    q.toSubgraph_connected.preconnected
    ⟨m,p.mem_verts_toSubgraph.mpr mp,q.end_mem_verts_toSubgraph⟩
  let S := A∪B
  have mem (x : V) : x∈S ↔ x∈H.verts := by simp [S,A,B,H]
  have I : A∩B={m} := by
    ext x; constructor
    · intro h
      obtain ⟨P,Q⟩ := mem_inter.mp h
      exact mem_singleton.mpr (inter (List.mem_toFinset.mp P) (List.mem_toFinset.mp Q))
    · intro h
      have e := mem_singleton.mp h
      subst x
      exact mem_inter.mpr ⟨hm,List.mem_toFinset.mpr q.end_mem_support⟩
  have cards : S.card=p.length+q.length+1 := by
    have Aeq : A.card=p.length+1 := (List.toFinset_card_of_nodup hp.support_nodup).trans p.length_support
    have Beq : B.card=q.length+1 := (List.toFinset_card_of_nodup hq.support_nodup).trans q.length_support
    have c := card_union_add_card_inter A B
    change S.card+(A∩B).card=A.card+B.card at c
    rw [I,card_singleton,Aeq,Beq] at c
    omega
  refine ⟨H,m,S,HC,mem,mem_union_left _ hm,?_,?_⟩
  · intro x xs
    have k (y : V) (hy : y∈G.neighborFinset x∩S) : H.Adj x y := by
      obtain ⟨ab,sy⟩ := mem_inter.mp hy
      exact connected_subtree_induced acy HC ((mem x).mp xs) ((mem y).mp sy) ((G.mem_neighborFinset x y).mp ab)
    have edge (y : V) (e : H.Adj x y) : p.toSubgraph.Adj x y ∨ q.toSubgraph.Adj x y := e
    by_cases atM : x=m
    · subst x
      obtain ⟨T,tl,tm⟩ := path_neighbors (x:=m) hp
      obtain ⟨U,ul,um⟩ := path_endpoint_neighbors hq
      have inc : G.neighborFinset m∩S⊆T∪U := by
        intro y hy
        exact (edge y (k y hy)).elim (fun z=>mem_union_left _ (tm y z)) (fun z=>mem_union_right _ (um y z))
      have K := (card_le_card inc).trans (card_union_le _ _)
      rw [if_pos (show m=m from rfl)]
      omega
    · simp only [if_neg atM,Nat.add_zero]
      by_cases xp : x∈p.support
      · obtain ⟨T,tl,tm⟩ := path_neighbors (x:=x) hp
        suffices (G.neighborFinset x∩S)⊆T from (card_le_card this).trans tl
        intro y hy
        rcases edge y (k y hy) with e|e
        · exact tm y e
        · exact False.elim (atM (inter xp (q.mem_verts_toSubgraph.mp (q.toSubgraph.edge_vert e))))
      · obtain ⟨T,tl,tm⟩ := path_neighbors (x:=x) hq
        suffices (G.neighborFinset x∩S)⊆T from (card_le_card this).trans tl
        intro y hy
        rcases edge y (k y hy) with e|e
        · exact False.elim (xp (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert e)))
        · exact tm y e
  · have L := congrArg Walk.length (p.take_spec mp)
    rw [Walk.length_append] at L
    have X := SimpleGraph.dist_le ((p.takeUntil m mp).append q.reverse)
    have Y := SimpleGraph.dist_le (q.append (p.dropUntil m mp))
    rw [Walk.length_append,Walk.length_reverse] at X
    rw [Walk.length_append] at Y
    rw [show G.dist a c=G.dist c a from dist_comm] at X
    rw [show G.dist c b=G.dist b c from dist_comm] at Y
    change p.length=G.dist a b at plen
    rw [cards]
    omega

theorem span_def [DecidableRel G.Adj] (acy : G.IsAcyclic) (a b c : V)
    (ab : G.Reachable a b) (ca : G.Reachable c a) :
    ∃ (H : G.Subgraph) (m : V) (S : Finset V),
      H.Connected ∧ (∀ x,x∈S ↔ x∈H.verts) ∧ m∈S ∧
      (∀ x∈S,x≠m → ((G.neighborFinset x)∩S).card≤2) ∧
      G.dist a b+G.dist b c+G.dist c a≤2*(S.card-1) := by
  obtain ⟨H,m,S,HC,mem,hm,deg,d⟩ := span_budget acy a b c ab ca
  exact ⟨H,m,S,HC,mem,hm,fun x xs ne=>by simpa only [if_neg ne,Nat.add_zero] using deg x xs,d⟩

#print axioms span_budget
#print axioms span_def
end TreeTriameter
