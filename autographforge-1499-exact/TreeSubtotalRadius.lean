import TreeDiameterMidpoint
import ClawFreeDegreeCoverBound
import CycleTotalRadius

open SimpleGraph Finset ClawFreeDegreeCoverBound
open scoped BigOperators

namespace TreeSubtotalRadius
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def leaves : Finset V := univ.filter (fun v=>G.degree v=1)

theorem total_surplus (hn : 2≤Fintype.card V) (tr : G.IsTree) :
    (∑ v,(G.degree v-2))+2=(leaves G).card := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have eq (v : V) :
      G.degree v+(if G.degree v=1 then 1 else 0)=2+(G.degree v-2) := by
    have e := tr.connected.preconnected.degree_pos_of_nontrivial v
    split <;> omega
  have s := sum_congr rfl (fun v (_ : v∈(univ : Finset V))=>eq v)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one,
    sum_const,Nat.nsmul_eq_mul,card_univ] at s
  have h := G.sum_degrees_eq_twice_card_edges
  have z := tr.card_edgeFinset
  change (∑ v,G.degree v)+(leaves G).card=Fintype.card V*2+∑ v,(G.degree v-2) at s
  omega

private theorem leaf_at_end {a b : V} {P : G.Walk a b} (p : P.IsPath)
    {v : V} (vP : v∈P.support) (leaf : G.degree v=1) : v=a ∨ v=b := by
  obtain ⟨i,hi,il⟩ := Walk.mem_support_iff_exists_getVert.mp vP
  by_cases z : i=0
  · exact Or.inl (by simpa [z] using hi.symm)
  by_cases e : i=P.length
  · exact Or.inr (by simpa [e] using hi.symm)
  have left : G.Adj v (P.getVert (i-1)) := by
    have d := P.adj_getVert_succ (i:=i-1) (by omega)
    rw [show i-1+1=i by omega,hi] at d
    exact d.symm
  have right : G.Adj v (P.getVert (i+1)) := by
    have d := P.adj_getVert_succ (i:=i) (by omega)
    rwa [hi] at d
  have ne : P.getVert (i-1)≠P.getVert (i+1) := by
    intro h
    have hl : i-1∈{i : ℕ | i≤P.length} := by change i-1≤P.length; omega
    have hr : i+1∈{i : ℕ | i≤P.length} := by change i+1≤P.length; omega
    have eq := p.getVert_injOn hl hr h
    omega
  obtain ⟨u,_,un⟩ := degree_eq_one_iff_existsUnique_adj.mp leaf
  exact False.elim (ne ((un _ left).trans (un _ right).symm))

theorem longest_path_with_leaves (tr : G.IsTree) :
    G.diam+1+(leaves G).card≤Fintype.card V+2 := by
  classical
  let _ : Nonempty V := tr.connected.nonempty
  obtain ⟨a,b,h⟩ := G.exists_dist_eq_diam
  obtain ⟨P,p,l⟩ := tr.connected.exists_path_of_dist a b
  let T := P.support.toFinset
  let L := leaves G
  have sz : T.card=G.diam+1 := by
    unfold T
    rw [List.toFinset_card_of_nodup ((Walk.isPath_def _).mp p),Walk.length_support,l,h]
  have cross : L∩T⊆{a,b} := by
    intro x xm
    obtain ⟨xL,xT⟩ := mem_inter.mp xm
    have e := leaf_at_end G p (List.mem_toFinset.mp xT) (mem_filter.mp xL).2
    simpa using e
  have col : (L∩T).card≤2 := (card_le_card cross).trans (by simpa using (card_insert_le a ({b} : Finset V)))
  have union := card_union_add_card_inter L T
  have N := card_le_univ (L∪T)
  change (L∪T).card+(L∩T).card=L.card+T.card at union
  rw [sz] at union
  change G.diam+1+L.card≤Fintype.card V+2
  omega

theorem subtotal_diameter_bound (hn : 2≤Fintype.card V) (tr : G.IsTree) :
    G.diam+1≤2*subtotal G := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have non := ClawFreeDegreeCoverBound.existence G
    (fun v=>tr.connected.preconnected.degree_pos_of_nontrivial v)
  obtain ⟨S,degree,cs⟩ := Nat.sInf_mem non
  change S.card=subtotal G at cs
  have s : (∑ v∈S,G.degree v)≤∑ v∈S,(2+(G.degree v-2)) :=
    sum_le_sum fun v _=>by omega
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,cs] at s
  have a : (∑ v∈S,(G.degree v-2))≤∑ v,(G.degree v-2) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
  have surplus := total_surplus G hn tr
  have p := longest_path_with_leaves G tr
  omega

theorem tree_radius_exact (tr : G.IsTree) :
    CompleteCycle.radiusNat G=(G.diam+1)/2 := by
  obtain ⟨v,cv⟩ := TreeDiameterMidpoint.diameter_midpoint tr
  have up : CompleteCycle.radiusNat G≤(G.diam+1)/2 := Nat.sInf_le ⟨v,cv⟩
  have ex : {r : ℕ | ∃ v,∀ x,G.dist v x≤r}.Nonempty := ⟨_,v,cv⟩
  obtain ⟨w,ww⟩ := Nat.sInf_mem ex
  have wh (x : V) : G.dist w x≤CompleteCycle.radiusNat G := ww x
  let _ : Nonempty V := tr.connected.nonempty
  obtain ⟨a,b,eq⟩ := G.exists_dist_eq_diam
  have z := tr.connected.dist_triangle (u:=a) (v:=w) (w:=b)
  rw [G.dist_comm (u:=a) (v:=w),eq] at z
  have x := wh a
  have y := wh b
  omega

/-- The pinned subcubic-tree hypothesis is not needed. -/
theorem row1499_all_trees (hn : 2≤Fintype.card V) (tr : G.IsTree) :
    CompleteCycle.radiusNat G≤subtotal G := by
  obtain ⟨v,cv⟩ := TreeDiameterMidpoint.diameter_midpoint tr
  have q : CompleteCycle.radiusNat G≤(G.diam+1)/2 := Nat.sInf_le ⟨v,cv⟩
  have d := subtotal_diameter_bound G hn tr
  omega

theorem strict_for_even_diameter (hn : 2≤Fintype.card V) (tr : G.IsTree) (e : G.diam%2=0) :
    CompleteCycle.radiusNat G<subtotal G := by
  obtain ⟨v,cv⟩ := TreeDiameterMidpoint.diameter_midpoint tr
  have q : CompleteCycle.radiusNat G≤(G.diam+1)/2 := Nat.sInf_le ⟨v,cv⟩
  have d := subtotal_diameter_bound G hn tr
  omega

#print axioms tree_radius_exact
#print axioms subtotal_diameter_bound
#print axioms row1499_all_trees
#print axioms strict_for_even_diameter
end TreeSubtotalRadius
