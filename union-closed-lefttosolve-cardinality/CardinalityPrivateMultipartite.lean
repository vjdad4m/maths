import CardinalityPrivateMultipartiteBalance

namespace UnionClosedBoundary
open Finset

/-- Every vertex has four distinct neighboring vertices. Counting
oriented edges gives the edge-to-vertex budget used by the score. -/
theorem multi_graph_budget {k : ℕ} (size : Fin k→ℕ) (parts : 2≤k)
    (big : ∀ i,4≤size i) :
    2*Fintype.card (MultiVertex size)≤Fintype.card (MultiEdge size) ∧
      16≤Fintype.card (MultiEdge size) := by
  classical
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have ne : a≠b := by intro e; have := congrArg Fin.val e; simp [a,b] at this
  let part (x : MultiVertex size) : Fin k := if x.1=a then b else a
  have other (x : MultiVertex size) : x.1≠part x := by
    by_cases h : x.1=a
    · simp [part,h,ne]
    · simp [part,h]
  let nbr (x : MultiVertex size) (i : Fin 4) : MultiVertex size :=
    ⟨part x,⟨i.val,i.isLt.trans_le (big (part x))⟩⟩
  let f (xi : MultiVertex size × Fin 4) : MultiEdge size × Bool :=
    if h : xi.1.1<part xi.1 then (⟨(xi.1,nbr xi.1 xi.2),h⟩,false)
    else (⟨(nbr xi.1 xi.2,xi.1),lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (other xi.1))⟩,true)
  let undo (e : MultiEdge size × Bool) : MultiVertex size × MultiVertex size :=
    if e.2 then (e.1.val.2,e.1.val.1) else e.1.val
  have eq (x : MultiVertex size × Fin 4) : undo (f x)=(x.1,nbr x.1 x.2) := by
    by_cases h : x.1.1<part x.1 <;> simp [f,undo,h]
  have one : Function.Injective f := by
    intro x y e
    have g : (x.1,nbr x.1 x.2)=(y.1,nbr y.1 y.2) :=
      (eq x).symm.trans ((congrArg undo e).trans (eq y))
    have fst := congrArg Prod.fst g
    have snd : x.2=y.2 := by
      apply Fin.ext
      exact congrArg (fun z : MultiVertex size => z.2.val) (congrArg Prod.snd g)
    exact Prod.ext fst snd
  have h := Fintype.card_le_of_injective f one
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
  have wide : 8≤Fintype.card (MultiVertex size) := by
    rw [multi_vertex_count]
    have e : size a+size b≤∑ i,size i := by
      have sub : ({a,b}:Finset (Fin k))⊆univ := subset_univ _
      have w := sum_le_sum_of_subset_of_nonneg sub (f:=size) (fun _ _ _ => Nat.zero_le _)
      have no : a∉({b}:Finset (Fin k)) := fun aa => ne (mem_singleton.mp aa)
      simpa only [sum_insert no,sum_singleton] using w
    have h₁ := big a
    have h₂ := big b
    omega
  omega

/-- Arbitrarily many parts of size four or more give both local
balances, without a bound on the generator sizes. -/
theorem private_multipartite_law {k : ℕ} (size : Fin k→ℕ)
    (parts : 2≤k) (big : ∀ i,4≤size i) :
    PrivateEdgeLaw (E:=MultiEdge size) multiEndpoints := by
  intro J board stable
  classical
  obtain ⟨bud,edges⟩ := multi_graph_budget size parts big
  let R := (univ:Finset (Finset (MultiVertex size))).filter (fun S => 2≤(multi_active S).card)
  have recov : ∀ S∈R, privateEdgeRecoverable multiEndpoints S :=
    fun S h => multi_state_recoverable S (mem_filter.mp h).2
  have other (S : Finset (MultiVertex size)) (h : S∉R) : 0<privateEdgeImbalance multiEndpoints S := by
    have lt : (multi_active S).card<2 := by
      by_contra! ge
      exact h (mem_filter.mpr ⟨mem_univ _,ge⟩)
    have e := multi_state_all_edges S lt
    unfold privateEdgeImbalance
    rw [e,card_univ]
    have z : (16:ℤ)≤Fintype.card (MultiEdge size) := by exact_mod_cast edges
    omega
  have o (S : Finset (MultiVertex size)) :
      multiChoiceOrdinary size (multi_part S)=privateEdgeImbalance multiEndpoints S := by
    simpa only [multi_selection_parts] using multi_choice_ordinary_eq size (multi_part S)
  have w := private_edge_stable_score multiEndpoints J board R recov
    (fun A => 8*memberBlockScore (privateEdgePrivateSet (MultiVertex size) (MultiEdge size)) A)
    (fun S => multiChoiceWeighted size (multi_part S))
    (fun S _ U _ => by
      unfold multiChoiceWeighted
      rw [o]
      simpa only [sub_sub] using private_edge_state_affine multiEndpoints S U)
    (fun S sx U _ => mul_nonneg (by decide) (private_edge_state_nonneg multiEndpoints S U (other S sx)))
    (multi_board_selection_pay size big J stable _
      (multi_choice_weighted_mono size) (fun act => multi_reference_weighted size act big bud edges))
  rw [←mul_sum] at w
  refine ⟨by omega,?_⟩
  exact private_edge_stable_score multiEndpoints J board R recov
    (gateImbalance (privateEdgePrivateSet (MultiVertex size) (MultiEdge size)))
    (fun S => multiChoiceOrdinary size (multi_part S))
    (fun S _ U _ => by rw [private_edge_state_ordinary,o])
    (fun S sx U _ => by rw [private_edge_state_ordinary]; exact (other S sx).le)
    (multi_board_selection_pay size big J stable _
      (multi_choice_ordinary_mono size) (fun act => multi_reference_ordinary size act big))

private theorem multi_private_nonempty {k : ℕ} (size : Fin k→ℕ)
    (parts : 2≤k) (big : ∀ i,4≤size i) :
    (privateEdgePrivateSet (MultiVertex size) (MultiEdge size)).Nonempty := by
  apply card_pos.mp
  rw [private_edge_private_card]
  have := (multi_graph_budget size parts big).2
  omega

theorem cardinalityWeighted_generated_private_multipartite {V : Type*} [DecidableEq V]
    {k : ℕ} (size : Fin k→ℕ) (parts : 2≤k) (big : ∀ i,4≤size i)
    (f : MultiCoordinate size↪V) (Ext : Finset (Finset V))
    (outside : ∀ A∈Ext,A∩((univ:Finset (MultiCoordinate size)).map f)⊆
      (privateEdgeGateSet (MultiVertex size) (MultiEdge size)).map f) :
    ∃ z∈(privateEdgePrivateSet (MultiVertex size) (MultiEdge size)).map f,
      0≤score (generatedFamily (Ext∪familyMap f (privateEdgeModule multiEndpoints))) z :=
  cardinalityWeighted_generated_private_edge multiEndpoints (private_multipartite_law size parts big)
    (multi_private_nonempty size parts big) f Ext outside

theorem cardinalityWeighted_generated_tied_private_multipartite {V : Type*} [DecidableEq V]
    {k : ℕ} (size : Fin k→ℕ) (parts : 2≤k) (big : ∀ i,4≤size i)
    (D : TiedExpansion V) (f : MultiCoordinate size↪V) (Ext : Finset (Finset V))
    (fD : ∀ i,f i∈D.index)
    (subH : (Ext∪familyMap f (privateEdgeModule multiEndpoints)).biUnion id⊆D.index)
    (outside : ∀ A∈Ext,A∩((univ:Finset (MultiCoordinate size)).map f)⊆
      (privateEdgeGateSet (MultiVertex size) (MultiEdge size)).map f) :
    ∃ z∈((univ:Finset (MultiCoordinate size)).map f),
      0≤score (D.family (Ext∪familyMap f (privateEdgeModule multiEndpoints))) z :=
  cardinalityWeighted_generated_tied_private_edge multiEndpoints (private_multipartite_law size parts big)
    (multi_private_nonempty size parts big) D f Ext fD subH outside

#print axioms cardinalityWeighted_generated_private_multipartite
#print axioms cardinalityWeighted_generated_tied_private_multipartite
end UnionClosedBoundary
