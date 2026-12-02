import ChordalEulerianCover

/-! The exact randomly-matchable classification on the induced-C₄-free domain. -/
namespace ChordalMatchSwap
open Finset SimpleGraph MatchingTotal SharpCoverTranslation
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem edge_in_some_perfect (no : ¬Deficient G) {a b : V} (ab : G.Adj a b) :
    ∃ M : Family V,Perfect G M ∧ ({a,b}:Finset V)∈M := by
  classical
  obtain ⟨M,perf⟩ := perfect_of_not_deficient G no
  obtain ⟨x,_,p⟩ := paired_at G perf a
  by_cases xb : x=b
  · exact ⟨M,perf,xb ▸ p⟩
  obtain ⟨y,_,q⟩ := paired_at G perf b
  have pq : ({a,x}:Finset V)≠{b,y} := by
    intro e
    have B : b∈({a,x}:Finset V) := e.symm ▸ mem_insert_self _ _
    simp only [mem_insert,mem_singleton] at B
    exact B.elim ab.ne.symm (fun f=>xb f.symm)
  exact perfect_of_good_cross G perf p q pq ab (opposite_adj G perf no p q pq ab)

theorem no_deficient_implies_trans (nf : NoInducedFour G) (no : ¬Deficient G)
    {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ac : a≠c) : G.Adj a c := by
  obtain ⟨M,perf,p⟩ := edge_in_some_perfect G no ab
  obtain ⟨d,_,q⟩ := paired_at G perf c
  have p' : ({b,a}:Finset V)∈M := by simpa [pair_comm] using p
  have q' : ({d,c}:Finset V)∈M := by simpa [pair_comm] using q
  have pd (x y : V) (cx : c∈({x,y}:Finset V)) : ({b,a}:Finset V)≠{x,y} := by
    intro e
    have K : c∈({b,a}:Finset V) := e.symm ▸ cx
    simp only [mem_insert,mem_singleton] at K
    exact K.elim bc.ne.symm (fun q=>ac q.symm)
  have bd := cross_neighbors_mate G perf no nf p' q (pd c d (mem_insert_self _ _)) bc
  exact opposite_adj G perf no p' q' (pd d c (mem_insert_of_mem (mem_singleton_self _))) bd

noncomputable def component (a : V) : Finset V := by
  classical
  exact (univ : Finset V).filter (G.Reachable a)

theorem mem_component (a x : V) : x∈component G a ↔ G.Reachable a x := by
  classical
  simp [component]

theorem reach_clique_of_no_deficient (nf : NoInducedFour G) (no : ¬Deficient G)
    {a b : V} (r : G.Reachable a b) (ne : a≠b) : G.Adj a b := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact (ne rfl).elim
  | @cons a u b e p ih =>
    by_cases q : u=b
    · exact q ▸ e
    · exact no_deficient_implies_trans G nf no e (ih q) ne

noncomputable def localMatches (M : Family V) (a : V) : Family V := by
  classical
  exact M.filter (fun e=>e ⊆ component G a)

theorem matched_in_component {M : Family V} (sub : M⊆edges G) {a x : V}
    (comp : x∈component G a) {p : Finset V} (hp : p∈M) (xp : x∈p) :
    p∈localMatches G M a := by
  classical
  obtain ⟨y,xy,eq⟩ := edge_can_be_named_at G (sub hp) xp
  have yc : y∈component G a := (mem_component G _ _).mpr
    (((mem_component G _ _).mp comp).trans xy.reachable)
  exact mem_filter.mpr ⟨hp,by
    rw [eq]
    intro u hu
    rcases mem_insert.mp hu with e|e
    · exact e.symm ▸ comp
    · exact (mem_singleton.mp e).symm ▸ yc⟩

theorem local_union_count {M : Family V} (sub : M⊆edges G) (mat : Matching M) (a : V) :
    ((localMatches G M a).biUnion id).card=2*(localMatches G M a).card := by
  classical
  let T := localMatches G M a
  have h : T⊆M := filter_subset ..
  calc
    _ = ∑ e∈T,e.card := card_biUnion (fun e he f hf ne=>mat e (h he) f (h hf) ne)
    _ = ∑ _e∈T,2 := sum_congr rfl fun e he=>edge_card G (sub (h he))
    _ = _ := by simp [Nat.mul_comm,T]

theorem even_components_of_perfect {M : Family V} (H : Perfect G M) (a : V) :
    Even (component G a).card := by
  classical
  let T := localMatches G M a
  have union : T.biUnion id=component G a := by
    ext x
    constructor
    · rintro hx
      obtain ⟨p,hp,xp⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hp).2 xp
    · intro hx
      obtain ⟨p,hp,xp⟩ := H.covers x
      exact mem_biUnion.mpr ⟨p,matched_in_component G H.subset hx hp xp,xp⟩
  have c := local_union_count G H.subset H.disjoint a
  change (T.biUnion id).card=2*T.card at c
  rw [union] at c
  exact ⟨T.card,by omega⟩

theorem exact_chordal_matching (nf : NoInducedFour G) :
    (¬Deficient G) ↔
      ((∀ a b,G.Reachable a b → a≠b → G.Adj a b) ∧ ∀ a,Even (component G a).card) := by
  classical
  constructor
  · intro no
    obtain ⟨M,perf⟩ := perfect_of_not_deficient G no
    exact ⟨fun a b=>reach_clique_of_no_deficient G nf no (a:=a) (b:=b),
      even_components_of_perfect G perf⟩
  · rintro ⟨cliques,even⟩ ⟨M,m,small⟩
    have Hcount : (M.biUnion id).card=2*M.card := by
      calc
        _ = ∑ p∈M,p.card := card_biUnion (fun p hp q hq ne=>m.2.1 p hp q hq ne)
        _ = ∑ _p∈M,2 := sum_congr rfl fun p hp=>edge_card G (m.1 hp)
        _ = _ := by simp [Nat.mul_comm]
    obtain ⟨a,_,afree⟩ := exists_mem_notMem_of_card_lt_card
      (show (M.biUnion id).card < (univ : Finset V).card by rw [Hcount,card_univ]; exact small)
    let T := localMatches G M a
    let B := T.biUnion id
    let U := (component G a)\B
    have inclusion : B⊆component G a := by
      intro x hx
      obtain ⟨p,ht,xp⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp ht).2 xp
    have count : U.card+B.card=(component G a).card := card_sdiff_add_card_eq_card inclusion
    have bc := local_union_count G m.1 m.2.1 a
    change B.card=2*T.card at bc
    obtain ⟨k,hk⟩ := even a
    have H (v : V) (hv : v∈U) : v∉M.biUnion id := by
      intro h
      have ⟨p,hp,vp⟩ := mem_biUnion.mp h
      exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr
        ⟨p,matched_in_component G m.1 (mem_sdiff.mp hv).1 hp vp,vp⟩)
    have ub : U.Nonempty := by
      have A : a∈component G a := (mem_component G _ _).mpr .rfl
      have no : a∉B := by
        intro h
        obtain ⟨p,hp,ap⟩ := mem_biUnion.mp h
        exact afree (mem_biUnion.mpr ⟨p,(mem_filter.mp hp).1,ap⟩)
      exact ⟨a,mem_sdiff.mpr ⟨A,no⟩⟩
    have big : 1<U.card := by have p := card_pos.mpr ub; omega
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp big
    have P := (mem_component G a x).mp (mem_sdiff.mp hx).1
    have Q := (mem_component G a y).mp (mem_sdiff.mp hy).1
    have e := cliques x y (P.symm.trans Q) xy
    obtain ⟨p,hp,inter⟩ := m.2.2 {x,y} (pair_mem G e)
    obtain ⟨u,ux,up⟩ := not_disjoint_iff.mp inter
    simp only [mem_insert,mem_singleton] at ux
    have free : u∉M.biUnion id := ux.elim (fun h=>h.symm ▸ H x hx) (fun h=>h.symm ▸ H y hy)
    exact free (mem_biUnion.mpr ⟨p,hp,up⟩)

#print axioms exact_chordal_matching
end ChordalMatchSwap
