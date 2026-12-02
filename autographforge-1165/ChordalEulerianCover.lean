import ChordalMatchSwap
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! No induced four-cycle and just one even-degree vertex suffice for a
maximal matching strictly smaller than half the order. -/
namespace ChordalMatchSwap
open Finset SimpleGraph MatchingTotal SharpCoverTranslation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem edge_can_be_named_at {p : Finset V} (hp : p∈edges G) {c : V} (hc : c∈p) :
    ∃ d,G.Adj c d ∧ p={c,d} := by
  obtain ⟨x,y,h,rfl⟩ := exists_pair G hp
  rcases mem_insert.mp hc with e|e
  · subst c
    exact ⟨y,h,rfl⟩
  · have eq := mem_singleton.mp e
    subst c
    exact ⟨x,h.symm,pair_comm _ _⟩

theorem odd_degrees_from_no_small_match {M : Family V} (h : Perfect G M)
    (notDef : ¬Deficient G) (nofour : NoInducedFour G) (a : V) :
    Odd (G.degree a) := by
  classical
  obtain ⟨b,ab,mp⟩ := paired_at G h a
  let P : Finset V := {a,b}
  let T := (M.erase P).filter (fun e=>∃ c∈e,G.Adj a c)
  have Tdef (e : Finset V) : e∈T ↔ e≠P ∧ e∈M ∧ ∃ c∈e,G.Adj a c := by
    simp [T,and_assoc]
  have sub : T⊆M := fun e he=>((Tdef e).mp he).2.1
  have B : T.biUnion id=(G.neighborFinset a).erase b := by
    ext x
    constructor
    · intro hx
      obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
      obtain ⟨notp,inm,c,ce,ac⟩ := (Tdef e).mp he
      obtain ⟨d,cd,eq⟩ := edge_can_be_named_at G (h.subset inm) ce
      have disj := Finset.disjoint_left.mp (h.disjoint _ mp _ inm (fun q=>notp q.symm))
      have xb : x≠b := by
        intro q
        subst x
        exact disj (mem_insert_of_mem (mem_singleton_self b)) xe
      have dif : (P:Finset V)≠{c,d} := fun q=>notp (eq.trans q.symm)
      have ad := cross_neighbors_mate G h notDef nofour mp (eq ▸ inm) dif ac
      have gx : G.Adj a x := by
        change x∈e at xe
        rw [eq,mem_insert,mem_singleton] at xe
        rcases xe with q|q
        · exact q ▸ ac
        · exact q ▸ ad
      exact mem_erase.mpr ⟨xb,(G.mem_neighborFinset _ _).mpr gx⟩
    · intro hx
      obtain ⟨xb,xN⟩ := mem_erase.mp hx
      have ax := (G.mem_neighborFinset _ _).mp xN
      obtain ⟨d,_,xd⟩ := paired_at G h x
      have neq : ({x,d}:Finset V)≠P := by
        intro e
        have K := e ▸ (mem_insert_self x ({d}:Finset V))
        change x∈({a,b}:Finset V) at K
        simp only [mem_insert,mem_singleton] at K
        exact K.elim ax.ne.symm xb
      exact mem_biUnion.mpr ⟨{x,d},(Tdef _).mpr ⟨neq,xd,x,mem_insert_self _ _,ax⟩,mem_insert_self _ _⟩
  have snd := card_biUnion (s:=T) (t:=id) (fun x hx y hy d=>h.disjoint x (sub hx) y (sub hy) d)
  have sum : (∑ e∈T,e.card)=T.card*2 := by
    calc
      _ = ∑ _e∈T,2 := sum_congr rfl fun e he=>edge_card G (h.subset (sub he))
      _ = _ := by simp
  change (T.biUnion id).card=∑ e∈T,e.card at snd
  rw [B,sum] at snd
  have q := card_erase_add_one ((G.mem_neighborFinset _ _).mpr ab)
  rw [card_neighborFinset_eq_degree,snd] at q
  exact ⟨T.card,by omega⟩

theorem perfect_of_not_deficient (no : ¬Deficient G) : ∃ M : Family V, Perfect G M := by
  classical
  let E := edges G
  have hits : Hits E E := by
    intro e he
    have d := edge_card G he
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<e.card)
    exact ⟨e,he,fun D=>Finset.disjoint_left.mp D hx hx⟩
  obtain ⟨M,hm,_⟩ := matching_of_edge_dom E E (fun _=>edge_card G) (Subset.rfl) hits
  have count : (M.biUnion id).card=2*M.card := by
    calc
      _ = ∑ e∈M,e.card := card_biUnion (fun e he f hf ne=>hm.2.1 e he f hf ne)
      _ = ∑ _e∈M,2 := sum_congr rfl fun e he=>edge_card G (hm.1 he)
      _ = _ := by simp [Nat.mul_comm]
  have enough : Fintype.card V≤2*M.card := by
    by_contra! h
    exact no ⟨M,hm,h⟩
  have all : M.biUnion id=univ := eq_univ_of_card _ (by have := card_le_univ (M.biUnion id); omega)
  have perf : Perfect G M := by
    refine ⟨hm.1,hm.2.1,?_⟩
    intro v
    exact mem_biUnion.mp (all.symm ▸ mem_univ v)
  exact ⟨M,perf⟩

theorem deficient_of_even_degree (nofour : NoInducedFour G) (a : V)
    (even : Even (G.degree a)) : Deficient G := by
  classical
  by_contra no
  obtain ⟨M,perf⟩ := perfect_of_not_deficient G no
  obtain ⟨t,ht⟩ := odd_degrees_from_no_small_match G perf no nofour a
  obtain ⟨s,hs⟩ := even
  omega

theorem cover_at_least_half {E : Family V} (e : EdgeCover G E) :
    Fintype.card V≤2*E.card := by
  have sub : (univ : Finset V)⊆E.biUnion id := fun v _=>mem_biUnion.mpr (e.2 v)
  have A := card_le_card sub
  rw [card_univ] at A
  have B := card_biUnion_le_card_mul E id 2 (fun p hp=>(edge_card G (e.1 hp)).le)
  exact A.trans (by simpa only [Nat.mul_comm] using B)

theorem normalized_1165 (nofour : IsEmpty (cycleGraph 4 ↪g G))
    (a : V) (even : Even (G.degree a)) {E : Family V} (e : EdgeCover G E) :
    minMaxMatch G+1≤E.card := by
  obtain ⟨M,hM,lt⟩ := deficient_of_even_degree G (no_four_from_chordality G nofour) a even
  have B := cover_at_least_half G e
  have A := Nat.sInf_le (s:={n | ∃ M : Family V,MaxMatching (edges G) M ∧ M.card=n})
    (m:=M.card) ⟨M,hM,rfl⟩
  change minMaxMatch G≤M.card at A
  omega

#print axioms deficient_of_even_degree
#print axioms normalized_1165
end ChordalMatchSwap
