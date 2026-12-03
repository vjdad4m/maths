import DagKellyPeel
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open Finset SimpleGraph
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagKelly

namespace DagDisconnected
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

theorem weak_univ_iff (G : V→V→Bool) :
    WeakConnected G (univ : Finset V) ↔ (weakSimple G).Connected := by
  let e : (weakSimple G).induce (↑(univ : Finset V) : Set V) ≃g weakSimple G :=
    ⟨Equiv.subtypeUnivEquiv (fun _=>mem_univ _),fun {_ _}=>Iff.rfl⟩
  exact e.connected_iff

private theorem reach_in_ambient {G : V→V→Bool} {S : Finset V} (conn : WeakConnected G S)
    {a b : V} (ha : a∈S) (hb : b∈S) : (weakSimple G).Reachable a b := by
  let f : (weakSimple G).induce (↑S : Set V) →g weakSimple G :=
    ⟨Subtype.val,fun h=>h⟩
  exact (conn.preconnected ⟨a,ha⟩ ⟨b,hb⟩).map f

theorem two_connected_cards {G : Graph (n+1)} (hn : 2≤n)
    {p q : Fin (n+1)} (pq : p≠q)
    (hp : WeakConnected G (univ.erase p)) (hq : WeakConnected G (univ.erase q)) :
    WeakConnected G univ := by
  classical
  have rr : ((univ : Finset (Fin (n+1)))\{p,q}).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair pq]
    omega
  obtain ⟨r,rr⟩ := rr
  have nr : r≠p ∧ r≠q := by simpa using (mem_sdiff.mp rr).2
  have reach (v : Fin (n+1)) : (weakSimple G).Reachable r v := by
    by_cases vq : v=q
    · exact reach_in_ambient hp (mem_erase.mpr ⟨nr.1,mem_univ _⟩)
        (mem_erase.mpr ⟨fun h=>pq (h.symm.trans vq),mem_univ _⟩)
    · exact reach_in_ambient hq (mem_erase.mpr ⟨nr.2,mem_univ _⟩)
        (mem_erase.mpr ⟨vq,mem_univ _⟩)
  exact (weak_univ_iff G).mpr ⟨fun a b=>(reach a).symm.trans (reach b)⟩

theorem at_least_two_connected_cards {G : V→V→Bool} (size : 2≤Fintype.card V)
    (conn : WeakConnected G univ) :
    ∃ p q : V,p≠q ∧ WeakConnected G (univ.erase p) ∧ WeakConnected G (univ.erase q) := by
  classical
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have wc := (weak_univ_iff G).mp conn
  obtain ⟨T,le,tree⟩ := wc.exists_isTree_le
  obtain ⟨p,q,pq,dp,dq⟩ := tree.exists_ne_and_degree_eq_one
  have leaves (v : V) (dv : T.degree v=1) : WeakConnected G (univ.erase v) := by
    have e : (↑(univ.erase v : Finset V) : Set V)=({v} : Set V)ᶜ := by ext x; simp
    unfold WeakConnected
    rw [e]
    apply (tree.connected.induce_compl_singleton_of_degree_eq_one dv).mono
    intro a b h
    exact le h
  exact ⟨p,q,pq,leaves p dp,leaves q dq⟩

theorem disconnected_deck {G H : Graph (n+1)} (hn : 2≤n)
    (d : SameDeck G H) (gd : ¬WeakConnected G univ) : ¬WeakConnected H univ := by
  intro hc
  obtain ⟨p,q,pq,hp,hq⟩ := at_least_two_connected_cards (by rw [Fintype.card_fin]; omega) hc
  obtain ⟨π,mate⟩ := d
  have eq (x : Fin (n+1)) : WeakConnected G (univ.erase x) ↔ WeakConnected H (univ.erase (π x)) := by
    obtain ⟨σ,h⟩ := mate x
    exact connected_of_copy_card (cardIso σ h)
  have a := eq (π.symm p)
  have b := eq (π.symm q)
  rw [π.apply_symm_apply] at a b
  exact gd (two_connected_cards hn (fun e=>pq (π.symm.injective e)) (a.mpr hp) (b.mpr hq))

theorem no_big_connected_copy {G : Graph (n+1)} {P : Graph m} (big : n<m)
    (g : ¬WeakConnected G univ) (c : (weakSimple P).Connected) : occurrences P G univ=0 := by
  apply Nat.eq_zero_of_not_pos
  intro p
  obtain ⟨S,s,cp⟩ := copy_of_positive p
  have size := copy_card cp
  have le := card_le_card s
  rw [card_univ,Fintype.card_fin] at le
  have full : S=(univ : Finset (Fin (n+1))) :=
    eq_of_subset_of_card_le s (by rw [card_univ,Fintype.card_fin]; omega)
  exact g (full ▸ (copy_connected_iff cp).mp c)

/-- Weakly disconnected digraphs of order at least three are reconstructible
from their vertex-deletion deck, with no assumption on the comparison digraph. -/
theorem reconstruct {G H : Graph (n+1)} (hn : 2≤n) (d : SameDeck G H)
    (g : ¬WeakConnected G univ) : Iso G H := by
  have h := disconnected_deck hn d g
  have counts : ConnectedCounts G H univ univ := by
    intro m P pc
    by_cases small : m≤n
    · exact kelly d small
    · rw [no_big_connected_copy (by omega) g pc,no_big_connected_copy (by omega) h pc]
  obtain ⟨e⟩ := from_connected_counts rfl counts
  refine ⟨extend e.val,fun a b=>?_⟩
  have aa := extend_on e.val (⟨a,mem_univ _⟩ : (univ : Finset (Fin (n+1))))
  have bb := extend_on e.val (⟨b,mem_univ _⟩ : (univ : Finset (Fin (n+1))))
  change extend e.val a=_ at aa
  change extend e.val b=_ at bb
  rw [aa,bb]
  exact e.property ⟨a,mem_univ _⟩ ⟨b,mem_univ _⟩

#print axioms disconnected_deck
#print axioms reconstruct
end DagDisconnected
