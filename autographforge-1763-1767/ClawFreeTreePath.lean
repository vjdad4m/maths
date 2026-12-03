import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse

namespace ClawFreeTree
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

def ClawFree (G : SimpleGraph V) :=
  ∀ x a b c,G.Adj x a→G.Adj x b→G.Adj x c→a≠b→a≠c→b≠c→
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

theorem no_triangle (acy : G.IsAcyclic) {x a b : V}
    (xa : G.Adj x a) (xb : G.Adj x b) (ab : G.Adj a b) : False := by
  let p : G.Walk a b := .cons xa.symm (.cons xb .nil)
  have h : p.IsPath := (Walk.IsPath.of_adj xb).cons (by simp [Adj.ne xa,ab.ne,Adj.ne xa.symm])
  have uniq := (acy.subsingleton_path a b).elim (⟨p,h⟩ : G.Path a b) (Path.singleton ab)
  have len := congrArg (fun q : G.Path a b=>q.val.length) uniq
  exact (by decide : (2:ℕ)≠1) len

theorem degree_le_two (acy : G.IsAcyclic) (claw : ClawFree G) (x : V) : G.degree x≤2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (show 2<(G.neighborFinset x).card from h)
  have xa := (G.mem_neighborFinset x a).mp ha
  have xb := (G.mem_neighborFinset x b).mp hb
  have xc := (G.mem_neighborFinset x c).mp hc
  rcases claw x a b c xa xb xc ab ac bc with e|e|e
  · exact no_triangle G acy xa xb e
  · exact no_triangle G acy xa xc e
  · exact no_triangle G acy xb xc e

private theorem longest_closes {u v : V} (p : G.Walk u v) (pp : p.IsPath)
    (longest : ∀ a b (q : G.Walk a b),q.IsPath→q.length≤p.length)
    (cap : ∀ x,G.degree x≤2) :
    ∀ x∈p.support,∀ y,G.Adj x y→y∈p.support := by
  intro x hx y xy
  by_contra outside
  obtain ⟨i,hi,idx⟩ := List.getElem_of_mem hx
  have le : i≤p.length := by rw [p.length_support] at hi; omega
  have at_i : p.getVert i=x := by
    rw [←Walk.support_getElem_eq_getVert (h:=hi)]
    exact idx
  by_cases first : i=0
  · have eq : u=x := by simpa [first] using at_i
    have e : G.Adj y u := eq.symm ▸ xy.symm
    have lp := longest y v (.cons e p) (pp.cons outside)
    simp at lp
  by_cases last : i=p.length
  · have eq : v=x := by simpa [last] using at_i
    have e : G.Adj v y := eq.symm ▸ xy
    have lp := longest u y (p.concat e) (pp.concat outside e)
    simp at lp
  have low : 0 < i := by omega
  have high : i<p.length := by omega
  let l := p.getVert (i-1)
  let r := p.getVert (i+1)
  have xL : G.Adj x l := by
    have t := p.adj_getVert_succ (i:=i-1) (by omega)
    rw [show i-1+1=i by omega,at_i] at t
    exact t.symm
  have xR : G.Adj x r := at_i ▸ p.adj_getVert_succ high
  have sep : l≠r := fun e=>by
    have eq := pp.getVert_injOn (by show i-1≤p.length; omega)
      (by show i+1≤p.length; omega) e
    omega
  have lmem : l∈p.support := p.getVert_mem_support (i-1)
  have rmem : r∈p.support := p.getVert_mem_support (i+1)
  have yl : y≠l := fun e=>outside (e.symm ▸ lmem)
  have yr : y≠r := fun e=>outside (e.symm ▸ rmem)
  have sub : ({y,l,r} : Finset V)⊆G.neighborFinset x := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact (G.mem_neighborFinset _ _).mpr xy
    · exact (G.mem_neighborFinset _ _).mpr xL
    · exact (G.mem_neighborFinset _ _).mpr xR
  have card := card_le_card sub
  rw [card_insert_of_notMem (by simp [yl,yr]),card_pair sep,card_neighborFinset_eq_degree] at card
  have k := cap x
  omega

theorem claw_free_tree_path (tree : G.IsTree) (claw : ClawFree G) :
    ∃ n, n+1=Fintype.card V ∧ Nonempty (pathGraph (n+1) ≃g G) := by
  classical
  letI : Nonempty V := tree.connected.nonempty
  obtain ⟨u,v,p,pp,longest⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have cap := degree_le_two G tree.isAcyclic claw
  have closed := longest_closes G p pp longest cap
  have all (w : V) : w∈p.support := by
    have start : u∈p.support := p.start_mem_support
    have rel := (G.reachable_iff_reflTransGen u w).mp (tree.connected u w)
    induction rel with
    | refl => exact start
    | tail _ e ih => exact closed _ ih _ e
  have spanning : p.toSubgraph.IsSpanning := fun w=>(p.mem_verts_toSubgraph).mpr (all w)
  let shift := (p.toSubgraph.spanningCoeEquivCoeOfSpanning spanning).symm
  let iso : pathGraph (p.length+1) ≃g p.toSubgraph.spanningCoe := pp.pathGraphIsoToSubgraph.trans shift
  have conn : p.toSubgraph.spanningCoe.Connected := (iso.connected_iff).mp (pathGraph_connected _)
  have ge : G≤p.toSubgraph.spanningCoe :=
    (isTree_iff_minimal_connected.mp tree).2 conn p.toSubgraph.spanningCoe_le
  have eq := le_antisymm p.toSubgraph.spanningCoe_le ge
  have iso' : pathGraph (p.length+1) ≃g G := Eq.mp (congrArg (fun H=>pathGraph (p.length+1) ≃g H) eq) iso
  exact ⟨p.length,by simpa using Fintype.card_congr iso'.toEquiv,⟨iso'⟩⟩

#print axioms claw_free_tree_path
end ClawFreeTree
