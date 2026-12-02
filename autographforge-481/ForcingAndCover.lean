import CographPSD
import DegreeTwoRows
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace ForcingAndCover
open Finset SimpleGraph CographPSD
open scoped Sym2
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] [DecidableEq V] in
private theorem dominated_half (ni : ∀u,∃v,G.Adj u v) :
    ∃ D : Finset V,2*D.card≤Fintype.card V ∧
      ∀ v∉D,∃ u∈D,G.Adj v u := by
  classical
  obtain ⟨F,sub,acyc,reach⟩ := G.exists_isAcyclic_reachable_eq_le
  have niF (a : V) : ∃ b,F.Adj a b := by
    obtain ⟨b,e⟩ := ni a
    have r : F.Reachable a b := reach ▸ e.reachable
    obtain ⟨w⟩ := r
    cases w with
    | nil => exact False.elim (e.ne rfl)
    | @cons _ x _ f _ => exact ⟨x,f⟩
  obtain ⟨s,t,bip⟩ := acyc.isBipartite.exists_isBipartiteWith
  let A := s.toFinite.toFinset
  let B := t.toFinite.toFinset
  have Am (a : V) : a∈A ↔ a∈s := Set.Finite.mem_toFinset _
  have Bm (a : V) : a∈B ↔ a∈t := Set.Finite.mem_toFinset _
  have U : A∪B=univ := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨w,e⟩ := niF v
    rcases bip.mem_of_adj e with l|r
    · exact mem_union_left _ ((Am v).mpr l.1)
    · exact mem_union_right _ ((Bm v).mpr r.1)
  have D : Disjoint A B := by
    rw [Finset.disjoint_left]
    exact fun a h g=>Set.disjoint_left.mp bip.disjoint ((Am a).mp h) ((Bm a).mp g)
  have E : A.card+B.card=Fintype.card V := by
    rw [←card_union_of_disjoint D,U,card_univ]
  by_cases small : A.card≤B.card
  · refine ⟨A,by omega,?_⟩
    intro v hv
    obtain ⟨w,e⟩ := niF v
    rcases bip.mem_of_adj e with h|h
    · exact False.elim (hv ((Am v).mpr h.1))
    · exact ⟨w,(Am w).mpr h.2,sub e⟩
  · refine ⟨B,by omega,?_⟩
    intro v hv
    obtain ⟨w,e⟩ := niF v
    rcases bip.mem_of_adj e with h|h
    · exact ⟨w,(Bm w).mpr h.2,sub e⟩
    · exact False.elim (hv ((Bm v).mpr h.1))

def powerSeed (D : Finset V) : Finset V := D∪D.biUnion (fun v=>G.neighborFinset v)
noncomputable def powerNumber : ℕ :=
  sInf {n | ∃ D : Finset V,D.card=n ∧ Forces G 1 (powerSeed G D)}

theorem power_le_half_total
    (existsTotal : ∃ S : Finset V, TotalForces G S) :
    2*powerNumber G≤totalForcingNumber G := by
  classical
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ TotalForces G S}
  obtain ⟨F,hF⟩ := existsTotal
  obtain ⟨S,hS,T⟩ := Nat.sInf_mem (s:=A) ⟨_,F,rfl,hF⟩
  let H := G.induce (S : Set V)
  have ni (u : S) : ∃ v,H.Adj u v := by
    obtain ⟨w,m,e⟩ := T.2 u.val u.prop
    exact ⟨⟨w,m⟩,e⟩
  obtain ⟨D,sz,dom⟩ := dominated_half H ni
  let E := D.image Subtype.val
  have card : E.card=D.card := card_image_of_injective _ Subtype.val_injective
  have sub : S⊆powerSeed G E := by
    intro v hv
    let x : S := ⟨v,hv⟩
    by_cases h : x∈D
    · exact mem_union_left _ (mem_image_of_mem _ h)
    · obtain ⟨y,hy,e⟩ := dom x h
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨y.val,mem_image_of_mem _ hy,(G.mem_neighborFinset y.val v).mpr e.symm⟩)
  have force : Forces G 1 (powerSeed G E) := fun X hX st=>T.1 X (sub.trans hX) st
  have lo : powerNumber G≤E.card := Nat.sInf_le
    (s:={n | ∃ D : Finset V,D.card=n ∧ Forces G 1 (powerSeed G D)}) ⟨E,rfl,force⟩
  rw [card] at lo
  have Ecard : Fintype.card (↥(S : Set V))=S.card := by
    rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  rw [Ecard] at sz
  change S.card=totalForcingNumber G at hS
  omega

theorem normalized_481 (noIsolates : ∀u,∃v,G.Adj u v) :
    2*powerNumber G≤totalForcingNumber G :=
  power_le_half_total G ((total_forcing_defined G).mpr noIsolates)

theorem minimum_degree_le_forcing [Nonempty V] (d : ℕ) (hd : ∀u,d≤G.degree u) :
    d≤forcingNumber G 1 := by
  classical
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ Forces G 1 S}
  have hw : Fintype.card V∈A := ⟨univ,card_univ,
    fun X sub _=>eq_univ_of_forall (fun u=>sub (mem_univ u))⟩
  obtain ⟨S,hs,h⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  change S.card=forcingNumber G 1 at hs
  rw [←hs]
  by_contra! hsmall
  have stable : Stable G 1 S := by
    intro u hu hb _
    have sub : (G.neighborFinset u)∩S⊆S.erase u := by
      intro v hv
      obtain ⟨n,m⟩ := mem_inter.mp hv
      exact mem_erase.mpr ⟨((G.mem_neighborFinset u v).mp n).ne.symm,m⟩
    have C := card_le_card sub
    rw [card_erase_of_mem hu] at C
    have K := card_sdiff_add_card_inter (G.neighborFinset u) S
    rw [card_neighborFinset_eq_degree] at K
    have hd' := hd u
    have sp := card_pos.mpr ⟨u,hu⟩
    omega
  have eq := h S Subset.rfl stable
  obtain ⟨u⟩ := ‹Nonempty V›
  have M := G.degree_lt_card_verts u
  have K := hd u
  rw [eq,card_univ] at hsmall
  omega

theorem normalized_532 [Nonempty V] {d : ℕ} (regular : G.IsRegularOfDegree d) :
    G.maxDegree≤forcingNumber G 1 := by
  have h : G.maxDegree≤d := G.maxDegree_le_of_forall_degree_le d (fun u=>(regular u).le)
  exact h.trans (minimum_degree_le_forcing G d (fun u=>(regular u).ge))

theorem normalized_1153 :
    DegreeTwoRows.vertexCoverNumber G≤G.edgeFinset.card := by
  classical
  have edge_has (e : G.edgeFinset) : ∃ v : V,v∈e.val := by
    obtain ⟨p,hp⟩ := e
    induction p using Sym2.inductionOn with
    | _ a b => exact ⟨a,Sym2.mem_iff.mpr (Or.inl rfl)⟩
  choose f hf using edge_has
  let S := (univ : Finset G.edgeFinset).image f
  have cover : DegreeTwoMatching.VertexCover G S := by
    intro a b e
    let p : G.edgeFinset := ⟨s(a,b),G.mem_edgeFinset.mpr e⟩
    have h : f p∈S := mem_image_of_mem _ (mem_univ _)
    rcases Sym2.mem_iff.mp (hf p) with E|E
    · exact Or.inl (E ▸ h)
    · exact Or.inr (E ▸ h)
  have hS : S.card≤G.edgeFinset.card := by
    have h : S.card≤(univ : Finset G.edgeFinset).card := card_image_le
    simpa only [card_univ,Fintype.card_coe] using h
  exact (Nat.sInf_le (s:={n | ∃ D : Finset V,D.card=n ∧ DegreeTwoMatching.VertexCover G D})
    ⟨S,rfl,cover⟩).trans hS

#print axioms normalized_481
#print axioms normalized_532
#print axioms normalized_1153
end ForcingAndCover
