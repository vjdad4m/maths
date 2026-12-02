import DegreeTwoMatching
import CographPSD
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace DegreeTwoRows
open Finset SimpleGraph MatchingTotal DegreeTwoMatching
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def IndependentDominates (D : Finset V) : Prop := G.IsIndepSet D ∧ DegreeTwoMatching.Dominates G D
noncomputable def independentDominationNumber : ℕ :=
  sInf {n | ∃ D : Finset V,D.card=n ∧ IndependentDominates G D}
noncomputable def vertexCoverNumber : ℕ :=
  sInf {n | ∃ D : Finset V,D.card=n ∧ VertexCover G D}
noncomputable def minMaximalMatchingNumber : ℕ :=
  sInf {n | ∃ M : Family V,M.card=n ∧ MaxMatching (edges G) M}

omit [DecidableRel G.Adj] in
theorem independent_domination_exists : ∃ D : Finset V,IndependentDominates G D := by
  classical
  obtain ⟨D,H⟩ := G.maximumIndepSet_exists
  refine ⟨D,H.isIndepSet,?_⟩
  intro v hv
  by_contra! h
  have K : G.IsIndepSet ((insert v D : Finset V) : Set V) := by
    intro x hx y hy ne
    change x∈insert v D at hx
    change y∈insert v D at hy
    rcases mem_insert.mp hx with ex|ex
    · subst x
      rcases mem_insert.mp hy with ey|ey
      · exact (ne ey.symm).elim
      · exact h _ ey
    · rcases mem_insert.mp hy with ey|ey
      · subst y
        exact fun e=>h _ ex e.symm
      · exact H.isIndepSet ex ey ne
  have c := H.maximum _ K
  rw [card_insert_of_notMem hv] at c
  omega

theorem normalized_527 (tri : TriangleFree G) (claw : ClawFree G) :
    G.edgeFinset.card≤2*vertexCoverNumber G := by
  let S : Set ℕ := {n | ∃ D : Finset V,D.card=n ∧ VertexCover G D}
  obtain ⟨D,hD,c⟩ := Nat.sInf_mem (s:=S) ⟨Fintype.card V,univ,card_univ,
    fun x _ _=>Or.inl (mem_univ x)⟩
  change D.card=vertexCoverNumber G at hD
  rw [←hD]
  exact edge_count_le_twice_cover G (degree_le_two G tri claw) c

theorem dominates_forces {k : ℕ} (deg : ∀u,G.degree u≤k)
    {D : Finset V} (dom : DegreeTwoMatching.Dominates G D) : CographPSD.Forces G k D := by
  intro X sub st
  apply eq_univ_of_forall
  intro v
  by_cases hv : v∈D
  · exact sub hv
  · obtain ⟨a,ha,e⟩ := dom v hv
    have low : (G.neighborFinset a \ X).card≤k := by
      have m := card_le_card (sdiff_subset (s:=G.neighborFinset a) (t:=X))
      rw [card_neighborFinset_eq_degree] at m
      exact m.trans (deg a)
    exact st a (sub ha) low ((G.mem_neighborFinset _ _).mpr e.symm)

theorem normalized_508 (tri : TriangleFree G) (claw : ClawFree G) :
    CographPSD.forcingNumber G 2≤ independentDominationNumber G := by
  let S : Set ℕ := {n | ∃ D : Finset V,D.card=n ∧ IndependentDominates G D}
  obtain ⟨D,hD⟩ := independent_domination_exists G
  obtain ⟨A,hA,h⟩ := Nat.sInf_mem (s:=S) ⟨D.card,D,rfl,hD⟩
  change A.card=independentDominationNumber G at hA
  rw [←hA]
  exact Nat.sInf_le (s:={n | ∃ T : Finset V,T.card=n ∧ CographPSD.Forces G 2 T})
    ⟨A,rfl,dominates_forces G (degree_le_two G tri claw) h.2⟩

theorem normalized_540 (tri : TriangleFree G) (claw : ClawFree G) :
    minMaximalMatchingNumber G≤ independentDominationNumber G := by
  let S : Set ℕ := {n | ∃ D : Finset V,D.card=n ∧ IndependentDominates G D}
  obtain ⟨D,hD⟩ := independent_domination_exists G
  obtain ⟨A,hA,h⟩ := Nat.sInf_mem (s:=S) ⟨D.card,D,rfl,hD⟩
  change A.card=independentDominationNumber G at hA
  obtain ⟨M,hm,hc⟩ := maximal_matching_le_dominating G tri (degree_le_two G tri claw) h.2
  exact (Nat.sInf_le (s:={n | ∃ M : Family V,M.card=n ∧ MaxMatching (edges G) M})
    ⟨M,rfl,hm⟩).trans (hA ▸ hc)

omit [Fintype V] [DecidableRel G.Adj] in
theorem complete_independent_domination [Nonempty V] :
    independentDominationNumber (⊤ : SimpleGraph V)=1 := by
  classical
  let H : SimpleGraph V := ⊤
  obtain ⟨v⟩ := ‹Nonempty V›
  let S : Set ℕ := {n | ∃ D : Finset V,D.card=n ∧ IndependentDominates H D}
  have singleton : IndependentDominates H {v} :=
    ⟨by simp,fun x hx=>⟨v,mem_singleton_self _,by change x≠v; simpa using hx⟩⟩
  have upper : independentDominationNumber H≤1 := Nat.sInf_le (s:=S)
    ⟨{v},card_singleton v,singleton⟩
  obtain ⟨D,hD,_,dom⟩ := Nat.sInf_mem (s:=S) ⟨1,{v},card_singleton v,singleton⟩
  have low : 1≤D.card := by
    by_cases vD : v∈D
    · exact card_pos.mpr ⟨v,vD⟩
    · obtain ⟨w,hw,_⟩ := dom v vD
      exact card_pos.mpr ⟨w,hw⟩
  change D.card=independentDominationNumber H at hD
  exact le_antisymm upper (hD ▸ low)

omit [DecidableRel G.Adj] in
theorem complete_min_maximal_matching :
    minMaximalMatchingNumber (⊤ : SimpleGraph V)=Fintype.card V/2 := by
  classical
  let H : SimpleGraph V := ⊤
  let : DecidableRel H.Adj := fun a b => inferInstanceAs (Decidable (a≠b))
  let E := edges H
  have pair (p : Finset V) (hp : p∈E) : p.card=2 := edge_card H hp
  have hits : Hits E E := by
    intro e he
    have n : 0<e.card := by rw [pair e he]; decide
    obtain ⟨v,hv⟩ := card_pos.mp n
    exact ⟨e,he,fun d=>Finset.disjoint_left.mp d hv hv⟩
  obtain ⟨M,hM,_⟩ := matching_of_edge_dom E E pair (Subset.rfl) hits
  have value (F : Family V) (hf : MaxMatching E F) : F.card=Fintype.card V/2 := by
    let W := F.biUnion id
    have P : W.card=2*F.card := by
      change (F.biUnion (fun x=>x)).card=_
      rw [card_biUnion hf.2.1]
      calc
        _ = ∑ _p∈F,2 := sum_congr rfl fun p h=>pair p (hf.1 h)
        _ = _ := by simp [Nat.mul_comm]
    let U := (univ : Finset V)\W
    have u : U.card≤1 := by
      by_contra! n
      obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp n
      have edge : ({a,b}:Finset V)∈E := (edge_iff H _).mpr ⟨a,b,ab,rfl⟩
      obtain ⟨p,hp,x⟩ := hf.2.2 _ edge
      obtain ⟨z,hz,hzp⟩ := not_disjoint_iff.mp x
      have zw : z∈W := mem_biUnion.mpr ⟨p,hp,hzp⟩
      rcases mem_insert.mp hz with rfl|hz
      · exact (mem_sdiff.mp ha).2 zw
      · obtain rfl := mem_singleton.mp hz
        exact (mem_sdiff.mp hb).2 zw
    have C := card_sdiff_add_card_eq_card (subset_univ W)
    change U.card+W.card=(univ : Finset V).card at C
    rw [P,card_univ] at C
    omega
  let S : Set ℕ := {n | ∃ F : Family V,F.card=n ∧ MaxMatching E F}
  have mem : M.card∈S := ⟨M,rfl,hM⟩
  obtain ⟨F,hF,h⟩ := Nat.sInf_mem (s:=S) ⟨_,mem⟩
  change F.card=minMaximalMatchingNumber H at hF
  exact hF.symm.trans (value F h)

theorem complete_regular_gap (m : ℕ) :
    let H : SimpleGraph (Fin (2*m+1)) := ⊤
    H.Connected ∧ H.IsRegularOfDegree (2*m) ∧
    independentDominationNumber H=1 ∧ minMaximalMatchingNumber H=m := by
  classical
  let H : SimpleGraph (Fin (2*m+1)) := ⊤
  change H.Connected ∧ H.IsRegularOfDegree _ ∧ _ ∧ _
  refine ⟨connected_top,?_,complete_independent_domination,?_⟩
  · intro v
    have e : H.neighborFinset v=univ.erase v := by
      ext w
      rw [H.mem_neighborFinset,mem_erase]
      change (v≠w) ↔ w≠v ∧ w∈univ
      simp [ne_comm]
    rw [←card_neighborFinset_eq_degree,e,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  · rw [complete_min_maximal_matching,Fintype.card_fin]
    omega

#print axioms normalized_508
#print axioms normalized_527
#print axioms normalized_540
#print axioms complete_regular_gap
end DegreeTwoRows
