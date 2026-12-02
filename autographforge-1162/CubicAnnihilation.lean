import CliqueCoverEdgeCover
import ChordalEulerianCover

/-! Three equivalent failures on cubic triangle-free graphs, with an exact
gap of m in a planar family of order 30m−2. -/
namespace CubicAttachment.CliqueAnnihilation
open Finset SimpleGraph MatchingTotal SharpCoverTranslation CliqueCoverEdgeCover
open ChordalMatchSwap
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Annihilates (S : Finset V) : Prop := (∑ v∈S,G.degree v)≤G.edgeFinset.card

noncomputable def annihilation : ℕ := sSup {n | ∃ S : Finset V,Annihilates G S ∧ S.card=n}

theorem annihilation_regular {d : ℕ} (pos : 0<d) (reg : ∀ v,G.degree v=d) :
    annihilation G=Fintype.card V/2 := by
  let A : Set ℕ := {n | ∃ S : Finset V,Annihilates G S ∧ S.card=n}
  have edgesZ : d*Fintype.card V=2*G.edgeFinset.card := by
    simpa [reg,Nat.mul_comm] using G.sum_degrees_eq_twice_card_edges
  have mass (S : Finset V) : (∑ v∈S,G.degree v)=d*S.card := by simp [reg,Nat.mul_comm]
  have iff (S : Finset V) : Annihilates G S ↔ 2*S.card≤Fintype.card V := by
    unfold Annihilates
    rw [mass]
    constructor
    · intro h
      have m := Nat.mul_le_mul_left 2 h
      rw [←edgesZ,show 2*(d*S.card)=d*(2*S.card) by ac_rfl] at m
      exact Nat.le_of_mul_le_mul_left m pos
    · intro h
      have m := Nat.mul_le_mul_left d h
      rw [edgesZ,show d*(2*S.card)=2*(d*S.card) by ac_rfl] at m
      omega
  have H (s : ℕ) (hs : s∈A) : s≤Fintype.card V/2 := by
    obtain ⟨S,hS,rfl⟩ := hs
    have q := (iff S).mp hS
    omega
  obtain ⟨S,_,sz⟩ := exists_subset_card_eq (s:=(univ : Finset V))
    (n:=Fintype.card V/2) (by rw [card_univ]; omega)
  have ex : Fintype.card V/2∈A := ⟨S,(iff S).mpr (by omega),sz⟩
  exact le_antisymm (csSup_le ⟨_,ex⟩ H) (le_csSup ⟨_,H⟩ ex)

theorem half_cover_is_perfect {E : Family V} (he : EdgeCover G E)
    (small : 2*E.card≤Fintype.card V) : Perfect G E := by
  classical
  refine ⟨he.1,?_,he.2⟩
  intro p hp q hq pq
  by_contra not
  obtain ⟨u,up,uq⟩ := not_disjoint_iff.mp not
  let A := (E.erase q).biUnion id
  let B := q.erase u
  have inc : (univ : Finset V)⊆A∪B := by
    intro x _
    obtain ⟨e,em,xe⟩ := he.2 x
    by_cases ne : e=q
    · subst e
      by_cases h : x=u
      · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_erase.mpr ⟨pq,hp⟩,h.symm ▸ up⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨h,xe⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨e,mem_erase.mpr ⟨ne,em⟩,xe⟩)
  have n := card_le_card inc
  rw [card_univ] at n
  have l := card_union_le A B
  have a : A.card≤(E.erase q).card*2 :=
    card_biUnion_le_card_mul _ _ 2 (fun p hp=>(edge_card G (he.1 (mem_erase.mp hp).2)).le)
  have c := card_erase_add_one hq
  have b : B.card=1 := by rw [show B=q.erase u from rfl,card_erase_of_mem uq,edge_card G (he.1 hq)]
  omega

theorem clique_le_half_iff (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (ni : ∀ v,∃ u,G.Adj v u) :
    2*cliqueNumber G≤Fintype.card V ↔ ∃ M : Family V,Perfect G M := by
  rw [equal_numbers G tri ni]
  constructor
  · intro j
    obtain ⟨E,Ee,_⟩ := cover_extend_matching G ni (M:=∅) (by simp) (by simp [Matching])
    let A : Set ℕ := {n | ∃ C : Family V,EdgeCover G C ∧ C.card=n}
    obtain ⟨F,Fe,Fc⟩ := Nat.sInf_mem (s:=A) ⟨_,E,Ee,rfl⟩
    change F.card=edgeCoverNumber G at Fc
    exact ⟨F,half_cover_is_perfect G Fe (Fc.symm ▸ j)⟩
  · rintro ⟨M,perf⟩
    have L := perfect_card G perf
    have h := Nat.sInf_le (s:={n | ∃ C : Family V,EdgeCover G C ∧ C.card=n})
      (m:=M.card) ⟨M,⟨perf.subset,perf.covers⟩,rfl⟩
    change edgeCoverNumber G≤M.card at h
    omega

private theorem cover_number_eq {n : ℕ} (ex : ∃ E : Family V,EdgeCover G E ∧ E.card=n)
    (low : ∀ E : Family V,EdgeCover G E→n≤E.card) :
    edgeCoverNumber G=n := by
  let A : Set ℕ := {a | ∃ F : Family V,EdgeCover G F ∧ F.card=a}
  obtain ⟨E,he,h⟩ := ex
  have nn : n∈A := ⟨E,he,h⟩
  have up := Nat.sInf_le (s:=A) nn
  obtain ⟨F,hF,hCard⟩ := Nat.sInf_mem (s:=A) ⟨n,nn⟩
  change F.card=edgeCoverNumber G at hCard
  exact le_antisymm up (hCard ▸ low F hF)

theorem unbounded_planar (m : ℕ) (pos : 0<m) :
    ∃ W : AllOrders.Witness (30*m-2) (16*m-1),
      ProperDrawing.HasGeometricDrawing W.graph ∧
      letI := W.finite; letI := W.eqDec; letI := W.adjDec
      cliqueNumber W.graph=16*m-1 ∧ annihilation W.graph=15*m-1 ∧
        W.graph.edgeFinset.card=45*m-3 := by
  have E := PlanarAllOrders.exact_at_every_even_order (30*m-2) (by omega) ⟨15*m-1,by omega⟩
  have eq : (30*m-2)/2+(30*m-2+2)/30=16*m-1 := by omega
  rw [eq] at E
  obtain ⟨W,P⟩ := E
  let _ := W.finite
  let _ := W.eqDec
  let _ := W.adjDec
  have cub : ∀ v,W.graph.degree v=3 := W.cubic
  have n : Fintype.card W.Vertex=30*m-2 := W.order
  refine ⟨W,P,?_,?_,?_⟩
  · rw [equal_numbers _ W.tri (CubicSharpUniversal.incident _ cub)]
    exact cover_number_eq _ W.cover.1 W.cover.2
  · rw [annihilation_regular _ (by decide : 0<(3:ℕ)) cub,n]
    omega
  · have D := W.graph.sum_degrees_eq_twice_card_edges
    have M : (∑v,W.graph.degree v)=3*Fintype.card W.Vertex := by simp [cub,Nat.mul_comm]
    rw [M,n] at D
    omega

theorem normalized_1160_1161_1162 (m : ℕ) (pos : 0<m) :
    ∃ W : AllOrders.Witness (30*m-2) (16*m-1),
      ProperDrawing.HasGeometricDrawing W.graph ∧
      letI := W.finite; letI := W.eqDec; letI := W.adjDec
      annihilation W.graph+m=cliqueNumber W.graph ∧
      Fintype.card W.Vertex+2*m=2*cliqueNumber W.graph ∧
      W.graph.edgeFinset.card+3*m=3*cliqueNumber W.graph := by
  obtain ⟨W,P,H⟩ := unbounded_planar m pos
  let _ := W.finite
  let _ := W.eqDec
  let _ := W.adjDec
  obtain ⟨cl,an,ed⟩ := H
  have n : Fintype.card W.Vertex=30*m-2 := W.order
  refine ⟨W,P,?_,?_,?_⟩ <;> simp only [cl,an,ed,n] <;> omega

#print axioms normalized_1160_1161_1162
#print axioms annihilation_regular
#print axioms clique_le_half_iff
#print axioms unbounded_planar
end CubicAttachment.CliqueAnnihilation
