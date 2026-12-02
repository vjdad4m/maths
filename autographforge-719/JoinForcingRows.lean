import JoinForcing
import ForcingComponents

/-! Three comparisons on connected cographs follow from the same
join transformation; the transformation itself does not use cographs. -/
namespace PlanarComplementForcing
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem ordinary_min : ∃ S : Finset V,
    S.card=TriangleForcing.forcingNumber G 1 ∧ TriangleForcing.Forces G 1 S := by
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ TriangleForcing.Forces G 1 S}
  have T : TriangleForcing.Forces G 1 univ := fun X h _=>eq_univ_of_forall (fun v=>h (mem_univ v))
  exact Nat.sInf_mem (s:=A) ⟨_,univ,rfl,T⟩

private theorem to_number {T : Finset V} (h : ConnectedForces G T) : number G≤T.card :=
  Nat.sInf_le (s:={n | ∃ S : Finset V,ConnectedForces G S ∧ S.card=n}) ⟨T,h,rfl⟩

theorem join_number_add_one [Nonempty V] (d : ∃ a b,¬Gᶜ.Reachable a b) :
    number G≤TriangleForcing.forcingNumber G 1+1 := by
  obtain ⟨S,sz,h⟩ := ordinary_min G
  obtain ⟨T,ht,t⟩ := join_add_one G h d
  exact (to_number G ht).trans (sz ▸ t)

theorem join_ordinary_le_connected [Nonempty V] (d : ∃ a b,¬Gᶜ.Reachable a b) :
    TriangleForcing.forcingNumber G 1≤number G := by
  obtain ⟨S,_,h⟩ := ordinary_min G
  obtain ⟨T,ht,_⟩ := join_add_one G h d
  let B : Set ℕ := {n | ∃ S : Finset V,ConnectedForces G S ∧ S.card=n}
  obtain ⟨U,hu,hc⟩ := Nat.sInf_mem (s:=B) ⟨_,T,ht,rfl⟩
  have B : U.card=number G := hc
  rw [←B]
  exact Nat.sInf_le (s:={n | ∃ D : Finset V,D.card=n ∧ TriangleForcing.Forces G 1 D})
    ⟨U,rfl,blue_to_forces G hu.2⟩

theorem join_min_degree_two [Nonempty V] (d : ∃ a b,¬Gᶜ.Reachable a b)
    (degree : ∀ v,2≤G.degree v) : number G=TriangleForcing.forcingNumber G 1 := by
  obtain ⟨S,sz,h⟩ := ordinary_min G
  obtain ⟨T,ht,t⟩ := join_swap G h d (min_degree_supplies_parent G degree)
  exact le_antisymm ((to_number G ht).trans_eq (t.trans sz)) (join_ordinary_le_connected G d)

theorem join_number_le_total [Nontrivial V] (conn : G.Connected) (d : ∃ a b,¬Gᶜ.Reachable a b) :
    number G≤CographPSD.totalForcingNumber G := by
  let A : Set ℕ := {n | ∃ S : Finset V,S.card=n ∧ CographPSD.TotalForces G S}
  have T : CographPSD.TotalForces G univ := ⟨
    (fun X h _=>eq_univ_of_forall (fun v=>h (mem_univ v))),
    fun u _=>by obtain ⟨v,e⟩ := conn.preconnected.exists_adj_of_nontrivial u; exact ⟨v,mem_univ _,e⟩⟩
  obtain ⟨S,sc,hs⟩ := Nat.sInf_mem (s:=A) ⟨_,univ,rfl,T⟩
  have SF : TriangleForcing.Forces G 1 S := hs.1
  obtain ⟨D,dD,Dc⟩ := join_swap G SF d (fun u hu _=>hs.2 u hu)
  exact (to_number G dD).trans_eq (Dc.trans sc)

theorem normalized_183 [Nontrivial V] (conn : G.Connected) (cograph : CographBurning.Cograph G) :
    number G≤CographPSD.totalForcingNumber G :=
  join_number_le_total G conn (CographBurning.complement_disconnected conn cograph)

theorem normalized_565 [Nontrivial V] (conn : G.Connected) (cograph : CographBurning.Cograph G)
    (even : ∀ v,Even (G.degree v)) : number G=TriangleForcing.forcingNumber G 1 := by
  apply join_min_degree_two G (CographBurning.complement_disconnected conn cograph)
  intro v
  obtain ⟨w,hw⟩ := conn.preconnected.exists_adj_of_nontrivial v
  have p := card_pos.mpr ⟨w,(G.mem_neighborFinset _ _).mpr hw⟩
  rw [card_neighborFinset_eq_degree] at p
  obtain ⟨k,hk⟩ := even v
  omega

theorem normalized_719 [Nontrivial V] (conn : G.Connected) (cograph : CographBurning.Cograph G) :
    number G≤TriangleForcing.forcingNumber G 1+1 :=
  join_number_add_one G (CographBurning.complement_disconnected conn cograph)

#print axioms normalized_183
#print axioms normalized_565
#print axioms normalized_719
end PlanarComplementForcing
