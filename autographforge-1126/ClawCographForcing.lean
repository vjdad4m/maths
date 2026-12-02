import ClawCographUpper
import TriangleForcing

/-! Connected zero forcing is at most two above two-forcing on
connected claw-free cographs. -/
namespace PlanarComplementForcing
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def numberTwo : ℕ :=
  sInf {n | ∃ S : Finset V,TriangleForcing.Forces G 2 S ∧ S.card=n}

private theorem forcingTwo_min :
    ∃ S : Finset V,TriangleForcing.Forces G 2 S ∧ S.card=numberTwo G := by
  let A : Set ℕ := {n | ∃ S : Finset V,TriangleForcing.Forces G 2 S ∧ S.card=n}
  have T : TriangleForcing.Forces G 2 univ := fun X h _=>eq_univ_of_forall (fun v=>h (mem_univ v))
  exact Nat.sInf_mem (s:=A) ⟨_,univ,T,rfl⟩

theorem at_most_k_avoided (k : ℕ)
    (discon : ∃ a b,¬Gᶜ.Reachable a b) (claw : ClawFree G)
    (cograph : CographBurning.Cograph G)
    {S : Finset V} (force : TriangleForcing.Forces G k S) {u : V} (uS : u∈S) :
    (((univ : Finset V)\S).filter (fun w=>¬G.Adj u w)).card≤k := by
  classical
  let W := (univ : Finset V)\S
  let B := W.filter (fun w=>¬G.Adj u w)
  let X := (univ : Finset V)\B
  change B.card≤k
  by_contra! h
  have Bne : B.Nonempty := card_pos.mp (by omega)
  have out {v : V} (hv : v∈B) : v∉S := (mem_sdiff.mp (mem_filter.mp hv).1).2
  have color {v : V} (hv : v∈X) : v∉B := (mem_sdiff.mp hv).2
  have non {v : V} (hv : v∈B) : Gᶜ.Adj u v := by
    refine ⟨fun e=>out hv (e ▸ uS),(mem_filter.mp hv).2⟩
  have SX : S⊆X := fun v hv=>mem_sdiff.mpr ⟨mem_univ _,fun hvB=>out hvB hv⟩
  have stable : TriangleForcing.Stable G k X := by
    intro v hv hcard w hw
    by_contra off
    have Bmem : w∈B := by
      by_contra h'
      exact off (mem_sdiff.mpr ⟨mem_univ w,h'⟩)
    have edge : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    have incl : B⊆(G.neighborFinset v)\X := by
      intro z hz
      have vx : v≠w := fun e=>color hv (e.symm ▸ Bmem)
      have vz : v≠z := fun e=>color hv (e.symm ▸ hz)
      have adj : G.Adj v z := (nonneighbor_twins G discon claw cograph
        (non Bmem) (non hz) vx vz).mp edge
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset v z).mpr adj,fun s=>color s hz⟩
    have bound := card_le_card incl
    omega
  have xU := force X SX stable
  obtain ⟨v,hv⟩ := Bne
  exact color (xU.symm ▸ mem_univ v) hv

theorem two_forcing_lower
    (discon : ∃ a b,¬Gᶜ.Reachable a b) (claw : ClawFree G)
    (cograph : CographBurning.Cograph G)
    {S : Finset V} (force : TriangleForcing.Forces G 2 S) :
    Fintype.card V≤S.card+4 := by
  classical
  by_contra! many
  let W := (univ : Finset V)\S
  have C : W.card+S.card=Fintype.card V := by simpa [W] using
    (card_sdiff_add_card_eq_card (subset_univ S))
  have stable : TriangleForcing.Stable G 2 S := by
    intro u uS h
    have B := at_most_k_avoided G 2 discon claw cograph force uS
    have F : (G.neighborFinset u)\S = W.filter (G.Adj u) := by
      ext w
      simp only [W,mem_sdiff,mem_neighborFinset,mem_filter,mem_univ,true_and]
      exact and_comm
    rw [F] at h
    have total := card_filter_add_card_filter_not (s:=W) (G.Adj u)
    change (W.filter (fun w=>¬G.Adj u w)).card≤2 at B
    omega
  have all := force S subset_rfl stable
  rw [all,card_univ] at many
  omega

private theorem complete_forcing_lower (complete : ∀ a b,a≠b→G.Adj a b)
    {S : Finset V} (force : TriangleForcing.Forces G 2 S) :
    Fintype.card V≤S.card+2 := by
  classical
  by_contra! big
  let W := (univ : Finset V)\S
  have C : W.card+S.card=Fintype.card V := by simpa [W] using
    (card_sdiff_add_card_eq_card (subset_univ S))
  have stable : TriangleForcing.Stable G 2 S := by
    intro u uS h
    have incl : W⊆(G.neighborFinset u)\S := by
      intro v hv
      have z := (mem_sdiff.mp hv).2
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (complete u v (fun e=>z (e ▸ uS))),z⟩
    have q := card_le_card incl
    omega
  have all := force S subset_rfl stable
  rw [all,card_univ] at big
  omega

theorem add_two_rule [Nontrivial V]
    (discon : ∃ a b,¬Gᶜ.Reachable a b) (claw : ClawFree G)
    (cograph : CographBurning.Cograph G) : number G≤numberTwo G+2 := by
  classical
  obtain ⟨D,F,q⟩ := forcingTwo_min G
  by_cases H : ∃ a b,Gᶜ.Adj a b
  · obtain ⟨S,hs,c⟩ := noncomplete_upper G discon claw H
    have z : number G≤S.card :=
      Nat.sInf_le (s:={n | ∃ S : Finset V,ConnectedForces G S ∧ S.card=n})
        ⟨S,hs,rfl⟩
    have lower := two_forcing_lower G discon claw cograph F
    omega
  · have complete (a b : V) (ne : a≠b) : G.Adj a b := by
      by_contra h
      exact H ⟨a,b,ne,h⟩
    obtain ⟨a,b,_⟩ := ‹Nontrivial V›.exists_pair_ne
    obtain ⟨S,hs,sz⟩ := universal_set G (fun b nb=>complete a b nb.symm)
    have z : number G≤S.card :=
      Nat.sInf_le (s:={n | ∃ S : Finset V,ConnectedForces G S ∧ S.card=n})
        ⟨S,hs,rfl⟩
    have deg : G.maxDegree≤Fintype.card V-1 := by
      apply G.maxDegree_le_of_forall_degree_le
      intro v
      have sub : G.neighborFinset v⊆(univ : Finset V).erase v := by
        intro w mem
        exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp mem).ne.symm,mem_univ _⟩
      have q := card_le_card sub
      simpa [card_neighborFinset_eq_degree] using q
    have k := complete_forcing_lower G complete F
    omega

theorem normalized_1126 [Nontrivial V] (conn : G.Connected) (claw : ClawFree G)
    (cograph : CographBurning.Cograph G) : number G≤numberTwo G+2 :=
  add_two_rule G (CographBurning.complement_disconnected conn cograph) claw cograph

#print axioms two_forcing_lower
#print axioms normalized_1126
end PlanarComplementForcing
