import ExactClawZ

/-! Connected claw-free cographs have equal connected zero forcing,
ordinary zero forcing, and vertex-cover numbers. -/
namespace PlanarComplementForcing
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def IsCover (S : Finset V) : Prop :=
  ∀ a b,G.Adj a b → a∈S∨b∈S

noncomputable def coverNumber : ℕ := sInf {n | ∃ S : Finset V,IsCover G S ∧ S.card=n}

private theorem outside_independent {S : Finset V} (h : IsCover G S) {a b : V}
    (aS : a∉S) (bS : b∉S) : ¬G.Adj a b :=
  fun e=>(h a b e).elim aS bS

theorem cover_formula [Nonempty V] (d : ∃ a b,¬Gᶜ.Reachable a b) (claw : ClawFree G) :
    coverNumber G=Fintype.card V-(if ∃ a b,Gᶜ.Adj a b then 2 else 1) := by
  classical
  by_cases nc : ∃ a b,Gᶜ.Adj a b
  · rw [if_pos nc]
    have lower (S : Finset V) (s : IsCover G S) : Fintype.card V-2≤S.card := by
      let W := (univ : Finset V)\S
      have Wle : W.card≤2 := by
        by_contra! h
        obtain ⟨U,sub,c⟩ := exists_subset_card_eq (s:=W) (show 3≤W.card by omega)
        obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp c
        have aW : a∈W := sub (e.symm ▸ mem_insert_self _ _)
        have bW : b∈W := sub (e.symm ▸ mem_insert_of_mem (mem_insert_self _ _))
        have cW : c∈W := sub (e.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        have na := (mem_sdiff.mp aW).2
        have nb := (mem_sdiff.mp bW).2
        have nc := (mem_sdiff.mp cW).2
        have coAB : Gᶜ.Adj a b := ⟨ab,outside_independent G s na nb⟩
        have coAC : Gᶜ.Adj a c := ⟨ac,outside_independent G s na nc⟩
        exact outside_independent G s nb nc (nonneighbor_clique G d claw coAB coAC bc)
      have card := card_sdiff_add_card_eq_card (subset_univ S)
      change W.card+S.card=_ at card
      rw [card_univ] at card
      omega
    obtain ⟨a,b,ab⟩ := nc
    let S := (univ : Finset V)\{a,b}
    have s : IsCover G S := by
      intro x y xy
      by_contra! nx
      have out (u : V) (n : u∉S) : u=a∨u=b := by
        have M : u∈({a,b}:Finset V) := by by_contra h; exact n (mem_sdiff.mpr ⟨mem_univ _,h⟩)
        simpa using M
      rcases out x nx.1 with h|h <;> rcases out y nx.2 with j|j
      · exact xy.ne (h.trans j.symm)
      · rw [h,j] at xy
        exact ab.2 xy
      · rw [h,j] at xy
        exact ab.2 xy.symm
      · exact xy.ne (h.trans j.symm)
    have c : S.card=Fintype.card V-2 := by simp [S,card_sdiff_of_subset (subset_univ _),card_pair ab.ne]
    let A : Set ℕ := {n | ∃ S : Finset V,IsCover G S ∧ S.card=n}
    have J : Fintype.card V-2∈A := ⟨S,s,c⟩
    obtain ⟨T,Tc,Tn⟩ := Nat.sInf_mem (s:=A) ⟨_,J⟩
    have L := lower T Tc
    change T.card=coverNumber G at Tn
    rw [Tn] at L
    exact le_antisymm (Nat.sInf_le J) L
  · rw [if_neg nc]
    have lower (S : Finset V) (s : IsCover G S) : Fintype.card V-1≤S.card := by
      let W := (univ : Finset V)\S
      have Wle : W.card≤1 := card_le_one.mpr (fun x hx y hy=>by
        by_contra h
        exact nc ⟨x,y,h,outside_independent G s (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2⟩)
      have card := card_sdiff_add_card_eq_card (subset_univ S)
      change W.card+S.card=_ at card
      rw [card_univ] at card
      omega
    obtain ⟨a⟩ := ‹Nonempty V›
    let S := (univ : Finset V).erase a
    have s : IsCover G S := by
      intro x y xy
      by_cases h : x=a
      · exact Or.inr (mem_erase.mpr ⟨fun e=>xy.ne (h.trans e.symm),mem_univ _⟩)
      · exact Or.inl (mem_erase.mpr ⟨h,mem_univ _⟩)
    have c : S.card=Fintype.card V-1 := by simp [S]
    let A : Set ℕ := {n | ∃ S : Finset V,IsCover G S ∧ S.card=n}
    have J : Fintype.card V-1∈A := ⟨S,s,c⟩
    obtain ⟨T,Tc,Tn⟩ := Nat.sInf_mem (s:=A) ⟨_,J⟩
    have L := lower T Tc
    change T.card=coverNumber G at Tn
    rw [Tn] at L
    exact le_antisymm (Nat.sInf_le J) L

theorem normalized_685 [Nontrivial V] (conn : G.Connected) (claw : ClawFree G)
    (cograph : CographBurning.Cograph G) : number G=coverNumber G := by
  rw [connected_zero_exact G conn claw cograph,
    cover_formula G (CographBurning.complement_disconnected conn cograph) claw]

#print axioms normalized_685
end PlanarComplementForcing
