import PathMatchingCover

namespace PrismTotalCover
open SimpleGraph Finset CompleteCycle ClawFreeTree

abbrev V := Fin 6

def G : SimpleGraph V where
  Adj a b := a≠b ∧ (a.val/3=b.val/3 ∨ a.val%3=b.val%3)
  symm := ⟨fun _ _ e=>⟨e.1.symm,e.2.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm)⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩
instance : DecidableRel G.Adj := fun a b=>
  inferInstanceAs (Decidable (a≠b ∧ (a.val/3=b.val/3 ∨ a.val%3=b.val%3)))

theorem cubic : ∀ v : V,G.degree v=3 := by decide +kernel

theorem no_four : G.CliqueFree 4 := by
  intro S q
  have finite : ∀ C∈(univ : Finset V).powerset,C.card=4 →
      ∃ a∈C,∃ b∈C,a≠b ∧ ¬G.Adj a b := by decide +kernel
  obtain ⟨a,am,b,bm,ne,ab⟩ := finite S (mem_powerset.mpr (subset_univ S)) q.card_eq
  exact ab (q.isClique am bm ne)

private instance (S : Finset V) : Decidable (Covers G S) := by unfold Covers; infer_instance
private instance (S : Finset V) : Decidable (TotalDominates G S) := by unfold TotalDominates; infer_instance

theorem cover_exact : coverNumber G=4 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨{0,1,4,5},by decide +kernel,by decide +kernel⟩
  · let A : Set ℕ := {n | ∃ S : Finset V,Covers G S ∧ S.card=n}
    have h : A.Nonempty := ⟨4,{0,1,4,5},by decide +kernel,by decide +kernel⟩
    obtain ⟨S,cover,eq⟩ := Nat.sInf_mem h
    change S.card=coverNumber G at eq
    rw [←eq]
    have finite : ∀ C∈(univ : Finset V).powerset,Covers G C → 4≤C.card := by decide +kernel
    exact finite S (mem_powerset.mpr (subset_univ _)) cover

theorem total_exact : totalNumber G=2 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨{0,3},by decide +kernel,by decide +kernel⟩
  · let A : Set ℕ := {n | ∃ S : Finset V,TotalDominates G S ∧ S.card=n}
    have h : A.Nonempty := ⟨2,{0,3},by decide +kernel,by decide +kernel⟩
    obtain ⟨S,cover,eq⟩ := Nat.sInf_mem h
    change S.card=totalNumber G at eq
    rw [←eq]
    have finite : ∀ C∈(univ : Finset V).powerset,TotalDominates G C → 2≤C.card := by decide +kernel
    exact finite S (mem_powerset.mpr (subset_univ _)) cover

theorem normalized1824_false : G.CliqueFree 4 ∧ (∀ v : V,G.degree v=3) ∧
    ¬3*coverNumber G≤5*totalNumber G := by
  refine ⟨no_four,cubic,?_⟩
  rw [cover_exact,total_exact]
  decide

#print axioms normalized1824_false
end PrismTotalCover
