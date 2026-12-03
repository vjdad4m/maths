import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum

namespace MatchingHall
open Finset Function

variable {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]

/-- Add d possible dummy representatives. If even the augmented Hall
condition fails, it gives a deficient subset of the original family.
Otherwise at most d source vertices can use dummies. -/
theorem deficiency_or_partial (t : A→Finset B) (d : ℕ) :
    (∃ S : Finset A,(S.biUnion t).card+d<S.card) ∨
    ∃ P : Finset A,Fintype.card A≤P.card+d ∧
      ∃ f : P → B, Injective f ∧ ∀ x,f x∈t x.val := by
  classical
  by_cases deficient : ∃ S : Finset A,(S.biUnion t).card+d<S.card
  · exact Or.inl deficient
  have cap (S : Finset A) : S.card ≤ (S.biUnion t).card+d :=
    Nat.le_of_not_gt (fun h => deficient ⟨S,h⟩)
  let real : B ↪ B ⊕ Fin d := Embedding.inl
  let dummy : Fin d ↪ B ⊕ Fin d := Embedding.inr
  let T (a : A) := (t a).map real ∪ (univ : Finset (Fin d)).map dummy
  have padded (S : Finset A) : S.card≤(S.biUnion T).card := by
    obtain empty|⟨a,ha⟩ := S.eq_empty_or_nonempty
    · simp [empty]
    have sub : (S.biUnion t).map real ∪ (univ : Finset (Fin d)).map dummy ⊆ S.biUnion T := by
      intro v hv
      rcases mem_union.mp hv with h|h
      · obtain ⟨w,hw,rfl⟩ := mem_map.mp h
        obtain ⟨b,hb,hbw⟩ := mem_biUnion.mp hw
        exact mem_biUnion.mpr ⟨b,hb,mem_union_left _ (mem_map.mpr ⟨w,hbw,rfl⟩)⟩
      · exact mem_biUnion.mpr ⟨a,ha,mem_union_right _ h⟩
    have hc := card_le_card sub
    have dis : Disjoint ((S.biUnion t).map real) ((univ : Finset (Fin d)).map dummy) :=
      disjoint_map_inl_map_inr _ _
    rw [card_union_of_disjoint dis,card_map,card_map,card_univ,Fintype.card_fin] at hc
    exact (cap S).trans hc
  obtain ⟨g,ginj,hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp padded
  let P := (univ : Finset A).filter fun a=>∃ b,g a=Sum.inl b
  let Q := univ \ P
  have real_exists (a : P) : ∃ b,g a.val=Sum.inl b := (mem_filter.mp a.property).2
  have dummy_exists (a : Q) : ∃ i,g a.val=Sum.inr i := by
    have np := (mem_sdiff.mp a.property).2
    cases e : g a.val with
    | inl v => exact (np (mem_filter.mpr ⟨mem_univ _,v,e⟩)).elim
    | inr i => exact ⟨i,rfl⟩
  choose f hf using real_exists
  choose z hz using dummy_exists
  have qinj : Injective z := by
    intro x y e
    exact Subtype.ext (ginj ((hz x).trans ((congrArg Sum.inr e).trans (hz y).symm)))
  have nd : Q.card≤d := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective z qinj
  have nP := card_sdiff_add_card_eq_card (subset_univ P)
  rw [card_univ] at nP
  refine Or.inr ⟨P,by dsimp [Q] at nd; omega,f,?_,?_⟩
  · intro x y e
    exact Subtype.ext (ginj ((hf x).trans ((congrArg Sum.inl e).trans (hf y).symm)))
  · intro x
    have h := hg x.val
    rw [hf x] at h
    rcases mem_union.mp h with h|h
    · obtain ⟨b,hb,e⟩ := mem_map.mp h
      exact Sum.inl.inj e ▸ hb
    · obtain ⟨i,_,e⟩ := mem_map.mp h
      change Sum.inr i = Sum.inl (f x) at e
      cases e

#print axioms deficiency_or_partial
end MatchingHall
