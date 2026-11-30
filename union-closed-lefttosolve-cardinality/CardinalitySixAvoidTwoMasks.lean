import CardinalityEightDenseSixTriples
import Mathlib.Data.Fintype.EquivFin

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem tiny : ∀ X ∈ (univ : Finset (Fin 6)).powersetCard 3,
    ∀ Y ∈ (univ : Finset (Fin 6)).powersetCard 3, X ≠ Y →
    (((univ : Finset (Fin 6)).powersetCard 3).filter
      (fun A => (A ∩ X).card ≠ 2 ∧ (A ∩ Y).card ≠ 2)).card ≤ 6 := by decide +kernel

/-- On six points, at most six triples can simultaneously avoid
intersection size two with two given distinct triples. -/
theorem six_avoid_two_intersections
    (T : Finset (Finset V)) (D X Y : Finset V) (hd : D.card = 6)
    (hX : X ⊆ D ∧ X.card = 3) (hY : Y ⊆ D ∧ Y.card = 3) (hne : X ≠ Y)
    (hT : ∀ A ∈ T, A ⊆ D ∧ A.card = 3 ∧ (A ∩ X).card ≠ 2 ∧ (A ∩ Y).card ≠ 2) :
    T.card ≤ 6 := by
  classical
  let e : D ≃ Fin 6 := D.equivFinOfCardEq hd
  let f (A : Finset V) := (A.subtype (fun a => a ∈ D)).map e.toEmbedding
  have memf (a : D) (A : Finset V) : e a ∈ f A ↔ a.val ∈ A := by simp [f]
  have cardf (A : Finset V) (hA : A ⊆ D) : (f A).card = A.card := by
    rw [card_map,card_subtype,filter_eq_self.mpr hA]
  have inter (A B : Finset V) : f (A ∩ B) = f A ∩ f B := by
    ext t
    obtain ⟨x,rfl⟩ := e.surjective t
    simp only [memf,mem_inter]
  have inj (A B : Finset V) (hA : A ⊆ D) (hB : B ⊆ D) (q : f A = f B) : A = B := by
    ext t
    constructor
    · intro ht
      exact (memf ⟨t,hA ht⟩ B).mp (q ▸ (memf ⟨t,hA ht⟩ A).mpr ht)
    · intro ht
      exact (memf ⟨t,hB ht⟩ A).mp (q.symm ▸ (memf ⟨t,hB ht⟩ B).mpr ht)
  let S := (univ : Finset (Fin 6)).powersetCard 3
  have hx : f X ∈ S := mem_powersetCard.mpr ⟨subset_univ _,(cardf _ hX.1).trans hX.2⟩
  have hy : f Y ∈ S := mem_powersetCard.mpr ⟨subset_univ _,(cardf _ hY.1).trans hY.2⟩
  have hn : f X ≠ f Y := fun h => hne (inj _ _ hX.1 hY.1 h)
  have cq := tiny _ hx _ hy hn
  have ch : T.card ≤ (S.filter (fun A => (A ∩ f X).card ≠ 2 ∧ (A ∩ f Y).card ≠ 2)).card := by
    apply card_le_card_of_injOn f
    · intro A ha
      obtain ⟨hAd,hA,hAx,hAy⟩ := hT A ha
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _,(cardf _ hAd).trans hA⟩,?_⟩
      rw [← inter,← inter,cardf _ (inter_subset_left.trans hAd),cardf _ (inter_subset_left.trans hAd)]
      exact ⟨hAx,hAy⟩
    · intro A ha B hb
      exact inj A B (hT A ha).1 (hT B hb).1
  exact ch.trans cq

#print axioms six_avoid_two_intersections
end UnionClosedBoundary
