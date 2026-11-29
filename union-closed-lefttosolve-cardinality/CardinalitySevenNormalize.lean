import CardinalitySevenSymmetry
import Mathlib.Data.Fintype.Sum

namespace UnionClosedBoundary.Search.Seven

open Finset
variable {V : Type*} [DecidableEq V]

theorem embedding_maps_anchor {T U : Finset V} (ht : T.card = 3)
    (hu : U.card = 7) (hs : T ⊆ U) :
    ∃ e : Fin 7 ↪ V, (univ : Finset (Fin 7)).map e = U ∧ anchor.map e = T := by
  classical
  have ha : anchor.card = 3 := by decide +kernel
  let d : (↥anchor) ≃ (↥T) := Finset.equivOfCardEq (ha.trans ht.symm)
  let f (i : Fin 7) : V := if h : i ∈ anchor then (d ⟨i,h⟩ : V)
      else ((U.equivFinOfCardEq hu).symm i : V)
  have fmap : anchor.image f ⊆ U := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hs (by simp [f,hi])
  have finj : Set.InjOn f (anchor : Set (Fin 7)) := by
    intro i hi j hj he
    change i ∈ anchor at hi
    change j ∈ anchor at hj
    have eq : d ⟨i,hi⟩ = d ⟨j,hj⟩ := Subtype.ext (by simpa [f,hi,hj] using he)
    exact congrArg Subtype.val (d.injective eq)
  obtain ⟨g,hg⟩ := Finset.exists_equiv_extend_of_card_eq
    (by simp [hu] : Fintype.card (Fin 7) = U.card) fmap finj
  let e : Fin 7 ↪ V := g.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨e, ?_, ?_⟩
  · apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact (g i).property
    · simp [hu]
  · apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      change (g i : V) ∈ T
      rw [hg i hi]
      simp [f,hi]
    · simp [ha,ht]

def liftFamily (e : Fin 7 ↪ V) (G : Family) : Finset (Finset V) :=
  G.map (Finset.mapEmbedding e).toEmbedding

theorem score_liftFamily (e : Fin 7 ↪ V) (G : Family) (i : Fin 7) :
    score (liftFamily e G) (e i) = score G i := by
  unfold score liftFamily
  rw [sum_map]
  apply sum_congr rfl
  intro A _
  simp [contribution]

theorem restrict_bad (F : Finset (Finset V)) (T U : Finset V)
    (hT : T ∈ F) (hU : U ∈ F) (ht : T.card = 3) (hu : U.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hcl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hneg : ∀ k : V, score F k < 0) :
    ∃ G : Family, Bad G := by
  classical
  obtain ⟨e,heU,heT⟩ := embedding_maps_anchor ht hu (hsub T hT)
  let G : Family := univ.filter (fun A => A.map e ∈ insert ∅ F)
  have memG (A : Finset (Fin 7)) : A ∈ G ↔ A.map e ∈ insert ∅ F := by simp [G]
  have eq : liftFamily e G = insert ∅ F := by
    ext A
    constructor
    · intro h
      obtain ⟨B,hB,rfl⟩ := mem_map.mp h
      exact (memG B).1 hB
    · intro h
      have hs : A ⊆ U := by
        rcases mem_insert.mp h with rfl | h
        · simp
        · exact hsub A h
      let B : Finset (Fin 7) := univ.filter (fun i => e i ∈ A)
      have hB : B.map e = A := by
        ext x
        constructor
        · intro h
          obtain ⟨i,hi,rfl⟩ := mem_map.mp h
          exact (mem_filter.mp hi).2
        · intro hx
          have hU' : x ∈ (univ : Finset (Fin 7)).map e := heU ▸ hs hx
          obtain ⟨i,hi,rfl⟩ := mem_map.mp hU'
          exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
      exact mem_map.mpr ⟨B, (memG B).2 (hB ▸ h), hB⟩
  refine ⟨G, ?_⟩
  constructor
  · exact (memG _).2 (heU ▸ mem_insert_of_mem hU)
  · exact (memG _).2 (by simp)
  · exact (memG _).2 (heT ▸ mem_insert_of_mem hT)
  · intro A hA hn
    have hm := (memG _).1 hA
    have ne : (A.map e).Nonempty := by simpa using hn
    have hA' : A.map e ∈ F := (mem_insert.mp hm).resolve_left ne.ne_empty
    simpa using hshort _ hA' ne
  · intro A hA B hB
    apply (memG _).2
    rw [map_union]
    have a := (memG A).1 hA
    have b := (memG B).1 hB
    rcases mem_insert.mp a with ha | ha
    · simpa [ha] using b
    rcases mem_insert.mp b with hb | hb
    · simpa [hb] using a
    exact mem_insert_of_mem (hcl _ ha _ hb)
  · intro i
    rw [← score_liftFamily e G i, eq]
    by_cases hem : (∅ : Finset V) ∈ F
    · simpa [insert_eq_of_mem hem] using hneg (e i)
    · have hh := hneg (e i)
      rw [score, sum_insert hem]
      change contribution (e i) ∅ + score F (e i) < 0
      simp [contribution]
      omega

#print axioms embedding_maps_anchor
#print axioms restrict_bad

end UnionClosedBoundary.Search.Seven

namespace UnionClosedBoundary.Search.Seven

open Finset
variable {V : Type*} [DecidableEq V]

/-- Once the exact anchored system has no completion, its certificate
proves the original inequality for any family using at most seven elements. -/
theorem cardinalityWeighted_seven_of_no_model
    (noModel : ¬ ∃ b, Agrees initialMask b ∧ Valid sys b)
    (relabeled : ∀ (i : Nat) (π : Mask → Mask), sys.actions[i]? = some π →
      ∃ e : Equiv.Perm (Fin 7), anchor.map e.toEmbedding = anchor ∧
        ∀ m, (original (π m)).map e.toEmbedding = original m)
    (F : Finset (Finset V))
    (hne : ∃ A ∈ F, A.Nonempty)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hU : (F.biUnion id).card ≤ 7) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_cases h6 : (F.biUnion id).card ≤ 6
  · exact cardinalityWeighted_six F hne hu h6
  have h7 : (F.biUnion id).card = 7 := by omega
  by_cases h1 : ∃ x : V, ({x} : Finset V) ∈ F
  · obtain ⟨x,hx⟩ := h1
    apply cardinalityWeighted_toggle F {x} x hx (by simp) hu
    intro A hA
    simpa using (mem_filter.mp hA).2
  by_cases h2 : ∃ x y : V, x ≠ y ∧ ({x,y} : Finset V) ∈ F
  · obtain ⟨x,y,hxy,hp⟩ := h2
    exact cardinalityWeighted_of_pair F hxy hp hu
  have hshort (B : Finset V) (hB : B ∈ F) (hBne : B.Nonempty) : 3 ≤ B.card := by
    have hpos := card_pos.mpr hBne
    by_contra h
    rcases (show B.card = 1 ∨ B.card = 2 by omega) with hc | hc
    · obtain ⟨x,rfl⟩ := card_eq_one.mp hc
      exact h1 ⟨x,hB⟩
    · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
      exact h2 ⟨x,y,hxy,hB⟩
  have hm (S : Finset (Finset V)) (hSF : S ⊆ F) (hS : S.Nonempty) : S.biUnion id ∈ F := by
    induction S using Finset.induction_on with
    | empty => simp at hS
    | insert A S _ ih =>
      rw [biUnion_insert]
      by_cases hh : S.Nonempty
      · exact hu A (hSF (mem_insert_self A S)) _ (ih (subset_insert _ _ |>.trans hSF) hh)
      · have eq : S = ∅ := not_nonempty_iff_eq_empty.mp hh
        simpa [eq] using hSF (mem_insert_self A S)
  obtain ⟨A,hA,_⟩ := hne
  have htop := hm F Subset.rfl ⟨A,hA⟩
  have hsub (A : Finset V) (hA : A ∈ F) : A ⊆ F.biUnion id := subset_biUnion_of_mem id hA
  by_cases h3 : ∃ T ∈ F, (T : Finset V).card = 3
  · obtain ⟨T,hT,hTc⟩ := h3
    by_contra hn
    have neg (k : V) : score F k < 0 :=
      lt_of_not_ge (fun h => hn ⟨k,(score_nonneg_iff F k).1 h⟩)
    exact noModel (exists_model_of_bad relabeled (restrict_bad F T _ hT htop hTc h7 hsub hu hshort neg))
  · apply cardinalityWeighted_seven_no_triple F _ htop (card_pos.mp (by omega)) h7 hsub
    intro T hT hTne
    have hh := hshort T hT hTne
    by_contra q
    exact h3 ⟨T,hT,by omega⟩

#print axioms cardinalityWeighted_seven_of_no_model

end UnionClosedBoundary.Search.Seven
