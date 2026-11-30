import CardinalityElevenOverlapAnchor

namespace UnionClosedBoundary.FiniteMask
open Finset

private abbrev Family := Finset (Finset (Fin 11))

private def imageFamily (e : Equiv.Perm (Fin 11)) (F : Family) : Family :=
  F.map (mapEmbedding e.toEmbedding).toEmbedding

private theorem mem_imageFamily (e : Equiv.Perm (Fin 11)) (F : Family) (B : Finset (Fin 11)) :
    B∈imageFamily e.symm F ↔ B.map e.toEmbedding∈F := by
  constructor
  · intro h
    obtain ⟨C,cF,eq⟩ := mem_map.mp h
    have eq' : C.map e.symm.toEmbedding=B := eq
    rw [←eq',map_map]
    simpa using cF
  · intro h
    refine mem_map.mpr ⟨B.map e.toEmbedding,h,?_⟩
    change (B.map e.toEmbedding).map e.symm.toEmbedding=B
    rw [map_map]
    simp

private theorem imageFamily_score (e : Equiv.Perm (Fin 11)) (F : Family) (i : Fin 11) :
    score (imageFamily e.symm F) i=score F (e i) := by
  unfold score imageFamily
  rw [sum_map]
  apply sum_congr rfl
  intro B _
  change contribution i (B.map e.symm.toEmbedding)=contribution (e i) B
  simp [contribution]

private theorem exists_small_score (F : Family)
    (closed : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (small : ∃ A∈F, A.Nonempty ∧ A.card≤2) : ∃ x : Fin 11, 0≤score F x := by
  obtain ⟨A,aF,aN,a2⟩ := small
  have pos := card_pos.mpr aN
  rcases (show A.card=1 ∨ A.card=2 by omega) with one|two
  · obtain ⟨a,rfl⟩ := card_eq_one.mp one
    have disj : ∀ B∈F.filter (fun B => a∉B), Disjoint B {a} := by
      intro B hB
      simpa using (mem_filter.mp hB).2
    obtain ⟨x,hx⟩ := cardinalityWeighted_toggle F {a} a aF (by simp) closed disj
    exact ⟨x,(score_nonneg_iff F x).2 hx⟩
  · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp two
    obtain ⟨x,hx⟩ := cardinalityWeighted_of_pair F ab aF closed
    exact ⟨x,(score_nonneg_iff F x).2 hx⟩

/-- Normalize any member triple to mask 7 when no other triple meets it in
one point. The canonical proof may assume there are no short members. -/
theorem cardinalityWeighted_eleven_no_single_overlap_of_canonical
    (canonical : ∀ G : Family, (univ : Finset (Fin 11))∈G →
      (∀ A : Finset (Fin 11), A.card=10 → A∈G) →
      (∀ A∈G, ∀ B∈G, A∪B∈G) →
      (∀ A∈G, A.Nonempty → 3≤A.card) →
      decode 11 7∈G →
      (∀ B∈G, B.card=3 → (B∩decode 11 7).card≠1) →
      ∃ x : Fin 11, 0≤score G x)
    (F : Family) (top : (univ : Finset (Fin 11))∈F)
    (co : ∀ A : Finset (Fin 11), A.card=10 → A∈F)
    (closed : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (T : Finset (Fin 11)) (tF : T∈F) (t3 : T.card=3)
    (sep : ∀ B∈F, B.card=3 → (B∩T).card≠1) :
    ∃ x : Fin 11, 0≤score F x := by
  classical
  by_cases small : ∃ A∈F, A.Nonempty ∧ A.card≤2
  · exact exists_small_score F closed small
  have hmin (A : Finset (Fin 11)) (h : A∈F) (n : A.Nonempty) : 3≤A.card := by
    by_contra! bad
    exact small ⟨A,h,n,by omega⟩
  have tCard : (decode 11 7).card=T.card := by rw [t3]; decide +kernel
  obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq (decode 11 7) T tCard
  let G := imageFamily e.symm F
  have memG (B : Finset (Fin 11)) : B∈G ↔ B.map e.toEmbedding ∈ F :=
    mem_imageFamily e F B
  have topG : univ∈G := (memG _).2 (by simpa using top)
  have coG (B : Finset (Fin 11)) (b : B.card=10) : B∈G :=
    (memG _).2 (co _ (by simpa using b))
  have clG (B : Finset (Fin 11)) (b : B∈G) (C : Finset (Fin 11)) (c : C∈G) :
      B∪C∈G := (memG _).2 (by rw [map_union]; exact closed _ ((memG _).1 b) _ ((memG _).1 c))
  have minG (B : Finset (Fin 11)) (b : B∈G) (n : B.Nonempty) : 3≤B.card := by
    simpa using hmin _ ((memG _).1 b) (show (B.map e.toEmbedding).Nonempty from n.map)
  have seven : decode 11 7∈G := (memG _).2 (he.symm ▸ tF)
  have sepG (B : Finset (Fin 11)) (bG : B∈G) (b3 : B.card=3) : (B∩decode 11 7).card≠1 := by
    have s := sep _ ((memG _).1 bG) (by simpa using b3)
    rw [←he,←map_inter,card_map] at s
    exact s
  obtain ⟨i,hi⟩ := canonical G topG coG clG minG seven sepG
  exact ⟨e i,(imageFamily_score e F i) ▸ hi⟩

#print axioms cardinalityWeighted_eleven_no_single_overlap_of_canonical

/-- Dispatch the full-coatom problem on eleven points to the no-triple
case and two explicitly normalized triple cases. -/
theorem cardinalityWeighted_eleven_all_coatoms_of_canonical
    (noTriples : ∀ F : Family, (univ : Finset (Fin 11))∈F →
      (∀ A : Finset (Fin 11), A.card=10 → A∈F) →
      (∀ A∈F, ∀ B∈F, A∪B∈F) →
      (∀ A∈F, A.card≠3) → ∃ x : Fin 11, 0≤score F x)
    (noSingleCanonical : ∀ G : Family, (univ : Finset (Fin 11))∈G →
      (∀ A : Finset (Fin 11), A.card=10 → A∈G) →
      (∀ A∈G, ∀ B∈G, A∪B∈G) →
      (∀ A∈G, A.Nonempty → 3≤A.card) →
      decode 11 7∈G →
      (∀ B∈G, B.card=3 → (B∩decode 11 7).card≠1) →
      ∃ x : Fin 11, 0≤score G x)
    (overlapCanonical : ∀ G : Family, (univ : Finset (Fin 11))∈G →
      (∀ A : Finset (Fin 11), A.card=10 → A∈G) →
      (∀ A∈G, ∀ B∈G, A∪B∈G) →
      (∀ A∈G, A.Nonempty → 3≤A.card) →
      decode 11 7∈G → decode 11 25∈G → decode 11 992∈G →
      ∃ x : Fin 11, 0≤score G x)
    (F : Family) (top : (univ : Finset (Fin 11))∈F)
    (co : ∀ A : Finset (Fin 11), A.card=10 → A∈F)
    (closed : ∀ A∈F, ∀ B∈F, A∪B∈F) :
    ∃ x : Fin 11, 0≤score F x := by
  classical
  by_cases fam : ∀ A∈F,A.card≠3
  · exact noTriples F top co closed fam
  push Not at fam
  obtain ⟨T,tF,t3⟩ := fam
  by_cases sep : ∀ B∈F,B.card=3 → (B∩T).card≠1
  · exact cardinalityWeighted_eleven_no_single_overlap_of_canonical
      noSingleCanonical F top co closed T tF t3 sep
  push Not at sep
  obtain ⟨B,bF,b3,i1⟩ := sep
  obtain ⟨p,lp,rp⟩ := exists_overlap_anchor B T b3 t3 i1
  exact cardinalityWeighted_eleven_overlap_of_canonical overlapCanonical F top co closed p
    (lp.symm ▸ bF) (rp.symm ▸ tF)

#print axioms cardinalityWeighted_eleven_all_coatoms_of_canonical
end UnionClosedBoundary.FiniteMask
