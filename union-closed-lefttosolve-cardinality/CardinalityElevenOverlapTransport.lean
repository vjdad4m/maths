import CardinalityElevenOverlapForcesFive
import Mathlib.Logic.Equiv.Fintype

namespace UnionClosedBoundary.FiniteMask
open Finset

private def standardFiveEmbed : Fin 5 ↪ Fin 11 where
  toFun i := ⟨i.val, by omega⟩
  inj' := by intro i j h; exact Fin.ext (congrArg (fun t : Fin 11 => t.val) h)

private def outsideFiveEmbed : Fin 5 ↪ Fin 11 where
  toFun i := ⟨i.val+5, by omega⟩
  inj' := by intro i j h; apply Fin.ext; have h' := congrArg (fun t : Fin 11 => t.val) h; change i.val + 5 = j.val + 5 at h'; omega

private theorem normalizeAnchors (p : Fin 5 ↪ Fin 11) (A : Finset (Fin 11))
    (a5 : A.card=5) (dis : Disjoint A ((univ:Finset (Fin 5)).map p)) :
    ∃ e : Equiv.Perm (Fin 11), (∀ i, e (standardFiveEmbed i)=p i) ∧
      (decode 11 992).map e.toEmbedding=A := by
  classical
  let q : Fin 5 ≃ A := (A.equivFinOfCardEq a5).symm
  let f : Fin 5 ⊕ Fin 5 → Fin 11 := Sum.elim standardFiveEmbed outsideFiveEmbed
  let g : Fin 5 ⊕ Fin 5 → Fin 11 := Sum.elim p (fun j => (q j).val)
  have fInjective : Function.Injective f := by
    change Function.Injective (Sum.elim standardFiveEmbed outsideFiveEmbed)
    decide +kernel
  have gInjective : Function.Injective g := by
    intro a b eq
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (p.injective eq)
      | inr j =>
        have mi : p i∈((univ:Finset (Fin 5)).map p) := mem_map.mpr ⟨i,mem_univ _,rfl⟩
        change p i=(q j).val at eq
        exact False.elim (Finset.disjoint_left.mp dis (q j).property (eq ▸ mi))
    | inr i =>
      cases b with
      | inl j =>
        have mj : p j∈((univ:Finset (Fin 5)).map p) := mem_map.mpr ⟨j,mem_univ _,rfl⟩
        change (q i).val=p j at eq
        exact False.elim (Finset.disjoint_left.mp dis (q i).property (eq.symm ▸ mj))
      | inr j => exact congrArg Sum.inr (q.injective (Subtype.ext eq))
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair f g fInjective gInjective
  refine ⟨e,fun i => he (Sum.inl i),?_⟩
  rw [show decode 11 992=(univ:Finset (Fin 5)).map outsideFiveEmbed by decide +kernel]
  apply eq_of_subset_of_card_le
  · intro x h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    change e (outsideFiveEmbed i)∈A
    rw [show e (outsideFiveEmbed i)=(q i).val from he (Sum.inr i)]
    exact (q i).property
  · simp [a5]

/-- Once the canonical masks 7, 25 and 992 are closed, so is the case
with any two triples sharing one point. This formulation takes the
embedding of the five anchor points as part of the hypothesis. -/
theorem cardinalityWeighted_eleven_overlap_of_canonical
    (canonical : ∀ G : Finset (Finset (Fin 11)), (univ : Finset (Fin 11))∈G →
      (∀ A : Finset (Fin 11), A.card=10 → A∈G) →
      (∀ A∈G, ∀ B∈G, A∪B∈G) →
      (∀ A∈G, A.Nonempty → 3≤A.card) →
      decode 11 7∈G → decode 11 25∈G → decode 11 992∈G →
      ∃ x : Fin 11, 0≤score G x)
    (F : Finset (Finset (Fin 11))) (top : (univ : Finset (Fin 11))∈F)
    (co : ∀ A : Finset (Fin 11), A.card=10 → A∈F)
    (closed : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (p : Fin 5 ↪ Fin 11)
    (left : overlapLeft.map p∈F) (right : overlapRight.map p∈F) :
    ∃ x : Fin 11, 0≤score F x := by
  classical
  by_cases small : ∃ A∈F, A.Nonempty ∧ A.card≤2
  · obtain ⟨A,aF,aN,a2⟩ := small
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
  have hmin (A : Finset (Fin 11)) (h : A∈F) (n : A.Nonempty) : 3≤A.card := by
    by_contra! bad
    exact small ⟨A,h,n,by omega⟩
  by_contra! neg
  obtain ⟨A,aF,dis,a5⟩ := eleven_overlap_forces_disjoint_five F univ p (by simp)
    (subset_univ _) (fun _ _ => subset_univ _) left right closed
    (fun x hx => co _ (by simp [card_erase_of_mem hx])) hmin (fun i => neg (p i))
  obtain ⟨e,he,hA⟩ := normalizeAnchors p A a5 dis
  let R := (mapEmbedding e.symm.toEmbedding).toEmbedding
  let G := F.map R
  have memG (B : Finset (Fin 11)) : B∈G ↔ B.map e.toEmbedding ∈ F := by
    constructor
    · intro h
      obtain ⟨C,cF,eq⟩ := mem_map.mp h
      have eq' : C.map e.symm.toEmbedding=B := eq
      rw [←eq',map_map]
      simpa using cF
    · intro h
      apply mem_map.mpr
      refine ⟨B.map e.toEmbedding,h,?_⟩
      change (B.map e.toEmbedding).map e.symm.toEmbedding=B
      rw [map_map]
      simp
  have topG : univ∈G := (memG _).2 (by simpa using top)
  have coG (B : Finset (Fin 11)) (b : B.card=10) : B∈G :=
    (memG _).2 (co _ (by simpa using b))
  have clG (B : Finset (Fin 11)) (b : B∈G) (C : Finset (Fin 11)) (c : C∈G) :
      B∪C∈G := (memG _).2 (by rw [map_union]; exact closed _ ((memG _).1 b) _ ((memG _).1 c))
  have minG (B : Finset (Fin 11)) (b : B∈G) (n : B.Nonempty) : 3≤B.card := by
    simpa using hmin _ ((memG _).1 b) (show (B.map e.toEmbedding).Nonempty from n.map)
  have changeAnchor (B : Finset (Fin 5)) :
      (B.map standardFiveEmbed).map e.toEmbedding=B.map p := by
    rw [map_map]
    congr 1
    apply Function.Embedding.ext
    intro i
    exact he i
  have seven : decode 11 7∈G := (memG _).2 (by
    rw [show decode 11 7=overlapLeft.map standardFiveEmbed by decide +kernel,changeAnchor]
    exact left)
  have twentyfive : decode 11 25∈G := (memG _).2 (by
    rw [show decode 11 25=overlapRight.map standardFiveEmbed by decide +kernel,changeAnchor]
    exact right)
  have outside : decode 11 992∈G := (memG _).2 (hA.symm ▸ aF)
  obtain ⟨i,hi⟩ := canonical G topG coG clG minG seven twentyfive outside
  have eq : score G i=score F (e i) := by
    unfold score G
    rw [sum_map]
    apply sum_congr rfl
    intro B _
    change contribution i (B.map e.symm.toEmbedding)=contribution (e i) B
    simp [contribution]
  rw [eq] at hi
  exact (not_le_of_gt (neg (e i))) hi

#print axioms cardinalityWeighted_eleven_overlap_of_canonical
end UnionClosedBoundary.FiniteMask
