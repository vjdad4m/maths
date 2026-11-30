import CardinalityGeneratedFamilies
import CardinalitySharedPointProductWitness

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

theorem generatedFamily_mono {H J : Finset (Finset V)} (sub : H⊆J) :
    generatedFamily H⊆generatedFamily J := by
  intro A a
  obtain ⟨S,sH,e⟩ := mem_generatedFamily.mp a
  exact mem_generatedFamily.mpr ⟨S,sH.trans sub,e⟩

/-- Generating with a union of two generator lists is an OR-product
of the two generated families, even when the supports overlap. -/
theorem generatedFamily_union_of_generators (L R : Finset (Finset V)) :
    generatedFamily (L∪R)=disjointFamilyProduct (generatedFamily L) (generatedFamily R) := by
  classical
  ext A
  constructor
  · intro a
    obtain ⟨S,s,rfl⟩ := mem_generatedFamily.mp a
    let P := S.filter (fun B => B∈L)
    let Q := S.filter (fun B => B∉L)
    have pl : P⊆L := fun B b => (mem_filter.mp b).2
    have qr : Q⊆R := fun B b => (mem_union.mp (s (mem_filter.mp b).1)).resolve_left (mem_filter.mp b).2
    have eq : P.biUnion id∪Q.biUnion id=S.biUnion id := by
      ext x
      constructor
      · intro m
        rcases mem_union.mp m with p|q
        · obtain ⟨D,d,h⟩ := mem_biUnion.mp p
          exact mem_biUnion.mpr ⟨D,(mem_filter.mp d).1,h⟩
        · obtain ⟨D,d,h⟩ := mem_biUnion.mp q
          exact mem_biUnion.mpr ⟨D,(mem_filter.mp d).1,h⟩
      · intro m
        obtain ⟨D,d,h⟩ := mem_biUnion.mp m
        by_cases ld : D∈L
        · exact mem_union_left _ (mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨d,ld⟩,h⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨d,ld⟩,h⟩)
    exact mem_familyUnionProduct.mpr ⟨P.biUnion id,mem_generatedFamily.mpr ⟨P,pl,rfl⟩,
      Q.biUnion id,mem_generatedFamily.mpr ⟨Q,qr,rfl⟩,eq⟩
  · intro h
    obtain ⟨B,b,C,c,rfl⟩ := mem_familyUnionProduct.mp h
    exact generatedFamily_closed _ B (generatedFamily_mono subset_union_left b)
      C (generatedFamily_mono subset_union_right c)

theorem generatedFamily_singleton (T : Finset V) :
    generatedFamily ({T}:Finset (Finset V))=({∅,T}:Finset (Finset V)) := by
  classical
  ext A
  constructor
  · intro a
    obtain ⟨S,s,rfl⟩ := mem_generatedFamily.mp a
    by_cases t : T∈S
    · have e : S={T} := s.antisymm (singleton_subset_iff.mpr t)
      simp [e]
    have empty : S=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B b
      have same : B=T := mem_singleton.mp (s b)
      exact t (same ▸ b)
    simp [empty]
  · simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact empty_mem_generatedFamily _
    · exact generatedFamily_contains (mem_singleton_self _)

/-- Double balance at a gluing point in either generator factor
survives joining the two factors along that single point. -/
theorem generated_union_shared_point_double_witness
    (L R : Finset (Finset V)) (s : V) (U W : Finset V)
    (sep : Disjoint (U.erase s) (W.erase s))
    (lU : ∀ A∈L,A⊆U) (rW : ∀ B∈R,B⊆W)
    (weighted : 0≤score (generatedFamily L) s)
    (ordinary : 0≤∑ A∈generatedFamily L,if s∈A then (1:ℤ) else -1) :
    0≤score (generatedFamily (L∪R)) s ∧
      0≤∑ A∈generatedFamily (L∪R),if s∈A then (1:ℤ) else -1 := by
  rw [generatedFamily_union_of_generators]
  apply shared_point_double_witness_union_product _ _ s U W sep _ _ weighted ordinary
  · intro A a x xx
    obtain ⟨B,b,xB⟩ := mem_biUnion.mp (generatedFamily_support a xx)
    exact lU B b xB
  · intro A a x xx
    obtain ⟨B,b,xB⟩ := mem_biUnion.mp (generatedFamily_support a xx)
    exact rW B b xB

/-- If a generator has at most one point in common with the rest of
the generator system, that point is a simultaneous ordinary and
cardinality-weighted witness, at arbitrary ambient order and with no
restrictions on the other generators. -/
theorem generated_leaf_generator_shared_witness
    (H : Finset (Finset V)) (T : Finset V) (tH : T∈H) (s : V) (sT : s∈T)
    (cut : Disjoint (T.erase s) (((H.erase T).biUnion id).erase s)) :
    0≤score (generatedFamily H) s ∧
      0≤∑ A∈generatedFamily H,if s∈A then (1:ℤ) else -1 := by
  classical
  have e : ({T}:Finset (Finset V))∪(H.erase T)=H := by
    ext A
    simp only [mem_union,mem_singleton,mem_erase]
    constructor
    · rintro (rfl|⟨_,h⟩)
      · exact tH
      · exact h
    · intro h
      by_cases e : A=T
      · exact Or.inl e
      · exact Or.inr ⟨e,h⟩
  have notEmpty : (∅:Finset V)∉({T}:Finset (Finset V)) := by
    intro h
    have q := mem_singleton.mp h
    exact notMem_empty _ (q.symm ▸ sT)
  have weighted : 0≤score (generatedFamily ({T}:Finset (Finset V))) s := by
    rw [generatedFamily_singleton,score,sum_insert notEmpty,sum_singleton]
    have a : contribution s (∅ : Finset V)=-1 := by simp [contribution]
    have b : contribution s T=(T.card:ℤ) := by simp [contribution,sT]
    have pos := card_pos.mpr (show T.Nonempty from ⟨s,sT⟩)
    rw [a,b]
    omega
  have ordinary : 0≤∑ A∈generatedFamily ({T}:Finset (Finset V)),if s∈A then (1:ℤ) else -1 := by
    rw [generatedFamily_singleton,sum_insert notEmpty,sum_singleton]
    simp [sT]
  have left (A : Finset V) (h : A∈({T}:Finset (Finset V))) : A⊆T :=
    (mem_singleton.mp h).symm ▸ subset_refl _
  have right (A : Finset V) (h : A∈H.erase T) : A⊆(H.erase T).biUnion id :=
    fun x p => mem_biUnion.mpr ⟨A,h,p⟩
  rw [←e]
  exact generated_union_shared_point_double_witness _ _ s _ _ cut left right weighted ordinary

#print axioms generatedFamily_union_of_generators
#print axioms generated_union_shared_point_double_witness
#print axioms generated_leaf_generator_shared_witness
/-- A nonempty generator whose intersection with all other
generators' support has size at most one forces a weighted witness.
This includes the leaf of a linear intersection forest. -/
theorem generated_has_witness_of_at_most_one_contact
    (H : Finset (Finset V)) (T : Finset V) (tH : T∈H) (tn : T.Nonempty)
    (small : (T∩(H.erase T).biUnion id).card≤1) :
    ∃ s∈T, 0≤score (generatedFamily H) s ∧
      0≤∑ A∈generatedFamily H,if s∈A then (1:ℤ) else -1 := by
  classical
  let W := (H.erase T).biUnion id
  have point : ∃ s∈T,T∩W⊆{s} := by
    by_cases empty : T∩W=∅
    · obtain ⟨s,st⟩ := tn
      exact ⟨s,st,empty.symm ▸ empty_subset _⟩
    have atLeast := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    change (T∩W).card≤1 at small
    obtain ⟨s,e⟩ := card_eq_one.mp (show (T∩W).card=1 by omega)
    have st : s∈T∩W := e.symm ▸ mem_singleton_self s
    exact ⟨s,(mem_inter.mp st).1,e.symm ▸ subset_refl _⟩
  obtain ⟨s,st,only⟩ := point
  have dis : Disjoint (T.erase s) (W.erase s) := by
    apply Finset.disjoint_left.mpr
    intro w hh hw
    obtain ⟨ne,wt⟩ := mem_erase.mp hh
    exact ne (mem_singleton.mp (only (mem_inter.mpr ⟨wt,(mem_erase.mp hw).2⟩)))
  exact ⟨s,st,generated_leaf_generator_shared_witness H T tH s st dis⟩

#print axioms generated_has_witness_of_at_most_one_contact
end UnionClosedBoundary
