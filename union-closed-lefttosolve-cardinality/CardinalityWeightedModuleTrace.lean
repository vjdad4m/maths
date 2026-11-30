import CardinalityStableMaskLift
import CardinalityPointTraceDecomposition
import CardinalityLocalModuleRelabel

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

theorem stable_trace_generated
    {W : Type*} [DecidableEq W] (J M : Finset (Finset W))
    (one : ∀ A∈J,∀ B∈M,A∪B∈J) :
    ∀ A∈J,∀ B∈generatedFamily M,A∪B∈J := by
  classical
  intro A a B b
  obtain ⟨S,sm,rfl⟩ := mem_generatedFamily.mp b
  suffices h : ∀ Q : Finset (Finset W),Q⊆M → ∀ X∈J,X∪Q.biUnion id∈J from h S sm A a
  intro Q
  induction Q using Finset.induction_on with
  | empty => intro _ X x; simpa using x
  | insert B Q bn ih =>
    intro s X x
    have bm : B∈M := s (mem_insert_self _ _)
    have qs : Q⊆M := fun A a => s (mem_insert_of_mem a)
    rw [biUnion_insert]
    change X∪(B∪Q.biUnion id)∈J
    rw [←union_assoc]
    exact ih qs (X∪B) (one X x B bm)

private theorem score_family_map
    {n : ℕ} (e : Fin n ↪ V) (J : Finset (Finset (Fin n))) (i : Fin n) :
    score (familyMap e J) (e i)=score J i := by
  classical
  unfold score familyMap
  rw [sum_map]
  apply sum_congr rfl
  intro A _
  change contribution (e i) (A.map e)=contribution i A
  simp [contribution]

private theorem ordinary_family_map
    {n : ℕ} (e : Fin n ↪ V) (J : Finset (Finset (Fin n))) (i : Fin n) :
    ordinaryBalance (familyMap e J) (e i)=ordinaryBalance J i := by
  classical
  unfold ordinaryBalance familyMap
  rw [sum_map]
  apply sum_congr rfl
  intro A _
  change (if e i∈A.map e then (1:ℤ) else -1)=(if i∈A then 1 else -1)
  simp

/-- A finite collection of forced members can give a weighted
witness across all exterior fibers. Different fibers need not
contain the forced members themselves; they are stable under
adding them. -/
theorem weighted_witness_from_forced_local_sets
    {n : ℕ} (F : Finset (Finset V)) (e : Fin n ↪ V)
    (M : Finset (Finset (Fin n))) (u : Fin n→ℕ) (i₀ : Fin n) (pos : 0<u i₀)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (forced : ∀ A∈M,A.map e∈F)
    (localLaw : ∀ J : Finset (Finset (Fin n)),
      (∀ A∈J,∀ B∈J,A∪B∈J) →
      (∀ A∈J,∀ B∈M,A∪B∈J) →
      (0≤∑ A∈J,maskWeightedIntrinsic u A) ∧
      (0≤∑ A∈J,maskWeightedOrdinary u A)) :
    ∃ z∈((univ:Finset (Fin n)).map e),0≤score F z := by
  classical
  let T : Finset V := (univ:Finset (Fin n)).map e
  have eT (i : Fin n) : e i∈T := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have fiber (R : Finset V) :
      0≤∑ i : Fin n,(u i:ℤ)*(score (pointTraceFamily F T R) (e i)+
        (R.card:ℤ)*ordinaryBalance (pointTraceFamily F T R) (e i)) := by
    let H := pointTraceFamily F T R
    let J := (univ:Finset (Fin n)).powerset.filter (fun P => P.map e∈H)
    have eq : familyMap e J=H := by
      ext A
      constructor
      · intro a
        obtain ⟨P,p,rfl⟩ := mem_familyMap.mp a
        exact (mem_filter.mp p).2
      · intro a
        have st : A⊆T := by
          obtain ⟨R,_,rfl⟩ := mem_image.mp a
          exact inter_subset_right
        obtain ⟨P,pg,pe⟩ := preimage_subset_of_map e univ A st
        exact mem_familyMap.mpr ⟨P,mem_filter.mpr ⟨mem_powerset.mpr pg,pe.symm ▸ a⟩,pe⟩
    have jCl : ∀ A∈J,∀ B∈J,A∪B∈J := by
      intro A a B b
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
      rw [map_union]
      exact pointTraceFamily_closed F T R cl _ (mem_filter.mp a).2 _ (mem_filter.mp b).2
    have jStable : ∀ A∈J,∀ B∈M,A∪B∈J := by
      intro A a B b
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
      rw [map_union]
      exact trace_add_internal_member F T R (A.map e) (B.map e) (mem_filter.mp a).2
        (forced B b) (map_subset_map.mpr (subset_univ _)) cl
    obtain ⟨w,o⟩ := localLaw J jCl jStable
    have refW :
        (∑ A∈J,maskWeightedIntrinsic u A)=∑ i : Fin n,(u i:ℤ)*score J i := by
      unfold maskWeightedIntrinsic score
      simp only [mul_sum]
      exact sum_comm
    have refO :
        (∑ A∈J,maskWeightedOrdinary u A)=∑ i : Fin n,(u i:ℤ)*ordinaryBalance J i := by
      unfold maskWeightedOrdinary ordinaryBalance
      simp only [mul_sum]
      exact sum_comm
    change 0≤∑ i : Fin n,(u i:ℤ)*(score H (e i)+(R.card:ℤ)*ordinaryBalance H (e i))
    rw [←eq]
    simp only [score_family_map,ordinary_family_map,mul_add,sum_add_distrib]
    have assoc :
        (∑ i : Fin n,(u i:ℤ)*((R.card:ℤ)*ordinaryBalance J i))=
          (R.card:ℤ)*(∑ i : Fin n,(u i:ℤ)*ordinaryBalance J i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [assoc]
    rw [refW] at w
    rw [refO] at o
    exact add_nonneg w (Int.mul_nonneg (Int.natCast_nonneg _) o)
  have total : 0≤∑ i : Fin n,(u i:ℤ)*score F (e i) := by
    have sc (i : Fin n) (_ : i∈(univ:Finset (Fin n))) := score_eq_trace_fiber_sum F T (e i) (eT i)
    have re :
        (∑ i : Fin n,(u i:ℤ)*score F (e i)) =
          ∑ R∈F.image (fun A => A\T),
            ∑ i : Fin n,(u i:ℤ)*(score (pointTraceFamily F T R) (e i)+
              (R.card:ℤ)*ordinaryBalance (pointTraceFamily F T R) (e i)) := by
      rw [sum_congr rfl (fun i m => congrArg (fun x : ℤ => (u i:ℤ)*x) (sc i m))]
      simp only [mul_sum]
      exact sum_comm
    rw [re]
    exact sum_nonneg fun R _ => fiber R
  by_contra! none
  have bad := mask_positive_presence u i₀ pos (fun i => score F (e i)) (fun i => none _ (eT i))
  exact (not_lt_of_ge total) bad

#print axioms weighted_witness_from_forced_local_sets
end UnionClosedBoundary
