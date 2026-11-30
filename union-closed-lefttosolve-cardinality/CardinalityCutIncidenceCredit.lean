import CardinalityCutCoatomCredit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem point_incidence_sum
    (J : Finset (Finset V)) (U : Finset V) (hJ : ∀ A ∈ J, A ⊆ U) :
    (∑ x ∈ U, (J.filter (fun A => x ∈ A)).card) = ∑ A ∈ J, A.card := by
  classical
  calc
    _ = ∑ x ∈ U, ∑ A ∈ J, if x ∈ A then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter]
      simp
    _ = ∑ A ∈ J, ∑ x ∈ U, if x ∈ A then (1 : ℕ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro A aJ
      rw [← sum_filter]
      have e : U.filter (fun y => y ∈ A) = A := by
        ext y
        exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hJ A aJ h,h⟩⟩
      simp [e]

/-- A global incidence budget finds a point where the coatom cut applies.
If every one-point deletion is settled, a counterexample must have at
least as many incidences in the smaller proper members as in its coatoms. -/
theorem cardinalityWeighted_cut_global_incidence
    (F : Finset (Finset V)) (U : Finset V) (htop : U ∈ F)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (budget :
      (∑ A ∈ (F.erase U).filter (fun A => A.card + 1 ≠ U.card), A.card) <
        (U.card - 1) * ((F.erase U).filter (fun A => A.card + 1 = U.card)).card)
    (small : ∀ G : Finset (Finset V), (∃ A ∈ G, A.Nonempty) →
      (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) → (G.biUnion id).card ≤ U.card - 1 →
      ∃ y : V, (∑ A ∈ G.filter (fun A => y ∉ A), (A.card + 1)) ≤
        ∑ A ∈ G.filter (fun A => y ∈ A), A.card) :
    ∃ y : V, (∑ A ∈ F.filter (fun A => y ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => y ∈ A), A.card := by
  classical
  let C := (F.erase U).filter (fun A => A.card + 1 = U.card)
  let L := (F.erase U).filter (fun A => A.card + 1 ≠ U.card)
  have csub (A : Finset V) (a : A ∈ C) : A ⊆ U :=
    hsub A (mem_erase.mp (mem_filter.mp a).1).2
  have lsub (A : Finset V) (a : A ∈ L) : A ⊆ U :=
    hsub A (mem_erase.mp (mem_filter.mp a).1).2
  have liftCoatoms (x : V) :
      ((F.filter (fun A => x ∈ A)).erase U).filter (fun A => A.card + 1 = U.card) =
        C.filter (fun A => x ∈ A) := by
    ext A
    simp only [mem_filter,mem_erase,C]
    tauto
  have liftLower (x : V) :
      ((F.filter (fun A => x ∈ A)).erase U).filter (fun A => A.card + 1 ≠ U.card) =
        L.filter (fun A => x ∈ A) := by
    ext A
    simp only [mem_filter,mem_erase,L]
    tauto
  have csum : (∑ A ∈ C, A.card) = (U.card-1)*C.card := by
    have same (A : Finset V) (a : A ∈ C) : A.card = U.card-1 := by
      have e := (mem_filter.mp a).2
      omega
    rw [sum_congr rfl same, sum_const, nsmul_eq_mul, mul_comm]
    norm_cast
  have witness : ∃ x ∈ U, (L.filter (fun A => x ∈ A)).card < (C.filter (fun A => x ∈ A)).card := by
    by_contra! h
    have e := sum_le_sum h
    rw [point_incidence_sum C U csub,point_incidence_sum L U lsub,csum] at e
    exact not_lt_of_ge e budget
  obtain ⟨x,hx,strict⟩ := witness
  apply cardinalityWeighted_cut_coatom_credit F U htop hsub hu hx
  · rw [liftLower,liftCoatoms]
    omega
  · intro G gn gu lim
    exact small G gn gu (by rwa [card_erase_of_mem hx] at lim)

/-- On eleven points with exactly five coatoms the preceding cut lifts
as soon as the smaller proper ranks have fewer than fifty incidences.
The smaller-dimension premise is the already proved ten-point theorem. -/
theorem cardinalityWeighted_eleven_five_coatoms_low_incidence
    (F : Finset (Finset V)) (U : Finset V) (htop : U ∈ F) (hU : U.card = 11)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (five : ((F.erase U).filter (fun A => A.card + 1 = U.card)).card = 5)
    (budget : (∑ A ∈ (F.erase U).filter (fun A => A.card + 1 ≠ U.card), A.card) < 50)
    (ten : ∀ G : Finset (Finset V), (∃ A ∈ G, A.Nonempty) →
      (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) → (G.biUnion id).card ≤ 10 →
      ∃ y : V, (∑ A ∈ G.filter (fun A => y ∉ A), (A.card + 1)) ≤
        ∑ A ∈ G.filter (fun A => y ∈ A), A.card) :
    ∃ y : V, (∑ A ∈ F.filter (fun A => y ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => y ∈ A), A.card := by
  apply cardinalityWeighted_cut_global_incidence F U htop hsub hu
  · rw [five]
    simpa [hU] using budget
  · simpa [hU] using ten

#print axioms cardinalityWeighted_cut_global_incidence
#print axioms cardinalityWeighted_eleven_five_coatoms_low_incidence
end UnionClosedBoundary
