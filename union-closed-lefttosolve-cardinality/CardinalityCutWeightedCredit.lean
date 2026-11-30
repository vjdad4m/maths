import CardinalityCutCoatomCredit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- At a point of the ambient set, at most one coatom makes a negative
contribution: the coatom obtained by deleting that point. -/
private theorem weighted_coatom_filter_miss_card_le_one
    (C : Finset (Finset V)) (U : Finset V) (y : V) (hy : y ∈ U)
    (hC : ∀ A ∈ C, A ⊆ U ∧ A.card + 1 = U.card) :
    (C.filter (fun A => y ∉ A)).card ≤ 1 := by
  have aux : ∀ A ∈ C.filter (fun A => y ∉ A), A = U.erase y := by
    intro A ha
    obtain ⟨ac,ny⟩ := mem_filter.mp ha
    obtain ⟨sub, size⟩ := hC A ac
    apply eq_of_subset_of_card_le
    · intro t ht
      exact mem_erase.mpr ⟨fun e => ny (e ▸ ht), sub ht⟩
    · rw [card_erase_of_mem hy]
      omega
  apply card_le_one.mpr
  exact fun A a B b => (aux A a).trans (aux B b).symm

/-- A top member cancels the only coatom that can miss a given point.
Every other coatom contributes its full size. Charge each smaller
member its exact worst-case deficit, its cardinality plus one. -/
theorem cutoff_slice_weighted_coatom_credit
    (H : Finset (Finset V)) (U : Finset V) (uH : U ∈ H)
    (hsub : ∀ A ∈ H, A ⊆ U)
    (budget :
      (∑ A ∈ (H.erase U).filter (fun A => A.card + 1 ≠ U.card), ((A.card : ℤ) + 1)) ≤
      ((((H.erase U).filter (fun A => A.card + 1 = U.card)).card : ℤ) - 1) *
        ((U.card : ℤ) - 1))
    {y : V} (hy : y ∈ U) : 0 ≤ score H y := by
  classical
  let C := (H.erase U).filter (fun A => A.card + 1 = U.card)
  let L := (H.erase U).filter (fun A => A.card + 1 ≠ U.card)
  let Cp := C.filter (fun A => y ∈ A)
  let Cm := C.filter (fun A => y ∉ A)
  let n : ℤ := U.card
  have npos : 1 ≤ n := by
    dsimp [n]
    exact_mod_cast card_pos.mpr ⟨y,hy⟩
  have hC (A : Finset V) (ha : A ∈ C) : A ⊆ U ∧ A.card + 1 = U.card := by
    obtain ⟨e, size⟩ := mem_filter.mp ha
    exact ⟨hsub A (mem_erase.mp e).2,size⟩
  have cm : Cm.card ≤ 1 := weighted_coatom_filter_miss_card_le_one C U y hy hC
  have cnt : Cp.card + Cm.card = C.card := card_filter_add_card_filter_not (fun A => y ∈ A)
  have cp : (C.card : ℤ) - 1 ≤ (Cp.card : ℤ) := by omega
  have posSum : (∑ A ∈ Cp, contribution y A) = (Cp.card : ℤ) * (n - 1) := by
    have he (A : Finset V) (a : A ∈ Cp) : contribution y A = n - 1 := by
      obtain ⟨aC,ya⟩ := mem_filter.mp a
      have eq := (hC A aC).2
      simp only [contribution,if_pos ya,n]
      omega
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
  have negSum : (∑ A ∈ Cm, contribution y A) = (Cm.card : ℤ) * (-n) := by
    have he (A : Finset V) (a : A ∈ Cm) : contribution y A = -n := by
      obtain ⟨aC,ya⟩ := mem_filter.mp a
      have eq := (hC A aC).2
      simp only [contribution,if_neg ya,n]
      omega
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
  have lowSum : -(∑ A ∈ L, ((A.card : ℤ)+1)) ≤ ∑ A ∈ L, contribution y A := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro A _
    by_cases f : y ∈ A <;> simp [contribution,f] <;> omega
  have splitC : (∑ A ∈ Cp, contribution y A) + (∑ A ∈ Cm, contribution y A) =
      ∑ A ∈ C, contribution y A :=
    sum_filter_add_sum_filter_not _ _ _
  have splitH : (∑ A ∈ C, contribution y A) + (∑ A ∈ L, contribution y A) =
      ∑ A ∈ H.erase U, contribution y A :=
    sum_filter_add_sum_filter_not _ _ _
  have top : contribution y U = n := by simp [contribution,hy,n]
  have cpos : (∑ A ∈ L, ((A.card : ℤ)+1)) ≤ (Cp.card : ℤ) * (n-1) :=
    budget.trans (Int.mul_le_mul_of_nonneg_right cp (by omega))
  have cneg : -n ≤ (Cm.card : ℤ) * (-n) := by
    rcases (show Cm.card = 0 ∨ Cm.card = 1 by omega) with e | e
    · simpa [e] using (show -n ≤ 0 by omega)
    · simp [e]
  unfold score
  rw [← sum_erase_add _ _ uH, ←splitH, ←splitC, posSum, negSum, top]
  omega

/-- A smaller-ground-set proof lifts when one point occurs in enough
coatoms to pay for all smaller members that also contain it. -/
theorem cardinalityWeighted_cut_weighted_coatom_credit
    (F : Finset (Finset V)) (U : Finset V) {x : V}
    (htop : U ∈ F) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hx : x ∈ U)
    (budget :
      (∑ A ∈ ((F.filter (fun A => x ∈ A)).erase U).filter
        (fun A => A.card + 1 ≠ U.card), ((A.card : ℤ)+1)) ≤
      (((((F.filter (fun A => x ∈ A)).erase U).filter
        (fun A => A.card + 1 = U.card)).card : ℤ) - 1) * ((U.card : ℤ)-1))
    (small : ∀ G : Finset (Finset V), (∃ A ∈ G, A.Nonempty) →
      (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) → (G.biUnion id).card ≤ (U.erase x).card →
      ∃ y : V, (∑ A ∈ G.filter (fun A => y ∉ A), (A.card + 1)) ≤
        ∑ A ∈ G.filter (fun A => y ∈ A), A.card) :
    ∃ y : V, (∑ A ∈ F.filter (fun A => y ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => y ∈ A), A.card := by
  classical
  have hit (A : Finset V) : ¬Disjoint ({x} : Finset V) A ↔ x ∈ A := by
    simp
  have scope : U \ ({x} : Finset V) = U.erase x := by
    ext y
    simp [and_comm]
  apply cardinalityWeighted_cut_lift F U {x} htop hsub hu (singleton_subset_iff.mpr hx)
    (singleton_nonempty _) (by simpa [scope] using small)
  · intro A _ hA
    exact singleton_subset_iff.mpr ((hit A).mp hA)
  · intro y hy
    have yU := (mem_sdiff.mp hy).1
    refine ⟨y,yU,fun _ _ e => e,?_⟩
    simp_rw [hit]
    exact cutoff_slice_weighted_coatom_credit (F.filter (fun A => x ∈ A)) U
      (mem_filter.mpr ⟨htop,hx⟩) (fun A hA => hsub A (mem_filter.mp hA).1) budget yU

#print axioms cutoff_slice_weighted_coatom_credit
#print axioms cardinalityWeighted_cut_weighted_coatom_credit
end UnionClosedBoundary
