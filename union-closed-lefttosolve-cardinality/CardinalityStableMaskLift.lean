import CardinalityLinearMaskCertificate

namespace UnionClosedBoundary
open Finset

theorem decodeSubset_covers (n : ℕ) :
    (range (2^n)).image (decodeSubset n)=(univ:Finset (Fin n)).powerset := by
  classical
  have sub : (range (2^n)).image (decodeSubset n)⊆(univ:Finset (Fin n)).powerset :=
    fun A _ => mem_powerset.mpr (subset_univ A)
  apply eq_of_subset_of_card_le sub
  rw [card_powerset,card_univ,Fintype.card_fin,card_image_of_injOn]
  · rw [card_range]
  · exact (decodeSubset_inj_below n).mono (fun _ h => mem_range.mp h)

def maskWeightedOrdinary {n : ℕ} (u : Fin n→ℕ) (A : Finset (Fin n)) : ℤ :=
  ∑ i : Fin n, (u i:ℤ)*(if i∈A then 1 else -1)

def maskWeightedIntrinsic {n : ℕ} (u : Fin n→ℕ) (A : Finset (Fin n)) : ℤ :=
  ∑ i : Fin n, (u i:ℤ)*contribution i A

/-- A checked local law on all closed, stable bit families transfers
to actual finite subsets. Nothing is assumed about the ambient order. -/
theorem stable_local_mask_lift
    (n : ℕ) (M : Finset ℕ) (w : Finset (Fin n)→ℤ)
    (mBound : ∀ a∈M,a<2^n)
    (law : ∀ S : Finset ℕ,S⊆range (2^n) → S.Nonempty →
      (∀ a∈S,∀ b∈S,a|||b∈S) →
      (∀ a∈S,∀ b∈M,a|||b∈S) →
      0≤∑ a∈S,w (decodeSubset n a))
    (J : Finset (Finset (Fin n))) (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (stable : ∀ A∈J,∀ b∈M,A∪decodeSubset n b∈J) :
    0≤∑ A∈J,w A := by
  classical
  by_cases jn : J.Nonempty
  · let S := (range (2^n)).filter (fun a => decodeSubset n a∈J)
    have image : S.image (decodeSubset n)=J := by
      ext A
      constructor
      · intro h
        obtain ⟨u,ua,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp ua).2
      · intro h
        have ac : A∈(range (2^n)).image (decodeSubset n) := by
          rw [decodeSubset_covers]
          exact mem_powerset.mpr (subset_univ _)
        obtain ⟨a,ar,ae⟩ := mem_image.mp ac
        exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ar,ae.symm ▸ h⟩,ae⟩
    have sn : S.Nonempty := by
      obtain ⟨A,aj⟩ := jn
      rw [←image] at aj
      obtain ⟨a,mem,_⟩ := mem_image.mp aj
      exact ⟨a,mem⟩
    have sub : S⊆range (2^n) := filter_subset _ _
    have jc : ∀ a∈S,∀ b∈S,a|||b∈S := by
      intro a ha b hb
      obtain ⟨ar,aj⟩ := mem_filter.mp ha
      obtain ⟨br,bj⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.or_lt_two_pow (mem_range.mp ar) (mem_range.mp br)),?_⟩
      rw [decodeSubset_or]
      exact cl _ aj _ bj
    have st : ∀ a∈S,∀ b∈M,a|||b∈S := by
      intro a ha b hb
      obtain ⟨ar,aj⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.or_lt_two_pow (mem_range.mp ar) (mBound b hb)),?_⟩
      rw [decodeSubset_or]
      exact stable _ aj _ hb
    have one : Set.InjOn (decodeSubset n) (↑S : Set ℕ) :=
      (decodeSubset_inj_below n).mono (fun _ h => mem_range.mp (sub h))
    rw [←image,sum_image one]
    exact law S sub sn jc st
  · have h : J=∅ := by simpa [nonempty_iff_ne_empty] using jn
    simp [h]

theorem mask_positive_presence
    {n : ℕ} (u : Fin n→ℕ) (w : Fin n) (pos : 0<u w)
    (f : Fin n→ℤ) (neg : ∀ i,f i<0) :
    (∑ i : Fin n,(u i:ℤ)*f i)<0 := by
  have prime := Int.mul_neg_of_pos_of_neg (show 0<(u w:ℤ) by exact_mod_cast pos) (neg w)
  have rest : (∑ i∈(univ:Finset (Fin n)).erase w,(u i:ℤ)*f i)≤0 :=
    sum_nonpos (fun i _ => Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (neg i).le)
  rw [←sum_erase_add _ _ (mem_univ w)]
  omega

#print axioms stable_local_mask_lift
end UnionClosedBoundary
