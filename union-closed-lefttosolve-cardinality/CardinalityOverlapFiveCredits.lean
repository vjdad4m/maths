import CardinalitySmall

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

theorem inside_inter_card {A B C : Finset V} {z : V}
    (aB : A⊆B) (overlap : B∩C={z}) (e : Bool)
    (hz : (z∈A) ↔ e=true) : (A∩C).card=e.toNat := by
  have sub : A∩C⊆{z} := by
    rw [←overlap]
    intro x hx
    exact mem_inter.mpr ⟨aB (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
  cases e
  · have h : A∩C=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have eq := mem_singleton.mp (sub hx)
      subst x
      simpa using hz.mp (mem_inter.mp hx).1
    simp [h]
  · have both : z∈B∩C := by rw [overlap]; simp
    have h : A∩C={z} :=
      Subset.antisymm sub (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz.mpr rfl,(mem_inter.mp both).2⟩))
    simp [h]

private theorem recover_inside_erase {A B C : Finset V} {z : V}
    (sub : A⊆B) (ov : B∩C={z}) : ((A∪C)∩B).erase z=A.erase z := by
  ext x
  simp only [mem_erase,mem_inter,mem_union]
  constructor
  · rintro ⟨ne,h,xb⟩
    refine ⟨ne,h.resolve_right ?_⟩
    intro xc
    exact ne (mem_singleton.mp (ov ▸ mem_inter.mpr ⟨xb,xc⟩))
  · rintro ⟨ne,xa⟩
    exact ⟨ne,Or.inl xa,sub xa⟩

private theorem eq_of_erase_eq_of_root_iff {A D : Finset V} {z : V}
    (er : A.erase z=D.erase z) (eq : (z∈A)↔(z∈D)) : A=D := by
  ext x
  by_cases h : x=z
  · simpa [h] using eq
  · have w := congrArg (fun X : Finset V => x∈X) er
    simpa [mem_erase,h] using w

/-- For two quintics intersecting in one point, fix membership of the common
point. Adjoining the opposite quintic again gives an injective rank credit. -/
theorem overlap_five_inside_credit
    (F : Finset (Finset V)) (B C : Finset V) (z : V)
    (bF : B∈F) (cF : C∈F) (b5 : B.card=5) (c5 : C.card=5)
    (ov : B∩C={z}) (hu : ∀ A∈F, ∀ D∈F, A∪D∈F)
    (r : ℕ) (e : Bool) (small : r+5-e.toNat<9) :
    (F.filter (fun A => A.card=r ∧ (A⊆B ∨ A⊆C) ∧ ((z∈A)↔e=true))).card ≤
      (F.filter (fun A => A.card=r+5-e.toNat)).card := by
  classical
  let I := F.filter fun A => A.card=r ∧ (A⊆B ∨ A⊆C) ∧ ((z∈A)↔e=true)
  let g (A : Finset V) := A∪(if A⊆B then C else B)
  have ov' : C∩B={z} := (inter_comm C B).trans ov
  have bu : (B∪C).card=9 := by
    have c := card_union_add_card_inter B C
    rw [ov,card_singleton,b5,c5] at c
    omega
  have found (A : Finset V) (aI : A∈I) : g A ∈ F ∧ (g A).card=r+5-e.toNat := by
    obtain ⟨aF,ar,side,hz⟩ := mem_filter.mp aI
    by_cases aB : A⊆B
    · dsimp [g]
      rw [if_pos aB]
      refine ⟨hu _ aF _ cF,?_⟩
      have h := card_union_add_card_inter A C
      rw [inside_inter_card aB ov e hz,ar,c5] at h
      omega
    · have aC := side.resolve_left aB
      dsimp [g]
      rw [if_neg aB]
      refine ⟨hu _ aF _ bF,?_⟩
      have h := card_union_add_card_inter A B
      rw [inside_inter_card aC ov' e hz,ar,b5] at h
      omega
  have inj : Set.InjOn g (↑I : Set (Finset V)) := by
    intro A aI D dI eq
    have ac := (mem_filter.mp (show A∈I from aI)).2
    have dc := (mem_filter.mp (show D∈I from dI)).2
    have root : (z∈A)↔(z∈D) := ac.2.2.trans dc.2.2.symm
    by_cases aB : A⊆B <;> by_cases dB : D⊆B
    · have h : A∪C=D∪C := by simpa [g,aB,dB] using eq
      have t := congrArg (fun X : Finset V => (X∩B).erase z) h
      rw [recover_inside_erase aB ov,recover_inside_erase dB ov] at t
      exact eq_of_erase_eq_of_root_iff t root
    · have hD : B⊆g D := by simp [g,dB,subset_union_right]
      have hA : C⊆g A := by simp [g,aB,subset_union_right]
      have h := card_le_card (union_subset (eq.symm ▸ hD : B⊆g A) hA)
      rw [bu,(found _ aI).2] at h
      omega
    · have hA : B⊆g A := by simp [g,aB,subset_union_right]
      have hD : C⊆g D := by simp [g,dB,subset_union_right]
      have h := card_le_card (union_subset hA (eq.symm ▸ hD : C⊆g A))
      rw [bu,(found _ aI).2] at h
      omega
    · have aC := ac.2.1.resolve_left aB
      have dC := dc.2.1.resolve_left dB
      have h : A∪B=D∪B := by simpa [g,aB,dB] using eq
      have t := congrArg (fun X : Finset V => (X∩C).erase z) h
      rw [recover_inside_erase aC ov',recover_inside_erase dC ov'] at t
      exact eq_of_erase_eq_of_root_iff t root
  have inc : I.image g⊆F.filter (fun A => A.card=r+5-e.toNat) := by
    intro A h
    obtain ⟨X,xI,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr (found X xI)
  have u := card_le_card inc
  rwa [card_image_of_injOn inj] at u

#print axioms overlap_five_inside_credit
end UnionClosedBoundary
