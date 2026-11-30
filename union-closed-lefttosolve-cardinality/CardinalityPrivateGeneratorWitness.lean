import CardinalityGeneratedFamilies

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A fixed point can be paired by adjoining one generator if every
generator avoiding that point has a private marker outside the
adjoined generator, relative only to the avoiding generators. -/
theorem cardinalityWeighted_generated_markers
    (H : Finset (Finset V)) (T : Finset V) (tH : T∈H) (x : V) (xT : x∈T)
    (markers : ∀ B∈H, x∉B → ∃ y∈B, y∉T ∧
      ∀ C∈H, x∉C → C≠B → y∉C) :
    0≤score (generatedFamily H) x := by
  classical
  let F := generatedFamily H
  let D := F.filter (fun A => x∉A)
  let E := F.filter (fun A => x∈A)
  let f := fun A : Finset V => A∪T
  have good (S : Finset (Finset V)) (sH : S⊆H) (none : x∉S.biUnion id)
      (B : Finset V) (bH : B∈H) (xB : x∉B) (y : V) (yB : y∈B) (yT : y∉T)
      (guard : ∀ C∈H, x∉C → C≠B → y∉C) :
      y∈S.biUnion id∪T ↔ B∈S := by
    constructor
    · intro yy
      have ys : y∈S.biUnion id := (mem_union.mp yy).resolve_right yT
      obtain ⟨C,cS,yC⟩ := mem_biUnion.mp ys
      have xC : x∉C := fun xx => none (mem_biUnion.mpr ⟨C,cS,xx⟩)
      by_cases eq : C=B
      · exact eq ▸ cS
      · exact False.elim (guard C (sH cS) xC eq yC)
    · intro b
      exact mem_union_left _ (mem_biUnion.mpr ⟨B,b,yB⟩)
  have inject : Set.InjOn f (↑D : Set (Finset V)) := by
    intro A a B b eq
    obtain ⟨aF,xa⟩ := mem_filter.mp a
    obtain ⟨bF,xb⟩ := mem_filter.mp b
    obtain ⟨S,sH,rfl⟩ := mem_generatedFamily.mp aF
    obtain ⟨R,rH,rfl⟩ := mem_generatedFamily.mp bF
    have copied : S=R := by
      ext C
      by_cases cH : C∈H
      · by_cases xC : x∈C
        · exact iff_of_false (fun c => xa (mem_biUnion.mpr ⟨C,c,xC⟩))
            (fun c => xb (mem_biUnion.mpr ⟨C,c,xC⟩))
        · obtain ⟨y,yC,yT,g⟩ := markers C cH xC
          calc
            C∈S ↔ y∈S.biUnion id∪T := (good S sH xa C cH xC y yC yT g).symm
            _ ↔ y∈R.biUnion id∪T := by
              change S.biUnion id∪T=R.biUnion id∪T at eq
              rw [eq]
            _ ↔ C∈R := good R rH xb C cH xC y yC yT g
      · exact iff_of_false (fun a => cH (sH a)) (fun b => cH (rH b))
    rw [copied]
  have incl : D.image f⊆E := by
    intro B b
    obtain ⟨A,aD,rfl⟩ := mem_image.mp b
    have aF := (mem_filter.mp aD).1
    exact mem_filter.mpr ⟨generatedFamily_closed H A aF T (generatedFamily_contains tH),
      mem_union_right _ xT⟩
  apply (score_nonneg_iff F x).mpr
  change (∑ A∈D,(A.card+1))≤∑ A∈E,A.card
  calc
    _ ≤ ∑ A∈D,(f A).card := by
      apply sum_le_sum
      intro A a
      have no := (mem_filter.mp a).2
      have strict : A⊂A∪T := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,?_⟩
        exact fun e => no (e.symm ▸ (mem_union_right A xT))
      exact card_lt_card strict
    _ = ∑ A∈D.image f,A.card := (sum_image inject).symm
    _ ≤ _ := sum_le_sum_of_subset incl

/-- When every generator has a private point, every point used by the
family is a weighted witness. Generators can intersect in any way. -/
theorem all_used_points_weighted_for_private_generators
    (H : Finset (Finset V))
    (privatePoint : ∀ B∈H, ∃ y∈B,∀ C∈H,C≠B → y∉C)
    (x : V) (xUsed : x∈H.biUnion id) : 0≤score (generatedFamily H) x := by
  obtain ⟨T,tH,xT⟩ := mem_biUnion.mp xUsed
  apply cardinalityWeighted_generated_markers H T tH x xT
  intro B b xB
  obtain ⟨y,yB,guard⟩ := privatePoint B b
  refine ⟨y,yB,guard T tH (fun e => xB (e ▸ xT)),?_⟩
  exact fun C c _ ne => guard C c ne

#print axioms cardinalityWeighted_generated_markers
#print axioms all_used_points_weighted_for_private_generators
end UnionClosedBoundary
