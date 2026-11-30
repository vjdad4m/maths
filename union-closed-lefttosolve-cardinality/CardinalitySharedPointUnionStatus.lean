import CardinalitySharedPointFootprints

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

theorem mem_familyUnionProduct {G J : Finset (Finset V)} {B : Finset V} :
    B∈disjointFamilyProduct G J ↔
      ∃ A∈G,∃ C∈J,A∪C=B := by
  constructor
  · intro h
    obtain ⟨⟨A,C⟩,mem,eq⟩ := mem_image.mp h
    obtain ⟨a,c⟩ := mem_product.mp mem
    exact ⟨A,a,C,c,eq⟩
  · rintro ⟨A,a,C,c,eq⟩
    exact mem_image.mpr ⟨(A,C),mem_product.mpr ⟨a,c⟩,eq⟩

theorem erase_subset_erase_support {B U : Finset V} {s : V} (b : B⊆U) :
    B.erase s⊆U.erase s := by
  intro x h
  obtain ⟨ne,xB⟩ := mem_erase.mp h
  exact mem_erase.mpr ⟨ne,b xB⟩

theorem bareFootprint_support (G : Finset (Finset V)) (s : V) (U : Finset V)
    (sub : ∀ A∈G,A⊆U) (R : Finset V) (r : R∈bareFootprints G s) : R⊆U.erase s := by
  intro x h
  obtain ⟨g,absent⟩ := mem_bareFootprints.mp r
  exact mem_erase.mpr ⟨fun eq => absent (eq ▸ h),sub R g h⟩

theorem raisedFootprint_support (G : Finset (Finset V)) (s : V) (U : Finset V)
    (sub : ∀ A∈G,A⊆U) (R : Finset V) (r : R∈raisedFootprints G s) : R⊆U.erase s := by
  intro x h
  obtain ⟨g,absent⟩ := mem_raisedFootprints.mp r
  exact mem_erase.mpr ⟨fun eq => absent (eq ▸ h),sub _ g (mem_insert_of_mem h)⟩

theorem union_parts_unique {U W A B A' B' : Finset V}
    (dis : Disjoint U W) (a : A⊆U) (b : B⊆W) (a' : A'⊆U) (b' : B'⊆W)
    (eq : A∪B=A'∪B') : A=A' ∧ B=B' := by
  have cut (L R P Q : Finset V) (le : L⊆P) (ri : R⊆Q) (d : Disjoint P Q) : (L∪R)∩P=L := by
    ext x
    constructor
    · intro h
      obtain ⟨h,xp⟩ := mem_inter.mp h
      exact (mem_union.mp h).resolve_right (fun xr => Finset.disjoint_left.mp d xp (ri xr))
    · intro h
      exact mem_inter.mpr ⟨mem_union_left _ h,le h⟩
  constructor
  · rw [←cut A B U W a b dis,←cut A' B' U W a' b' dis,eq]
  · rw [←cut B A W U b a dis.symm,←cut B' A' W U b' a' dis.symm,union_comm B A,union_comm B' A',eq]

private theorem erase_union_same (A B : Finset V) (s : V) :
    (A∪B).erase s=A.erase s∪B.erase s := by
  ext x
  simp only [mem_erase,mem_union]
  tauto

private theorem footprint_of_member (G : Finset (Finset V)) (A : Finset V) (aG : A∈G) (s : V) :
    A.erase s∈bareFootprints G s ∨ A.erase s∈raisedFootprints G s := by
  by_cases hs : s∈A
  · exact Or.inr (mem_image.mpr ⟨A,mem_filter.mpr ⟨aG,hs⟩,rfl⟩)
  · exact Or.inl (by rw [erase_eq_of_notMem hs]; exact mem_bareFootprints.mpr ⟨aG,hs⟩)

theorem bare_merged_pair {G J : Finset (Finset V)} {s : V} {R : Finset V} :
    R∈bareFootprints (disjointFamilyProduct G J) s ↔
      ∃ A∈bareFootprints G s, ∃ B∈bareFootprints J s,A∪B=R := by
  constructor
  · rintro h
    obtain ⟨f,no⟩ := mem_bareFootprints.mp h
    obtain ⟨A,a,B,b,rfl⟩ := mem_familyUnionProduct.mp f
    exact ⟨A,mem_bareFootprints.mpr ⟨a,fun hs => no (mem_union_left _ hs)⟩,
      B,mem_bareFootprints.mpr ⟨b,fun hs => no (mem_union_right _ hs)⟩,rfl⟩
  · rintro ⟨A,a,B,b,rfl⟩
    obtain ⟨aG,noA⟩ := mem_bareFootprints.mp a
    obtain ⟨bJ,noB⟩ := mem_bareFootprints.mp b
    exact mem_bareFootprints.mpr ⟨mem_familyUnionProduct.mpr ⟨A,aG,B,bJ,rfl⟩,
      fun h => (mem_union.mp h).elim noA noB⟩

private theorem insert_union_same (s : V) (A B : Finset V) :
    (insert s A)∪B=insert s (A∪B) := by
  ext x
  simp only [mem_insert,mem_union]
  tauto

theorem raised_merged_left {G J : Finset (Finset V)} {s : V} {A B : Finset V}
    (left : A∈raisedFootprints G s)
    (right : B∈bareFootprints J s ∨ B∈raisedFootprints J s) :
    A∪B∈raisedFootprints (disjointFamilyProduct G J) s := by
  obtain ⟨aG,na⟩ := mem_raisedFootprints.mp left
  have nb : s∉B := right.elim (fun b => (mem_bareFootprints.mp b).2)
    (fun b => (mem_raisedFootprints.mp b).2)
  apply mem_raisedFootprints.mpr
  refine ⟨?_,fun h => (mem_union.mp h).elim na nb⟩
  rcases right with b|b
  · exact mem_familyUnionProduct.mpr ⟨insert s A,aG,B,(mem_bareFootprints.mp b).1,insert_union_same ..⟩
  · exact mem_familyUnionProduct.mpr ⟨insert s A,aG,insert s B,(mem_raisedFootprints.mp b).1,by
      ext x
      simp only [mem_insert,mem_union]
      tauto⟩

theorem swap_union_product (G J : Finset (Finset V)) :
    disjointFamilyProduct G J=disjointFamilyProduct J G := by
  ext A
  constructor
  · intro mem
    obtain ⟨B,b,C,c,e⟩ := mem_familyUnionProduct.mp mem
    exact mem_familyUnionProduct.mpr ⟨C,c,B,b,(union_comm C B).trans e⟩
  · intro mem
    obtain ⟨C,c,B,b,e⟩ := mem_familyUnionProduct.mp mem
    exact mem_familyUnionProduct.mpr ⟨B,b,C,c,(union_comm B C).trans e⟩

theorem raised_merged_right {G J : Finset (Finset V)} {s : V} {A B : Finset V}
    (left : A∈bareFootprints G s ∨ A∈raisedFootprints G s)
    (right : B∈raisedFootprints J s) :
    A∪B∈raisedFootprints (disjointFamilyProduct G J) s := by
  rw [union_comm A B,swap_union_product G J]
  exact raised_merged_left right left

theorem raised_merged_has_raised_side {G J : Finset (Finset V)} {s : V} {R : Finset V}
    (h : R∈raisedFootprints (disjointFamilyProduct G J) s) :
    ∃ A∈G,∃ B∈J,A.erase s∪B.erase s=R ∧
      (A.erase s∈raisedFootprints G s ∨ B.erase s∈raisedFootprints J s) := by
  obtain ⟨mem,no⟩ := mem_raisedFootprints.mp h
  obtain ⟨A,a,B,b,e⟩ := mem_familyUnionProduct.mp mem
  have erase : (A∪B).erase s=R := by rw [e,erase_insert no]
  rw [erase_union_same] at erase
  refine ⟨A,a,B,b,erase,?_⟩
  have ss : s∈A∪B := e.symm ▸ mem_insert_self ..
  rcases mem_union.mp ss with sa|sb
  · exact Or.inl (mem_image.mpr ⟨A,mem_filter.mpr ⟨a,sa⟩,rfl⟩)
  · exact Or.inr (mem_image.mpr ⟨B,mem_filter.mpr ⟨b,sb⟩,rfl⟩)

/-- Forced absence in a one-point join is exactly the product of
forced-absent exterior footprints in both factors. -/
theorem forced_absent_union_product
    (G J : Finset (Finset V)) (s : V) (U W : Finset V)
    (dis : Disjoint (U.erase s) (W.erase s))
    (gU : ∀ A∈G,A⊆U) (jW : ∀ B∈J,B⊆W) :
    forcedAbsentFootprints (disjointFamilyProduct G J) s =
      disjointFamilyProduct (forcedAbsentFootprints G s) (forcedAbsentFootprints J s) := by
  ext R
  constructor
  · intro h
    obtain ⟨bare,noRaise⟩ := mem_sdiff.mp h
    obtain ⟨A,a,B,b,rfl⟩ := bare_merged_pair.mp bare
    have na : A∉raisedFootprints G s := fun ar => noRaise (raised_merged_left ar (Or.inl b))
    have nb : B∉raisedFootprints J s := fun br => noRaise (raised_merged_right (Or.inl a) br)
    exact mem_familyUnionProduct.mpr ⟨A,mem_sdiff.mpr ⟨a,na⟩,B,mem_sdiff.mpr ⟨b,nb⟩,rfl⟩
  · intro h
    obtain ⟨A,a,B,b,rfl⟩ := mem_familyUnionProduct.mp h
    obtain ⟨ba,na⟩ := mem_sdiff.mp a
    obtain ⟨bb,nb⟩ := mem_sdiff.mp b
    refine mem_sdiff.mpr ⟨bare_merged_pair.mpr ⟨A,ba,B,bb,rfl⟩,?_⟩
    intro raise
    obtain ⟨C,c,D,d,eq,one⟩ := raised_merged_has_raised_side raise
    have same := union_parts_unique dis
      (erase_subset_erase_support (gU C c)) (erase_subset_erase_support (jW D d))
      (bareFootprint_support G s U gU A ba) (bareFootprint_support J s W jW B bb) eq
    exact one.elim (fun q => na (same.1 ▸ q)) (fun q => nb (same.2 ▸ q))

/-- Forced presence in one factor and forced absence in the other
always yields a forced-present exterior footprint in the join. -/
theorem forced_present_absent_subset_union_product
    (G J : Finset (Finset V)) (s : V) (U W : Finset V)
    (dis : Disjoint (U.erase s) (W.erase s))
    (gU : ∀ A∈G,A⊆U) (jW : ∀ B∈J,B⊆W) :
    disjointFamilyProduct (forcedPresentFootprints G s) (forcedAbsentFootprints J s)⊆
      forcedPresentFootprints (disjointFamilyProduct G J) s := by
  intro R h
  obtain ⟨A,a,B,b,rfl⟩ := mem_familyUnionProduct.mp h
  obtain ⟨ra,na⟩ := mem_sdiff.mp a
  obtain ⟨bb,_⟩ := mem_sdiff.mp b
  refine mem_sdiff.mpr ⟨raised_merged_left ra (Or.inl bb),?_⟩
  intro bare
  obtain ⟨C,c,D,d,eq⟩ := bare_merged_pair.mp bare
  have same := union_parts_unique dis
    (bareFootprint_support G s U gU C c) (bareFootprint_support J s W jW D d)
    (raisedFootprint_support G s U gU A ra) (bareFootprint_support J s W jW B bb) eq
  exact na (same.1 ▸ c)

#print axioms forced_absent_union_product
#print axioms forced_present_absent_subset_union_product
end UnionClosedBoundary
