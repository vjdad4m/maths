import CardinalityTiedRankThree

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Two points are twins when they occur in the same generating sets. -/
def generatorSignature (H : Finset (Finset V)) (x : V) : Finset (Finset V) :=
  H.filter (fun A => x∈A)

theorem membership_of_equal_signature (H : Finset (Finset V))
    (A : Finset V) (a : A∈H) (x y : V)
    (e : generatorSignature H x=generatorSignature H y) :
    x∈A ↔ y∈A := by
  constructor
  · intro xA
    have h : A∈generatorSignature H x := mem_filter.mpr ⟨a,xA⟩
    have hy : A∈generatorSignature H y := e ▸ h
    exact (mem_filter.mp hy).2
  · intro yA
    have h : A∈generatorSignature H y := mem_filter.mpr ⟨a,yA⟩
    have hx : A∈generatorSignature H x := e.symm ▸ h
    exact (mem_filter.mp hx).2

/-- Canonical quotient by occurrence signatures. Intersecting a
generator with the representatives gives exactly one point per
signature that it contains, and then expanding recovers it. -/
theorem tiedExpansion_from_signatures
    (H : Finset (Finset V)) (used : (H.biUnion id).Nonempty) :
    ∃ D : TiedExpansion V,D.index⊆H.biUnion id ∧
      ∀ A∈H,D.expand (A∩D.index)=A ∧
        (A∩D.index).card=(A.image (generatorSignature H)).card := by
  classical
  let G := H.biUnion id
  let sig := generatorSignature H
  obtain ⟨pivot,_⟩ := used
  let choose (s : Finset (Finset V)) := if h : ∃ x∈G,sig x=s then Classical.choose h else pivot
  let rep (x : V) := choose (sig x)
  let I := G.image rep
  have matchRep (x : V) (g : x∈G) : rep x∈G ∧ sig (rep x)=sig x := by
    have e : ∃ y∈G,sig y=sig x := ⟨x,g,rfl⟩
    simpa only [rep,choose,dif_pos e] using Classical.choose_spec e
  have iu : I⊆G := by
    intro x xI
    obtain ⟨y,yu,rfl⟩ := mem_image.mp xI
    exact (matchRep y yu).1
  have fixed (x : V) (i : x∈I) : rep x=x := by
    obtain ⟨y,yg,e⟩ := mem_image.mp i
    have eq : sig x=sig y := e ▸ (matchRep y yg).2
    exact (congrArg choose eq).trans e
  let B (x : V) := G.filter (fun y => sig y=sig x)
  let D : TiedExpansion V :=
    ⟨I,B,fun x i => mem_filter.mpr ⟨iu i,rfl⟩,by
      intro x xI y yI ne
      apply disjoint_left.mpr
      intro z zx zy
      have same : sig x=sig y := (mem_filter.mp zx).2.symm.trans (mem_filter.mp zy).2
      exact ne ((fixed x xI).symm.trans ((congrArg choose same).trans (fixed y yI)))⟩
  refine ⟨D,iu,?_⟩
  intro A a
  have ag : A⊆G := fun x xa => mem_biUnion.mpr ⟨A,a,xa⟩
  have reconstruct : D.expand (A∩I)=A := by
    ext x
    constructor
    · intro m
      obtain ⟨r,ar,xB⟩ := mem_biUnion.mp m
      have eq : sig x=sig r := (mem_filter.mp xB).2
      exact (membership_of_equal_signature H A a x r eq).mpr (mem_inter.mp ar).1
    · intro xA
      have rI : rep x∈I := mem_image_of_mem _ (ag xA)
      have same : sig (rep x)=sig x := (matchRep x (ag xA)).2
      have rA := (membership_of_equal_signature H A a (rep x) x same).mpr xA
      exact mem_biUnion.mpr ⟨rep x,mem_inter.mpr ⟨rA,rI⟩,mem_filter.mpr ⟨ag xA,same.symm⟩⟩
  have im : A∩I=A.image rep := by
    ext x
    constructor
    · intro xi
      obtain ⟨xa,xI⟩ := mem_inter.mp xi
      exact mem_image.mpr ⟨x,xa,fixed x xI⟩
    · intro x
      obtain ⟨y,yA,rfl⟩ := mem_image.mp x
      exact mem_inter.mpr ⟨(membership_of_equal_signature H A a (rep y) y
        (matchRep y (ag yA)).2).mpr yA,mem_image_of_mem _ (ag yA)⟩
  have cs (s : Finset (Finset V)) (h : s∈A.image sig) : sig (choose s)=s := by
    obtain ⟨x,xa,rfl⟩ := mem_image.mp h
    exact (matchRep x (ag xa)).2
  have inj : Set.InjOn choose (↑(A.image sig) : Set (Finset (Finset V))) := by
    intro s hs t ht eq
    exact (cs s hs).symm.trans ((congrArg sig eq).trans (cs t ht))
  refine ⟨reconstruct,?_⟩
  change (A∩I).card=(A.image sig).card
  have im' : A.image rep=(A.image sig).image choose := by
    change A.image (choose ∘ sig)=(A.image sig).image choose
    rw [image_image]
  rw [im,im',card_image_of_injOn inj]

/-- Direct formulation on the original generators: count distinct
occurrence signatures in each generator, not its cardinality. -/
theorem cardinalityWeighted_generated_three_twin_classes
    (H : Finset (Finset V)) (used : (H.biUnion id).Nonempty)
    (rank : ∀ A∈H,(A.image (generatorSignature H)).card≤3) :
    ∃ x∈H.biUnion id,0≤score (generatedFamily H) x := by
  classical
  obtain ⟨D,_,exp⟩ := tiedExpansion_from_signatures H used
  let K : Finset (Finset V) := H.image (fun A => A∩D.index)
  have hsub : K.biUnion id⊆D.index := by
    intro x xK
    obtain ⟨A,a,xa⟩ := mem_biUnion.mp xK
    obtain ⟨B,b,rfl⟩ := mem_image.mp a
    exact (mem_inter.mp xa).2
  have images : K.image D.expand=H := by
    ext A
    constructor
    · intro h
      obtain ⟨P,p,rfl⟩ := mem_image.mp h
      obtain ⟨Q,q,rfl⟩ := mem_image.mp p
      rw [(exp Q q).1]
      exact q
    · intro h
      exact mem_image.mpr ⟨A∩D.index,mem_image_of_mem _ h,(exp A h).1⟩
  have kr : ∀ A∈K,A.card≤3 := by
    intro A a
    obtain ⟨B,b,rfl⟩ := mem_image.mp a
    exact (exp B b).2.le.trans (rank B b)
  have kn : (K.biUnion id).Nonempty := by
    obtain ⟨x,xH⟩ := used
    obtain ⟨A,a,xa⟩ := mem_biUnion.mp xH
    have xB : x∈D.expand (A∩D.index) := (exp A a).1.symm ▸ xa
    obtain ⟨i,iI,_⟩ := mem_biUnion.mp xB
    exact ⟨i,mem_biUnion.mpr ⟨A∩D.index,mem_image_of_mem _ a,iI⟩⟩
  obtain ⟨x,h,w⟩ := cardinalityWeighted_generated_three_block_images D K hsub kn kr
  rw [images] at h w
  exact ⟨x,h,w⟩

#print axioms tiedExpansion_from_signatures
#print axioms cardinalityWeighted_generated_three_twin_classes
end UnionClosedBoundary
