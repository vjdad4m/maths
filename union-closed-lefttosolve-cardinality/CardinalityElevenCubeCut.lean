import CardinalityFiniteSingleCore
import CardinalityTenCompleteStrong

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)
variable {V : Type*} [DecidableEq V]

def elevenCubeShape : OmissionShape := [(1,0),(1,0),(1,0),(1,7)]

def elevenCubeSlots : Finset ℕ := {2040,2041,2042,2043,2044,2045,2046,2047}

def elevenCubeKnown : Finset ℕ := {2043,2045,2046,2047}

def elevenCubeExceptional (S : Finset ℕ) : Prop :=
  2040∈S ∧ (S∩{2041,2042,2044}).card=2

instance (S : Finset ℕ) : Decidable (elevenCubeExceptional S) := by
  unfold elevenCubeExceptional
  infer_instance

set_option maxRecDepth 22000 in
private theorem elevenCube_scores :
    ∀ S∈elevenCubeSlots.powerset, elevenCubeKnown⊆S →
      ¬elevenCubeExceptional S → ∀ i : Fin 11,
        0≤∑ a∈S, singletonMaskScore i a := by decide +kernel

private theorem elevenCube_codes :
    ∀ a∈List.range 2048, allowsShape 11 elevenCubeShape a=true →
      a.testBit 3=true → a∈elevenCubeSlots := by decide +kernel

private theorem elevenCube_known :
    ∀ a∈elevenCubeKnown, a∈shapeKnown 11 elevenCubeShape ∧ a.testBit 3=true := by decide +kernel

/-- The large four-coatom block lifts to at most ten points unless
exactly two of its three upper nine-sets occur and its bottom occurs. -/
theorem cardinalityWeighted_eleven_large_cube_safe
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (sh : E.shape=elevenCubeShape)
    (safe : ¬elevenCubeExceptional ((F.image E.f).filter (fun a => a.testBit 3=true))) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  classical
  obtain ⟨z,zU,ez⟩ := point_of_slot F U E 3
  let M := (F.image E.f).filter (fun a => a.testBit 3=true)
  let G := F.filter (fun A => ¬Disjoint ({z} : Finset V) A)
  have incl : M⊆elevenCubeSlots := by
    intro a aM
    obtain ⟨aK,bit⟩ := mem_filter.mp aM
    obtain ⟨A,aF,rfl⟩ := mem_image.mp aK
    have f := E.allowed A aF
    rw [sh] at f
    exact elevenCube_codes _ (List.mem_range.mpr (E.bound A)) f bit
  have kn : elevenCubeKnown⊆M := by
    intro a m
    obtain ⟨p,b⟩ := elevenCube_known a m
    have h : a∈(shapeKnown 11 E.shape).toFinset := by rw [sh,List.mem_toFinset]; exact p
    exact mem_filter.mpr ⟨E.known h,b⟩
  have bit (A : Finset V) (aF : A∈F) :
      z∈A ↔ (E.f A).testBit 3=true := mem_point_iff_bit E z zU 3 ez A (hsub _ aF)
  have image : G.image E.f=M := by
    ext a
    constructor
    · intro p
      obtain ⟨A,ag,rfl⟩ := mem_image.mp p
      obtain ⟨aF,az⟩ := mem_filter.mp ag
      exact mem_filter.mpr ⟨mem_image_of_mem _ aF,(bit _ aF).mp (by
        simpa [Finset.disjoint_singleton_left] using az)⟩
    · intro p
      obtain ⟨q,r⟩ := mem_filter.mp p
      obtain ⟨A,aF,rfl⟩ := mem_image.mp q
      exact mem_image_of_mem _ (mem_filter.mpr ⟨aF,by
        simpa [Finset.disjoint_singleton_left] using (bit _ aF).mpr r⟩)
  refine cardinalityWeighted_cut_lift F U {z} htop hsub hu (singleton_subset_iff.mpr zU)
    (singleton_nonempty z) ?_ ?_ ?_
  · intro L nL uL gL
    apply cardinalityWeighted_ten L nL uL
    rwa [card_sdiff_of_subset (singleton_subset_iff.mpr zU),hU,card_singleton] at gL
  · intro A _ az
    exact singleton_subset_iff.mpr (by simpa [Finset.disjoint_singleton_left] using az)
  · intro y yC
    have yU := (mem_sdiff.mp yC).1
    refine ⟨y,yU,fun _ _ h => h,?_⟩
    obtain ⟨i,iy⟩ := finite_mask_slot_of_point E y yU
    have nx := elevenCube_scores _ (mem_powerset.mpr incl) kn safe i
    rw [←image,sum_image (fun _ a _ b e =>
      E.inj _ (hsub _ (mem_filter.mp a).1) _ (hsub _ (mem_filter.mp b).1) e)] at nx
    have scoreEq : (∑ A∈G, singletonMaskScore i (E.f A))=score G y := by
      unfold score
      apply sum_congr rfl
      intro A aG
      have aF := (mem_filter.mp aG).1
      have h := mem_point_iff_bit E y yU i iy A (hsub _ aF)
      by_cases e : y∈A
      · simp [singletonMaskScore,rank,contribution,e,h.mp e,E.rank _ (hsub _ aF)]
      · have k : (E.f A).testBit i.val=false := Bool.eq_false_iff.mpr (fun q => e (h.mpr q))
        simp [singletonMaskScore,rank,contribution,e,k,E.rank _ (hsub _ aF)]
        omega
    exact scoreEq ▸ nx

#print axioms cardinalityWeighted_eleven_large_cube_safe
end UnionClosedBoundary.FiniteMask
