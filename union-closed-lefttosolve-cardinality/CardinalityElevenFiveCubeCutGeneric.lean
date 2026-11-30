import CardinalityFiniteSingleCore
import CardinalityElevenFiveCubePatterns

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)
variable {V : Type*} [DecidableEq V]

/-- A five-coatom upper cube reduces to ten points as soon as its
sixteen possible upper members have nonnegative coordinate scores. -/
theorem cardinalityWeighted_eleven_five_cube_safe_given_ten
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)

    (small : ∀ G : Finset (Finset V), (∃ A∈G,A.Nonempty) →
      (∀ A∈G,∀ B∈G,A∪B∈G) → (G.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈G.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈G.filter (fun A => x∈A), A.card)
    (safe : fiveCubeNonneg ((F.image E.f).filter (fun a => a.testBit 4=true))) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  classical
  obtain ⟨z,zU,ez⟩ := point_of_slot F U E 4
  let M := (F.image E.f).filter (fun a => a.testBit 4=true)
  let G := F.filter (fun A => ¬Disjoint ({z} : Finset V) A)
  have bit (A : Finset V) (aF : A∈F) :
      z∈A ↔ (E.f A).testBit 4=true := mem_point_iff_bit E z zU 4 ez A (hsub _ aF)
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
    apply small L nL uL
    rwa [card_sdiff_of_subset (singleton_subset_iff.mpr zU),hU,card_singleton] at gL
  · intro A _ az
    exact singleton_subset_iff.mpr (by simpa [Finset.disjoint_singleton_left] using az)
  · intro y yC
    have yU := (mem_sdiff.mp yC).1
    refine ⟨y,yU,fun _ _ h => h,?_⟩
    obtain ⟨i,iy⟩ := finite_mask_slot_of_point E y yU
    have nx := safe i
    change 0≤∑ a∈M, singletonMaskScore i a at nx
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

#print axioms cardinalityWeighted_eleven_five_cube_safe_given_ten
end UnionClosedBoundary.FiniteMask
