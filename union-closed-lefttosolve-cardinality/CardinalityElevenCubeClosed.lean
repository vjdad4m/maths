import CardinalityElevenCubeCut
import CardinalityElevenFourSeedTree43

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

private def cubeFixed : List (ℕ×Bool) :=
  [(2040,true),(2041,false),(2042,true),(2044,true)]

private def cubePerms : List (MaskRewire 11) :=
  [[0,1,2,3,4,5,6,7,8,9,10],[1,0,2,3,4,5,6,7,8,9,10],[2,1,0,3,4,5,6,7,8,9,10]]

private theorem cubePermValid : ∀ p∈cubePerms, shapeOrbitValid elevenCubeShape p := by decide +kernel

private theorem cubeSlotBit : ∀ a∈elevenCubeSlots, a<2048 ∧ a.testBit 3=true := by decide +kernel

set_option maxRecDepth 32000 in
private theorem cubeExceptional_rewire :
    ∀ S∈elevenCubeSlots.powerset, elevenCubeExceptional S →
      ∃ p∈cubePerms, ∀ m∈cubeFixed, ∃ a∈elevenCubeSlots,
        rewireMask p a=m.1 ∧ (a∈S ↔ m.2=true) := by decide +kernel

private theorem cubeSlots_cover :
    ∀ a∈List.range 2048, allowsShape 11 elevenCubeShape a=true →
      a.testBit 3=true → a∈elevenCubeSlots := by decide +kernel

/-- The sole apparent obstruction to the large-block lift has a
Lean-checked seeded proof. Relabeling the optional points reduces the
three possible exceptional upper patterns to the same certificate. -/
theorem cardinalityWeighted_eleven_large_cube_closed
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=elevenCubeShape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  classical
  let M := (F.image E.f).filter (fun a => a.testBit 3=true)
  by_cases h : elevenCubeExceptional M
  · have incl : M⊆elevenCubeSlots := by
      intro a aM
      obtain ⟨aK,bit⟩ := mem_filter.mp aM
      obtain ⟨A,aF,rfl⟩ := mem_image.mp aK
      have f := E.allowed A aF
      rw [sh] at f
      exact cubeSlots_cover _ (List.mem_range.mpr (E.bound A)) f bit
    obtain ⟨p,pP,ext⟩ := cubeExceptional_rewire M (mem_powerset.mpr incl) h
    have pv : shapeOrbitValid E.shape p := sh.symm ▸ cubePermValid p pP
    let D := orbitEncoding E p pv
    have shD : D.shape=elevenFourSeedShape43 := (orbitEncoding_shape E p pv).trans sh
    by_contra! reject
    have neg (x : V) : score F x<0 :=
      lt_of_not_ge (fun s => (not_le_of_gt (reject x)) ((score_nonneg_iff F x).mp s))
    refine shapeUnsat_sound F U hsub hu hmin elevenFourSeedShape43 cubeFixed neg
      elevenFourSeedProof43 D shD ?_
    intro a b ab
    obtain ⟨y,yS,eq,yn⟩ := ext (a,b) ab
    obtain ⟨r,bit⟩ := cubeSlotBit y yS
    change rewireMask p y=a at eq
    have em : y∈F.image E.f ↔ b=true := by
      simpa only [M,mem_filter,bit,and_true] using yn
    rw [←eq,orbitEncoding_value E p pv y r]
    cases b
    · exact if_neg (fun t => Bool.noConfusion (em.mp t))
    · exact if_pos (em.mpr rfl)
  · exact cardinalityWeighted_eleven_large_cube_safe E htop hU hsub hu sh h

#print axioms cardinalityWeighted_eleven_large_cube_closed
end UnionClosedBoundary.FiniteMask
