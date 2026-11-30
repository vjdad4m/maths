import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

private theorem fiveCubePerm_fix4 : ∀ p∈fiveCubePermutations, rewireFn p (4 : Fin 11)=4 := by decide +kernel

/-- Transfer an exact certificate for a canonical upper-cube pattern to
any original family with that pattern after rewire. -/
theorem cardinalityWeighted_eleven_five_cube_of_cert
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=fiveCubeShape)
    (p : MaskRewire 11) (perm : p∈fiveCubePermutations)
    (S : Finset ℕ) (pattern : ((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p)=S)
    (fixed : List (ℕ×Bool))
    (values : ∀ q∈fixed, q.1.testBit 4=true ∧ (q.1∈S ↔ q.2=true))
    (P : ShapeUnsat 11 fiveCubeShape fixed) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  classical
  have vp : shapeOrbitValid E.shape p := sh.symm ▸ fiveCubePermValid p perm
  let D := orbitEncoding E p vp
  have sd := (orbitEncoding_shape E p vp).trans sh
  by_contra! reject
  have neg (x : V) : score F x<0 :=
    lt_of_not_ge (fun s => (not_le_of_gt (reject x)) ((score_nonneg_iff F x).mp s))
  refine shapeUnsat_sound F U hsub hu hmin fiveCubeShape fixed neg P D sd ?_
  intro a b ab
  obtain ⟨a4,m⟩ := values (a,b) ab
  have equiv : a∈F.image D.f ↔ a∈S := by
    rw [←pattern]
    constructor
    · intro one
      obtain ⟨A,aF,e⟩ := mem_image.mp one
      change (orbitEncoding E p vp).f A=a at e
      rw [orbitEncoding_f] at e
      have b4 := rewire_mask_bit p vp.1.1 (E.f A) (4 : Fin 11)
      rw [fiveCubePerm_fix4 _ perm,e] at b4
      exact mem_image.mpr ⟨E.f A,mem_filter.mpr ⟨mem_image_of_mem _ aF,b4.symm.trans a4⟩,e⟩
    · intro one
      obtain ⟨x,xM,e⟩ := mem_image.mp one
      obtain ⟨xI,_⟩ := mem_filter.mp xM
      obtain ⟨A,aF,xa⟩ := mem_image.mp xI
      exact mem_image.mpr ⟨A,aF,(orbitEncoding_f ..).trans ((congrArg (rewireMask p) xa).trans e)⟩
  cases b
  · exact if_neg (fun z => Bool.noConfusion (m.mp (equiv.mp z)))
  · exact if_pos (equiv.mpr (m.mpr rfl))

#print axioms cardinalityWeighted_eleven_five_cube_of_cert
end UnionClosedBoundary.FiniteMask
