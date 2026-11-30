import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveCubeSeedTree0
import CardinalityElevenFiveCubeSeedTree1
import CardinalityElevenFiveCubeSeedTree3
import CardinalityElevenFiveCubeSeedTree4
import CardinalityElevenFiveCubeSeedTree5
import CardinalityElevenFiveCubeSeedTree7

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

structure FiveCubeCheckedPattern where
  upper : Finset ℕ
  fixed : List (ℕ×Bool)
  values : ∀ q∈fixed, q.1.testBit 4=true ∧ (q.1∈upper ↔ q.2=true)
  cert : ShapeUnsat 11 fiveCubeShape fixed

def fiveCubePatternChecked0 : FiveCubeCheckedPattern where
  upper := {2032, 2033, 2034, 2035, 2039, 2043, 2045, 2046, 2047}
  fixed := [(2032,true), (2033,true), (2034,true), (2035,true), (2036,false), (2037,false), (2038,false), (2040,false), (2041,false), (2042,false), (2044,false)]
  values := by decide +kernel
  cert := elevenFiveCubeSeedProof0

def fiveCubePatternChecked1 : FiveCubeCheckedPattern where
  upper := {2032, 2033, 2035, 2037, 2039, 2043, 2045, 2046, 2047}
  fixed := [(2032,true), (2033,true), (2034,false), (2035,true), (2036,false), (2037,true), (2038,false), (2040,false), (2041,false), (2042,false), (2044,false)]
  values := by decide +kernel
  cert := elevenFiveCubeSeedProof1

def fiveCubePatternChecked3 : FiveCubeCheckedPattern where
  upper := {2032, 2033, 2034, 2035, 2037, 2039, 2043, 2045, 2046, 2047}
  fixed := [(2032,true), (2033,true), (2034,true), (2035,true), (2036,false), (2037,true), (2038,false), (2040,false), (2041,false), (2042,false), (2044,false)]
  values := by decide +kernel
  cert := elevenFiveCubeSeedProof3

def fiveCubePatternChecked4 : FiveCubeCheckedPattern where
  upper := {2032, 2033, 2035, 2038, 2039, 2043, 2045, 2046, 2047}
  fixed := [(2032,true), (2033,true), (2034,false), (2035,true), (2036,false), (2037,false), (2038,true), (2040,false), (2041,false), (2042,false), (2044,false)]
  values := by decide +kernel
  cert := elevenFiveCubeSeedProof4

def fiveCubePatternChecked5 : FiveCubeCheckedPattern where
  upper := {2032, 2035, 2037, 2038, 2039, 2043, 2045, 2046, 2047}
  fixed := [(2032,true), (2033,false), (2034,false), (2035,true), (2036,false), (2037,true), (2038,true), (2040,false), (2041,false), (2042,false), (2044,false)]
  values := by decide +kernel
  cert := elevenFiveCubeSeedProof5

def fiveCubePatternChecked7 : FiveCubeCheckedPattern where
  upper := {2032, 2033, 2035, 2037, 2038, 2039, 2043, 2045, 2046, 2047}
  fixed := [(2032,true), (2033,true), (2034,false), (2035,true), (2036,false), (2037,true), (2038,true), (2040,false), (2041,false), (2042,false), (2044,false)]
  values := by decide +kernel
  cert := elevenFiveCubeSeedProof7

def fiveCubeCheckedPatterns : List FiveCubeCheckedPattern := [fiveCubePatternChecked0, fiveCubePatternChecked1, fiveCubePatternChecked3, fiveCubePatternChecked4, fiveCubePatternChecked5, fiveCubePatternChecked7]

theorem cardinalityWeighted_eleven_five_cube_checked_patterns
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F,A⊆U)
    (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=fiveCubeShape)
    (p : MaskRewire 11) (hp : p∈fiveCubePermutations)
    (checked : (((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p)) ∈
      fiveCubeCheckedPatterns.map FiveCubeCheckedPattern.upper) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  obtain ⟨W,_,eq⟩ := List.mem_map.mp checked
  exact cardinalityWeighted_eleven_five_cube_of_cert E hsub hu hmin sh p hp
    W.upper eq.symm W.fixed W.values W.cert

#print axioms cardinalityWeighted_eleven_five_cube_checked_patterns
end UnionClosedBoundary.FiniteMask
