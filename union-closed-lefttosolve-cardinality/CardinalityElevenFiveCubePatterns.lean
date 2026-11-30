import CardinalityFiniteOmissionOrbit
import CardinalityFiniteOmissionLP

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)

def fiveCubeShape : OmissionShape := [(1,0),(1,0),(1,0),(1,0),(1,6)]
def fiveCubeSlots : Finset ℕ := {2032, 2033, 2034, 2035, 2036, 2037, 2038, 2039, 2040, 2041, 2042, 2043, 2044, 2045, 2046, 2047}
def fiveCubeKnown : Finset ℕ := {2039, 2043, 2045, 2046, 2047}
def fiveCubeOptAt (j : Fin 11) : ℕ := (#[2032,2033,2034,2035,2036,2037,2038,2040,2041,2042,2044] : Array ℕ)[j.val]!
def fiveCubeChoice (bits : ℕ) : Finset ℕ := fiveCubeKnown ∪ (decode 11 bits).image fiveCubeOptAt
def fiveCubePermutations : List (MaskRewire 11) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
  [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10],
  [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10],
  [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10],
  [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10],
  [0, 3, 2, 1, 4, 5, 6, 7, 8, 9, 10],
  [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10],
  [1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10],
  [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10],
  [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10],
  [1, 3, 0, 2, 4, 5, 6, 7, 8, 9, 10],
  [1, 3, 2, 0, 4, 5, 6, 7, 8, 9, 10],
  [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10],
  [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10],
  [2, 1, 0, 3, 4, 5, 6, 7, 8, 9, 10],
  [2, 1, 3, 0, 4, 5, 6, 7, 8, 9, 10],
  [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10],
  [2, 3, 1, 0, 4, 5, 6, 7, 8, 9, 10],
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10],
  [3, 0, 2, 1, 4, 5, 6, 7, 8, 9, 10],
  [3, 1, 0, 2, 4, 5, 6, 7, 8, 9, 10],
  [3, 1, 2, 0, 4, 5, 6, 7, 8, 9, 10],
  [3, 2, 0, 1, 4, 5, 6, 7, 8, 9, 10],
  [3, 2, 1, 0, 4, 5, 6, 7, 8, 9, 10]
]
def fiveCubeExceptions : List (Finset ℕ) := [
  {2032, 2033, 2034, 2035, 2039, 2043, 2045, 2046, 2047},
  {2032, 2033, 2035, 2037, 2039, 2043, 2045, 2046, 2047},
  {2033, 2034, 2035, 2037, 2039, 2043, 2045, 2046, 2047},
  {2032, 2033, 2034, 2035, 2037, 2039, 2043, 2045, 2046, 2047},
  {2032, 2033, 2035, 2038, 2039, 2043, 2045, 2046, 2047},
  {2032, 2035, 2037, 2038, 2039, 2043, 2045, 2046, 2047},
  {2033, 2035, 2037, 2038, 2039, 2043, 2045, 2046, 2047},
  {2032, 2033, 2035, 2037, 2038, 2039, 2043, 2045, 2046, 2047},
  {2033, 2034, 2035, 2037, 2038, 2039, 2043, 2045, 2046, 2047},
  {2032, 2033, 2034, 2035, 2037, 2038, 2039, 2043, 2045, 2046, 2047},
  {2033, 2034, 2035, 2036, 2037, 2038, 2039, 2043, 2045, 2046, 2047},
  {2032, 2033, 2034, 2035, 2036, 2037, 2038, 2039, 2043, 2045, 2046, 2047},
  {2032, 2033, 2034, 2035, 2037, 2039, 2041, 2043, 2045, 2046, 2047},
  {2032, 2033, 2035, 2037, 2038, 2039, 2041, 2043, 2045, 2046, 2047},
  {2033, 2034, 2035, 2037, 2038, 2039, 2041, 2043, 2045, 2046, 2047},
  {2032, 2033, 2034, 2035, 2037, 2038, 2039, 2041, 2043, 2045, 2046, 2047},
  {2033, 2034, 2035, 2036, 2037, 2038, 2039, 2041, 2043, 2045, 2046, 2047},
  {2032, 2033, 2034, 2035, 2036, 2037, 2038, 2039, 2041, 2043, 2045, 2046, 2047},
  {2032, 2033, 2034, 2035, 2037, 2039, 2042, 2043, 2045, 2046, 2047},
  {2032, 2033, 2035, 2037, 2038, 2039, 2042, 2043, 2045, 2046, 2047},
  {2032, 2033, 2034, 2035, 2037, 2038, 2039, 2041, 2042, 2043, 2045, 2046, 2047},
  {2033, 2034, 2035, 2036, 2037, 2038, 2039, 2041, 2042, 2043, 2045, 2046, 2047},
  {2032, 2033, 2034, 2035, 2036, 2037, 2038, 2039, 2041, 2042, 2043, 2045, 2046, 2047},
  {2032, 2033, 2034, 2035, 2037, 2039, 2043, 2044, 2045, 2046, 2047},
  {2033, 2034, 2035, 2037, 2038, 2039, 2043, 2044, 2045, 2046, 2047},
  {2032, 2033, 2034, 2035, 2037, 2038, 2039, 2043, 2044, 2045, 2046, 2047},
  {2032, 2033, 2034, 2035, 2037, 2038, 2039, 2041, 2043, 2044, 2045, 2046, 2047},
  {2032, 2033, 2034, 2035, 2036, 2037, 2038, 2039, 2041, 2042, 2043, 2044, 2045, 2046, 2047}
]
def fiveCubeNonneg (S : Finset ℕ) : Prop :=
    ∀ i : Fin 11, 0≤∑ a∈S, singletonMaskScore i a

instance (S : Finset ℕ) : Decidable (fiveCubeNonneg S) := by
  unfold fiveCubeNonneg
  infer_instance

def fiveCubeUnionClosed (S : Finset ℕ) : Prop :=
    ∀ a∈S, ∀ b∈S, a|||b∈S

instance (S : Finset ℕ) : Decidable (fiveCubeUnionClosed S) := by
  unfold fiveCubeUnionClosed
  infer_instance

def fiveCubeCheck (b : ℕ) : Prop :=
  let S := fiveCubeChoice b
  fiveCubeUnionClosed S → ¬fiveCubeNonneg S →
    ∃ p∈fiveCubePermutations, S.image (rewireMask p) ∈ fiveCubeExceptions

instance (b : ℕ) : Decidable (fiveCubeCheck b) := by
  unfold fiveCubeCheck
  infer_instance

theorem fiveCubeSlots_opt :
    ∀ a∈fiveCubeSlots, a∉fiveCubeKnown → ∃ j : Fin 11, fiveCubeOptAt j=a := by decide +kernel

theorem fiveCubePermValid : ∀ p∈fiveCubePermutations, shapeOrbitValid fiveCubeShape p := by decide +kernel

theorem fiveCubeChoice_exists (M : Finset ℕ) (sub : M⊆fiveCubeSlots) (kn : fiveCubeKnown⊆M) :
    ∃ b∈List.range 2048, M=fiveCubeChoice b := by
  classical
  let R := (univ : Finset (Fin 11)).filter (fun j => fiveCubeOptAt j∈M)
  refine ⟨code R,List.mem_range.mpr (code_lt R),?_⟩
  unfold fiveCubeChoice
  rw [decode_code]
  ext a
  constructor
  · intro m
    by_cases k : a∈fiveCubeKnown
    · exact mem_union_left _ k
    · obtain ⟨j,h⟩ := fiveCubeSlots_opt a (sub m) k
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h ▸ m⟩,h⟩)
  · intro m
    rcases mem_union.mp m with u|w
    · exact kn u
    · obtain ⟨j,jR,rfl⟩ := mem_image.mp w
      exact (mem_filter.mp jR).2

#print axioms fiveCubeChoice_exists
end UnionClosedBoundary.FiniteMask
