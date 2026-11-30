import CardinalityElevenFiveCubeAtlasGeneric
import CardinalityElevenFiveCubeCheckedPatterns
import CardinalityElevenFiveNoon2
import CardinalityElevenFiveNoon8
import CardinalityElevenFiveNoon9
import CardinalityElevenFiveNoon10
import CardinalityElevenFiveNoon11
import CardinalityElevenFiveNoon12
import CardinalityElevenFiveNoon13
import CardinalityElevenFiveNoon15
import CardinalityElevenFiveNoon16
import CardinalityElevenFiveNoon17
import CardinalityElevenFiveNoon18
import CardinalityElevenFiveNoon19
import CardinalityElevenFiveNoon20
import CardinalityElevenFiveNoon21
import CardinalityElevenFiveNoon22
import CardinalityElevenFiveNoon23
import CardinalityElevenFiveNoon24
import CardinalityElevenFiveNoon25
import CardinalityElevenFiveNoon26
import CardinalityElevenFiveBound6
import CardinalityElevenFiveBound14
import CardinalityElevenFiveBound27

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 40000
set_option maxHeartbeats 14000000

def fiveCubeAdditionalSolved : List (Finset ℕ) := [fiveNoon2Upper, fiveNoon8Upper, fiveNoon9Upper, fiveNoon10Upper, fiveNoon11Upper, fiveNoon12Upper, fiveNoon13Upper, fiveNoon15Upper, fiveNoon16Upper, fiveNoon17Upper, fiveNoon18Upper, fiveNoon19Upper, fiveNoon20Upper, fiveNoon21Upper, fiveNoon22Upper, fiveNoon23Upper, fiveNoon24Upper, fiveNoon25Upper, fiveNoon26Upper, fiveBoundAt3_6Upper, fiveBoundAt3_14Upper, fiveBoundAt3_27Upper]

def fiveCubeRemaining : List (Finset ℕ) :=
  fiveCubeExceptions.filter (fun A =>
    A ∉ (fiveCubeCheckedPatterns.map FiveCubeCheckedPattern.upper) ++ fiveCubeAdditionalSolved)

theorem fiveCubeRemaining_count : fiveCubeRemaining.length = 0 := by decide +kernel

/-- A five-coatom large-block counterexample must be in one of the
explicitly remaining upper patterns. -/
theorem cardinalityWeighted_eleven_five_cube_restricted_frontier
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveCubeShape)
    (small : ∀ G : Finset (Finset V), (∃ A∈G,A.Nonempty) →
      (∀ A∈G,∀ B∈G,A∪B∈G) → (G.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈G.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈G.filter (fun A => x∈A), A.card)
    :
    (∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card) ∨
    ∃ p∈fiveCubePermutations, shapeOrbitValid E.shape p ∧
      (((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p))∈fiveCubeRemaining := by
  classical
  rcases cardinalityWeighted_eleven_five_cube_frontier_given_ten E htop hU hsub hu small sh with done | rest
  · exact Or.inl done
  obtain ⟨p,hp,vp,hS⟩ := rest
  let S := (((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p))
  have eq : (((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p))=S := rfl
  by_cases done : S∈(fiveCubeCheckedPatterns.map FiveCubeCheckedPattern.upper) ++ fiveCubeAdditionalSolved
  · apply Or.inl
    rcases List.mem_append.mp done with old | new
    · exact cardinalityWeighted_eleven_five_cube_checked_patterns E hsub hu hmin sh p hp old
    simp only [fiveCubeAdditionalSolved,List.mem_cons,List.not_mem_nil,or_false] at new
    rcases new with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact cardinalityWeighted_eleven_five_canonical_noon_2 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_8 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_9 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_10 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_11 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_12 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_13 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_15 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_16 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_17 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_18 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_19 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_20 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_21 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_22 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_23 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_24 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_25 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_noon_26 E hsub hu hmin sh p hp (eq.trans h)
    · exact cardinalityWeighted_eleven_five_canonical_bound_6 E hsub htop hU hu hmin sh p hp (eq.trans h) small
    · exact cardinalityWeighted_eleven_five_canonical_bound_14 E hsub htop hU hu hmin sh p hp (eq.trans h) small
    · exact cardinalityWeighted_eleven_five_canonical_bound_27 E hsub htop hU hu hmin sh p hp (eq.trans h) small

  · exact Or.inr ⟨p,hp,vp,List.mem_filter.mpr ⟨hS,by simpa using done⟩⟩

#print axioms fiveCubeRemaining_count
#print axioms cardinalityWeighted_eleven_five_cube_restricted_frontier
end UnionClosedBoundary.FiniteMask
