import CardinalityElevenFiveCubeCutGeneric
import CardinalityElevenFiveCubeCheck0
import CardinalityElevenFiveCubeCheck1
import CardinalityElevenFiveCubeCheck2
import CardinalityElevenFiveCubeCheck3
import CardinalityElevenFiveCubeCheck4
import CardinalityElevenFiveCubeCheck5
import CardinalityElevenFiveCubeCheck6
import CardinalityElevenFiveCubeCheck7
import CardinalityElevenFiveCubeCheck8
import CardinalityElevenFiveCubeCheck9
import CardinalityElevenFiveCubeCheck10
import CardinalityElevenFiveCubeCheck11
import CardinalityElevenFiveCubeCheck12
import CardinalityElevenFiveCubeCheck13
import CardinalityElevenFiveCubeCheck14
import CardinalityElevenFiveCubeCheck15
import CardinalityElevenFiveCubeCheck16
import CardinalityElevenFiveCubeCheck17
import CardinalityElevenFiveCubeCheck18
import CardinalityElevenFiveCubeCheck19
import CardinalityElevenFiveCubeCheck20
import CardinalityElevenFiveCubeCheck21
import CardinalityElevenFiveCubeCheck22
import CardinalityElevenFiveCubeCheck23
import CardinalityElevenFiveCubeCheck24
import CardinalityElevenFiveCubeCheck25
import CardinalityElevenFiveCubeCheck26
import CardinalityElevenFiveCubeCheck27
import CardinalityElevenFiveCubeCheck28
import CardinalityElevenFiveCubeCheck29
import CardinalityElevenFiveCubeCheck30
import CardinalityElevenFiveCubeCheck31
namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

private theorem fiveCube_block (k : ℕ) (h : k<32) :
    ∀ r∈List.range 64, fiveCubeCheck (64*k+r) := by
  rcases (show k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13∨k=14∨k=15∨k=16∨k=17∨k=18∨k=19∨k=20∨k=21∨k=22∨k=23∨k=24∨k=25∨k=26∨k=27∨k=28∨k=29∨k=30∨k=31 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fiveCubeCheck0
  · exact fiveCubeCheck1
  · exact fiveCubeCheck2
  · exact fiveCubeCheck3
  · exact fiveCubeCheck4
  · exact fiveCubeCheck5
  · exact fiveCubeCheck6
  · exact fiveCubeCheck7
  · exact fiveCubeCheck8
  · exact fiveCubeCheck9
  · exact fiveCubeCheck10
  · exact fiveCubeCheck11
  · exact fiveCubeCheck12
  · exact fiveCubeCheck13
  · exact fiveCubeCheck14
  · exact fiveCubeCheck15
  · exact fiveCubeCheck16
  · exact fiveCubeCheck17
  · exact fiveCubeCheck18
  · exact fiveCubeCheck19
  · exact fiveCubeCheck20
  · exact fiveCubeCheck21
  · exact fiveCubeCheck22
  · exact fiveCubeCheck23
  · exact fiveCubeCheck24
  · exact fiveCubeCheck25
  · exact fiveCubeCheck26
  · exact fiveCubeCheck27
  · exact fiveCubeCheck28
  · exact fiveCubeCheck29
  · exact fiveCubeCheck30
  · exact fiveCubeCheck31

private theorem fiveCubeCheck_all (b : ℕ) (h : b<2048) : fiveCubeCheck b := by
  have x : b/64<32 := by omega
  have y : b%64<64 := Nat.mod_lt _ (by decide)
  have z := fiveCube_block (b/64) x (b%64) (List.mem_range.mpr y)
  rwa [show 64*(b/64)+b%64=b by omega] at z

private theorem fiveCube_codes :
    ∀ a∈List.range 2048, allowsShape 11 fiveCubeShape a=true →
      a.testBit 4=true → a∈fiveCubeSlots := by decide +kernel

private theorem fiveCube_known :
    ∀ a∈fiveCubeKnown, a ∈ shapeKnown 11 fiveCubeShape ∧ a.testBit 4=true := by decide +kernel

/-- Either the large five-coatom profile already lifts to ten points, or
its upper cube is one of 28 explicitly checked patterns up to rewire. -/
theorem cardinalityWeighted_eleven_five_cube_frontier_given_ten
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (small : ∀ G : Finset (Finset V), (∃ A∈G,A.Nonempty) →
      (∀ A∈G,∀ B∈G,A∪B∈G) → (G.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈G.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈G.filter (fun A => x∈A), A.card)
    (sh : E.shape=fiveCubeShape) :
    (∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card) ∨
      ∃ p∈fiveCubePermutations, shapeOrbitValid E.shape p ∧
        (((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p))∈fiveCubeExceptions := by
  classical
  let M := (F.image E.f).filter (fun a => a.testBit 4=true)
  by_cases h : fiveCubeNonneg M
  · exact Or.inl (cardinalityWeighted_eleven_five_cube_safe_given_ten E htop hU hsub hu small h)
  have sub : M⊆fiveCubeSlots := by
    intro a aM
    obtain ⟨aI,a4⟩ := mem_filter.mp aM
    obtain ⟨A,aF,rfl⟩ := mem_image.mp aI
    have s := E.allowed A aF
    rw [sh] at s
    exact fiveCube_codes _ (List.mem_range.mpr (E.bound A)) s a4
  have kn : fiveCubeKnown⊆M := by
    intro a hm
    obtain ⟨k,t⟩ := fiveCube_known a hm
    have k' : a ∈ (shapeKnown 11 E.shape).toFinset := by rw [sh,List.mem_toFinset]; exact k
    exact mem_filter.mpr ⟨E.known k',t⟩
  have cls : fiveCubeUnionClosed M := by
    intro a aM b bM
    obtain ⟨ai,a4⟩ := mem_filter.mp aM
    obtain ⟨bi,b4⟩ := mem_filter.mp bM
    obtain ⟨A,aF,rfl⟩ := mem_image.mp ai
    obtain ⟨B,bF,rfl⟩ := mem_image.mp bi
    refine mem_filter.mpr ⟨E.join A B ▸ mem_image_of_mem _ (hu A aF B bF),?_⟩
    rw [Nat.testBit_or,a4,Bool.true_or]
  obtain ⟨b,bl,bm⟩ := fiveCubeChoice_exists M sub kn
  have check := fiveCubeCheck_all b (List.mem_range.mp bl)
  have z : ∃ p∈fiveCubePermutations, M.image (rewireMask p)∈fiveCubeExceptions := by
    rw [bm]
    exact check (bm ▸ cls) (bm ▸ h)
  obtain ⟨p,pp,good⟩ := z
  exact Or.inr ⟨p,pp,sh.symm ▸ fiveCubePermValid _ pp,good⟩

theorem fiveCubeExceptions_card_generic : fiveCubeExceptions.toFinset.card = 28 := by decide +kernel

#print axioms cardinalityWeighted_eleven_five_cube_frontier_given_ten
end UnionClosedBoundary.FiniteMask
