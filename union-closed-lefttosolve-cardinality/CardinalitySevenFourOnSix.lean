import CardinalityRankFourTransfer
import CardinalityRankFourOrbitCover
import CardinalitySevenOnSixCases0
import CardinalitySevenOnSixCases1
import CardinalitySevenOnSixCases2
import CardinalitySevenOnSixCases3
import CardinalitySevenOnSixCases4
import CardinalitySevenOnSixCases5

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem sevenOnSix_orbit_props :
    ∀ k ∈ range 24,
      Disjoint (rankFourRootFamily (sevenOnSixOrbitCode k)) (rankFourRootFamily (rankFourOrbitCode k)) ∧
      rankFourRootFamily (sevenOnSixOrbitCode k) ⊆ (univ : Finset (Fin 6)).powersetCard 4 ∧
      (rankFourRootFamily (rankFourOrbitCode k)).card = 8 := by decide

theorem sevenOnSixOrbitLaw (k : ℕ) (h : k < 24) :
    ∃ u : Fin 6 → ℕ, ∃ i₀ : Fin 6, 0 < u i₀ ∧
      ∀ J : Finset (Finset (Fin 6)), (∀ A ∈ J, ∀ B ∈ J, A ∪ B ∈ J) →
        (∀ A ∈ J, ∀ C ∈ rankFourRootFamily (sevenOnSixOrbitCode k), A ∪ C ∈ J) →
        (0 ≤ ∑ A ∈ J, maskWeightedIntrinsic u A) ∧ (0 ≤ ∑ A ∈ J, maskWeightedOrdinary u A) := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨
      k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨sevenSix0Weights, 0, by decide, sevenOnSixCase0_law⟩
  · exact ⟨sevenSix1Weights, 0, by decide, sevenOnSixCase1_law⟩
  · exact ⟨sevenSix2Weights, 0, by decide, sevenOnSixCase2_law⟩
  · exact ⟨sevenSix3Weights, 0, by decide, sevenOnSixCase3_law⟩
  · exact ⟨sevenSix4Weights, 0, by decide, sevenOnSixCase4_law⟩
  · exact ⟨sevenSix5Weights, 0, by decide, sevenOnSixCase5_law⟩
  · exact ⟨sevenSix6Weights, 0, by decide, sevenOnSixCase6_law⟩
  · exact ⟨sevenSix7Weights, 0, by decide, sevenOnSixCase7_law⟩
  · exact ⟨sevenSix8Weights, 0, by decide, sevenOnSixCase8_law⟩
  · exact ⟨sevenSix9Weights, 0, by decide, sevenOnSixCase9_law⟩
  · exact ⟨sevenSix10Weights, 0, by decide, sevenOnSixCase10_law⟩
  · exact ⟨sevenSix11Weights, 0, by decide, sevenOnSixCase11_law⟩
  · exact ⟨sevenSix12Weights, 0, by decide, sevenOnSixCase12_law⟩
  · exact ⟨sevenSix13Weights, 0, by decide, sevenOnSixCase13_law⟩
  · exact ⟨sevenSix14Weights, 0, by decide, sevenOnSixCase14_law⟩
  · exact ⟨sevenSix15Weights, 0, by decide, sevenOnSixCase15_law⟩
  · exact ⟨sevenSix16Weights, 0, by decide, sevenOnSixCase16_law⟩
  · exact ⟨sevenSix17Weights, 0, by decide, sevenOnSixCase17_law⟩
  · exact ⟨sevenSix18Weights, 0, by decide, sevenOnSixCase18_law⟩
  · exact ⟨sevenSix19Weights, 0, by decide, sevenOnSixCase19_law⟩
  · exact ⟨sevenSix20Weights, 0, by decide, sevenOnSixCase20_law⟩
  · exact ⟨sevenSix21Weights, 0, by decide, sevenOnSixCase21_law⟩
  · exact ⟨sevenSix22Weights, 0, by decide, sevenOnSixCase22_law⟩
  · exact ⟨sevenSix23Weights, 0, by decide, sevenOnSixCase23_law⟩

/-- Label any seven distinct four-subsets of a six-point set by the complement
of one of the 24 eight-set local configurations. -/
theorem seven_four_members_orbit
    (T : Finset V) (six : T.card = 6) (S : Finset (Finset V))
    (sub : S ⊆ T.powersetCard 4) (seven : S.card = 7) :
    ∃ k < 24, ∃ e : Fin 6 ↪ V, ((univ : Finset (Fin 6)).map e) = T ∧
      ∀ A ∈ rankFourRootFamily (sevenOnSixOrbitCode k), A.map e ∈ S := by
  classical
  let Sc := T.powersetCard 4 \ S
  have scCard : Sc.card = 8 := by
    have h15 : (T.powersetCard 4).card = 15 := by
      rw [card_powersetCard, six]; decide
    have hadd := card_sdiff_add_card_eq_card sub
    change Sc.card + S.card = (T.powersetCard 4).card at hadd
    omega
  obtain ⟨k, kb, e, top, hcomp⟩ :=
    eight_four_members_orbit_of_cover rankFourCoveredCode T six Sc sdiff_subset scCard
  obtain ⟨hdisj, hsub7, hcard8⟩ := sevenOnSix_orbit_props k (mem_range.mpr kb)
  have imEq : (rankFourRootFamily (rankFourOrbitCode k)).image (fun B => B.map e) = Sc := by
    apply eq_of_subset_of_card_le
    · intro X hX
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hX
      exact hcomp B hB
    · rw [card_image_of_injective _ (map_injective e), hcard8, scCard]
  refine ⟨k, kb, e, top, ?_⟩
  intro A hA
  have hA4 : A ∈ (univ : Finset (Fin 6)).powersetCard 4 := hsub7 hA
  have hAe4 : A.map e ∈ T.powersetCard 4 := by
    rw [mem_powersetCard] at hA4 ⊢
    refine ⟨?_, by rw [card_map, hA4.2]⟩
    rw [← top]
    exact map_subset_map.mpr (subset_univ A)
  by_contra hnotS
  have hInSc : A.map e ∈ Sc := mem_sdiff.mpr ⟨hAe4, hnotS⟩
  rw [← imEq] at hInSc
  obtain ⟨B, hB, hBA⟩ := mem_image.mp hInSc
  have eqBA : B = A := map_injective e hBA
  exact disjoint_left.mp hdisj hA (eqBA ▸ hB)

/-- Seven distinct four-element members on a six-point support
force a weighted witness, irrespective of exterior points. -/
theorem cardinalityWeighted_seven_four_members_on_six
    (F : Finset (Finset V)) (T : Finset V) (six : T.card = 6)
    (cl : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (dense : 7 ≤ ((T.powersetCard 4).filter (· ∈ F)).card) :
    ∃ x ∈ T, 0 ≤ score F x := by
  classical
  obtain ⟨S, sub, seven⟩ := exists_subset_card_eq dense
  obtain ⟨k, kb, e, top, root⟩ := seven_four_members_orbit T six S
    (sub.trans (filter_subset _ _)) seven
  obtain ⟨u, i₀, pos, law⟩ := sevenOnSixOrbitLaw k kb
  rw [← top]
  exact weighted_witness_from_forced_local_sets F e
    (rankFourRootFamily (sevenOnSixOrbitCode k)) u i₀ pos cl
    (fun A h => (mem_filter.mp (sub (root A h))).2) law

/-- The same seven-on-six local forcing with arbitrary, possibly unequal tied
blocks instead of individual coordinates. -/
theorem cardinalityWeighted_seven_four_tied_members_on_six
    (F : Finset (Finset V)) (T : Finset V) (six : T.card = 6)
    (B : V → Finset V) (rep : ∀ x ∈ T, x ∈ B x) (dis : (↑T : Set V).PairwiseDisjoint B)
    (cl : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F)
    (tied : ∀ A ∈ F, ∀ x ∈ T, (x ∈ A → B x ⊆ A) ∧ (x ∉ A → Disjoint A (B x)))
    (dense : 7 ≤ ((T.powersetCard 4).filter (fun A => A.biUnion B ∈ F)).card) :
    ∃ x ∈ T, 0 ≤ score F x := by
  classical
  obtain ⟨S, sub, seven⟩ := exists_subset_card_eq dense
  obtain ⟨k, kb, e, top, root⟩ := seven_four_members_orbit T six S
    (sub.trans (filter_subset _ _)) seven
  obtain ⟨u, i₀, pos, law⟩ := sevenOnSixOrbitLaw k kb
  have on (i : Fin 6) : e i ∈ T := top ▸ mem_map.mpr ⟨i, mem_univ _, rfl⟩
  have forced (A : Finset (Fin 6)) (a : A ∈ rankFourRootFamily (sevenOnSixOrbitCode k)) :
      A.biUnion (fun i => B (e i)) ∈ F := by
    rw [← biUnion_map_block]
    exact (mem_filter.mp (sub (root A a))).2
  have dd : (Set.univ : Set (Fin 6)).PairwiseDisjoint (fun i => B (e i)) :=
    fun i _ j _ ne => dis (on i) (on j) (fun h => ne (e.injective h))
  obtain ⟨i, ok⟩ := weighted_witness_from_forced_tied_blocks F (fun i => B (e i)) e
    (fun i => rep (e i) (on i)) dd (rankFourRootFamily (sevenOnSixOrbitCode k)) u i₀ pos cl
    (fun A a i => tied A a (e i) (on i)) forced law
  exact ⟨e i, on i, ok⟩

#print axioms cardinalityWeighted_seven_four_members_on_six
#print axioms cardinalityWeighted_seven_four_tied_members_on_six
end UnionClosedBoundary
