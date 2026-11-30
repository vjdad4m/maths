import CardinalityAffinePlaneData
import CardinalityTiedLocalTransfer

namespace UnionClosedBoundary
open Finset

def affineCount (J : Finset (Finset (Fin 8))) (s : ℕ) : ℕ :=
  ((affineRank s).filter (·∈J)).card

private theorem affine_upper_promotes
    (J : Finset (Finset (Fin 8))) (stable : ∀ A∈J,∀ Q∈affinePlaneSeeds,A∪Q∈J)
    (A : Finset (Fin 8)) (a : A∈J) (B : Finset (Fin 8)) (high : 6≤B.card) (ab : A⊆B) :
    B∈J := by
  have b : B∈generatedFamily affinePlaneSeeds := by
    refine mem_generatedFamily.mpr ⟨affinePlaneSeeds.filter (·⊆B),filter_subset _ _,?_⟩
    exact affine_upper_cover B high
  have q := stable_trace_generated J affinePlaneSeeds stable A a B b
  rwa [union_eq_right.mpr ab] at q

private theorem affine_upper_density
    (J : Finset (Finset (Fin 8))) (stable : ∀ A∈J,∀ Q∈affinePlaneSeeds,A∪Q∈J)
    (s t : ℕ) (st : s≤t) (hi : 6≤t) :
    affineCount J s*(8:ℕ).choose t≤affineCount J t*(8:ℕ).choose s := by
  have z := powerset_layer_density_le (univ:Finset (Fin 8)) J s t st (fun A a B b h =>
    affine_upper_promotes J stable A a B ((mem_powersetCard.mp b).2.symm ▸ hi) h)
  simpa only [affineCount,affineRank,card_powersetCard,card_univ,Fintype.card_fin] using z

private theorem affine_port_density
    (J : Finset (Finset (Fin 8))) (stable : ∀ A∈J,∀ Q∈affinePlaneSeeds,A∪Q∈J)
    (s : ℕ) (lo : 1≤s) (hi : s≤3) :
    affineCount J s*(8:ℕ).choose 5≤affineCount J 5*(8:ℕ).choose s := by
  have rule (r c d : ℕ) (dp : 0<d)
      (l : ∀ A∈affineRank r,((affineRank 5).filter (affinePort A)).card=c)
      (rr : ∀ B∈affineRank 5,((affineRank r).filter (fun A => affinePort A B)).card=d) :
      affineCount J r*(8:ℕ).choose 5≤affineCount J 5*(8:ℕ).choose r := by
    have e := biregular_density_le (affineRank r) (affineRank 5)
      ((affineRank r).filter (·∈J)) ((affineRank 5).filter (·∈J))
      (filter_subset _ _) (filter_subset _ _) affinePort c d dp l rr (fun A a B b h => by
        obtain ⟨Q,q,rfl⟩ := h
        exact mem_filter.mpr ⟨b,stable A (mem_filter.mp a).2 Q q⟩)
    simpa only [affineCount,affine_rank_card] using e
  have cases : s=1∨s=2∨s=3 := by omega
  rcases cases with rfl|rfl|rfl
  · exact rule 1 7 1 (by decide) affine_incidence_one_left affine_incidence_one_right
  · exact rule 2 8 4 (by decide) affine_incidence_two_left affine_incidence_two_right
  · exact rule 3 6 6 (by decide) affine_incidence_three_left affine_incidence_three_right

private theorem affine_rank_sum (J : Finset (Finset (Fin 8))) (f : ℕ→ℤ) :
    (∑ A∈J,f A.card)=∑ s∈range 9,(affineCount J s:ℤ)*f s := by
  classical
  have toR : ∀ A∈J,A.card∈range 9 := by
    intro A _
    have sz : A.card≤8 := by simpa using card_le_card (subset_univ A)
    exact mem_range.mpr (by omega)
  rw [←sum_fiberwise_of_maps_to toR (fun A => f A.card)]
  apply sum_congr rfl
  intro s _
  have eq : J.filter (fun A => A.card=s)=(affineRank s).filter (·∈J) := by
    ext A
    simp only [affineRank,mem_filter,mem_powersetCard,subset_univ,true_and,and_comm]
  have w (A : Finset (Fin 8)) (h : A∈J.filter (fun A => A.card=s)) :
      f A.card=f s := congrArg f (mem_filter.mp h).2
  rw [sum_congr rfl w,sum_const,nsmul_eq_mul,eq,affineCount]

private theorem affine_counts_pay
    (c : ℕ→ℕ)
    (bounded : ∀ s,c s≤(8:ℕ).choose s)
    (port : ∀ s,1≤s→s≤3→c s*(8:ℕ).choose 5≤c 5*(8:ℕ).choose s)
    (upper : ∀ s t,s≤t→6≤t→c s*(8:ℕ).choose t≤c t*(8:ℕ).choose s)
    (empty : c 0=0 ∨ c 0=1 ∧ c 6=28 ∧ c 7=8 ∧ c 8=1) :
    (0≤-8*(c 0:ℤ)-6*c 1-4*c 2-2*c 3+2*c 5+4*c 6+6*c 7+8*c 8) ∧
      (0≤-8*(c 0:ℤ)-13*c 1-14*c 2-11*c 3-4*c 4+7*c 5+22*c 6+41*c 7+64*c 8) := by
  have k15 := port 1 (by decide) (by decide)
  have k25 := port 2 (by decide) (by decide)
  have k35 := port 3 (by decide) (by decide)
  have k16 := upper 1 6 (by decide) (by decide)
  have k26 := upper 2 6 (by decide) (by decide)
  have k36 := upper 3 6 (by decide) (by decide)
  have k46 := upper 4 6 (by decide) (by decide)
  have k17 := upper 1 7 (by decide) (by decide)
  have k27 := upper 2 7 (by decide) (by decide)
  have k37 := upper 3 7 (by decide) (by decide)
  have k47 := upper 4 7 (by decide) (by decide)
  have k18 := upper 1 8 (by decide) (by decide)
  have k28 := upper 2 8 (by decide) (by decide)
  have k38 := upper 3 8 (by decide) (by decide)
  have k48 := upper 4 8 (by decide) (by decide)
  have b1 := bounded 1
  have b2 := bounded 2
  have b3 := bounded 3
  have b4 := bounded 4
  norm_num [Nat.choose] at k15 k25 k35 k16 k26 k36 k46 k17 k27 k37 k47 k18 k28 k38 k48 b1 b2 b3 b4
  rcases empty with e|⟨e,h6,h7,h8⟩
  · constructor <;> omega
  · constructor <;> omega

private theorem affine_local_law
    (J : Finset (Finset (Fin 8))) (stable : ∀ A∈J,∀ Q∈affinePlaneSeeds,A∪Q∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic (fun _ => 1) A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary (fun _ => 1) A) := by
  classical
  let c := affineCount J
  have b (s : ℕ) : c s≤(8:ℕ).choose s := by
    rw [←affine_rank_card]
    exact card_filter_le _ _
  have e : c 0=0∨c 0=1∧c 6=28∧c 7=8∧c 8=1 := by
    by_cases h : (∅:Finset (Fin 8))∈J
    · apply Or.inr
      have full (s : ℕ) (hi : 6≤s) : c s=(8:ℕ).choose s := by
        have eq : (affineRank s).filter (·∈J)=affineRank s := by
          apply filter_true_of_mem
          intro A a
          exact affine_upper_promotes J stable ∅ h A ((mem_powersetCard.mp a).2.symm ▸ hi) (empty_subset _)
        unfold c affineCount
        rw [eq,affine_rank_card]
      refine ⟨?_,?_,?_,?_⟩
      · simp [c,affineCount,affineRank,filter_singleton,h]
      · simpa [Nat.choose] using full 6 (by decide)
      · simpa [Nat.choose] using full 7 (by decide)
      · simpa [Nat.choose] using full 8 (by decide)
    · exact Or.inl (by simp [c,affineCount,affineRank,filter_singleton,h])
  obtain ⟨o,w⟩ := affine_counts_pay c b (affine_port_density J stable) (affine_upper_density J stable) e
  have ord (A : Finset (Fin 8)) :
      maskWeightedOrdinary (fun _ => 1) A=2*(A.card:ℤ)-8 := by
    have h := sum_signed_hits (univ:Finset (Fin 8)) A
    simpa [maskWeightedOrdinary,gateImbalance] using h
  have wt (A : Finset (Fin 8)) : maskWeightedIntrinsic (fun _ => 1) A=
      (2*(A.card:ℤ)-8)*(A.card:ℤ)-(8-(A.card:ℤ)) := by
    have h := memberBlockScore_formula (univ:Finset (Fin 8)) A
    simpa [maskWeightedIntrinsic,memberBlockScore] using h
  constructor
  · rw [sum_congr rfl (fun A _ => wt A),affine_rank_sum J (fun s => (2*(s:ℤ)-8)*(s:ℤ)-(8-(s:ℤ)))]
    change 0≤∑ s∈range 9,(c s:ℤ)*((2*(s:ℤ)-8)*(s:ℤ)-(8-(s:ℤ)))
    norm_num [sum_range_succ]
    omega
  · rw [sum_congr rfl (fun A _ => ord A),affine_rank_sum J (fun s => 2*(s:ℤ)-8)]
    change 0≤∑ s∈range 9,(c s:ℤ)*(2*(s:ℤ)-8)
    norm_num [sum_range_succ]
    omega

variable {V : Type*} [DecidableEq V]

/-- The 14 affine planes of the three-dimensional binary cube
force the cardinality-weighted inequality at arbitrary order. -/
theorem cardinalityWeighted_binary_affine_planes
    (F : Finset (Finset V)) (f : Fin 8↪V)
    (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (present : ∀ Q∈affinePlaneSeeds,Q.map f∈F) :
    ∃ x∈((univ:Finset (Fin 8)).map f),0≤score F x :=
  weighted_witness_from_forced_local_sets F f affinePlaneSeeds (fun _ => 1)
    0 (by decide) cl present (fun J _ stable => affine_local_law J stable)

/-- Both balances persist for arbitrary tied blocks in place of
the eight individual coordinates. -/
theorem cardinalityWeighted_binary_affine_tied_planes
    (F : Finset (Finset V)) (B : Fin 8→Finset V) (rep : Fin 8→V)
    (repIn : ∀ i,rep i∈B i) (dis : (Set.univ : Set (Fin 8)).PairwiseDisjoint B)
    (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (tied : ∀ A∈F,∀ i,(rep i∈A→B i⊆A) ∧ (rep i∉A→Disjoint A (B i)))
    (present : ∀ Q∈affinePlaneSeeds,Q.biUnion B∈F) :
    ∃ i : Fin 8,0≤score F (rep i) :=
  weighted_witness_from_forced_tied_blocks F B rep repIn dis affinePlaneSeeds
    (fun _ => 1) 0 (by decide) cl tied present (fun J _ stable => affine_local_law J stable)

#print axioms cardinalityWeighted_binary_affine_planes
#print axioms cardinalityWeighted_binary_affine_tied_planes
end UnionClosedBoundary
