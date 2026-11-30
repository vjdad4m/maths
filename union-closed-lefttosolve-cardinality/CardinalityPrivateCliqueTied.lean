import CardinalityPrivateClique
import CardinalityFintypeTiedTransfer
import CardinalityGeneratedTiedExpansion

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

def cliqueCoordinateWeights (n : ℕ) (i : CliqueCoordinate n) : ℕ :=
  if i∈cliquePrivateSet n then 1 else 0

private theorem clique_weighted_univ_restrict (n : ℕ) (w : CliqueCoordinate n→ℤ) :
    (∑ i : CliqueCoordinate n,(cliqueCoordinateWeights n i:ℤ)*w i)=
      ∑ i∈cliquePrivateSet n,w i := by
  calc
    _ = ∑ i : CliqueCoordinate n,if i∈cliquePrivateSet n then w i else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : i∈cliquePrivateSet n <;> simp [cliqueCoordinateWeights,h]
    _ = _ := by
      rw [←sum_filter]
      have set : (univ : Finset (CliqueCoordinate n)).filter (·∈cliquePrivateSet n)=cliquePrivateSet n := by
        ext i
        simp
      rw [set]

theorem clique_finite_weighted (n : ℕ) (A : Finset (CliqueCoordinate n)) :
    finiteWeightedIntrinsic (cliqueCoordinateWeights n) A=memberBlockScore (cliquePrivateSet n) A :=
  clique_weighted_univ_restrict n (fun i => contribution i A)

theorem clique_finite_ordinary (n : ℕ) (A : Finset (CliqueCoordinate n)) :
    finiteWeightedOrdinary (cliqueCoordinateWeights n) A=gateImbalance (cliquePrivateSet n) A := by
  unfold finiteWeightedOrdinary
  rw [clique_weighted_univ_restrict,sum_signed_hits]

/-- The private clique remains a forcing module when all edge and
gate coordinates stand for indivisible blocks of arbitrary size. -/
theorem cardinalityWeighted_private_clique_tied_board
    (n : ℕ) (hn : 4≤n) (F : Finset (Finset V))
    (B : CliqueCoordinate n→Finset V) (rep : CliqueCoordinate n→V)
    (repIn : ∀ i,rep i∈B i)
    (dis : (Set.univ : Set (CliqueCoordinate n)).PairwiseDisjoint B)
    (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (tied : ∀ A∈F,∀ i,(rep i∈A→B i⊆A) ∧ (rep i∉A→Disjoint A (B i)))
    (forced : ∀ S∈cliqueModule n,S.biUnion B∈F)
    (board : ∀ A∈F,((univ:Finset (CliqueCoordinate n)).filter (fun i => rep i∈A))∈cliqueBoard n) :
    ∃ i : CliqueCoordinate n,0≤score F (rep i) := by
  have nz : (cliquePrivateSet n).Nonempty := by
    apply card_pos.mp
    rw [clique_private_card]
    exact Nat.choose_pos (by omega)
  obtain ⟨i,inI⟩ := nz
  have p : 0<cliqueCoordinateWeights n i := by simp [cliqueCoordinateWeights,inI]
  refine weighted_witness_from_finite_tied_board F B rep repIn dis (cliqueModule n) (cliqueBoard n)
    (cliqueCoordinateWeights n) i p cl tied forced board ?_
  intro J j _ stable
  simpa only [clique_finite_weighted,clique_finite_ordinary] using
    private_clique_stable_board_law n hn J j stable

private def cliqueProjection {n : ℕ} (f : CliqueCoordinate n↪V) (A : Finset V) :
    Finset (CliqueCoordinate n) := univ.filter (fun i => f i∈A)

/-- Generated version: the exterior generators may use arbitrary
subsets of the gate representatives but avoid all private edges. -/
theorem cardinalityWeighted_generated_tied_private_clique
    (n : ℕ) (hn : 4≤n) (D : TiedExpansion V) (f : CliqueCoordinate n↪V)
    (E : Finset (Finset V)) (fD : ∀ i,f i∈D.index)
    (subH : (E∪familyMap f (cliqueModule n)).biUnion id⊆D.index)
    (outside : ∀ A∈E,A∩((univ:Finset (CliqueCoordinate n)).map f)⊆(cliqueGateSet n).map f) :
    ∃ z∈((univ:Finset (CliqueCoordinate n)).map f),
      0≤score (D.family (E∪familyMap f (cliqueModule n))) z := by
  classical
  let H := E∪familyMap f (cliqueModule n)
  have d : (Set.univ : Set (CliqueCoordinate n)).PairwiseDisjoint (fun i => D.block (f i)) :=
    fun i _ j _ ne => D.separated (fD i) (fD j) (fun h => ne (f.injective h))
  have forced (A : Finset (CliqueCoordinate n)) (a : A∈cliqueModule n) :
      A.biUnion (fun i => D.block (f i))∈D.family H := by
    rw [←blocks_biUnion_map f D.block]
    exact D.family_generator H (A.map f) (mem_union_right _ (mem_familyMap.mpr ⟨A,a,rfl⟩))
  have projectedGate (A : Finset V) (a : A∈generatedFamily E) :
      cliqueProjection f A⊆cliqueGateSet n := by
    intro i m
    obtain ⟨S,s,rfl⟩ := mem_generatedFamily.mp a
    obtain ⟨R,r,ir⟩ := mem_biUnion.mp (mem_filter.mp m).2
    have rr := outside R (s r) (mem_inter.mpr ⟨ir,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩)
    obtain ⟨j,jJ,eq⟩ := mem_map.mp rr
    exact f.injective eq ▸ jJ
  have allowed (A : Finset V) (a : A∈D.family H) :
      cliqueProjection f A∈cliqueBoard n := by
    obtain ⟨X,x,rfl⟩ := mem_image.mp a
    have ex : cliqueProjection f (D.expand X)=cliqueProjection f X := by
      ext i
      simpa only [cliqueProjection,mem_filter,mem_univ,true_and] using
        D.rep_mem_expand_iff X ((generatedFamily_support x).trans subH) (f i) (fD i)
    rw [ex]
    change X∈generatedFamily (E∪familyMap f (cliqueModule n)) at x
    rw [generatedFamily_union_of_generators] at x
    obtain ⟨A,ha,B,b,rfl⟩ := mem_familyUnionProduct.mp x
    rw [←familyMap_generated] at b
    obtain ⟨C,c,rfl⟩ := mem_familyMap.mp b
    have proj : cliqueProjection f (A∪C.map f)=cliqueProjection f A∪C := by
      ext i
      simp [cliqueProjection]
    rw [proj]
    exact clique_board_of_gate_plus_module n _ C (projectedGate A ha) c
  obtain ⟨i,good⟩ := cardinalityWeighted_private_clique_tied_board n hn (D.family H)
    (fun i => D.block (f i)) f (fun i => D.rep _ (fD i)) d (D.family_closed H)
    (fun A a i => D.family_tied H subH A a (f i) (fD i)) forced allowed
  exact ⟨f i,mem_map.mpr ⟨i,mem_univ _,rfl⟩,good⟩

#print axioms cardinalityWeighted_private_clique_tied_board
#print axioms cardinalityWeighted_generated_tied_private_clique
end UnionClosedBoundary
