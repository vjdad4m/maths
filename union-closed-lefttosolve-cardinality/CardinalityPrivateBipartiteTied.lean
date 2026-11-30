import CardinalityPrivateBipartite
import CardinalityFintypeTiedTransfer
import CardinalityGeneratedTiedExpansion

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

def bipCoordinateWeights (a b : ℕ) (i : BipCoordinate a b) : ℕ :=
  if i∈bipPrivateSet a b then 1 else 0

private theorem bip_weighted_univ_restrict (a b : ℕ) (w : BipCoordinate a b→ℤ) :
    (∑ i : BipCoordinate a b,(bipCoordinateWeights a b i:ℤ)*w i)=
      ∑ i∈bipPrivateSet a b,w i := by
  calc
    _ = ∑ i : BipCoordinate a b,if i∈bipPrivateSet a b then w i else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : i∈bipPrivateSet a b <;> simp [bipCoordinateWeights,h]
    _ = _ := by
      rw [←sum_filter]
      have set : (univ : Finset (BipCoordinate a b)).filter (·∈bipPrivateSet a b)=bipPrivateSet a b := by
        ext i
        simp
      rw [set]

theorem bip_finite_weighted (a b : ℕ) (A : Finset (BipCoordinate a b)) :
    finiteWeightedIntrinsic (bipCoordinateWeights a b) A=memberBlockScore (bipPrivateSet a b) A :=
  bip_weighted_univ_restrict a b (fun i => contribution i A)

theorem bip_finite_ordinary (a b : ℕ) (A : Finset (BipCoordinate a b)) :
    finiteWeightedOrdinary (bipCoordinateWeights a b) A=gateImbalance (bipPrivateSet a b) A := by
  unfold finiteWeightedOrdinary
  rw [bip_weighted_univ_restrict,sum_signed_hits]

/-- The private complete bipartite module remains a forcing module when all edge and
gate coordinates stand for indivisible blocks of arbitrary size. -/
theorem cardinalityWeighted_private_bipartite_tied_board
    (a b : ℕ) (ha : 4≤a) (hb : 4≤b) (F : Finset (Finset V))
    (B : BipCoordinate a b→Finset V) (rep : BipCoordinate a b→V)
    (repIn : ∀ i,rep i∈B i)
    (dis : (Set.univ : Set (BipCoordinate a b)).PairwiseDisjoint B)
    (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (tied : ∀ A∈F,∀ i,(rep i∈A→B i⊆A) ∧ (rep i∉A→Disjoint A (B i)))
    (forced : ∀ S∈bipModule a b,S.biUnion B∈F)
    (board : ∀ A∈F,((univ:Finset (BipCoordinate a b)).filter (fun i => rep i∈A))∈bipBoard a b) :
    ∃ i : BipCoordinate a b,0≤score F (rep i) := by
  have nz : (bipPrivateSet a b).Nonempty := by
    apply card_pos.mp
    rw [bip_private_card]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨i,inI⟩ := nz
  have p : 0<bipCoordinateWeights a b i := by simp [bipCoordinateWeights,inI]
  refine weighted_witness_from_finite_tied_board F B rep repIn dis (bipModule a b) (bipBoard a b)
    (bipCoordinateWeights a b) i p cl tied forced board ?_
  intro J j _ stable
  simpa only [bip_finite_weighted,bip_finite_ordinary] using
    private_bipartite_stable_board_law a b ha hb J j stable

private def bipProjection {a b : ℕ} (f : BipCoordinate a b↪V) (A : Finset V) :
    Finset (BipCoordinate a b) := univ.filter (fun i => f i∈A)

/-- Generated version: the exterior generators may use arbitrary
subsets of the gate representatives but avoid all private edges. -/
theorem cardinalityWeighted_generated_tied_private_bipartite
    (a b : ℕ) (ha : 4≤a) (hb : 4≤b) (D : TiedExpansion V) (f : BipCoordinate a b↪V)
    (E : Finset (Finset V)) (fD : ∀ i,f i∈D.index)
    (subH : (E∪familyMap f (bipModule a b)).biUnion id⊆D.index)
    (outside : ∀ A∈E,A∩((univ:Finset (BipCoordinate a b)).map f)⊆(bipGateSet a b).map f) :
    ∃ z∈((univ:Finset (BipCoordinate a b)).map f),
      0≤score (D.family (E∪familyMap f (bipModule a b))) z := by
  classical
  let H := E∪familyMap f (bipModule a b)
  have d : (Set.univ : Set (BipCoordinate a b)).PairwiseDisjoint (fun i => D.block (f i)) :=
    fun i _ j _ ne => D.separated (fD i) (fD j) (fun h => ne (f.injective h))
  have forced (A : Finset (BipCoordinate a b)) (memA : A∈bipModule a b) :
      A.biUnion (fun i => D.block (f i))∈D.family H := by
    rw [←blocks_biUnion_map f D.block]
    exact D.family_generator H (A.map f) (mem_union_right _ (mem_familyMap.mpr ⟨A,memA,rfl⟩))
  have projectedGate (A : Finset V) (memA : A∈generatedFamily E) :
      bipProjection f A⊆bipGateSet a b := by
    intro i m
    obtain ⟨S,s,rfl⟩ := mem_generatedFamily.mp memA
    obtain ⟨R,r,ir⟩ := mem_biUnion.mp (mem_filter.mp m).2
    have rr := outside R (s r) (mem_inter.mpr ⟨ir,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩)
    obtain ⟨j,jJ,eq⟩ := mem_map.mp rr
    exact f.injective eq ▸ jJ
  have allowed (A : Finset V) (memA : A∈D.family H) :
      bipProjection f A∈bipBoard a b := by
    obtain ⟨X,x,rfl⟩ := mem_image.mp memA
    have ex : bipProjection f (D.expand X)=bipProjection f X := by
      ext i
      simpa only [bipProjection,mem_filter,mem_univ,true_and] using
        D.rep_mem_expand_iff X ((generatedFamily_support x).trans subH) (f i) (fD i)
    rw [ex]
    change X∈generatedFamily (E∪familyMap f (bipModule a b)) at x
    rw [generatedFamily_union_of_generators] at x
    obtain ⟨A,haA,B,memB,rfl⟩ := mem_familyUnionProduct.mp x
    rw [←familyMap_generated] at memB
    obtain ⟨C,c,rfl⟩ := mem_familyMap.mp memB
    have proj : bipProjection f (A∪C.map f)=bipProjection f A∪C := by
      ext i
      simp [bipProjection]
    rw [proj]
    exact bip_board_of_gate_plus_module a b _ C (projectedGate A haA) c
  obtain ⟨i,good⟩ := cardinalityWeighted_private_bipartite_tied_board a b ha hb (D.family H)
    (fun i => D.block (f i)) f (fun i => D.rep _ (fD i)) d (D.family_closed H)
    (fun A a i => D.family_tied H subH A a (f i) (fD i)) forced allowed
  exact ⟨f i,mem_map.mpr ⟨i,mem_univ _,rfl⟩,good⟩

#print axioms cardinalityWeighted_private_bipartite_tied_board
#print axioms cardinalityWeighted_generated_tied_private_bipartite
end UnionClosedBoundary
