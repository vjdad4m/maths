import CardinalityPrivateDenseGeometry
import CardinalityPrivateEdgeTied

namespace UnionClosedBoundary
open Finset

private theorem dense_private_rank_pay {n : ℕ} (K : Finset (CliqueEdge n))
    (J : Finset (Finset (DensePrivateCoordinate K)))
    (stable : ∀ A∈J,∀ C∈privateEdgeModule densePrivateEndpoints,A∪C∈J)
    (c : ℕ) (cn : c≤n+1) (w : ℕ→ℤ) (mono : Monotone w)
    (base : 0≤∑ s∈range c,cliqueRankMass n s*w s) :
    0≤∑ S∈(univ:Finset (Fin n)).powerset.filter (fun S => S.card<c),
      ((privateEdgeLayer densePrivateEndpoints J S).card:ℤ)*w S.card := by
  classical
  let Select := (univ:Finset (Fin n)).powerset.filter (fun S => S.card<c)
  let fee (S : Finset (Fin n)) := ((privateEdgeLayer densePrivateEndpoints J S).card:ℤ)*w S.card
  change 0≤∑ S∈Select,fee S
  have hits : ∀ S∈Select,S.card∈range c := fun _ h => mem_range.mpr (mem_filter.mp h).2
  have layer (s : ℕ) (sr : s∈range c) :
      (∑ S∈Select.filter (fun S => S.card=s),fee S)=
        w s*(privateEdgeLayerCount densePrivateEndpoints J s:ℤ) := by
    have eq : Select.filter (fun S => S.card=s)=(univ:Finset (Fin n)).powersetCard s := by
      ext S
      simp only [Select,mem_filter,mem_powerset,mem_powersetCard]
      exact ⟨fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨⟨a,b.symm ▸ mem_range.mp sr⟩,b⟩⟩
    rw [eq,privateEdgeLayerCount,Nat.cast_sum,mul_sum]
    apply sum_congr rfl
    intro S ss
    simp only [fee,(mem_powersetCard.mp ss).2,mul_comm]
  rw [←sum_fiberwise_of_maps_to hits fee,sum_congr rfl layer]
  apply score_nonnegative_of_cross_rank_density (range c) (cliqueRankMass n)
    (fun s => (privateEdgeLayerCount densePrivateEndpoints J s:ℤ)) w
  · intro s _
    unfold cliqueRankMass
    positivity
  · intro s _
    exact Int.natCast_nonneg _
  · intro s sr neg
    have sn : s≤n := by have := mem_range.mp sr; omega
    have q : 0<(n.choose s:ℤ) := by exact_mod_cast Nat.choose_pos sn
    have pos : 0<cliqueRankMass n s := by unfold cliqueRankMass; positivity
    omega
  · simpa only [mul_comm] using base
  · intro s _ t tr zs zt
    have st : s≤t := by
      by_contra! gt
      have e := mono gt.le
      omega
    have tn : t≤n := by have := mem_range.mp tr; omega
    simpa only [Fintype.card_fin] using
      private_edge_normalized_means_cross densePrivateEndpoints J stable s t st (by simpa using tn)

/-- A private graph with at least 95% of all edges, at least 48 vertices,
and minimum degree at least 2 floor(n/3), is a forcing module. -/
theorem dense_private_edge_law {n : ℕ} (K : Finset (CliqueEdge n))
    (hn : 48≤n) (dense : 19*n.choose 2≤20*K.card)
    (degree : ∀ x,privateDenseCutoff n≤(densePrivateNeighbors K x).card) :
    PrivateEdgeLaw (E:=DensePrivateEdges K) densePrivateEndpoints := by
  intro J board stable
  classical
  let c := privateDenseCutoff n
  let S0 := (univ:Finset (Fin n)).powerset.filter (fun S => S.card<c)
  have recov : ∀ S∈S0,privateEdgeRecoverable (E:=DensePrivateEdges K) densePrivateEndpoints S :=
    fun S h => dense_private_state_reconstruct K degree S (mem_filter.mp h).2
  have high (S : Finset (Fin n)) (out : S∉S0) :
      0<privateEdgeImbalance (E:=DensePrivateEdges K) densePrivateEndpoints S := by
    apply lt_of_lt_of_le _ (dense_private_ordinary_lower K S)
    apply private_dense_ordinary_high n K.card S.card hn dense
    exact le_of_not_gt (fun hz => out (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hz⟩))
  have cn : c≤n+1 := by dsimp [c,privateDenseCutoff]; omega
  have oz := private_dense_reference_ordinary n K.card hn dense (dense_private_size_le K)
  have wz := private_dense_reference_weighted n K.card hn dense (dense_private_size_le K)
  have ordinary := private_edge_stable_score densePrivateEndpoints J board S0 recov
    (gateImbalance (privateEdgePrivateSet (Fin n) (DensePrivateEdges K)))
      (fun S => privateDenseOrdinary n K.card S.card)
      (fun S _ U _ => by rw [private_edge_state_ordinary]; exact dense_private_ordinary_lower K S)
      (fun S so U _ => by rw [private_edge_state_ordinary]; exact (high S so).le)
      (dense_private_rank_pay K J stable c cn _ (private_dense_ordinary_mono n K.card) oz)
  have weighted := private_edge_stable_score densePrivateEndpoints J board S0 recov
    (fun A => 8*memberBlockScore (privateEdgePrivateSet (Fin n) (DensePrivateEdges K)) A)
      (fun S => privateDenseWeighted n K.card S.card) (fun S _ U _ => by
        refine le_trans ?_ (private_edge_state_affine densePrivateEndpoints S U)
        have h := Int.mul_le_mul_of_nonneg_left (dense_private_ordinary_lower K S)
          (show 0≤4*((K.card:ℤ)+1+n) by positivity)
        have e : Fintype.card (DensePrivateEdges K)=K.card := Fintype.card_coe K
        simp only [privateDenseWeighted,Fintype.card_fin,e]
        linarith only [h])
      (fun S so U _ => mul_nonneg (by decide) (private_edge_state_nonneg densePrivateEndpoints S U (high S so)))
      (dense_private_rank_pay K J stable c cn _ (private_dense_weighted_mono n K.card) wz)
  rw [←mul_sum] at weighted
  exact ⟨by omega,ordinary⟩

private theorem dense_private_nonempty {n : ℕ} (K : Finset (CliqueEdge n))
    (hn : 48≤n) (dense : 19*n.choose 2≤20*K.card) :
    (privateEdgePrivateSet (Fin n) (DensePrivateEdges K)).Nonempty := by
  apply card_pos.mp
  rw [private_edge_private_card,Fintype.card_coe]
  have z := Nat.choose_pos (show 2≤n by omega)
  omega

/-- Arbitrary exterior order and arbitrary exterior reuse of the gates. -/
theorem cardinalityWeighted_generated_private_dense_graph {V : Type*} [DecidableEq V]
    {n : ℕ} (K : Finset (CliqueEdge n))
    (hn : 48≤n) (dense : 19*n.choose 2≤20*K.card)
    (degree : ∀ x,privateDenseCutoff n≤(densePrivateNeighbors K x).card)
    (f : DensePrivateCoordinate K↪V) (Ext : Finset (Finset V))
    (outside : ∀ A∈Ext,A∩((univ:Finset (DensePrivateCoordinate K)).map f)⊆
      (privateEdgeGateSet (Fin n) (DensePrivateEdges K)).map f) :
    ∃ z∈(privateEdgePrivateSet (Fin n) (DensePrivateEdges K)).map f,
      0≤score (generatedFamily (Ext∪familyMap f (privateEdgeModule densePrivateEndpoints))) z :=
  cardinalityWeighted_generated_private_edge densePrivateEndpoints (dense_private_edge_law K hn dense degree)
    (dense_private_nonempty K hn dense) f Ext outside

/-- The graph may be expanded into tied blocks of arbitrary unequal sizes. -/
theorem cardinalityWeighted_generated_tied_private_dense_graph {V : Type*} [DecidableEq V]
    {n : ℕ} (K : Finset (CliqueEdge n))
    (hn : 48≤n) (dense : 19*n.choose 2≤20*K.card)
    (degree : ∀ x,privateDenseCutoff n≤(densePrivateNeighbors K x).card)
    (D : TiedExpansion V) (f : DensePrivateCoordinate K↪V) (Ext : Finset (Finset V))
    (fD : ∀ i,f i∈D.index)
    (subH : (Ext∪familyMap f (privateEdgeModule densePrivateEndpoints)).biUnion id⊆D.index)
    (outside : ∀ A∈Ext,A∩((univ:Finset (DensePrivateCoordinate K)).map f)⊆
      (privateEdgeGateSet (Fin n) (DensePrivateEdges K)).map f) :
    ∃ z∈((univ:Finset (DensePrivateCoordinate K)).map f),
      0≤score (D.family (Ext∪familyMap f (privateEdgeModule densePrivateEndpoints))) z :=
  cardinalityWeighted_generated_tied_private_edge densePrivateEndpoints (dense_private_edge_law K hn dense degree)
    (dense_private_nonempty K hn dense) D f Ext fD subH outside

#print axioms cardinalityWeighted_generated_private_dense_graph
#print axioms cardinalityWeighted_generated_tied_private_dense_graph
#print axioms dense_private_edge_law
end UnionClosedBoundary
