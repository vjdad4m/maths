import CardinalityPrivateEdgeBoard
import CardinalityPrivateCliqueGeometry
import CardinalityPrivateDenseArithmetic

namespace UnionClosedBoundary
open Finset

abbrev DensePrivateEdges {n : ℕ} (K : Finset (CliqueEdge n)) := ↥K
abbrev DensePrivateCoordinate {n : ℕ} (K : Finset (CliqueEdge n)) := Fin n ⊕ DensePrivateEdges K

def densePrivateEndpoints {n : ℕ} {K : Finset (CliqueEdge n)} (e : DensePrivateEdges K) : Finset (Fin n) :=
  e.val.val

def densePrivateNeighbors {n : ℕ} (K : Finset (CliqueEdge n)) (x : Fin n) : Finset (Fin n) :=
  (K.filter (fun e => x∈e.val)).biUnion (fun e => e.val.erase x)

theorem dense_private_size_le {n : ℕ} (K : Finset (CliqueEdge n)) : K.card≤n.choose 2 := by
  calc
    _ ≤ (univ : Finset (CliqueEdge n)).card := card_le_card (subset_univ _)
    _ = _ := by simp [CliqueEdge]

theorem dense_private_missing_le {n : ℕ} (K : Finset (CliqueEdge n)) (S : Finset (Fin n)) :
    (Fintype.card (DensePrivateEdges K):ℤ)-
      (privateEdgeTouched (densePrivateEndpoints (K:=K)) S).card ≤ cliquePrivateMissing n S.card := by
  let B := (univ : Finset (DensePrivateEdges K)).filter
    (fun e => ¬(densePrivateEndpoints e∩S).Nonempty)
  let C := (univ : Finset (CliqueEdge n)).filter (fun e => ¬(e.val∩S).Nonempty)
  let j : DensePrivateEdges K↪CliqueEdge n := ⟨Subtype.val,Subtype.val_injective⟩
  have sub : B.map j⊆C := by
    intro x hx
    obtain ⟨e,h,e⟩ := mem_map.mp hx
    rw [←e]
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have cnt := card_le_card sub
  rw [card_map] at cnt
  have b := card_filter_add_card_filter_not
    (s := (univ : Finset (DensePrivateEdges K))) (p := fun e => (densePrivateEndpoints e∩S).Nonempty)
  have c := card_filter_add_card_filter_not
    (s := (univ : Finset (CliqueEdge n))) (p := fun e => (e.val∩S).Nonempty)
  change (privateEdgeTouched (densePrivateEndpoints (K:=K)) S).card+B.card=(univ:Finset (DensePrivateEdges K)).card at b
  change (cliqueTouched n S).card+C.card=(univ:Finset (CliqueEdge n)).card at c
  rw [card_univ] at b
  have all : (univ:Finset (CliqueEdge n)).card=n.choose 2 := by simp [CliqueEdge]
  rw [all] at c
  have z := clique_touched_card n S
  unfold cliquePrivatePresent at z
  omega

theorem dense_private_ordinary_lower {n : ℕ} (K : Finset (CliqueEdge n)) (S : Finset (Fin n)) :
    privateDenseOrdinary n K.card S.card ≤ privateEdgeImbalance (E:=DensePrivateEdges K) densePrivateEndpoints S := by
  have h := dense_private_missing_le K S
  have e : Fintype.card (DensePrivateEdges K)=K.card := Fintype.card_coe K
  unfold privateDenseOrdinary privateEdgeImbalance
  rw [e] at h ⊢
  omega

theorem dense_private_state_reconstruct {n : ℕ} (K : Finset (CliqueEdge n))
    (degree : ∀ x,privateDenseCutoff n≤(densePrivateNeighbors K x).card)
    (S : Finset (Fin n)) (small : S.card<privateDenseCutoff n) :
    privateEdgeRecoverable (E:=DensePrivateEdges K) densePrivateEndpoints S := by
  intro x xS
  have no : ¬densePrivateNeighbors K x⊆S := fun h =>
    (not_le_of_gt small) ((degree x).trans (card_le_card h))
  obtain ⟨y,yn,ys⟩ := not_subset.mp no
  obtain ⟨e,eK,ye⟩ := mem_biUnion.mp yn
  obtain ⟨ee,xe⟩ := mem_filter.mp eK
  obtain ⟨yx,ye⟩ := mem_erase.mp ye
  have pair : ({x,y}:Finset (Fin n))=e.val := by
    apply eq_of_subset_of_card_le
    · intro z hz
      rcases mem_insert.mp hz with rfl|q
      · exact xe
      · exact (mem_singleton.mp q).symm ▸ ye
    · have size := (mem_powersetCard.mp e.property).2
      rw [size,card_insert_of_notMem (by simpa using Ne.symm yx),card_singleton]
  refine ⟨⟨e,ee⟩,xe,?_⟩
  change Disjoint e.val S
  rw [←pair]
  exact disjoint_left.mpr (fun z hz zs =>
    (mem_insert.mp hz).elim (fun e => xS (e ▸ zs)) (fun hz => ys ((mem_singleton.mp hz) ▸ zs)))

#print axioms dense_private_ordinary_lower
#print axioms dense_private_state_reconstruct
end UnionClosedBoundary
