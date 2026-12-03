import LeafRingStructure
import LapAlgebraicMultiplicity

open Finset Matrix Polynomial SimpleGraph Module.End
namespace LeafRing
set_option linter.unusedSimpArgs false

abbrev Param := Core × Fin 3

def leafValue (f : Param→ℝ) (i : Core) (j : Fin 4) : ℝ :=
  if h : j.val<3 then f (i,⟨j.val,h⟩) else -(∑ k : Fin 3,f (i,k))

def mode (f : Param→ℝ) : Vertex→ℝ
  | .inl _ => 0
  | .inr p => leafValue f p.1 p.2

def modeMap : (Param→ℝ) →ₗ[ℝ] (Vertex→ℝ) where
  toFun := mode
  map_add' f g := by
    funext v
    cases v with
    | inl i => simp [mode]
    | inr p =>
      obtain ⟨i,j⟩ := p
      simp only [mode,leafValue,Pi.add_apply,Finset.sum_add_distrib,neg_add_rev]
      split <;> ring
  map_smul' c f := by
    funext v
    cases v with
    | inl i => simp [mode]
    | inr p =>
      obtain ⟨i,j⟩ := p
      simp only [mode,leafValue,Pi.smul_apply,smul_eq_mul,←Finset.mul_sum]
      split <;> simp

theorem mode_injective : Function.Injective modeMap := by
  intro f g h
  funext p
  obtain ⟨i,j⟩ := p
  let k : Fin 4 := ⟨j.val,j.isLt.trans_le (by decide)⟩
  have E := congrFun h (leaf i k)
  change leafValue f i k=leafValue g i k at E
  simpa only [leafValue,dif_pos (show k.val<3 from j.isLt),k] using E

theorem four_leaf_sum (f : Param→ℝ) (i : Core) :
    (∑ j : Fin 4,leafValue f i j)=0 := by
  simp [leafValue,Fin.sum_univ_succ]
  ring

theorem mode_adj_zero (f : Param→ℝ) :
    (graph.adjMatrix ℝ).mulVec (mode f)=0 := by
  funext v
  rw [adjMatrix_mulVec_apply]
  change (∑ u∈graph.neighborFinset v,mode f u)=0
  cases v with
  | inl i =>
    change (∑ u∈graph.neighborFinset (center i),mode f u)=0
    rw [←Finset.sum_subset (center_four_neighbors i)]
    · rw [fan,Finset.sum_map]
      exact four_leaf_sum f i
    · intro u hu missed
      cases u with
      | inl j => rfl
      | inr p =>
        obtain ⟨j,k⟩ := p
        have h : i=j := (graph.mem_neighborFinset _ _).mp hu
        subst j
        exact (missed (Finset.mem_map.mpr ⟨k,mem_univ _,rfl⟩)).elim
  | inr p =>
    obtain ⟨i,j⟩ := p
    change (∑ u∈graph.neighborFinset (leaf i j),mode f u)=0
    simp [leaf_neighbor,center,mode]

noncomputable def nullMode : (Param→ℝ) →ₗ[ℝ] eigenspace (graph.adjMatrix ℝ).toLin' 0 :=
  modeMap.codRestrict _ (fun f=>mem_eigenspace_iff.mpr (by rw [zero_smul]; exact mode_adj_zero f))

theorem nullMode_injective : Function.Injective nullMode := by
  intro f g h
  exact mode_injective (congrArg Subtype.val h)

theorem zero_adjacency_count : 120≤(graph.adjMatrix ℝ).charpoly.rootMultiplicity 0 := by
  rw [LapComplement.symmetric_multiplicity _ (graph.isHermitian_adjMatrix (R:=ℝ))]
  have m := LinearMap.finrank_le_finrank_of_injective nullMode_injective
  simpa [Module.finrank_fintype_fun_eq_card,Fintype.card_prod] using m

#print axioms zero_adjacency_count
end LeafRing
