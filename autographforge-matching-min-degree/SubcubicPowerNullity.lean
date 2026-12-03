import AdjacencyNullityTwo
import SubcubicPowerZero

namespace SubcubicPowerNullity
open SimpleGraph Finset
open AutoGraphPowerBurning (power)
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every solution of the homogeneous adjacency equations is determined by
its values on a zero forcing set. -/
theorem adjacency_ker_le {S : Finset V} (force : CherryForcing.Forces G S) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (G.adjMatrix ℝ))) ≤ S.card := by
  classical
  let L := Matrix.toLin' (G.adjMatrix ℝ)
  let K := LinearMap.ker L
  let R : K →ₗ[ℝ] (S → ℝ) :=
    LinearMap.pi (fun i => (LinearMap.proj (R:=ℝ) i.val).comp K.subtype)
  have injective : Function.Injective R := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x h
    apply Subtype.ext
    funext v
    change x.val v=0
    have eq : L x.val=0 := x.property
    apply force {u | x.val u=0} _ _ v
    · intro u hu
      exact congrFun (LinearMap.mem_ker.mp h) ⟨u,hu⟩
    · intro a _ b ab rest
      have ha := congrFun eq a
      change ∑ j : V, (G.adjMatrix ℝ a j)*x.val j=0 at ha
      rw [Finset.sum_eq_single b (fun c _ cb=>?_ ) (by simp)] at ha
      · simpa [adjMatrix_apply,ab] using ha
      · by_cases ac : G.Adj a c
        · have hc : x.val c=0 := rest c ac cb
          rw [hc,mul_zero]
        · simp [adjMatrix_apply,ac]
  have h := LinearMap.finrank_le_finrank_of_injective injective
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h

theorem zero_count_eq_kernel :
    AdjacencyNullityTwo.zeroCount G =
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (G.adjMatrix ℝ))) := by
  classical
  have herm : (G.adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_adjMatrix G)
  have count := Fintype.card_subtype_compl (fun i=>herm.eigenvalues i=0)
  rw [← herm.rank_eq_card_non_zero_eigs] at count
  have hk := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (G.adjMatrix ℝ))
  have hr := (G.adjMatrix ℝ).rank_eq_finrank_range_toLin (Pi.basisFun ℝ V) (Pi.basisFun ℝ V)
  rw [Matrix.toLin_eq_toLin'] at hr
  rw [← hr, Module.finrank_fintype_fun_eq_card] at hk
  have le : Fintype.card {i // herm.eigenvalues i=0} ≤ Fintype.card V :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  unfold AdjacencyNullityTwo.zeroCount
  rw [Nat.card_eq_fintype_card]
  omega

theorem nullity_bound_degree {D : ℕ} (minD : 2≤D) (cap : ∀ a,G.degree a≤D) :
    AdjacencyNullityTwo.zeroCount G ≤ D*power G := by
  have ex : {n | ∃ S : Finset V,n=S.card ∧ ∀ v,AutoGraphPowerBurning.Observed G S v}.Nonempty :=
    ⟨_,univ,rfl,fun _=>AutoGraphPowerBurning.Observed.root (mem_univ _)⟩
  obtain ⟨S,eq,h⟩ := Nat.sInf_mem ex
  change power G=S.card at eq
  obtain ⟨T,sz,ht,_⟩ := SubcubicPowerZero.power_seed_witness_degree G minD cap h
  exact ((zero_count_eq_kernel G).le.trans (adjacency_ker_le G ht)).trans (eq.symm ▸ sz)

theorem nullity_bound (cap : ∀ a,G.degree a≤3) :
    AdjacencyNullityTwo.zeroCount G ≤ 3*power G :=
  nullity_bound_degree G (by decide : 2≤3) cap

theorem row5490 (h : 3*power G<AdjacencyNullityTwo.zeroCount G) :
    ¬∀ a,G.degree a≤3 := fun cap=>(nullity_bound G cap).not_gt h

theorem row5489 (h : 3*power G<AdjacencyNullityTwo.zeroCount G) :
    ¬G.IsRegularOfDegree 3 := fun cub=>row5490 G h (fun a=>(cub a).le)

#print axioms adjacency_ker_le
#print axioms nullity_bound_degree
#print axioms row5489
#print axioms row5490
end SubcubicPowerNullity
