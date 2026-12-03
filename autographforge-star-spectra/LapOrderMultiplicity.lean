import LapOrderEquality

open Finset Matrix Polynomial SimpleGraph Module.End
open scoped BigOperators
namespace LapComplement
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]

theorem order_eigenvector_iff (f : V→ℝ) :
    (G.lapMatrix ℝ).mulVec f=(Fintype.card V:ℝ) • f ↔
      (∑ i,f i)=0 ∧ (Gᶜ.lapMatrix ℝ).mulVec f=0 := by
  refine ⟨?_,fun h => action f h.1 h.2⟩
  intro ef
  let s : ℝ := ∑ i,f i
  have q := congrArg (fun A : Matrix V V ℝ=>A.mulVec f) (sum_eq G)
  rw [Matrix.add_mulVec,ef,Matrix.sub_mulVec] at q
  have bar (i : V) : (Gᶜ.lapMatrix ℝ).mulVec f i = -s := by
    have e := congrFun q i
    rw [Pi.add_apply,Pi.sub_apply,Matrix.scalar_apply,Matrix.mulVec_diagonal] at e
    change (Fintype.card V:ℝ)*f i+(Gᶜ.lapMatrix ℝ).mulVec f i =
      (Fintype.card V:ℝ)*f i-(∑ j,(1:ℝ)*f j) at e
    simp only [one_mul] at e
    dsimp [s]
    linarith only [e]
  have ps := (Gᶜ.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg f
  simp only [star_trivial,dotProduct,bar,←sum_mul] at ps
  change 0≤s*(-s) at ps
  have hz : s=0 := by
    have h : s*s=0 := le_antisymm (by nlinarith only [ps]) (mul_self_nonneg _)
    exact (mul_eq_zero.mp h).elim id id
  refine ⟨hz,?_⟩
  funext i
  rw [bar,hz,neg_zero]
  rfl

noncomputable def total (V : Type*) [Fintype V] : (V→ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i,f i
  map_add' f g := sum_add_distrib
  map_smul' c f := by simp [Finset.mul_sum]

theorem order_eigenspace_finrank [Nonempty V] :
    Module.finrank ℝ (eigenspace (G.lapMatrix ℝ).toLin' (Fintype.card V:ℝ)) + 1 =
      Fintype.card Gᶜ.ConnectedComponent := by
  classical
  let E := eigenspace (G.lapMatrix ℝ).toLin' (Fintype.card V:ℝ)
  let K := (Gᶜ.lapMatrix ℝ).toLin'.ker
  let T := (total V).comp K.subtype
  have ek {f : V→ℝ} : f ∈ E ↔ (∑ i,f i)=0 ∧ f ∈ K := by
    rw [mem_eigenspace_iff]
    exact order_eigenvector_iff G f
  have hle : E ≤ K := fun _ h => (ek.mp h).2
  have hker : T.ker = E.comap K.subtype := by
    ext x
    change ((∑ i,(x:V→ℝ) i)=0 ↔ (x:V→ℝ) ∈ E)
    exact ⟨fun h => ek.mpr ⟨h,x.property⟩,fun h => (ek.mp h).1⟩
  have sur : Function.Surjective T := by
    intro a
    let c : ℝ := a / (Fintype.card V:ℝ)
    let f : V→ℝ := fun _ => c
    have fk : f ∈ K := (lapMatrix_mulVec_eq_zero_iff_forall_adj Gᶜ).mpr fun _ _ _ => rfl
    refine ⟨⟨f,fk⟩,?_⟩
    change (∑ _ : V,c) = a
    have n : (Fintype.card V:ℝ) ≠ 0 := by positivity
    rw [sum_const,card_univ,nsmul_eq_mul]
    rw [mul_comm]
    exact div_mul_cancel₀ a n
  have hr : T.range = ⊤ := LinearMap.range_eq_top.mpr sur
  have hk := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have eq := T.finrank_range_add_finrank_ker
  rw [hr,finrank_top,Module.finrank_self,hker,hk] at eq
  have final := Gᶜ.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix
  change Module.finrank ℝ E + 1 = _
  rw [final,←eq,add_comm]
 
#print axioms order_eigenspace_finrank
end LapComplement
