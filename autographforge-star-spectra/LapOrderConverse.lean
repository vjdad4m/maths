import LapJoinOrder

open Finset Matrix Polynomial SimpleGraph Module.End
open scoped BigOperators
namespace LapComplement
set_option maxHeartbeats 1300000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]

/-- Reaching the order bound forces a disconnected complement. -/
theorem not_connected_complement_of_order_root
    (h : (G.lapMatrix ℝ).charpoly.IsRoot (Fintype.card V:ℝ)) : ¬Gᶜ.Connected := by
  intro connected
  let F : Module.End ℝ (V→ℝ) := (G.lapMatrix ℝ).toLin'
  have h' : F.charpoly.IsRoot (Fintype.card V:ℝ) := by
    simpa only [F,Matrix.charpoly_toLin'] using h
  obtain ⟨f,hf,ne⟩ := ((hasEigenvalue_iff_isRoot_charpoly F _).mpr h').exists_hasEigenvector
  have ef : (G.lapMatrix ℝ).mulVec f=(Fintype.card V:ℝ) • f := (mem_eigenspace_iff).mp hf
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
    have r : s*s=0 := le_antisymm (by nlinarith only [ps]) (mul_self_nonneg _)
    exact (mul_eq_zero.mp r).elim id id
  have zero : (Gᶜ.lapMatrix ℝ).mulVec f=0 := by
    funext i
    rw [bar,hz,neg_zero]
    rfl
  have all := (lapMatrix_mulVec_eq_zero_iff_forall_reachable Gᶜ).mp zero
  have some : ∃ i, f i≠0 := by
    by_contra! e
    exact ne (funext e)
  obtain ⟨i,hi⟩ := some
  have eq : (∑ j : V,f j)=(Fintype.card V:ℝ)*f i := by
    simp_rw [fun j : V => all j i (connected.preconnected j i)]
    simp
  have nonempty : Nonempty V := ⟨i⟩
  have n : (Fintype.card V:ℝ)≠0 := by positivity
  exact hi ((mul_eq_zero.mp (eq.symm.trans hz)).resolve_left n)

#print axioms not_connected_complement_of_order_root
end LapComplement
