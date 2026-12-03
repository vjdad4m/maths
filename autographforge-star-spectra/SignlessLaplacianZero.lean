import SignlessLaplacianEnergy

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem signless_zero_alternates {f : V→ℝ}
    (eq : f ⬝ᵥ (((G.degMatrix ℝ)+(G.adjMatrix ℝ)).mulVec f)=0) :
    ∀ i j,G.Adj i j → f i+f j=0 := by
  rw [signless_lap_energy G f] at eq
  unfold plusEnergy at eq
  have E : (∑ i,∑ j,if G.Adj i j then (f i+f j)^2 else 0)=0 :=
    (div_eq_zero_iff.mp eq).resolve_right (by norm_num)
  have nonneg (i j : V) : 0≤(if G.Adj i j then (f i+f j)^2 else 0) :=
    by split <;> positivity
  intro i j e
  have r := (sum_eq_zero_iff_of_nonneg (fun a _=>sum_nonneg fun b _=>nonneg a b)).mp E i (mem_univ i)
  have r' := (sum_eq_zero_iff_of_nonneg (fun b _=>nonneg i b)).mp r j (mem_univ j)
  rw [if_pos e] at r'
  rw [pow_two] at r'
  exact (mul_eq_zero.mp r').elim id id

theorem alternate_all_nonzero (con : G.Connected) {f : V→ℝ} (ne : f≠0)
    (alt : ∀ i j,G.Adj i j → f i+f j=0) :
    ∀ u,f u≠0 := by
  have some : ∃ v,f v≠0 := by
    by_contra! h
    exact ne (funext h)
  obtain ⟨v,hv⟩ := some
  intro u
  have reach := (G.reachable_iff_reflTransGen v u).mp (con v u)
  induction reach with
  | refl => exact hv
  | tail _ e ih =>
    intro h
    exact ih (by linarith only [alt _ _ e,h])

theorem alternate_adj_equals_degree {f : V→ℝ}
    (alt : ∀ i j,G.Adj i j → f i+f j=0) (i : V) :
    (G.adjMatrix ℝ).mulVec f i= -(G.degree i:ℝ)*f i := by
  rw [adjMatrix_mulVec_apply]
  have sum : (∑ j∈G.neighborFinset i,f j)=∑ j∈G.neighborFinset i,-f i := by
    apply sum_congr rfl
    intro j h
    linarith only [alt _ _ ((G.mem_neighborFinset i j).mp h)]
  rw [sum,Finset.sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul]
  ring

#print axioms signless_zero_alternates
end LapComplement
