import ColorModeEqualityNeighborCounts

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem connected_coloring_bound_equality_integral (con : G.Connected) {k : ℕ}
    (c : G.Coloring (Fin k)) (kn : 1<k) (a s : ℝ)
    (rt : (G.adjMatrix ℝ).charpoly.IsRoot a)
    (ub : ∀ t : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot t → t≤s)
    (eq : (k:ℝ)*a=((k:ℝ)-1)*s) :
    ∃ q : ℕ, G.IsRegularOfDegree ((k-1)*q) ∧ s=(k:ℝ)*q ∧ a=((k-1)*q:ℕ) := by
  obtain ⟨d,reg,ra⟩ := connected_coloring_bound_equality_regular G con c kn a s rt ub eq
  obtain ⟨u⟩ := con.nonempty
  let z : Fin k := ⟨0,by omega⟩
  let o : Fin k := ⟨1,by omega⟩
  have zo : z≠o := by
    intro h
    have q := congrArg Fin.val h
    change 0=1 at q
    omega
  obtain ⟨i,hi⟩ : ∃ i : Fin k,c u≠i := by
    by_cases h : c u=z
    · exact ⟨o,fun e=>zo (h.symm.trans e)⟩
    · exact ⟨z,h⟩
  let q := colorNeighbors G c u i
  have qs : (k:ℝ)*(q:ℝ)=s := connected_coloring_bound_equality_counts G con c kn a s rt ub eq u i hi
  have kp : (k:ℝ)≠0 := by exact ne_of_gt (by exact_mod_cast (show 0<k by omega))
  have dr : (d:ℝ)=((k:ℝ)-1)*(q:ℝ) := by
    apply mul_left_cancel₀ kp
    linear_combination eq - (k:ℝ)*ra - ((k:ℝ)-1)*qs
  have dk : d=(k-1)*q := by
    have ks : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by simpa using (Nat.cast_sub (R:=ℝ) (show 1≤k from kn.le))
    have pv : (d:ℝ)=(((k-1)*q:ℕ):ℝ) := by simpa only [Nat.cast_mul,ks] using dr
    exact_mod_cast pv
  refine ⟨q,?_,qs.symm,?_⟩
  · rw [←dk]
    exact reg
  · rw [←dk]
    exact ra

#print axioms connected_coloring_bound_equality_integral
end LapComplement
