import CographSpectralDegree

open Finset Matrix Polynomial SimpleGraph
namespace CographSpectrum
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def orderedDistanceSum : ℝ := ∑ u : V,∑ v : V,(G.dist u v:ℝ)
noncomputable def meanDistance : ℝ := orderedDistanceSum G /
  ((Fintype.card V:ℝ)*((Fintype.card V:ℝ)-1))

theorem distance_sum_bound_of_diameter_two (h : ∀ u v,G.dist u v≤2) :
    orderedDistanceSum G ≤
      2*(Fintype.card V:ℝ)*((Fintype.card V:ℝ)-1) - ∑ u,(G.degree u:ℝ) := by
  let f (u v : V) : ℝ := (2-2*(if v=u then 1 else 0))-(if G.Adj u v then 1 else 0)
  have fub (u v : V) : (G.dist u v:ℝ)≤f u v := by
    by_cases e : v=u
    · subst v
      simp [f]
    · by_cases a : G.Adj u v
      · norm_num [f,e,a,SimpleGraph.dist_eq_one_iff_adj.mpr a]
      · have d : (G.dist u v:ℝ)≤2 := by exact_mod_cast h u v
        simpa [f,e,a] using d
  have bound : orderedDistanceSum G≤∑ u,∑ v,f u v :=
    Finset.sum_le_sum (fun u _=>Finset.sum_le_sum fun v _=>fub u v)
  have row (u : V) : (∑ v,f u v)=2*((Fintype.card V:ℝ)-1)-(G.degree u:ℝ) := by
    simp only [f,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,degree_eq_sum_if_adj (R:=ℝ) (G:=G)]
    ring
  have total : (∑ u,∑ v,f u v)=
      2*(Fintype.card V:ℝ)*((Fintype.card V:ℝ)-1)-∑ u,(G.degree u:ℝ) := by
    simp only [row,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    ring
  exact bound.trans_eq total

theorem connected_cograph_mean_bound (n2 : 2≤Fintype.card V) (con : G.Connected) (cog : IsCograph G) :
    meanDistance G≤2-2/(Fintype.card V:ℝ) := by
  let n : ℝ := Fintype.card V
  have np : 0<n := by dsimp [n]; exact_mod_cast (show 0<Fintype.card V by omega)
  have nm : 0<n-1 := by
    dsimp [n]
    exact sub_pos.mpr (by exact_mod_cast (show 1<Fintype.card V by omega))
  have D := distance_sum_bound_of_diameter_two G (CographResidue1816.dist_le_two G n2 con cog)
  change orderedDistanceSum G≤2*n*(n-1)-∑ u,(G.degree u:ℝ) at D
  have S := connected_cograph_degree_sum_ge G n2 con cog
  have sr : 2*(n-1)≤∑ u,(G.degree u:ℝ) := by
    have sc : ((2*(Fintype.card V-1):ℕ):ℝ)≤((∑ u,G.degree u:ℕ):ℝ) := by exact_mod_cast S
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 1≤Fintype.card V by omega),
      Nat.cast_one,Nat.cast_sum,n] using sc
  change orderedDistanceSum G/(n*(n-1))≤2-2/n
  apply (div_le_iff₀ (mul_pos np nm)).mpr
  have e : (2-2/n)*(n*(n-1))=2*n*(n-1)-2*(n-1) := by
    field_simp [np.ne']
  rw [e]
  linarith only [D,sr]

#print axioms connected_cograph_mean_bound
end CographSpectrum
