import ClawFreeDiamondIndep
import CycleMeanDistance
import Mathlib.Tactic.NormNum

namespace ClawFreeDiamondWitness
open SimpleGraph Finset CompleteCycle
set_option maxRecDepth 30000
set_option maxHeartbeats 26000000

private def matrix : Array (Array ℕ) := #[
  #[0, 1, 1, 1, 2, 2, 3, 4, 5, 5, 6, 7, 8, 8, 9, 10, 11, 11, 12, 12, 13, 13],
  #[1, 0, 1, 1, 2, 2, 3, 4, 5, 5, 6, 7, 8, 8, 9, 10, 11, 11, 12, 12, 13, 13],
  #[1, 1, 0, 2, 1, 2, 2, 3, 4, 4, 5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12],
  #[1, 1, 2, 0, 2, 1, 2, 3, 4, 4, 5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12],
  #[2, 2, 1, 2, 0, 1, 1, 2, 3, 3, 4, 5, 6, 6, 7, 8, 9, 9, 10, 10, 11, 11],
  #[2, 2, 2, 1, 1, 0, 1, 2, 3, 3, 4, 5, 6, 6, 7, 8, 9, 9, 10, 10, 11, 11],
  #[3, 3, 2, 2, 1, 1, 0, 1, 2, 2, 3, 4, 5, 5, 6, 7, 8, 8, 9, 9, 10, 10],
  #[4, 4, 3, 3, 2, 2, 1, 0, 1, 1, 2, 3, 4, 4, 5, 6, 7, 7, 8, 8, 9, 9],
  #[5, 5, 4, 4, 3, 3, 2, 1, 0, 1, 1, 2, 3, 3, 4, 5, 6, 6, 7, 7, 8, 8],
  #[5, 5, 4, 4, 3, 3, 2, 1, 1, 0, 1, 2, 3, 3, 4, 5, 6, 6, 7, 7, 8, 8],
  #[6, 6, 5, 5, 4, 4, 3, 2, 1, 1, 0, 1, 2, 2, 3, 4, 5, 5, 6, 6, 7, 7],
  #[7, 7, 6, 6, 5, 5, 4, 3, 2, 2, 1, 0, 1, 1, 2, 3, 4, 4, 5, 5, 6, 6],
  #[8, 8, 7, 7, 6, 6, 5, 4, 3, 3, 2, 1, 0, 1, 1, 2, 3, 3, 4, 4, 5, 5],
  #[8, 8, 7, 7, 6, 6, 5, 4, 3, 3, 2, 1, 1, 0, 1, 2, 3, 3, 4, 4, 5, 5],
  #[9, 9, 8, 8, 7, 7, 6, 5, 4, 4, 3, 2, 1, 1, 0, 1, 2, 2, 3, 3, 4, 4],
  #[10, 10, 9, 9, 8, 8, 7, 6, 5, 5, 4, 3, 2, 2, 1, 0, 1, 1, 2, 2, 3, 3],
  #[11, 11, 10, 10, 9, 9, 8, 7, 6, 6, 5, 4, 3, 3, 2, 1, 0, 1, 1, 2, 2, 2],
  #[11, 11, 10, 10, 9, 9, 8, 7, 6, 6, 5, 4, 3, 3, 2, 1, 1, 0, 2, 1, 2, 2],
  #[12, 12, 11, 11, 10, 10, 9, 8, 7, 7, 6, 5, 4, 4, 3, 2, 1, 2, 0, 2, 1, 1],
  #[12, 12, 11, 11, 10, 10, 9, 8, 7, 7, 6, 5, 4, 4, 3, 2, 2, 1, 2, 0, 1, 1],
  #[13, 13, 12, 12, 11, 11, 10, 9, 8, 8, 7, 6, 5, 5, 4, 3, 2, 2, 1, 1, 0, 1],
  #[13, 13, 12, 12, 11, 11, 10, 9, 8, 8, 7, 6, 5, 5, 4, 3, 2, 2, 1, 1, 1, 0]]

def entry (x y : V) : ℕ := matrix[x.val]![y.val]!

private theorem base : ∀ x : V,entry x x=0 := by decide +kernel
private theorem eq_of_zero : ∀ x y : V,entry x y=0 → x=y := by decide +kernel
private theorem lipschitz : ∀ x y z : V,graph.Adj y z → entry x z≤entry x y+1 := by
  intro x
  fin_cases x <;> decide +kernel
private theorem pred : ∀ x y : V, x≠y →
    ∃ z : V,graph.Adj z y ∧ entry x z+1=entry x y := by
  intro x
  fin_cases x <;> decide +kernel

theorem exact_entry (x y : V) : graph.dist x y=entry x y := by
  have walk_lower {u v : V} (p : graph.Walk u v) : entry x v≤entry x u+p.length := by
    induction p with
    | nil => simp
    | cons e p ih =>
      have z := lipschitz x _ _ e
      rw [Walk.length_cons]
      omega
  obtain ⟨p,ep⟩ := (connected x y).exists_walk_length_eq_dist
  have lower := walk_lower p
  rw [base,zero_add,ep] at lower
  have upper (d : ℕ) : ∀ w : V,entry x w=d → graph.dist x w≤d := by
    induction d with
    | zero =>
      intro w h
      rw [eq_of_zero x w h,dist_self]
    | succ d ih =>
      intro w h
      have ne : x≠w := fun aw=>by subst w; rw [base] at h; omega
      obtain ⟨z,e,step⟩ := pred x w ne
      have q := ih z (by omega)
      have tri := connected.dist_triangle (u:=x) (v:=z) (w:=w)
      rw [dist_eq_one_iff_adj.mpr e] at tri
      omega
  exact le_antisymm (upper _ _ rfl) lower

theorem mean_exact : meanDistance graph=175/33 := by
  have d : (∑ a : V,∑ b : V,entry a b)=2450 := by decide +kernel
  unfold meanDistance
  simp_rw [exact_entry]
  rw [d]
  norm_num [V]

noncomputable def slater : ℕ := sInf {n | ∃ S : Finset V,S.card=n ∧
    Fintype.card V≤S.card+∑ v∈S,graph.degree v}

theorem slater_exact : slater=6 := by
  let S : Finset V := {0,1,2,3,4,5}
  let L : Set ℕ := {n | ∃ W : Finset V,W.card=n ∧ Fintype.card V≤W.card+∑ v∈W,graph.degree v}
  have w : (6 : ℕ)∈L := by
    refine ⟨S,by decide +kernel,?_⟩
    simp_rw [cubic]
    decide +kernel
  have ub : slater≤6 := Nat.sInf_le w
  obtain ⟨W,hW,eq⟩ := Nat.sInf_mem (show L.Nonempty from ⟨6,w⟩)
  change W.card=slater at hW
  simp_rw [cubic,sum_const,Nat.nsmul_eq_mul,Fintype.card_fin] at eq
  omega

theorem normalized1782_1783_false :
    graph.Connected ∧ (∀ v : V,graph.degree v=3) ∧
    (∀ v x y z : V,graph.Adj v x → graph.Adj v y → graph.Adj v z →
      x≠y → x≠z → y≠z → graph.Adj x y ∨ graph.Adj x z ∨ graph.Adj y z) ∧
    ¬meanDistance graph≤(13/16)*(slater : ℚ)+3/16 ∧
    ¬meanDistance graph≤(7/13)*(graph.indepNum : ℚ)+6/13 := by
  refine ⟨connected,cubic,claw_free,?_⟩
  rw [mean_exact,slater_exact,indep_eq_eight]
  norm_num

#print axioms normalized1782_1783_false
end ClawFreeDiamondWitness
