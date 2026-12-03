import PathBurningExact
import ExactPathTotal
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open Finset SimpleGraph ClawFreeTree PathBurningExact CompleteCycle
open private neighbors_cap from ExactPathTotal

namespace PathBurningTotal
open scoped Sym2
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

private theorem arithmetic (n : ℕ) (hn : 2≤n) :
    n/2+(if n%4=0 then 0 else 1)+8≤5*((n-1).sqrt+1) ↔
      n≤73 ∨ (82≤n ∧ n≤84) := by
  let k := (n-1).sqrt+1
  change n/2+(if n%4=0 then 0 else 1)+8≤5*k ↔ _
  have lo : (k-1)^2<n := by
    have h := Nat.sqrt_le' (n-1)
    dsimp [k]
    omega
  have hi : n≤k^2 := by
    have h := Nat.lt_succ_sqrt' (n-1)
    change n-1<k^2 at h
    omega
  have k2 : 2≤k := by
    by_contra h
    have z : k=0 ∨ k=1 := by omega
    rcases z with e|e <;> rw [e] at hi <;> omega
  by_cases big : 11≤k
  · obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le big
    have sq : (k-1:ℕ)=10+t := by omega
    have q : 10*k≤(k-1)^2+16 := by rw [sq,e]; nlinarith
    have a : 100≤(k-1)^2 := by rw [sq]; nlinarith
    by_cases z : n%4=0 <;> simp [z] <;> omega
  · have a : k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 := by omega
    rcases a with e|e|e|e|e|e|e|e|e <;> rw [e] at lo hi ⊢ <;>
      norm_num at lo hi ⊢ <;> by_cases r : n%4=0 <;> simp [r] <;> omega

theorem path_range {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (hn : 2≤n) (conn : G.Connected) (F : pathGraph n ≃g G) :
    ((1/5 : ℚ)*totalNumber G+8/5≤burning G) ↔ n≤73 ∨ (82≤n ∧ n≤84) := by
  have tt : totalNumber G=n/2+(if n%4=0 then 0 else 1) :=
    (ClawFreeTree.total_iso F).trans (ClawFreeTree.exact_path_total n hn)
  rw [tt,burning_exact (by omega) conn F]
  have e : ((1/5 : ℚ)*((n/2+(if n%4=0 then 0 else 1) : ℕ):ℚ)+8/5≤
      (((n-1).sqrt+1 : ℕ):ℚ)) ↔
    (((n/2+(if n%4=0 then 0 else 1) : ℕ):ℚ)+8≤5*(((n-1).sqrt+1 : ℕ):ℚ)) :=
    by constructor <;> intro h <;> linarith
  rw [e]
  have e' : (((n/2+(if n%4=0 then 0 else 1) : ℕ):ℚ)+8≤5*(((n-1).sqrt+1 : ℕ):ℚ)) ↔
      n/2+(if n%4=0 then 0 else 1)+8≤5*((n-1).sqrt+1) := by exact_mod_cast Iff.rfl
  rw [e']
  exact arithmetic n hn

private instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun a b=>decidable_of_iff (a.val+1=b.val ∨ b.val+1=a.val) pathGraph_adj.symm

private theorem forward_bridge {n : ℕ} (a b : Fin n) (e : a.val+1=b.val) :
    (pathGraph n).IsBridge s(a,b) := by
  apply isBridge_iff.mpr
  intro r
  let G := (pathGraph n).deleteEdges {s(a,b)}
  have stay {x y : Fin n} (p : G.Walk x y) (h : x.val≤a.val) : y.val≤a.val := by
    induction p with
    | nil => exact h
    | @cons x u y adj _ ih =>
      apply ih
      by_contra! L
      have j := SimpleGraph.deleteEdges_adj.mp adj
      rcases pathGraph_adj.mp j.1 with S|S
      · have X : x=a := Fin.ext (by omega)
        have Y : u=b := Fin.ext (by omega)
        exact j.2 (by simp [X,Y])
      · omega
  have H := stay r.some (le_refl _)
  omega

theorem path_acyclic (n : ℕ) : (pathGraph n).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro a b adj
  rcases pathGraph_adj.mp adj with e|e
  · exact forward_bridge a b e
  · rw [Sym2.eq_swap]
    exact forward_bridge b a e

theorem row1990_false :
    (pathGraph 74).IsTree ∧ (∀ v,(pathGraph 74).degree v≤3) ∧
      (burning (pathGraph 74):ℚ)<(1/5 : ℚ)*totalNumber (pathGraph 74)+8/5 := by
  have c : (pathGraph 74).Connected := pathGraph_connected 73
  refine ⟨⟨c,path_acyclic _⟩,fun v=>(neighbors_cap v).trans (by decide),?_⟩
  apply lt_of_not_ge
  intro e
  have z := (path_range (pathGraph 74) (by decide) c Iso.refl).mp e
  exact (by decide : ¬(74≤73 ∨ (82≤74 ∧ 74≤84))) z

#print axioms path_range
#print axioms row1990_false
end PathBurningTotal
