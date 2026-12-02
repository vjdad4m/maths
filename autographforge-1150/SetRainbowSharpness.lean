import DegreeTwoRainbow
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace TreeTriameter.SetLabels
open Finset SimpleGraph
open scoped Sym2
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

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

def periodPaint (i : ℕ) : Finset (Fin 3) :=
  if i%4=0 then {2} else if i%4=2 then {0,1} else ∅

theorem period_rainbow (m : ℕ) :
    DegreeTwoRainbow.Rainbow (pathGraph (4*m+1)) (fun v=>periodPaint v.val) := by
  intro (x : Fin (4*m+1)) white j
  have h0 : x.val%4≠0 := by
    intro e
    simp [periodPaint,e] at white
  have h2 : x.val%4≠2 := by
    intro e
    simp [periodPaint,e,h0] at white
  have hx0 : 0<x.val := by omega
  have hxn : x.val+1<4*m+1 := by have H := x.isLt; omega
  let l : Fin (4*m+1) := ⟨x.val-1,by have H:=x.isLt; omega⟩
  let r : Fin (4*m+1) := ⟨x.val+1,hxn⟩
  have el : (pathGraph (4*m+1)).Adj x l := pathGraph_adj.mpr (.inr (by dsimp [l]; omega))
  have er : (pathGraph (4*m+1)).Adj x r := pathGraph_adj.mpr (.inl rfl)
  by_cases q : x.val%4=1
  · have L : l.val%4=0 := by dsimp [l]; omega
    have R : r.val%4=2 := by dsimp [r]; omega
    fin_cases j
    · exact ⟨r,er,by simp [periodPaint,R]⟩
    · exact ⟨r,er,by simp [periodPaint,R]⟩
    · exact ⟨l,el,by simp [periodPaint,L]⟩
  · have L : l.val%4=2 := by dsimp [l]; omega
    have R : r.val%4=0 := by dsimp [r]; omega
    fin_cases j
    · exact ⟨l,el,by simp [periodPaint,L]⟩
    · exact ⟨l,el,by simp [periodPaint,L]⟩
    · exact ⟨r,er,by simp [periodPaint,R]⟩

private theorem period_sum (m : ℕ) :
    ∑ i∈range (4*m+1),(periodPaint i).card=3*m+1 := by
  induction m with
  | zero => decide
  | succ n ih =>
    have H : 4*(n+1)+1=(4*n+1)+1+1+1+1 := by omega
    rw [H,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih]
    have a : (4*n+1)%4=1 := by omega
    have b : (4*n+1+1)%4=2 := by omega
    have c : (4*n+1+1+1)%4=3 := by omega
    have d : (4*n+1+1+1+1)%4=0 := by omega
    simp [periodPaint,a,b,c,d]
    omega

theorem period_mass (m : ℕ) : (∑ i : Fin (4*m+1),(periodPaint i.val).card)=3*m+1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i=>(periodPaint i).card)]
  exact period_sum m

private theorem rise {n : ℕ} {a b : Fin n} (p : (pathGraph n).Walk a b) :
    b.val≤a.val+p.length := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    rcases pathGraph_adj.mp e with d|d <;> simp only [Walk.length_cons] <;> omega

private theorem lower {n : ℕ} (a b : Fin (n+1)) :
    b.val-a.val≤(pathGraph (n+1)).dist a b := by
  obtain ⟨p,h⟩ := (pathGraph_connected n).exists_walk_length_eq_dist a b
  have E := rise p
  omega

theorem path_distance_sum_lower (m : ℕ) (u : Fin (4*m+1)) :
    8*m≤(pathGraph (4*m+1)).dist 0 u+(pathGraph (4*m+1)).dist u (Fin.last (4*m))+
      (pathGraph (4*m+1)).dist (Fin.last (4*m)) 0 := by
  let G := pathGraph (4*m+1)
  have A := lower 0 u
  have B := lower u (Fin.last (4*m))
  have C := lower 0 (Fin.last (4*m))
  rw [show G.dist 0 (Fin.last (4*m))=G.dist (Fin.last (4*m)) 0 from dist_comm] at C
  have U : u.val≤4*m := by have h := u.isLt; omega
  simp only [Fin.val_zero,Fin.val_last,Nat.sub_zero] at A B C
  change 4*m≤(pathGraph (4*m+1)).dist (Fin.last (4*m)) 0 at C
  omega

theorem no_smaller_constant (p q : ℕ) (lt : 3*p<8*q) :
    ∃ (m : ℕ) (a b c : Fin (4*m+1)) (f : Fin (4*m+1)→Finset (Fin 3)),
      (pathGraph (4*m+1)).IsAcyclic ∧ a≠b ∧ b≠c ∧ a≠c ∧
      DegreeTwoRainbow.Rainbow (pathGraph (4*m+1)) f ∧
      p*(∑ i,(f i).card)<q*((pathGraph (4*m+1)).dist a b+
        (pathGraph (4*m+1)).dist b c+(pathGraph (4*m+1)).dist c a) := by
  let m := p+1
  have positive : 0<m := by omega
  let b : Fin (4*m+1) := ⟨2*m,by omega⟩
  let c := Fin.last (4*m)
  have ab : (0 : Fin (4*m+1))≠b := by intro e; have h:=congrArg Fin.val e; simp [b,m] at h
  have bc : b≠c := by intro e; have h:=congrArg Fin.val e; simp [b,c,m] at h
  have ac : (0 : Fin (4*m+1))≠c := by intro e; have h:=congrArg Fin.val e; simp [c,m] at h
  refine ⟨m,0,b,c,fun i=>periodPaint i.val,path_acyclic _,ab,bc,ac,period_rainbow m,?_⟩
  rw [period_mass]
  have low := Nat.mul_le_mul_left q (path_distance_sum_lower m b)
  have cmp := Nat.mul_le_mul_right m (show 3*p+1≤8*q by omega)
  have K : p*(3*m+1)<q*(8*m) := by
    have L : p*(3*m+1)=3*p*m+p := by ring
    have R : q*(8*m)=8*q*m := by ring
    rw [L,R]
    rw [Nat.add_mul,one_mul] at cmp
    omega
  exact K.trans_le low

#print axioms no_smaller_constant
end TreeTriameter.SetLabels
