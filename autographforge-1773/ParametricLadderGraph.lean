import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

namespace TwinCappedLadder
open SimpleGraph Finset
set_option maxHeartbeats 14000000
set_option linter.unusedSectionVars false

abbrev V (n : ℕ) := Fin (n+4)×Bool

def vertex (n i : ℕ) (h : i<n+4) (b : Bool) : V n := (⟨i,h⟩,b)

def leftTwin (n : ℕ) (b : Bool) : V n := vertex n 0 (by omega) b
def leftPort (n : ℕ) (b : Bool) : V n := vertex n 1 (by omega) b
def rightTwin (n : ℕ) (b : Bool) : V n := vertex n (n+3) (by omega) b
def rightPort (n : ℕ) (b : Bool) : V n := vertex n (n+2) (by omega) b

def AdjShape (n : ℕ) (u v : V n) : Prop :=
  (u.1.val=v.1.val ∧ u.1.val≠1 ∧ u.1.val≠n+2 ∧ u.2≠v.2) ∨
  (u.1.val+1=v.1.val ∧ (u.1.val=0 ∨ u.1.val=n+2 ∨ u.2=v.2)) ∨
  (v.1.val+1=u.1.val ∧ (v.1.val=0 ∨ v.1.val=n+2 ∨ u.2=v.2))

instance (n : ℕ) (u v : V n) : Decidable (AdjShape n u v) := by
  unfold AdjShape
  infer_instance

def G (n : ℕ) : SimpleGraph (V n) where
  Adj := AdjShape n
  symm := ⟨fun a b h=>by
    rcases h with ⟨eq,p,q,z⟩|⟨eq,c⟩|⟨eq,c⟩
    · exact Or.inl ⟨eq.symm,fun w=>p (eq.trans w),fun w=>q (eq.trans w),z.symm⟩
    · rcases c with c|c|c
      · exact Or.inr (Or.inr ⟨eq,Or.inl c⟩)
      · exact Or.inr (Or.inr ⟨eq,Or.inr (Or.inl c)⟩)
      · exact Or.inr (Or.inr ⟨eq,Or.inr (Or.inr c.symm)⟩)
    · rcases c with c|c|c
      · exact Or.inr (Or.inl ⟨eq,Or.inl c⟩)
      · exact Or.inr (Or.inl ⟨eq,Or.inr (Or.inl c)⟩)
      · exact Or.inr (Or.inl ⟨eq,Or.inr (Or.inr c.symm)⟩)⟩
  loopless := ⟨fun a h=>by
    rcases h with h|h|h
    · exact h.2.2.2 rfl
    · omega
    · omega⟩
instance (n : ℕ) : DecidableRel (G n).Adj := fun a b=>inferInstanceAs (Decidable (AdjShape n a b))

theorem level_step {n : ℕ} (a b : V n) (e : (G n).Adj a b) : b.1.val≤a.1.val+1 := by
  rcases e with e|e|e <;> omega

theorem same_track {n i : ℕ} (h : i+1<n+4) (b : Bool) :
    (G n).Adj (vertex n i (by omega) b) (vertex n (i+1) h b) :=
  Or.inr (Or.inl ⟨rfl,Or.inr (Or.inr rfl)⟩)

theorem same_layer {n i : ℕ} (h : i<n+4) (h1 : i≠1) (h2 : i≠n+2) (b : Bool) :
    (G n).Adj (vertex n i h b) (vertex n i h (!b)) :=
  Or.inl ⟨rfl,h1,h2,by cases b <;> simp [vertex]⟩

theorem connected (n : ℕ) : (G n).Connected := by
  have same (a b : Fin (n+4)) (c : Bool) : (G n).Reachable (a,c) (b,c) := by
    let f : pathGraph (n+4)→g G n := ⟨fun i=>(i,c),by
      intro i j e
      rcases pathGraph_adj.mp e with d|d
      · exact Or.inr (Or.inl ⟨d,Or.inr (Or.inr rfl)⟩)
      · exact Or.inr (Or.inr ⟨d,Or.inr (Or.inr rfl)⟩)⟩
    exact (pathGraph_preconnected (n+4) a b).map f
  refine ⟨?_⟩
  rintro ⟨a,c⟩ ⟨b,d⟩
  have cross : (G n).Reachable ((0:Fin (n+4)),c) (0,d) := by
    cases c <;> cases d
    · exact .rfl
    · exact (same_layer (n:=n) (i:=0) (by omega) (by decide) (by omega) false).reachable
    · exact (same_layer (n:=n) (i:=0) (by omega) (by decide) (by omega) true).reachable
    · exact .rfl
  exact (same a 0 c).trans (cross.trans (same 0 b d))

theorem left_neighbors (n : ℕ) (b : Bool) (v : V n) :
    (G n).Adj (leftTwin n b) v ↔
    v=leftTwin n (!b) ∨ v=leftPort n false ∨ v=leftPort n true := by
  rcases v with ⟨i,c⟩
  have ih := i.isLt
  cases b <;> cases c <;>
    simp [G,AdjShape,leftTwin,leftPort,vertex,Fin.ext_iff,-Fin.val_eq_zero_iff] <;> omega

theorem right_neighbors (n : ℕ) (b : Bool) (v : V n) :
    (G n).Adj (rightTwin n b) v ↔
    v=rightTwin n (!b) ∨ v=rightPort n false ∨ v=rightPort n true := by
  rcases v with ⟨i,c⟩
  have ih := i.isLt
  cases b <;> cases c <;>
    simp [G,AdjShape,rightTwin,rightPort,vertex,Fin.ext_iff,-Fin.val_eq_zero_iff] <;> omega

theorem near_neighbors (n : ℕ) (p : 0<n) (b : Bool) (v : V n) :
    (G n).Adj (leftPort n b) v ↔
    v=leftTwin n false ∨ v=leftTwin n true ∨ v=vertex n 2 (by omega) b := by
  rcases v with ⟨i,c⟩
  have ih := i.isLt
  cases b <;> cases c <;>
    simp [G,AdjShape,leftTwin,leftPort,vertex,Fin.ext_iff,-Fin.val_eq_zero_iff] <;> omega

theorem far_neighbors (n : ℕ) (p : 0<n) (b : Bool) (v : V n) :
    (G n).Adj (rightPort n b) v ↔
    v=rightTwin n false ∨ v=rightTwin n true ∨ v=vertex n (n+1) (by omega) b := by
  rcases v with ⟨i,c⟩
  have ih := i.isLt
  cases b <;> cases c <;>
    simp [G,AdjShape,rightTwin,rightPort,vertex,Fin.ext_iff,-Fin.val_eq_zero_iff] <;> omega

theorem middle_neighbors (n i : ℕ) (lo : 2 ≤ i) (hi : i ≤ n+1) (b : Bool) (v : V n) :
    (G n).Adj (vertex n i (by omega) b) v ↔
    v=vertex n i (by omega) (!b) ∨ v=vertex n (i-1) (by omega) b ∨
    v=vertex n (i+1) (by omega) b := by
  rcases v with ⟨j,c⟩
  have jh := j.isLt
  cases b <;> cases c <;>
    simp [G,AdjShape,vertex,Fin.ext_iff,-Fin.val_eq_zero_iff] <;> omega

private theorem degree_of_neighbors {n : ℕ} {v a b c : V n}
    (spec : ∀ z,(G n).Adj v z ↔ z=a ∨ z=b ∨ z=c)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) : (G n).degree v=3 := by
  have congr : (G n).neighborFinset v={a,b,c} := by
    ext z
    rw [(G n).mem_neighborFinset v z,spec]
    simp
  rw [←card_neighborFinset_eq_degree,congr,card_insert_of_notMem (by simp [ab,ac]),card_pair bc]

theorem cubic (n : ℕ) (p : 0<n) : ∀ v : V n,(G n).degree v=3 := by
  rintro ⟨i,b⟩
  have ilt := i.isLt
  have e : i.val=0 ∨ i.val=1 ∨ i.val=n+2 ∨ i.val=n+3 ∨ (2 ≤ i.val ∧ i.val ≤ n+1) := by omega
  rcases e with e|e|e|e|⟨lo,hi⟩
  · have eq : (i,b)=leftTwin n b := Prod.ext (Fin.ext e) rfl
    rw [eq]
    apply degree_of_neighbors (left_neighbors n b)
    all_goals cases b <;> simp [leftTwin,leftPort,vertex,-Fin.val_eq_zero_iff]
  · have eq : (i,b)=leftPort n b := Prod.ext (Fin.ext e) rfl
    rw [eq]
    apply degree_of_neighbors (near_neighbors n p b)
    all_goals cases b <;> simp [leftTwin,vertex,Fin.ext_iff,-Fin.val_eq_zero_iff]
  · have eq : (i,b)=rightPort n b := Prod.ext (Fin.ext e) rfl
    rw [eq]
    apply degree_of_neighbors (far_neighbors n p b)
    all_goals cases b <;> simp [rightTwin,vertex,Fin.ext_iff,-Fin.val_eq_zero_iff]
  · have eq : (i,b)=rightTwin n b := Prod.ext (Fin.ext e) rfl
    rw [eq]
    apply degree_of_neighbors (right_neighbors n b)
    all_goals cases b <;> simp [rightTwin,rightPort,vertex,Fin.ext_iff,-Fin.val_eq_zero_iff]
  · change (G n).degree (vertex n i.val ilt b)=3
    apply degree_of_neighbors (middle_neighbors n i.val lo hi b)
    all_goals intro h; have k := congrArg (fun v : V n=>v.1.val) h; simp [vertex] at k <;> omega

#print axioms cubic
end TwinCappedLadder
