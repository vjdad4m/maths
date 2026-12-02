import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-! A path of scaffold triangles, each linked by a bridge to a private pendant
triangle. The two unlinked pendant vertices form a true-twin fort. -/
namespace BurningForts
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
abbrev V (m : ℕ) := Fin m × Fin 6
private def mask : Fin 6 → ℕ := ![6,5,11,52,40,24]
def localAdj (a b : Fin 6) : Prop := (mask a).testBit b.val=true
instance : DecidableRel localAdj := fun a b => inferInstanceAs (Decidable ((mask a).testBit b.val=true))

def adj {m : ℕ} (a b : V m) : Prop :=
  (a.1=b.1 ∧ localAdj a.2 b.2) ∨
    (a.1.val+1=b.1.val ∧ a.2=1 ∧ b.2=0) ∨ (b.1.val+1=a.1.val ∧ a.2=0 ∧ b.2=1)
instance {m : ℕ} : DecidableRel (@adj m) := fun a b => by unfold adj; infer_instance

private theorem local_symm : ∀ a b,localAdj a b→localAdj b a := by decide
private theorem local_loop : ∀ a,¬localAdj a a := by decide
def G (m : ℕ) : SimpleGraph (V m) where
  Adj := adj
  symm := ⟨by
    rintro a b (⟨h,e⟩|⟨h,e,f⟩|⟨h,e,f⟩)
    · exact Or.inl ⟨h.symm,local_symm _ _ e⟩
    · exact Or.inr (Or.inr ⟨h,f,e⟩)
    · exact Or.inr (Or.inl ⟨h,f,e⟩)⟩
  loopless := ⟨by
    rintro a (⟨_,h⟩|⟨h,_⟩|⟨h,_⟩)
    · exact local_loop _ h
    · omega
    · omega⟩
instance {m : ℕ} : DecidableRel (G m).Adj := inferInstanceAs (DecidableRel (@adj m))

theorem inside {m : ℕ} (i : Fin m) {a b : Fin 6} (e : localAdj a b) :
    (G m).Adj (i,a) (i,b) := Or.inl ⟨rfl,e⟩
theorem advance {m : ℕ} {i j : Fin m} (h : i.val+1=j.val) :
    (G m).Adj (i,1) (j,0) := Or.inr (Or.inl ⟨h,rfl,rfl⟩)

theorem local_path {m : ℕ} (i : Fin m) (a : Fin 6) :
    ∃ p : (G m).Walk (i,a) (i,0),p.length≤3 := by
  let e (x y : Fin 6) (h : localAdj x y) : (G m).Adj (i,x) (i,y) := inside i h
  fin_cases a
  · exact ⟨.nil,by simp [Walk.length]⟩
  · exact ⟨.cons (e 1 0 (by decide)) .nil,by simp [Walk.length]⟩
  · exact ⟨.cons (e 2 0 (by decide)) .nil,by simp [Walk.length]⟩
  · exact ⟨.cons (e 3 2 (by decide)) (.cons (e 2 0 (by decide)) .nil),by simp [Walk.length]⟩
  · exact ⟨.cons (e 4 3 (by decide)) (.cons (e 3 2 (by decide)) (.cons (e 2 0 (by decide)) .nil)),by simp [Walk.length]⟩
  · exact ⟨.cons (e 5 3 (by decide)) (.cons (e 3 2 (by decide)) (.cons (e 2 0 (by decide)) .nil)),by simp [Walk.length]⟩

private theorem forward_path {m : ℕ} (d : ℕ) (i j : Fin m) (e : j.val=i.val+d) :
    ∃ p : (G m).Walk (i,0) (j,0),p.length≤2*d := by
  induction d generalizing i j with
  | zero =>
    have h : i=j := Fin.ext (by omega)
    subst j
    exact ⟨.nil,by simp [Walk.length]⟩
  | succ d ih =>
    let z : Fin m := ⟨i.val+1,by have := j.isLt; omega⟩
    obtain ⟨p,hp⟩ := ih z j (by change j.val=i.val+1+d; omega)
    refine ⟨.cons (inside i (by decide : localAdj 0 1)) (.cons (advance (j:=z) rfl) p),?_⟩
    simp only [Walk.length_cons]
    omega

theorem anchor_path {m : ℕ} (i j : Fin m) :
    ∃ p : (G m).Walk (i,0) (j,0),p.length≤2*((i.val-j.val)+(j.val-i.val)) := by
  by_cases h : i.val≤j.val
  · obtain ⟨p,L⟩ := forward_path (j.val-i.val) i j (by omega)
    exact ⟨p,by omega⟩
  · obtain ⟨p,L⟩ := forward_path (i.val-j.val) j i (by omega)
    refine ⟨p.reverse,?_⟩
    rw [Walk.length_reverse]
    omega

theorem conn {m : ℕ} (pos : 0<m) : (G m).Connected := by
  refine @SimpleGraph.Connected.mk _ (G m) ?_ ⟨(⟨0,pos⟩,0)⟩
  rintro ⟨i,a⟩ ⟨j,b⟩
  obtain ⟨p,_⟩ := local_path i a
  obtain ⟨q,_⟩ := anchor_path i j
  obtain ⟨r,_⟩ := local_path j b
  exact p.reachable.trans (q.reachable.trans r.reachable.symm)

theorem center_bound {m : ℕ} (i j : Fin m) (a : Fin 6) :
    (G m).dist (i,a) (j,0)≤2*((i.val-j.val)+(j.val-i.val))+3 := by
  obtain ⟨p,hp⟩ := local_path i a
  obtain ⟨q,hq⟩ := anchor_path i j
  have P := SimpleGraph.dist_le (p.append q)
  rw [Walk.length_append] at P
  omega

theorem anchor_lower {m : ℕ} {i j : Fin m} :
    2*(j.val-i.val)≤(G m).dist (i,0) (j,0) := by
  let h (p : V m) : ℕ := 2*p.1.val+(if p.2=0 then 0 else 1)
  have step (a b : V m) (e : (G m).Adj a b) : h b≤h a+1 := by
    rcases e with ⟨E,_⟩|⟨E,A,B⟩|⟨E,A,B⟩
    · unfold h; rw [E]
      split <;> split <;> omega
    · unfold h; rw [A,B]
      simp; omega
    · unfold h; rw [A,B]
      simp; omega
  have walk {a b : V m} (p : (G m).Walk a b) : h b≤h a+p.length := by
    induction p with
    | nil => simp
    | @cons a b c e p ih =>
      have P := step a b e
      simp only [Walk.length_cons]
      omega
  have pos : 0<m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  obtain ⟨p,hp⟩ := (conn pos).exists_walk_length_eq_dist (i,0) (j,0)
  have P := walk p
  simp [h,hp] at P
  omega

#print axioms conn
#print axioms center_bound
#print axioms anchor_lower
end BurningForts
