import TriangleFreeTriameter
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A complete heap tree on labels 1 through 4m−1. -/
namespace HeapPower
open Finset SimpleGraph
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
abbrev V (m : ℕ) := Fin (4*m-1)

def label {m : ℕ} (v : V m) : ℕ := v.val+1

theorem label_pos {m : ℕ} (v : V m) : 0<label v := by unfold label; omega
theorem label_cap {m : ℕ} (v : V m) : label v<4*m := by
  have l := v.isLt
  unfold label
  omega
theorem label_inj {m : ℕ} : Function.Injective (@label m) := by
  intro a b e
  unfold label at e
  exact Fin.ext (by omega)

def atLabel {m : ℕ} (x : ℕ) (pos : 0<x) (cap : x<4*m) : V m := ⟨x-1,by omega⟩

@[simp] theorem label_atLabel {m x : ℕ} {hp : 0<x} {hl : x<4*m} :
    label (atLabel (m:=m) x hp hl)=x := by unfold label atLabel; dsimp; omega

def heapAdj {m : ℕ} (u v : V m) : Prop :=
  label u/2=label v ∨ label v/2=label u
instance {m : ℕ} (u v : V m) : Decidable (heapAdj u v) := by unfold heapAdj; infer_instance

def heap (m : ℕ) : SimpleGraph (V m) where
  Adj := heapAdj
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun v h=>by have p := label_pos v; unfold heapAdj at h; omega⟩
instance (m : ℕ) : DecidableRel (heap m).Adj := fun _ _=>inferInstanceAs (Decidable (heapAdj _ _))

theorem adj_iff {m : ℕ} {u v : V m} :
    (heap m).Adj u v ↔ (label u/2=label v ∨ label v=2*label u ∨ label v=2*label u+1) := by
  change (label u/2=label v ∨ label v/2=label u) ↔ _
  omega

def root (m : ℕ) (pos : 0<m) : V m := atLabel 1 (by decide) (by omega)

private theorem walk_to_bound {m : ℕ} (pos : 0<m) (k : ℕ) (v : V m) (size : label v<2^(k+1)) :
    ∃ p : (heap m).Walk (root m pos) v,p.length≤k := by
  induction k generalizing v with
  | zero =>
    have p := label_pos v
    have e : label v=1 := by change label v<2 at size; omega
    have vr : v=root m pos := label_inj (by simpa [root] using e)
    subst v
    exact ⟨.nil,by rfl⟩
  | succ k ih =>
    by_cases one : label v=1
    · have vr : v=root m pos := label_inj (by simpa [root] using one)
      subst v
      exact ⟨.nil,by simp⟩
    · have q := label_pos v
      have lim := label_cap v
      let w : V m := atLabel (label v/2) (by omega) (by omega)
      have eq : label w=label v/2 := label_atLabel
      have ws : label w<2^(k+1) := by
        rw [pow_succ] at size
        omega
      obtain ⟨p,pl⟩ := ih w ws
      have adj : (heap m).Adj w v := Or.inr eq.symm
      refine ⟨p.concat adj,?_⟩
      rw [Walk.length_concat]
      omega

theorem heap_connected {m : ℕ} (pos : 0<m) : (heap m).Connected := by
  letI : Nonempty (V m) := ⟨root m pos⟩
  constructor
  intro a b
  obtain ⟨s,_⟩ := walk_to_bound pos (4*m) a (by
    have h := label_cap a
    have p := (Nat.lt_two_pow_self : 4*m+1<2^(4*m+1))
    omega)
  obtain ⟨t,_⟩ := walk_to_bound pos (4*m) b (by
    have h := label_cap b
    have p := (Nat.lt_two_pow_self : 4*m+1<2^(4*m+1))
    omega)
  exact s.reachable.symm.trans t.reachable

theorem subcubic (m : ℕ) (v : V m) : (heap m).degree v≤3 := by
  let A := (heap m).neighborFinset v
  have cover : A.image label⊆({label v/2,2*label v,2*label v+1}:Finset ℕ) := by
    intro x h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have adj := adj_iff.mp (((heap m).mem_neighborFinset _ _).mp ha)
    simp only [mem_insert,mem_singleton]
    omega
  have h := card_le_card cover
  rw [card_image_of_injective _ label_inj] at h
  exact h.trans ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))

theorem triameter_bound (h : ℕ) :
    TriangleFreeTriameter.triameter (heap (2^h))≤6*(h+1) := by
  have hm : 0<(2:ℕ)^h := Nat.pow_pos (by decide)
  let r := root (2^h) hm
  have to_root (v : V (2^h)) : (heap (2^h)).dist r v≤h+1 := by
    have l := label_cap v
    have e : (2:ℕ)^(h+1+1)=4*2^h := by rw [pow_succ,pow_succ]; omega
    obtain ⟨w,sz⟩ := walk_to_bound hm (h+1) v (by rw [e]; exact l)
    exact (dist_le w).trans sz
  have pair (a b : V (2^h)) : (heap (2^h)).dist a b≤2*(h+1) := by
    have e := (heap_connected hm).dist_triangle (u:=a) (v:=r) (w:=b)
    rw [SimpleGraph.dist_comm (u:=a) (v:=r)] at e
    have p := to_root a
    have q := to_root b
    omega
  unfold TriangleFreeTriameter.triameter
  apply Finset.sup_le
  intro a _
  apply Finset.sup_le
  intro b _
  apply Finset.sup_le
  intro c _
  have p := pair a b
  have q := pair a c
  have s := pair b c
  omega

#print axioms heap_connected
#print axioms subcubic
#print axioms triameter_bound
end HeapPower
