import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

/-! A fixed sub-total domination number need not bound total domination,
even if every component is complete bipartite. -/
namespace DisjointBipartiteBudget
open Finset SimpleGraph
abbrev V (t : ℕ) := (Bool ⊕ Fin (2*t)) ⊕ (Fin t × Bool)
abbrev Class (t : ℕ) := Option (Fin t) × Bool

def label {t : ℕ} : V t → Class t
  | .inl (.inl _) => (none,false)
  | .inl (.inr _) => (none,true)
  | .inr (i,b) => (some i,b)

def left {t : ℕ} (a : Bool) : V t := .inl (.inl a)
def right {t : ℕ} (a : Fin (2*t)) : V t := .inl (.inr a)
def small {t : ℕ} (i : Fin t) (b : Bool) : V t := .inr (i,b)

def G (t : ℕ) : SimpleGraph (V t) where
  Adj a b := (label a).1=(label b).1 ∧ (label a).2≠(label b).2
  symm := ⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h=>h.2 rfl⟩
instance (t : ℕ) : DecidableRel (G t).Adj := fun _ _=>inferInstanceAs (Decidable (_ ∧ _))

theorem cograph (t : ℕ) : ∀ a b c d,
    (G t).Adj a b → (G t).Adj b c → (G t).Adj c d →
    ¬(G t).Adj a c → ¬(G t).Adj b d → (G t).Adj a d := by
  intro a b c d ha hb hc _ _
  refine ⟨ha.1.trans (hb.1.trans hc.1),?_⟩
  have P := ha.2
  have Q := hb.2
  have R := hc.2
  cases h₁ : (label a).2 <;> cases h₂ : (label b).2 <;>
    cases h₃ : (label c).2 <;> cases h₄ : (label d).2 <;> simp_all

theorem bipartite (t : ℕ) :
    ∃ c : V t→Bool,∀ u v,(G t).Adj u v → c u≠c v :=
  ⟨fun v=>(label v).2,fun _ _ h=>h.2⟩

theorem isolate_free {t : ℕ} (ht : 0<t) (v : V t) : ∃ w,(G t).Adj v w := by
  rcases v with (a|a)|(⟨i,b⟩)
  · exact ⟨right ⟨0,by omega⟩,rfl,by simp [label,right]⟩
  · exact ⟨left false,rfl,by simp [label,left]⟩
  · exact ⟨small i (!b),rfl,by cases b <;> simp [label,small]⟩

theorem order_exact (t : ℕ) : Fintype.card (V t)=4*t+2 := by
  simp [Fintype.card_sum,Fintype.card_prod]
  omega

private theorem left_neighbors {t : ℕ} (b : Bool) :
    (G t).neighborFinset (left b)=(univ : Finset (Fin (2*t))).image right := by
  ext x
  rw [(G t).mem_neighborFinset]
  rcases x with (a|a)|⟨i,c⟩
  · simp [G,label,left,right]
  · simp [G,label,left,right]
  · simp [G,label,left,right]

private theorem right_neighbors {t : ℕ} (a : Fin (2*t)) :
    (G t).neighborFinset (right a)={left false,left true} := by
  ext x
  rw [(G t).mem_neighborFinset]
  rcases x with (b|b)|⟨i,c⟩
  · cases b <;> simp [G,label,left,right]
  · simp [G,label,left,right]
  · simp [G,label,left,right]

private theorem small_neighbors {t : ℕ} (i : Fin t) (b : Bool) :
    (G t).neighborFinset (small i b)={small i (!b)} := by
  ext x
  rw [(G t).mem_neighborFinset]
  rcases x with (a|a)|⟨j,c⟩
  · simp [G,label,small]
  · simp [G,label,small]
  · cases b <;> cases c <;> simp [G,label,small,eq_comm]

theorem left_degree {t : ℕ} (b : Bool) : (G t).degree (left b)=2*t := by
  have h : Function.Injective (@right t) := fun _ _ e=>Sum.inr.inj (Sum.inl.inj e)
  rw [← card_neighborFinset_eq_degree,left_neighbors,
    card_image_of_injective _ h,
    card_univ,Fintype.card_fin]

theorem right_degree {t : ℕ} (a : Fin (2*t)) : (G t).degree (right a)=2 := by
  rw [← card_neighborFinset_eq_degree,right_neighbors]
  exact card_pair (by simp [left])

theorem small_degree {t : ℕ} (i : Fin t) (b : Bool) : (G t).degree (small i b)=1 := by
  rw [← card_neighborFinset_eq_degree,small_neighbors,card_singleton]

theorem degree_bound {t : ℕ} (ht : 0<t) (v : V t) : (G t).degree v≤2*t := by
  rcases v with (a|a)|⟨i,b⟩
  · change (G t).degree (left a)≤_
    rw [left_degree]
  · change (G t).degree (right a)≤_
    rw [right_degree]
    omega
  · change (G t).degree (small i b)≤_
    rw [small_degree]
    omega

def Total {t : ℕ} (S : Finset (V t)) : Prop := ∀ v,∃ w∈S,(G t).Adj v w
def SubTotal {t : ℕ} (S : Finset (V t)) : Prop := Fintype.card (V t)≤∑ v∈S,(G t).degree v

private def flip {t : ℕ} (x : Class t) : Class t := (x.1,!x.2)
private theorem flip_twice {t : ℕ} (x : Class t) : flip (flip x)=x := by
  cases x
  simp [flip]
private theorem adjacency_labels {t : ℕ} {a b : V t} (e : (G t).Adj a b) :
    label b=flip (label a) := by
  apply Prod.ext
  · exact e.1.symm
  · have E := e.2
    change (label b).2 = !(label a).2
    cases A : (label a).2 <;> cases B : (label b).2 <;> simp_all

private def pick {t : ℕ} (ht : 0<t) (x : Class t) : V t :=
  match x with
  | (none,false) => left false
  | (none,true) => right ⟨0,by omega⟩
  | (some i,b) => small i b

private theorem pick_label {t : ℕ} (ht : 0<t) (x : Class t) :
    label (pick ht x)=x := by
  rcases x with ⟨_ | i,b⟩
  · cases b <;> rfl
  · rfl

theorem total_min {t : ℕ} (ht : 0<t) {S : Finset (V t)} (h : Total S) :
    2*t+2≤S.card := by
  have E : S.image label=univ := by
    ext x
    simp only [mem_univ,iff_true]
    obtain ⟨w,hw,ew⟩ := h (pick ht (flip x))
    have L := adjacency_labels ew
    rw [pick_label,flip_twice] at L
    exact mem_image.mpr ⟨w,hw,L⟩
  have H : (S.image label).card≤S.card := card_image_le
  rw [E,card_univ,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_bool] at H
  omega

theorem total_upper {t : ℕ} (ht : 0<t) :
    ∃ S : Finset (V t), S.card=2*t+2 ∧ Total S := by
  let S := (univ : Finset (Class t)).image (pick ht)
  have inj : Function.Injective (pick ht) := by
    intro x y he
    have H := congrArg label he
    simpa only [pick_label] using H
  have sc : S.card=2*t+2 := by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_option,
      Fintype.card_fin,Fintype.card_bool]
    omega
  refine ⟨S,sc,fun v=>?_⟩
  refine ⟨pick ht (flip (label v)),mem_image_of_mem _ (mem_univ _),?_⟩
  change (label v).1=(label (pick ht (flip (label v)))).1 ∧
    (label v).2≠(label (pick ht (flip (label v)))).2
  rw [pick_label]
  simp [flip]

theorem subtotal_min {t : ℕ} (ht : 0<t) {S : Finset (V t)} (h : SubTotal S) :
    3≤S.card := by
  have sum : (∑ v∈S,(G t).degree v)≤S.card*(2*t) := by
    calc
      _ ≤ ∑ _v∈S,2*t := sum_le_sum fun v _=>degree_bound ht v
      _ = _ := by simp
  by_contra hb
  have bound : S.card*(2*t)≤2*(2*t) := Nat.mul_le_mul_right _ (by omega)
  change Fintype.card (V t)≤∑ v∈S,(G t).degree v at h
  rw [order_exact] at h
  omega

theorem subtotal_upper {t : ℕ} (ht : 0<t) :
    ∃ S : Finset (V t), S.card=3 ∧ SubTotal S := by
  let a : Fin (2*t) := ⟨0,by omega⟩
  have h : left false ∉ ({left true,right a}:Finset (V t)) := by simp [left,right]
  have h' : left true ∉ ({right a}:Finset (V t)) := by simp [left,right]
  let S : Finset (V t) := {left false,left true,right a}
  refine ⟨S,?_,?_⟩
  · change (insert (left false) (insert (left true) {right a}) : Finset (V t)).card=3
    rw [card_insert_of_notMem h,card_insert_of_notMem h',card_singleton]
  · unfold SubTotal
    change Fintype.card (V t)≤∑ v∈insert (left false) (insert (left true) {right a}),(G t).degree v
    rw [order_exact,sum_insert h,sum_insert h',sum_singleton,left_degree,left_degree,right_degree]
    omega

theorem normalized_496 {t : ℕ} (ht : 2≤t) :
    (∃ c : V t→Bool,∀ u v,(G t).Adj u v → c u≠c v) ∧
    (∀ a b c d,(G t).Adj a b → (G t).Adj b c → (G t).Adj c d →
      ¬(G t).Adj a c → ¬(G t).Adj b d → (G t).Adj a d) ∧
    (∃ S : Finset (V t),S.card=3 ∧ SubTotal S) ∧
    (∀ S : Finset (V t),SubTotal S → 3≤S.card) ∧
    (∃ S : Finset (V t),S.card=2*t+2 ∧ Total S) ∧
    (∀ S : Finset (V t),Total S → 2*t+2≤S.card) :=
  ⟨bipartite t,cograph t,subtotal_upper (by omega),fun _=>subtotal_min (by omega),
    total_upper (by omega),fun _=>total_min (by omega)⟩

#print axioms normalized_496
end DisjointBipartiteBudget
