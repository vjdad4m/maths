import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace MaximumMatchingAugment.CubicPortFamily
open SimpleGraph Finset
set_option linter.unusedSimpArgs false

abbrev W := Fin 6
abbrev I (k : ℕ) := Fin (k+3)
abbrev V (k : ℕ) := I k × W

def oriented (a b : W) : Prop :=
  (a=0 ∧ b=1) ∨ (a=1 ∧ (b=2 ∨ b=3)) ∨
    ((a=2 ∨ a=3) ∧ (b=4 ∨ b=5)) ∨ (a=4 ∧ b=5)
instance (a b : W) : Decidable (oriented a b) := by unfold oriented; infer_instance

def localGraph : SimpleGraph W where
  Adj a b := oriented a b ∨ oriented b a
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel localGraph.Adj := fun a b=>show Decidable (oriented a b ∨ oriented b a) by infer_instance

def E (a b : V k) : Prop :=
  (a.1=b.1 ∧ localGraph.Adj a.2 b.2) ∨
  (a.2=0 ∧ b.2=0 ∧ (cycleGraph (k+3)).Adj a.1 b.1)
instance (a b : V k) : Decidable (E a b) := by unfold E; infer_instance

def graph (k : ℕ) : SimpleGraph (V k) where
  Adj := E
  symm := ⟨fun _ _ h=>h.elim (fun q=>Or.inl ⟨q.1.symm,q.2.symm⟩)
    (fun q=>Or.inr ⟨q.2.1,q.1,q.2.2.symm⟩)⟩
  loopless := ⟨fun _ h=>h.elim (fun q=>q.2.ne rfl) (fun q=>q.2.2.ne rfl)⟩

instance (k : ℕ) : DecidableRel (graph k).Adj := inferInstanceAs (DecidableRel E)

def atIndex (i : I k) : W ↪ V k :=
  ⟨fun a=>(i,a),fun _ _ e=>congrArg Prod.snd e⟩
def atCore (k : ℕ) : I k ↪ V k :=
  ⟨fun i=>(i,0),fun _ _ e=>congrArg Prod.fst e⟩

private theorem local_counts : ∀ a : W,localGraph.degree a=if a=0 then 1 else 3 := by decide

private theorem neighbor_decompose (k : ℕ) (a : V k) :
    (graph k).neighborFinset a =
      (localGraph.neighborFinset a.2).map (atIndex a.1) ∪
      (if a.2=0 then ((cycleGraph (k+3)).neighborFinset a.1).map (atCore k) else ∅) := by
  ext ⟨b,v⟩
  rw [mem_neighborFinset,mem_union]
  have L : (b,v)∈(localGraph.neighborFinset a.2).map (atIndex a.1) ↔
      a.1=b ∧ localGraph.Adj a.2 v := by
    constructor
    · intro h
      obtain ⟨w,hw,eq⟩ := mem_map.mp h
      change (a.1,w)=(b,v) at eq
      obtain rfl := (Prod.ext_iff.mp eq).2
      exact ⟨(Prod.ext_iff.mp eq).1,(localGraph.mem_neighborFinset _ _).mp hw⟩
    · rintro ⟨h,ad⟩
      exact mem_map.mpr ⟨v,(localGraph.mem_neighborFinset _ _).mpr ad,Prod.ext h rfl⟩
  have R : (b,v)∈(if a.2=0 then ((cycleGraph (k+3)).neighborFinset a.1).map (atCore k) else ∅) ↔
      a.2=0 ∧ v=0 ∧ (cycleGraph (k+3)).Adj a.1 b := by
    by_cases h : a.2=0
    · rw [if_pos h]
      constructor
      · intro p
        obtain ⟨c,hc,eq⟩ := mem_map.mp p
        change (c,0)=(b,v) at eq
        obtain ⟨e₁,e₂⟩ := Prod.ext_iff.mp eq
        change c=b at e₁
        subst c
        exact ⟨h,e₂.symm,((cycleGraph (k+3)).mem_neighborFinset _ _).mp hc⟩
      · rintro ⟨_,rfl,e⟩
        exact mem_map.mpr ⟨b,((cycleGraph (k+3)).mem_neighborFinset _ _).mpr e,rfl⟩
    · simp [h]
  rw [L,R]
  rfl

theorem cubic (k : ℕ) : (graph k).IsRegularOfDegree 3 := by
  intro a
  let A := (localGraph.neighborFinset a.2).map (atIndex a.1)
  let B := if a.2=0 then ((cycleGraph (k+3)).neighborFinset a.1).map (atCore k) else ∅
  have dis : Disjoint A B := by
    by_cases h : a.2=0
    · apply Finset.disjoint_left.mpr
      intro z hz hb
      obtain ⟨b,bp,eq⟩ := mem_map.mp hz
      have hb' : z∈((cycleGraph (k+3)).neighborFinset a.1).map (atCore k) := by simpa [B,h] using hb
      obtain ⟨c,cp,ce⟩ := mem_map.mp hb'
      change (a.1,b)=z at eq
      change (c,0)=z at ce
      have E := eq.trans ce.symm
      exact (((cycleGraph (k+3)).mem_neighborFinset _ _).mp cp).ne ((Prod.ext_iff.mp E).1)
    · simp [B,h]
  rw [←card_neighborFinset_eq_degree,neighbor_decompose]
  change (A∪B).card=3
  rw [card_union_of_disjoint dis]
  unfold A B
  rw [card_map,card_neighborFinset_eq_degree,local_counts]
  by_cases h : a.2=0
  · simp [h,cycleGraph_degree_three_le]
  · simp [h]

private def parent : W→W := ![0,0,1,1,2,2]
private theorem parent_data : ∀ a : W,a≠0 → localGraph.Adj a (parent a) ∧ (parent a).val<a.val := by decide

private theorem reach_core (i : I k) (a : W) : (graph k).Reachable (i,a) (i,0) := by
  by_cases h : a=0
  · subst a
    exact .rfl
  · have R := parent_data a h
    have e : (graph k).Adj (i,a) (i,parent a) := Or.inl ⟨rfl,R.1⟩
    exact e.reachable.trans (reach_core i (parent a))
termination_by a.val
decreasing_by exact (parent_data a h).2

private theorem core_walk {i j : I k} (p : (cycleGraph (k+3)).Walk i j) :
    (graph k).Reachable (i,0) (j,0) := by
  induction p with
  | nil => exact .rfl
  | @cons i w j e p ih =>
    have h : (graph k).Adj (i,0) (w,0) := Or.inr ⟨rfl,rfl,e⟩
    exact h.reachable.trans ih

theorem connected (k : ℕ) : (graph k).Connected := by
  refine ⟨fun a b=>?_⟩
  obtain ⟨p⟩ := cycleGraph_connected (n:=k+2) a.1 b.1
  exact (reach_core a.1 a.2).trans ((core_walk p).trans (reach_core b.1 b.2).symm)

#print axioms cubic
#print axioms connected
end MaximumMatchingAugment.CubicPortFamily
