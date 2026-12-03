import TreeCherryPower

namespace MaximumMatchingAugment.EulerianLongTrianglePower
open SimpleGraph Finset
open scoped Sym2
open MaximumMatchingAugment.TreeCherryZeroForcing (Observed power)

abbrev V := Fin 21

def left (i : Fin 7) : V := ⟨7+2*i.val,by have := i.isLt; omega⟩
def right (i : Fin 7) : V := ⟨8+2*i.val,by have := i.isLt; omega⟩
def center (i : Fin 7) : V := ⟨i.val,by have := i.isLt; omega⟩
def patch (i : Fin 7) : Finset V := {center i,left i,right i}
def pair (i : Fin 7) : Finset V := {left i,right i}

def nextCore (a b : V) : Prop := a.val < 7 ∧ b.val < 7 ∧
  (a.val+1=b.val ∨ b.val+1=a.val ∨ (a.val=0 ∧ b.val=6) ∨ (b.val=0 ∧ a.val=6))
def E (a b : V) : Prop := a≠b ∧
  (nextCore a b ∨ ∃ i : Fin 7,a∈patch i ∧ b∈patch i)
instance (a b : V) : Decidable (E a b) := by unfold E nextCore; infer_instance

private theorem nextCore_symm {a b : V} (q : nextCore a b) : nextCore b a := by
  refine ⟨q.2.1,q.1,?_⟩
  rcases q.2.2 with z|z|z|z
  · exact Or.inr (Or.inl z)
  · exact Or.inl z
  · exact Or.inr (Or.inr (Or.inr z))
  · exact Or.inr (Or.inr (Or.inl z))

def graph : SimpleGraph V where
  Adj := E
  symm := ⟨fun _ _ h=>⟨h.1.symm,h.2.elim
    (fun q=>Or.inl (nextCore_symm q)) (fun ⟨i,x,y⟩=>Or.inr ⟨i,y,x⟩)⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel E)

private theorem to_earlier (a : V) : a=0 ∨ ∃ b : V, b.val<a.val ∧ graph.Adj a b := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr ⟨0,by decide,by decide⟩
  · exact Or.inr ⟨1,by decide,by decide⟩
  · exact Or.inr ⟨2,by decide,by decide⟩
  · exact Or.inr ⟨3,by decide,by decide⟩
  · exact Or.inr ⟨4,by decide,by decide⟩
  · exact Or.inr ⟨5,by decide,by decide⟩
  · exact Or.inr ⟨0,by decide,by decide⟩
  · exact Or.inr ⟨0,by decide,by decide⟩
  · exact Or.inr ⟨1,by decide,by decide⟩
  · exact Or.inr ⟨1,by decide,by decide⟩
  · exact Or.inr ⟨2,by decide,by decide⟩
  · exact Or.inr ⟨2,by decide,by decide⟩
  · exact Or.inr ⟨3,by decide,by decide⟩
  · exact Or.inr ⟨3,by decide,by decide⟩
  · exact Or.inr ⟨4,by decide,by decide⟩
  · exact Or.inr ⟨4,by decide,by decide⟩
  · exact Or.inr ⟨5,by decide,by decide⟩
  · exact Or.inr ⟨5,by decide,by decide⟩
  · exact Or.inr ⟨6,by decide,by decide⟩
  · exact Or.inr ⟨6,by decide,by decide⟩

private theorem reach_zero (a : V) : graph.Reachable a 0 := by
  rcases to_earlier a with rfl|⟨b,h,e⟩
  · exact .rfl
  · exact e.reachable.trans (reach_zero b)
termination_by a.val

theorem connected : graph.Connected :=
  ⟨fun a b=>(reach_zero a).trans (reach_zero b).symm⟩

theorem even_degrees : ∀ v, Even (graph.degree v) := by decide
theorem max_degree : graph.maxDegree=4 := by decide

def tour : graph.Walk 0 0 :=
  .cons (show graph.Adj 0 7 by decide)
  (.cons (show graph.Adj 7 8 by decide)
  (.cons (show graph.Adj 8 0 by decide)
  (.cons (show graph.Adj 0 1 by decide)
  (.cons (show graph.Adj 1 9 by decide)
  (.cons (show graph.Adj 9 10 by decide)
  (.cons (show graph.Adj 10 1 by decide)
  (.cons (show graph.Adj 1 2 by decide)
  (.cons (show graph.Adj 2 11 by decide)
  (.cons (show graph.Adj 11 12 by decide)
  (.cons (show graph.Adj 12 2 by decide)
  (.cons (show graph.Adj 2 3 by decide)
  (.cons (show graph.Adj 3 13 by decide)
  (.cons (show graph.Adj 13 14 by decide)
  (.cons (show graph.Adj 14 3 by decide)
  (.cons (show graph.Adj 3 4 by decide)
  (.cons (show graph.Adj 4 15 by decide)
  (.cons (show graph.Adj 15 16 by decide)
  (.cons (show graph.Adj 16 4 by decide)
  (.cons (show graph.Adj 4 5 by decide)
  (.cons (show graph.Adj 5 17 by decide)
  (.cons (show graph.Adj 17 18 by decide)
  (.cons (show graph.Adj 18 5 by decide)
  (.cons (show graph.Adj 5 6 by decide)
  (.cons (show graph.Adj 6 19 by decide)
  (.cons (show graph.Adj 19 20 by decide)
  (.cons (show graph.Adj 20 6 by decide)
  (.cons (show graph.Adj 6 0 by decide)
  (.nil))))))))))))))))))))))))))))

theorem euler_circuit (a : V) : ∀ b,graph.Adj a b → tour.edges.count s(a,b)=1 := by
  fin_cases a <;> decide

private theorem left_ngb : ∀ i w,graph.Adj (left i) w ↔ w=center i ∨ w=right i := by decide
private theorem right_ngb : ∀ i w,graph.Adj (right i) w ↔ w=center i ∨ w=left i := by decide
private theorem patch_disjoint : ∀ i j,i≠j → Disjoint (patch i) (patch j) := by decide
private theorem left_right : ∀ i,left i≠right i := by decide

private theorem no_observation {S : Finset V} (i : Fin 7) (out : Disjoint S (patch i))
    {v : V} (o : Observed graph S v) : v∉pair i := by
  induction o with
  | @root a ha =>
    exact fun hb=>disjoint_left.mp out ha (mem_insert_of_mem hb)
  | @neighbor a b hb e =>
    intro h
    rcases (show a=left i ∨ a=right i by simpa [pair] using h) with rfl|rfl
    · rcases (left_ngb i b).mp e with rfl|rfl <;> exact disjoint_left.mp out hb (by simp [patch])
    · rcases (right_ngb i b).mp e with rfl|rfl <;> exact disjoint_left.mp out hb (by simp [patch])
  | @force a b e ob all ihb ih =>
    intro h
    rcases (show a=left i ∨ a=right i by simpa [pair] using h) with rfl|rfl
    · rcases (left_ngb i b).mp e with rfl|rfl
      · exact ih (right i) ((right_ngb i (center i)).mpr (Or.inl rfl)).symm
          (left_right i).symm (by simp [pair])
      · exact ihb (by simp [pair])
    · rcases (right_ngb i b).mp e with rfl|rfl
      · exact ih (left i) ((left_ngb i (center i)).mpr (Or.inl rfl)).symm
          (left_right i) (by simp [pair])
      · exact ihb (by simp [pair])

theorem power_lower : 7≤power graph := by
  classical
  have ex : {n | ∃ S : Finset V, n=S.card ∧ ∀ v,Observed graph S v}.Nonempty :=
    ⟨_,univ,rfl,fun _=>Observed.root (mem_univ _)⟩
  obtain ⟨S,hs,h⟩ := Nat.sInf_mem ex
  have hit (i : Fin 7) : ∃ v∈S,v∈patch i := by
    by_contra! h'
    have av : Disjoint S (patch i) := disjoint_left.mpr h'
    exact no_observation i av (h (left i)) (by simp [pair])
  choose a seedMem ac using hit
  let f (i : Fin 7) : S := ⟨a i,seedMem i⟩
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have q : a i=a j := congrArg Subtype.val e
    exact disjoint_left.mp (patch_disjoint i j ne) (ac i) (by rw [q]; exact ac j)
  have size := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin,Fintype.card_coe] at size
  unfold power
  rw [hs]
  exact size

def centers : Finset V := {0,1,2,3,4,5,6}
private theorem dominates : ∀ v : V,v∈centers ∨ ∃ w∈centers,graph.Adj v w := by decide

theorem power_exact : power graph=7 := by
  apply le_antisymm _ power_lower
  have q : ∀ v,Observed graph centers v := by
    intro v
    rcases dominates v with h|⟨w,hw,e⟩
    · exact .root h
    · exact .neighbor hw e
  have n : centers.card=7 := by decide
  exact Nat.sInf_le ⟨centers,n.symm,q⟩

theorem row5130_counterexample :
    graph.Connected ∧ (∀ v,Even (graph.degree v)) ∧ graph.maxDegree < power graph := by
  refine ⟨connected,even_degrees,?_⟩
  rw [max_degree,power_exact]
  decide

#print axioms euler_circuit
#print axioms row5130_counterexample
end MaximumMatchingAugment.EulerianLongTrianglePower
