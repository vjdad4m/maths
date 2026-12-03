import SteinerCliqueIntersection

namespace MaximumMatchingAugment
open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

@[simp] theorem SteinerArms.swapAB_carrier {x y z : V} (D : SteinerArms G x y z) :
    D.swapAB.carrier = D.carrier := by
  ext v
  change v=D.root ∨ v∈D.B.tailSet ∨ v∈D.A.tailSet ∨ v∈D.C.tailSet ↔
    v=D.root ∨ v∈D.A.tailSet ∨ v∈D.B.tailSet ∨ v∈D.C.tailSet
  tauto

@[simp] theorem SteinerArms.swapAC_carrier {x y z : V} (D : SteinerArms G x y z) :
    D.swapAC.carrier = D.carrier := by
  ext v
  change v=D.root ∨ v∈D.C.tailSet ∨ v∈D.B.tailSet ∨ v∈D.A.tailSet ↔
    v=D.root ∨ v∈D.A.tailSet ∨ v∈D.B.tailSet ∨ v∈D.C.tailSet
  tauto

@[simp] theorem SteinerArms.swapAB_cliqueMeet {x y z : V} (D : SteinerArms G x y z) (S : Finset V) :
    D.swapAB.cliqueMeet S = D.cliqueMeet S := by
  ext v
  simp only [SteinerArms.mem_cliqueMeet,SteinerArms.swapAB_carrier]

@[simp] theorem SteinerArms.swapAC_cliqueMeet {x y z : V} (D : SteinerArms G x y z) (S : Finset V) :
    D.swapAC.cliqueMeet S = D.cliqueMeet S := by
  ext v
  simp only [SteinerArms.mem_cliqueMeet,SteinerArms.swapAC_carrier]

theorem SteinerArms.minimum_cliqueMeet_shallow
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {x y z : V}
    (D : SteinerArms G x y z) (minimum : ∀ T : SteinerArms G x y z,D.length ≤ T.length)
    {S : Finset V} (cl : G.IsClique (S:Set V)) (many : 2 < (D.cliqueMeet S).card) :
    (∀ i, D.A.vertex i∈S → i.val ≤ 1) ∧
    (∀ i, D.B.vertex i∈S → i.val ≤ 1) ∧
    (∀ i, D.C.vertex i∈S → i.val ≤ 1) := by
  refine ⟨?_,?_,?_⟩
  · intro i h
    by_contra! q
    exact (not_le_of_gt many) (D.minimum_deep_first_cliqueMeet_le_two minimum cl q h)
  · intro i h
    by_contra! q
    have e := D.swapAB.minimum_deep_first_cliqueMeet_le_two
      (fun T=>by simpa only [SteinerArms.swapAB_length] using minimum T.swapAB) cl q h
    rw [SteinerArms.swapAB_cliqueMeet] at e
    exact (not_le_of_gt many) e
  · intro i h
    by_contra! q
    have e := D.swapAC.minimum_deep_first_cliqueMeet_le_two
      (fun T=>by simpa only [SteinerArms.swapAC_length] using minimum T.swapAC) cl q h
    rw [SteinerArms.swapAC_cliqueMeet] at e
    exact (not_le_of_gt many) e

def PathArm.firstIndex {root : V} {n : ℕ} (_ : PathArm G root n) : Fin (n+1) :=
  ⟨min n 1,by omega⟩

def PathArm.first {root : V} {n : ℕ} (A : PathArm G root n) : V :=
  A.vertex A.firstIndex

theorem PathArm.vertex_eq_root_or_first {root : V} {n : ℕ} (A : PathArm G root n)
    (i : Fin (n+1)) (h : i.val ≤ 1) :
    A.vertex i=root ∨ A.vertex i=A.first := by
  by_cases i0 : i.val=0
  · exact Or.inl (congrArg A.vertex (Fin.ext i0) |>.trans A.initial)
  · have eq : i=A.firstIndex := Fin.ext (by
      change i.val=min n 1
      have := i.isLt
      omega)
    exact Or.inr (congrArg A.vertex eq)

theorem PathArm.first_mem_tail_of_ne_root {root : V} {n : ℕ} (A : PathArm G root n)
    (h : A.first≠root) : A.first∈A.tailSet := by
  refine ⟨A.firstIndex,?_,rfl⟩
  by_contra q
  change ¬ (0 < min n 1) at q
  have eq : A.firstIndex=0 := Fin.ext (by change min n 1=0; omega)
  exact h ((congrArg A.vertex eq).trans A.initial)

theorem SteinerArms.minimum_cliqueMeet_subset_firsts [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {x y z : V} (D : SteinerArms G x y z) (minimum : ∀ T : SteinerArms G x y z,D.length ≤ T.length)
    {S : Finset V} (cl : G.IsClique (S:Set V)) (many : 2 < (D.cliqueMeet S).card) :
    D.cliqueMeet S ⊆ {D.root,D.A.first,D.B.first,D.C.first} := by
  obtain ⟨A,B,C⟩ := D.minimum_cliqueMeet_shallow minimum cl many
  intro v hv
  obtain ⟨sv,cv⟩ := (D.mem_cliqueMeet S v).mp hv
  rcases cv with e|e|e|e
  · simp [e]
  · obtain ⟨i,_,e⟩ := e
    have s : D.A.vertex i∈S := by rwa [e]
    rcases D.A.vertex_eq_root_or_first i (A i s) with e'|e'
    all_goals simp [←e,e']
  · obtain ⟨i,_,e⟩ := e
    have s : D.B.vertex i∈S := by rwa [e]
    rcases D.B.vertex_eq_root_or_first i (B i s) with e'|e'
    all_goals simp [←e,e']
  · obtain ⟨i,_,e⟩ := e
    have s : D.C.vertex i∈S := by rwa [e]
    rcases D.C.vertex_eq_root_or_first i (C i s) with e'|e'
    all_goals simp [←e,e']

#print axioms SteinerArms.minimum_cliqueMeet_subset_firsts
end MaximumMatchingAugment
