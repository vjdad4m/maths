import SteinerArmEdgeCount

namespace MaximumMatchingAugment
open SimpleGraph Finset
open scoped Sym2

variable {V : Type*}

def PathArm.mapLE {G H : SimpleGraph V} (le : G≤H) {root : V} {n : ℕ}
    (A : PathArm G root n) : PathArm H root n :=
  ⟨A.vertex,A.initial,fun _ _ h=>le (A.step _ _ h)⟩

def SteinerArms.mapLE {G H : SimpleGraph V} (le : G≤H) {x y z : V}
    (D : SteinerArms G x y z) : SteinerArms H x y z :=
  ⟨D.root,D.a,D.b,D.c,D.A.mapLE le,D.B.mapLE le,D.C.mapLE le,
   D.x_eq,D.y_eq,D.z_eq,D.ab,D.ac,D.bc⟩

@[simp] theorem SteinerArms.mapLE_length {G H : SimpleGraph V} (le : G≤H) {x y z : V}
    (D : SteinerArms G x y z) : (D.mapLE le).length=D.length := rfl

variable [DecidableEq V]

def restrictEdges (G : SimpleGraph V) (E : Finset (Sym2 V)) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ s(a,b)∈E
  symm := ⟨fun _ _ ⟨h,e⟩=>⟨h.symm,by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ h=>G.loopless.irrefl _ h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V)) :
    DecidableRel (restrictEdges G E).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj a b ∧ s(a,b)∈E))

omit [DecidableEq V] in
theorem restrictEdges_le (G : SimpleGraph V) (E : Finset (Sym2 V)) : restrictEdges G E≤G :=
  fun _ _ h=>h.1

theorem restrictEdges_mem [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) : (restrictEdges G E).edgeFinset ⊆ E := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b => exact ((restrictEdges G E).mem_edgeFinset.mp he).2

theorem steiner_le_of_restrictEdges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) {x y z : V} (xy : (restrictEdges G E).Reachable x y)
    (zx : (restrictEdges G E).Reachable z x) :
    ∃ T : SteinerArms G x y z,T.length≤E.card := by
  obtain ⟨T⟩ := steiner_arms_exists_of_reachable xy zx
  refine ⟨T.mapLE (restrictEdges_le G E),?_⟩
  rw [SteinerArms.mapLE_length]
  exact T.length_le_edge_count.trans (card_le_card (restrictEdges_mem G E))

omit [DecidableEq V] in
theorem PathArm.restrict_step {G : SimpleGraph V} {root : V} {n : ℕ} (A : PathArm G root n)
    (E : Finset (Sym2 V)) (i : Fin n) (e : A.edgeAt i∈E) :
    (restrictEdges G E).Adj (A.vertex (A.low i)) (A.vertex (A.high i)) :=
  ⟨A.step _ _ rfl,e⟩

omit [DecidableEq V] in
theorem PathArm.restrict_prefix_reach {G : SimpleGraph V} {root : V} {n : ℕ} (A : PathArm G root n)
    (E : Finset (Sym2 V)) (i : Fin (n+1)) (h : ∀ j : Fin n,j.val < i.val → A.edgeAt j∈E) :
    (restrictEdges G E).Reachable root (A.vertex i) := by
  induction e : i.val using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases q : i.val=0
    · have eq : i=0 := Fin.ext q
      rw [eq,A.initial]
    · let j : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
      have jlt : j.val< i.val := by dsimp [j]; omega
      have f := A.restrict_step E j (h j jlt)
      have ej : A.high j=i := Fin.ext (by change j.val+1=i.val; dsimp [j]; omega)
      rw [ej] at f
      have pre : (restrictEdges G E).Reachable root (A.vertex (A.low j)) := by
        apply ih (A.low j).val (by change j.val<k; omega) (A.low j)
        · intro t ht
          exact h t (by change t.val < j.val at ht; omega)
        · rfl
      exact pre.trans f.reachable

omit [DecidableEq V] in
theorem PathArm.restrict_suffix_reach {G : SimpleGraph V} {root : V} {n : ℕ} (A : PathArm G root n)
    (E : Finset (Sym2 V)) (i : Fin (n+1)) (h : ∀ j : Fin n, i.val ≤ j.val → A.edgeAt j∈E) :
    (restrictEdges G E).Reachable (A.vertex i) A.tip := by
  induction e : n-i.val using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases q : i.val=n
    · have eq : i=Fin.last n := Fin.ext q
      rw [eq]
      exact .rfl
    · let j : Fin n := ⟨i.val,by have := i.isLt; omega⟩
      have f := A.restrict_step E j (h j le_rfl)
      have ej : A.low j=i := Fin.ext rfl
      rw [ej] at f
      have su : (restrictEdges G E).Reachable (A.vertex (A.high j)) A.tip := by
        apply ih (n-(A.high j).val) (by change n-(i.val+1)<k; have := i.isLt; omega) (A.high j)
        · intro t ht
          exact h t (by change i.val+1 ≤ t.val at ht; omega)
        · rfl
      exact f.reachable.trans su

#print axioms steiner_le_of_restrictEdges
#print axioms PathArm.restrict_suffix_reach
end MaximumMatchingAugment
