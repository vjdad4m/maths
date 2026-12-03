import MinimalSteinerArms

namespace MaximumMatchingAugment
open SimpleGraph Finset
open scoped Sym2

variable {V : Type*} {G : SimpleGraph V}

def PathArm.low {root : V} {n : ℕ} (_ : PathArm G root n) (i : Fin n) : Fin (n+1) :=
  ⟨i.val,by have := i.isLt; omega⟩
def PathArm.high {root : V} {n : ℕ} (_ : PathArm G root n) (i : Fin n) : Fin (n+1) :=
  ⟨i.val+1,by have := i.isLt; omega⟩

def PathArm.edgeAt {root : V} {n : ℕ} (A : PathArm G root n) (i : Fin n) : Sym2 V :=
  s(A.vertex (A.low i),A.vertex (A.high i))

theorem PathArm.edgeAt_inj {root : V} {n : ℕ} (A : PathArm G root n) :
    Function.Injective A.edgeAt := by
  intro i j h
  change s(A.vertex (A.low i),A.vertex (A.high i))=
    s(A.vertex (A.low j),A.vertex (A.high j)) at h
  rw [Sym2.mk_eq_mk_iff (p := (A.vertex (A.low i),A.vertex (A.high i)))
    (q := (A.vertex (A.low j),A.vertex (A.high j)))] at h
  simp only [Prod.ext_iff,Prod.swap_prod_mk] at h
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · have u := congrArg Fin.val (A.vertex.injective l)
    exact Fin.ext u
  · have hl := congrArg Fin.val (A.vertex.injective l)
    have hr := congrArg Fin.val (A.vertex.injective r)
    dsimp [PathArm.low,PathArm.high] at hl hr
    omega

private theorem PathArm.edgeAt_ne_of_disjoint {root : V} {a b : ℕ}
    (A : PathArm G root a) (B : PathArm G root b) (h : Disjoint A.tailSet B.tailSet)
    (i : Fin a) (j : Fin b) : A.edgeAt i≠B.edgeAt j := by
  intro e
  have high (u : Fin a) : A.vertex (A.high u)∈A.tailSet := ⟨_,by
    change 0 < u.val+1; omega,rfl⟩
  have highB (u : Fin b) : B.vertex (B.high u)∈B.tailSet := ⟨_,by
    change 0 < u.val+1; omega,rfl⟩
  change s(A.vertex (A.low i),A.vertex (A.high i))=
    s(B.vertex (B.low j),B.vertex (B.high j)) at e
  rw [Sym2.mk_eq_mk_iff (p := (A.vertex (A.low i),A.vertex (A.high i)))
    (q := (B.vertex (B.low j),B.vertex (B.high j)))] at e
  simp only [Prod.ext_iff,Prod.swap_prod_mk] at e
  rcases e with ⟨_,r⟩|⟨_,r⟩
  · exact Set.disjoint_left.mp h (high i) (r.symm ▸ highB j)
  · by_cases j0 : j.val=0
    · have l : B.low j=0 := Fin.ext j0
      rw [l,B.initial] at r
      have h := high i
      rw [r] at h
      exact A.root_not_tail h
    · have hlow : B.vertex (B.low j)∈B.tailSet := ⟨B.low j,by
        change 0 < j.val; omega,rfl⟩
      rw [←r] at hlow
      exact Set.disjoint_left.mp h (high i) hlow

theorem SteinerArms.length_le_edge_count [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {x y z : V} (D : SteinerArms G x y z) : D.length≤G.edgeFinset.card := by
  classical
  let f : Fin D.a ⊕ Fin D.b ⊕ Fin D.c → Sym2 V :=
    Sum.elim D.A.edgeAt (Sum.elim D.B.edgeAt D.C.edgeAt)
  have f_inj : Function.Injective f := by
    intro i j h
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (D.A.edgeAt_inj h)
    · rcases j with j|j
      · exact (D.A.edgeAt_ne_of_disjoint D.B D.ab i j h).elim
      · exact (D.A.edgeAt_ne_of_disjoint D.C D.ac i j h).elim
    · rcases i with i|i
      · exact (D.A.edgeAt_ne_of_disjoint D.B D.ab j i h.symm).elim
      · exact (D.A.edgeAt_ne_of_disjoint D.C D.ac j i h.symm).elim
    · rcases i with i|i <;> rcases j with j|j
      · exact congrArg (fun q=>Sum.inr (Sum.inl q)) (D.B.edgeAt_inj h)
      · exact (D.B.edgeAt_ne_of_disjoint D.C D.bc i j h).elim
      · exact (D.B.edgeAt_ne_of_disjoint D.C D.bc j i h.symm).elim
      · exact congrArg (fun q=>Sum.inr (Sum.inr q)) (D.C.edgeAt_inj h)
  have in_graph {root : V} {n : ℕ} (A : PathArm G root n) (i : Fin n) :
      A.edgeAt i∈G.edgeFinset := G.mem_edgeFinset.mpr (A.step _ _ rfl)
  let F (i : Fin D.a ⊕ Fin D.b ⊕ Fin D.c) : G.edgeFinset := ⟨f i, by
    rcases i with i|i
    · exact in_graph D.A i
    · rcases i with i|i
      · exact in_graph D.B i
      · exact in_graph D.C i⟩
  have cap := Fintype.card_le_of_injective F (fun a b e=>f_inj (congrArg Subtype.val e))
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] at cap
  unfold SteinerArms.length
  omega

#print axioms SteinerArms.length_le_edge_count
end MaximumMatchingAugment
