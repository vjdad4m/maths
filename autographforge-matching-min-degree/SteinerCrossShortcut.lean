import RestrictedSteinerArms
import SteinerArmShortcut

namespace MaximumMatchingAugment
open SimpleGraph Finset
open scoped Sym2

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V]

def PathArm.suffixEdgeSet {root : V} {n : ℕ} (A : PathArm G root n)
    (i : Fin (n+1)) : Finset (Sym2 V) :=
  (univ : Finset (Fin (n-i.val))).image (fun j=>A.edgeAt ⟨i.val+j.val,by
    have := j.isLt
    omega⟩)

theorem PathArm.suffixEdgeSet_card_le {root : V} {n : ℕ} (A : PathArm G root n)
    (i : Fin (n+1)) : (A.suffixEdgeSet i).card≤n-i.val := by
  unfold PathArm.suffixEdgeSet
  exact card_image_le.trans_eq (by simp)

theorem PathArm.mem_suffixEdgeSet {root : V} {n : ℕ} (A : PathArm G root n)
    (i : Fin (n+1)) (j : Fin n) (h : i.val ≤ j.val) : A.edgeAt j∈A.suffixEdgeSet i := by
  let k : Fin (n-i.val) := ⟨j.val-i.val,by have := j.isLt; omega⟩
  apply mem_image.mpr
  refine ⟨k,mem_univ _,?_⟩
  apply congrArg A.edgeAt
  apply Fin.ext
  change i.val+(j.val-i.val)=j.val
  omega

def PathArm.allEdges {root : V} {n : ℕ} (A : PathArm G root n) : Finset (Sym2 V) :=
  (univ : Finset (Fin n)).image A.edgeAt

theorem PathArm.allEdges_card_le {root : V} {n : ℕ} (A : PathArm G root n) :
    A.allEdges.card≤n := by
  unfold PathArm.allEdges
  exact card_image_le.trans_eq (by simp)

theorem PathArm.mem_allEdges {root : V} {n : ℕ} (A : PathArm G root n) (j : Fin n) :
    A.edgeAt j∈A.allEdges := mem_image.mpr ⟨j,mem_univ _,rfl⟩

/-- An edge joining the first two arms of a shortest three-terminal connection
cannot meet the first arm more than one step from the root. -/
theorem SteinerArms.minimum_cross_first_depth [Fintype V] [DecidableRel G.Adj]
    {x y z : V} (D : SteinerArms G x y z) (minimum : ∀ T : SteinerArms G x y z,D.length ≤ T.length)
    {i : Fin (D.a+1)} {j : Fin (D.b+1)}
    (e : G.Adj (D.A.vertex i) (D.B.vertex j)) : i.val ≤ 1 := by
  classical
  by_contra! h
  let chord := s(D.A.vertex i,D.B.vertex j)
  let E := D.A.suffixEdgeSet i ∪ D.B.allEdges ∪ D.C.allEdges ∪ {chord}
  let H := restrictEdges G E
  have asuff {l : Fin D.a} (hl : i.val ≤ l.val) : D.A.edgeAt l∈E :=
    mem_union_left _ (mem_union_left _ (mem_union_left _ (D.A.mem_suffixEdgeSet i l hl)))
  have bsupp (l : Fin D.b) : D.B.edgeAt l∈E :=
    mem_union_left _ (mem_union_left _ (mem_union_right _ (D.B.mem_allEdges l)))
  have csupp (l : Fin D.c) : D.C.edgeAt l∈E :=
    mem_union_left _ (mem_union_right _ (D.C.mem_allEdges l))
  have cross : H.Adj (D.A.vertex i) (D.B.vertex j) :=
    ⟨e,mem_union_right _ (mem_singleton_self _)⟩
  have px : H.Reachable (D.A.vertex i) x := by
    simpa only [D.x_eq] using D.A.restrict_suffix_reach E i (fun _ hl=>asuff hl)
  have pj : H.Reachable D.root (D.B.vertex j) :=
    D.B.restrict_prefix_reach E j (fun l _=>bsupp l)
  have py : H.Reachable D.root y := by
    have u : H.Reachable D.root D.B.tip :=
      D.B.restrict_prefix_reach E (Fin.last D.b) (fun l _=>bsupp l)
    simpa only [D.y_eq] using u
  have pz : H.Reachable D.root z := by
    have u : H.Reachable D.root D.C.tip :=
      D.C.restrict_prefix_reach E (Fin.last D.c) (fun l _=>csupp l)
    simpa only [D.z_eq] using u
  have rootx := pj.trans (cross.symm.reachable.trans px)
  obtain ⟨T,ts⟩ := steiner_le_of_restrictEdges G E (rootx.symm.trans py) (pz.symm.trans rootx)
  have cap : E.card ≤ D.a-i.val+D.b+D.c+1 := by
    have u1 := card_union_le (D.A.suffixEdgeSet i) D.B.allEdges
    have u2 := card_union_le (D.A.suffixEdgeSet i∪D.B.allEdges) D.C.allEdges
    have u3 := card_union_le (D.A.suffixEdgeSet i∪D.B.allEdges∪D.C.allEdges) {chord}
    have q1 := D.A.suffixEdgeSet_card_le i
    have q2 := D.B.allEdges_card_le
    have q3 := D.C.allEdges_card_le
    simp only [card_singleton] at u3
    dsimp [E]
    omega
  have low := (minimum T).trans (ts.trans cap)
  unfold SteinerArms.length at low
  have := i.isLt
  omega

theorem SteinerArms.minimum_cross_second_depth [Fintype V] [DecidableRel G.Adj]
    {x y z : V} (D : SteinerArms G x y z) (minimum : ∀ T : SteinerArms G x y z,D.length ≤ T.length)
    {i : Fin (D.a+1)} {j : Fin (D.b+1)}
    (e : G.Adj (D.A.vertex i) (D.B.vertex j)) : j.val ≤ 1 :=
  D.swapAB.minimum_cross_first_depth (fun T => by
    simpa only [SteinerArms.swapAB_length] using minimum T.swapAB) e.symm

#print axioms SteinerArms.minimum_cross_first_depth
#print axioms SteinerArms.minimum_cross_second_depth
end MaximumMatchingAugment
