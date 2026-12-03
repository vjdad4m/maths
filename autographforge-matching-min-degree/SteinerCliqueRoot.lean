import SteinerCliqueShallow

namespace MaximumMatchingAugment
open SimpleGraph Finset
open scoped Sym2

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- If at least three vertices of a clique meet a shortest terminal
connection, the root must itself belong to the clique. -/
theorem SteinerArms.minimum_cliqueMeet_root_mem
    {x y z : V} (D : SteinerArms G x y z) (minimum : ∀ T : SteinerArms G x y z,D.length ≤ T.length)
    {S : Finset V} (cl : G.IsClique (S:Set V)) (many : 2 < (D.cliqueMeet S).card) :
    D.root∈S := by
  classical
  by_contra rn
  have sub := D.minimum_cliqueMeet_subset_firsts minimum cl many
  have hf : D.A.first∈S ∧ D.B.first∈S ∧ D.C.first∈S := by
    have mem (v : V) (hv : v∈D.cliqueMeet S) :
      v∈S ∧ (v=D.A.first ∨ v=D.B.first ∨ v=D.C.first) := by
      have sv := ((D.mem_cliqueMeet S v).mp hv).1
      have q := sub hv
      simp only [mem_insert,mem_singleton] at q
      exact ⟨sv,q.resolve_left (fun e=>rn (e ▸ sv))⟩
    refine ⟨?_,?_,?_⟩
    · by_contra an
      have s : D.cliqueMeet S ⊆ {D.B.first,D.C.first} := by
        intro v hv
        obtain ⟨sv,q⟩ := mem v hv
        simpa only [mem_insert,mem_singleton] using q.resolve_left (fun e=>an (e ▸ sv))
      have c := card_le_card s
      have d := card_insert_le (s:={D.C.first}) (a:=D.B.first)
      rw [card_singleton] at d
      omega
    · by_contra bn
      have s : D.cliqueMeet S ⊆ {D.A.first,D.C.first} := by
        intro v hv
        obtain ⟨sv,q⟩ := mem v hv
        rcases q with e|e|e
        · exact mem_insert.mpr (Or.inl e)
        · exact (bn (e ▸ sv)).elim
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr e))
      have c := card_le_card s
      have d := card_insert_le (s:={D.C.first}) (a:=D.A.first)
      rw [card_singleton] at d
      omega
    · by_contra cn
      have s : D.cliqueMeet S ⊆ {D.A.first,D.B.first} := by
        intro v hv
        obtain ⟨sv,q⟩ := mem v hv
        rcases q with e|e|e
        · exact mem_insert.mpr (Or.inl e)
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr e))
        · exact (cn (e ▸ sv)).elim
      have c := card_le_card s
      have d := card_insert_le (s:={D.B.first}) (a:=D.A.first)
      rw [card_singleton] at d
      omega
  have xa : D.A.first∈D.A.tailSet := D.A.first_mem_tail_of_ne_root fun e=>rn (e ▸ hf.1)
  have xb : D.B.first∈D.B.tailSet := D.B.first_mem_tail_of_ne_root fun e=>rn (e ▸ hf.2.1)
  have xc : D.C.first∈D.C.tailSet := D.C.first_mem_tail_of_ne_root fun e=>rn (e ▸ hf.2.2)
  have nab : D.A.first≠D.B.first := fun e=>Set.disjoint_left.mp D.ab xa (e.symm ▸ xb)
  have nac : D.A.first≠D.C.first := fun e=>Set.disjoint_left.mp D.ac xa (e.symm ▸ xc)
  let a := D.A.firstIndex
  let b := D.B.firstIndex
  let c := D.C.firstIndex
  have a1 : a.val=1 := by
    change min D.a 1=1
    by_contra! h
    have q : D.A.firstIndex=0 := Fin.ext (by change min D.a 1=0; omega)
    exact D.A.root_not_tail (by simpa only [PathArm.first,q,D.A.initial] using xa)
  have b1 : b.val=1 := by
    change min D.b 1=1
    by_contra! h
    have q : D.B.firstIndex=0 := Fin.ext (by change min D.b 1=0; omega)
    exact D.B.root_not_tail (by simpa only [PathArm.first,q,D.B.initial] using xb)
  have c1 : c.val=1 := by
    change min D.c 1=1
    by_contra! h
    have q : D.C.firstIndex=0 := Fin.ext (by change min D.c 1=0; omega)
    exact D.C.root_not_tail (by simpa only [PathArm.first,q,D.C.initial] using xc)
  let packs := D.A.suffixEdgeSet a ∪ D.B.suffixEdgeSet b ∪ D.C.suffixEdgeSet c
  let e1 := s(D.A.first,D.B.first)
  let e2 := s(D.A.first,D.C.first)
  let E := packs ∪ {e1,e2}
  let H := restrictEdges G E
  have A : H.Reachable D.A.first x := by
    have h := D.A.restrict_suffix_reach E a (fun l h=>mem_union_left _
      (mem_union_left _ (mem_union_left _ (D.A.mem_suffixEdgeSet a l h))))
    simpa only [D.x_eq,PathArm.first,a] using h
  have B : H.Reachable D.B.first y := by
    have h := D.B.restrict_suffix_reach E b (fun l h=>mem_union_left _
      (mem_union_left _ (mem_union_right _ (D.B.mem_suffixEdgeSet b l h))))
    simpa only [D.y_eq,PathArm.first,b] using h
  have C : H.Reachable D.C.first z := by
    have h := D.C.restrict_suffix_reach E c (fun l h=>mem_union_left _
      (mem_union_right _ (D.C.mem_suffixEdgeSet c l h)))
    simpa only [D.z_eq,PathArm.first,c] using h
  have E1 : H.Adj D.A.first D.B.first := ⟨cl hf.1 hf.2.1 nab,
    mem_union_right _ (mem_insert_self _ _)⟩
  have E2 : H.Adj D.A.first D.C.first := ⟨cl hf.1 hf.2.2 nac,
    mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))⟩
  obtain ⟨T,ts⟩ := steiner_le_of_restrictEdges G E
    (A.symm.trans (E1.reachable.trans B)) (C.symm.trans (E2.symm.reachable.trans A))
  have cap : E.card ≤ D.length-1 := by
    have qa := D.A.suffixEdgeSet_card_le a
    have qb := D.B.suffixEdgeSet_card_le b
    have qc := D.C.suffixEdgeSet_card_le c
    have q1 := card_union_le (D.A.suffixEdgeSet a) (D.B.suffixEdgeSet b)
    have q2 := card_union_le (D.A.suffixEdgeSet a∪D.B.suffixEdgeSet b) (D.C.suffixEdgeSet c)
    have q3 := card_union_le packs {e1,e2}
    have q4 := card_insert_le (s:={e2}) (a:=e1)
    rw [card_singleton] at q4
    have av := a.isLt
    have bv := b.isLt
    have cv := c.isLt
    dsimp [E,packs,SteinerArms.length]
    dsimp [packs] at q3
    omega
  have h := (minimum T).trans (ts.trans cap)
  have av := a.isLt
  have bv := b.isLt
  have cv := c.isLt
  unfold SteinerArms.length at h
  omega

#print axioms SteinerArms.minimum_cliqueMeet_root_mem
end MaximumMatchingAugment
