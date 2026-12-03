import SteinerCrossShortcut

namespace MaximumMatchingAugment
open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

def SteinerArms.swapBC {x y z : V} (D : SteinerArms G x y z) : SteinerArms G x z y :=
  ⟨D.root,D.a,D.c,D.b,D.A,D.C,D.B,D.x_eq,D.z_eq,D.y_eq,D.ac,D.ab,D.bc.symm⟩

@[simp] theorem SteinerArms.swapBC_length {x y z : V} (D : SteinerArms G x y z) :
    D.swapBC.length=D.length := by
  change D.a+D.c+D.b=D.a+D.b+D.c
  omega

theorem SteinerArms.minimum_cross_first_third_depth [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {x y z : V} (D : SteinerArms G x y z) (minimum : ∀ T : SteinerArms G x y z,D.length ≤ T.length)
    {i : Fin (D.a+1)} {j : Fin (D.c+1)}
    (e : G.Adj (D.A.vertex i) (D.C.vertex j)) : i.val ≤ 1 :=
  D.swapBC.minimum_cross_first_depth (fun T => by
    simpa only [SteinerArms.swapBC_length] using minimum T.swapBC) e

def SteinerArms.carrier {x y z : V} (D : SteinerArms G x y z) : Set V :=
  fun v => v=D.root ∨ v∈D.A.tailSet ∨ v∈D.B.tailSet ∨ v∈D.C.tailSet

noncomputable def SteinerArms.cliqueMeet {x y z : V} (D : SteinerArms G x y z) (S : Finset V) :
    Finset V := by
  classical
  exact S.filter (·∈D.carrier)

theorem SteinerArms.mem_cliqueMeet {x y z : V} (D : SteinerArms G x y z) (S : Finset V) (v : V) :
    v∈D.cliqueMeet S ↔ v∈S ∧ v∈D.carrier := by
  classical
  exact mem_filter

theorem SteinerArms.minimum_deep_first_cliqueMeet_le_two
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {x y z : V}
    (D : SteinerArms G x y z) (minimum : ∀ T : SteinerArms G x y z,D.length ≤ T.length)
    {S : Finset V} (cl : G.IsClique (S:Set V)) {i : Fin (D.a+1)}
    (hi : 2 ≤ i.val) (hs : D.A.vertex i∈S) :
    (D.cliqueMeet S).card≤2 := by
  classical
  let J := D.cliqueMeet S
  have ha : D.A.vertex i∈D.A.tailSet := ⟨i,by omega,rfl⟩
  have located (v : J) : ∃ l : Fin (D.a+1),D.A.vertex l=v.val := by
    have ⟨sv,cv⟩ := (D.mem_cliqueMeet S v.val).mp v.property
    rcases cv with e|e|e|e
    · exact ⟨0,D.A.initial.trans e.symm⟩
    · obtain ⟨j,_,hj⟩ := e
      exact ⟨j,hj⟩
    · obtain ⟨j,hj,jv⟩ := e
      have ne : D.A.vertex i≠D.B.vertex j := by
        intro r
        exact Set.disjoint_left.mp D.ab ha ⟨j,hj,r.symm⟩
      have mem : D.B.vertex j∈S := by rwa [jv]
      have cap := D.minimum_cross_first_depth minimum (cl hs mem ne)
      omega
    · obtain ⟨j,hj,jv⟩ := e
      have ne : D.A.vertex i≠D.C.vertex j := by
        intro r
        exact Set.disjoint_left.mp D.ac ha ⟨j,hj,r.symm⟩
      have mem : D.C.vertex j∈S := by rwa [jv]
      have cap := D.minimum_cross_first_third_depth minimum (cl hs mem ne)
      omega
  choose index at_index using located
  let f (v : J) : Fin 2 := ⟨(index v).val%2,Nat.mod_lt _ (by decide)⟩
  have inject : Function.Injective f := by
    intro u v e
    by_contra q
    have ne : u.val≠v.val := fun d=>q (Subtype.ext d)
    have iu : (index u).val≠(index v).val := fun d=>
      ne ((at_index u).symm.trans ((Fin.ext d) ▸ at_index v))
    have uu := (D.mem_cliqueMeet S u.val).mp u.property
    have vv := (D.mem_cliqueMeet S v.val).mp v.property
    have ad : G.Adj (D.A.vertex (index u)) (D.A.vertex (index v)) := by
      rw [at_index u,at_index v]
      exact cl uu.1 vv.1 ne
    have modEq := congrArg Fin.val e
    change (index u).val%2=(index v).val%2 at modEq
    rcases lt_or_gt_of_ne iu with h|h
    · have h' := D.minimum_first_arm_no_jump minimum h ad
      omega
    · have h' := D.minimum_first_arm_no_jump minimum h ad.symm
      omega
  have cap := Fintype.card_le_of_injective f inject
  simpa only [Fintype.card_fin,Fintype.card_coe,J] using cap

#print axioms SteinerArms.minimum_deep_first_cliqueMeet_le_two
end MaximumMatchingAugment
