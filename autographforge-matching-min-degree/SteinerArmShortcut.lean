import MinimalSteinerArms

namespace MaximumMatchingAugment
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem PathArm.shortcut {root : V} {n : ℕ} (A : PathArm G root n)
    {i j : Fin (n+1)} (gap : i.val+1 < j.val)
    (e : G.Adj (A.vertex i) (A.vertex j)) :
    ∃ k < n, ∃ B : PathArm G root k, B.tip=A.tip ∧ B.tailSet⊆A.tailSet := by
  let d := j.val-i.val-1
  let k := n-d
  have iv := i.isLt
  have jv := j.isLt
  have dpos : 0 < d := by dsimp [d]; omega
  have klt : k < n := by dsimp [k,d]; omega
  have ik : i.val < k := by dsimp [k,d]; omega
  have dk : k+d=n := by dsimp [k,d]; omega
  let lift (u : Fin (k+1)) : Fin (n+1) :=
    ⟨if u.val ≤ i.val then u.val else u.val+d,by
      have h := u.isLt
      split <;> omega⟩
  have li : Function.Injective lift := by
    intro u v q
    have q' := congrArg Fin.val q
    change (if u.val ≤ i.val then u.val else u.val+d) =
      (if v.val ≤ i.val then v.val else v.val+d) at q'
    apply Fin.ext
    split at q' <;> split at q' <;> omega
  let B : PathArm G root k := {
    vertex := ⟨fun u => A.vertex (lift u),fun u v h=> li (A.vertex.injective h)⟩
    initial := by
      change A.vertex (lift 0)=root
      have q : lift 0=0 := Fin.ext (by simp [lift])
      rw [q,A.initial]
    step := by
      intro u v eq
      change G.Adj (A.vertex (lift u)) (A.vertex (lift v))
      by_cases eqi : u.val=i.val
      · have qu : lift u=i := Fin.ext (by change (if u.val ≤ i.val then u.val else u.val+d)=i.val; simp [eqi])
        have qv : lift v=j := Fin.ext (by
          change (if v.val ≤ i.val then v.val else v.val+d)=j.val
          rw [if_neg (by omega)]
          dsimp [d]
          omega)
        rw [qu,qv]; exact e
      · apply A.step
        change (if u.val ≤ i.val then u.val else u.val+d)+1 =
          (if v.val ≤ i.val then v.val else v.val+d)
        split <;> split <;> omega }
  refine ⟨k,klt,B,?_,?_⟩
  · have eq : lift (Fin.last k)=Fin.last n := Fin.ext (by
      change (if k ≤ i.val then k else k+d)=n
      rwa [if_neg (by omega)])
    change A.vertex (lift (Fin.last k))=A.vertex (Fin.last n)
    rw [eq]
  · intro v hv
    obtain ⟨u,hu,h⟩ := hv
    refine ⟨lift u,?_,h⟩
    change 0 < (if u.val ≤ i.val then u.val else u.val+d)
    split <;> omega

/-- In a shortest three-arm connection no edge skips vertices
on a single arm. -/
theorem SteinerArms.minimum_first_arm_no_jump {x y z : V} (D : SteinerArms G x y z)
    (minimum : ∀ T : SteinerArms G x y z,D.length ≤ T.length)
    {i j : Fin (D.a+1)} (h : i.val < j.val)
    (e : G.Adj (D.A.vertex i) (D.A.vertex j)) : i.val+1=j.val := by
  by_contra q
  obtain ⟨k,kl,B,eq,sub⟩ := D.A.shortcut (i:=i) (j:=j) (by omega) e
  have ab : Disjoint B.tailSet D.B.tailSet :=
    Set.disjoint_left.mpr fun v w=> Set.disjoint_left.mp D.ab (sub w)
  have ac : Disjoint B.tailSet D.C.tailSet :=
    Set.disjoint_left.mpr fun v w=> Set.disjoint_left.mp D.ac (sub w)
  let T : SteinerArms G x y z :=
    ⟨D.root,k,D.b,D.c,B,D.B,D.C,eq.trans D.x_eq,D.y_eq,D.z_eq,ab,ac,D.bc⟩
  have lb := minimum T
  change D.a+D.b+D.c ≤ k+D.b+D.c at lb
  omega

def SteinerArms.swapAB {x y z : V} (D : SteinerArms G x y z) : SteinerArms G y x z :=
  ⟨D.root,D.b,D.a,D.c,D.B,D.A,D.C,D.y_eq,D.x_eq,D.z_eq,D.ab.symm,D.bc,D.ac⟩

def SteinerArms.swapAC {x y z : V} (D : SteinerArms G x y z) : SteinerArms G z y x :=
  ⟨D.root,D.c,D.b,D.a,D.C,D.B,D.A,D.z_eq,D.y_eq,D.x_eq,D.bc.symm,D.ac.symm,D.ab.symm⟩

@[simp] theorem SteinerArms.swapAB_length {x y z : V} (D : SteinerArms G x y z) :
    D.swapAB.length=D.length := by
  change D.b+D.a+D.c=D.a+D.b+D.c
  omega

@[simp] theorem SteinerArms.swapAC_length {x y z : V} (D : SteinerArms G x y z) :
    D.swapAC.length=D.length := by
  change D.c+D.b+D.a=D.a+D.b+D.c
  omega

theorem SteinerArms.minimum_second_arm_no_jump {x y z : V} (D : SteinerArms G x y z)
    (minimum : ∀ T : SteinerArms G x y z,D.length ≤ T.length)
    {i j : Fin (D.b+1)} (h : i.val < j.val)
    (e : G.Adj (D.B.vertex i) (D.B.vertex j)) : i.val+1=j.val :=
  D.swapAB.minimum_first_arm_no_jump (fun T => by
    simpa only [SteinerArms.swapAB_length] using minimum T.swapAB) h e

theorem SteinerArms.minimum_third_arm_no_jump {x y z : V} (D : SteinerArms G x y z)
    (minimum : ∀ T : SteinerArms G x y z,D.length ≤ T.length)
    {i j : Fin (D.c+1)} (h : i.val < j.val)
    (e : G.Adj (D.C.vertex i) (D.C.vertex j)) : i.val+1=j.val :=
  D.swapAC.minimum_first_arm_no_jump (fun T => by
    simpa only [SteinerArms.swapAC_length] using minimum T.swapAC) h e

#print axioms SteinerArms.minimum_second_arm_no_jump
#print axioms SteinerArms.minimum_third_arm_no_jump
#print axioms SteinerArms.minimum_first_arm_no_jump
end MaximumMatchingAugment
