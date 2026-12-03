import TriameterExternalMatching
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace MaximumMatchingAugment
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem first_path_hit {a b : V} (S : V→Prop) (p : G.Walk a b)
    (hp : p.IsPath) (hb : S b) :
    ∃ w, S w ∧ ∃ q : G.Walk a w,q.IsPath ∧
      (∀ v∈q.support, v∈p.support) ∧ (∀ v∈q.support,S v→v=w) := by
  classical
  induction p with
  | nil =>
    exact ⟨_,hb,.nil,Walk.IsPath.nil,fun _ h=>h,by simp⟩
  | @cons a v b e p ih =>
    by_cases h : S a
    · refine ⟨a,h,.nil,Walk.IsPath.nil,?_,by simp⟩
      intro w hw
      have q : w=a := by simpa using hw
      subst w
      exact Walk.start_mem_support _
    · obtain ⟨w,sw,q,qP,qSub,qHit⟩ := ih hp.of_cons hb
      have notin : a∉p.support := (Walk.cons_isPath_iff e p).mp hp |>.2
      have aQ : a∉q.support := fun e'=>notin (qSub _ e')
      refine ⟨w,sw,.cons e q,(Walk.cons_isPath_iff e q).mpr ⟨qP,aQ⟩,?_,?_⟩
      · intro t ht
        simp only [Walk.support_cons,List.mem_cons] at ht ⊢
        exact ht.imp id (qSub t)
      · intro t ht st
        rcases List.mem_cons.mp ht with eq|e'
        · exact (h (eq ▸ st)).elim
        · exact qHit _ e' st

def PathArm.ofWalk {root tip : V} (p : G.Walk root tip) (hp : p.IsPath) :
    PathArm G root p.length where
  vertex := ⟨fun i=>p.getVert i.val,fun i j e=>Fin.ext
    (hp.getVert_injOn (by change i.val ≤ p.length; exact Nat.le_of_lt_succ i.isLt)
      (by change j.val ≤ p.length; exact Nat.le_of_lt_succ j.isLt) e)⟩
  initial := by change p.getVert 0 = root; exact p.getVert_zero
  step i j e := by
    change G.Adj (p.getVert i.val) (p.getVert j.val)
    have h := p.adj_getVert_succ (i:=i.val) (by have := j.isLt; omega)
    rwa [e] at h

theorem PathArm.ofWalk_tip {root tip : V} (p : G.Walk root tip) (hp : p.IsPath) :
    (PathArm.ofWalk p hp).tip=tip := by
  change p.getVert p.length=tip
  exact p.getVert_length

theorem PathArm.ofWalk_tail_support {root tip : V} (p : G.Walk root tip) (hp : p.IsPath)
    {w : V} (hw : w∈(PathArm.ofWalk p hp).tailSet) : w∈p.support := by
  obtain ⟨i,_,hi⟩ := hw
  change p.getVert i.val=w at hi
  rw [←hi]
  exact p.getVert_mem_support _

structure SteinerArms (G : SimpleGraph V) (x y z : V) where
  root : V
  a : ℕ
  b : ℕ
  c : ℕ
  A : PathArm G root a
  B : PathArm G root b
  C : PathArm G root c
  x_eq : A.tip=x
  y_eq : B.tip=y
  z_eq : C.tip=z
  ab : Disjoint A.tailSet B.tailSet
  ac : Disjoint A.tailSet C.tailSet
  bc : Disjoint B.tailSet C.tailSet

def SteinerArms.length {x y z : V} (D : SteinerArms G x y z) : ℕ := D.a+D.b+D.c

/-- A common-center system of internally disjoint paths joining any
three vertices of a connected graph. Its arms may have length zero. -/
theorem steiner_arms_exists_of_reachable {x y z : V} (xy : G.Reachable x y) (zx : G.Reachable z x) :
    Nonempty (SteinerArms G x y z) := by
  classical
  obtain ⟨p,hp,_⟩ := xy.exists_path_of_dist
  obtain ⟨q,hq,_⟩ := zx.exists_path_of_dist
  obtain ⟨w,wp,q',qp,_,qh⟩ := first_path_hit (·∈p.support) q hq p.start_mem_support
  obtain ⟨l,r,lp,rp,lr⟩ := hp.mem_support_iff_exists_append.mp wp
  let A := PathArm.ofWalk l.reverse lp.reverse
  let B := PathArm.ofWalk r rp
  let C := PathArm.ofWalk q'.reverse qp.reverse
  have Al (v : V) (h : v∈A.tailSet) : v∈l.support := by
    have e := PathArm.ofWalk_tail_support _ _ h
    simpa using e
  have Br (v : V) (h : v∈B.tailSet) : v∈r.support := PathArm.ofWalk_tail_support _ _ h
  have Cq (v : V) (h : v∈C.tailSet) : v∈q'.support := by
    have e := PathArm.ofWalk_tail_support _ _ h
    simpa using e
  have holder (v : V) (e : v∈l.support) : v∈p.support := by
    rw [lr]
    exact (l.mem_support_append_iff r).mpr (Or.inl e)
  have holdr (v : V) (e : v∈r.support) : v∈p.support := by
    rw [lr]
    exact (l.mem_support_append_iff r).mpr (Or.inr e)
  refine ⟨⟨w,_,_,_,A,B,C,PathArm.ofWalk_tip _ _,PathArm.ofWalk_tip _ _,PathArm.ofWalk_tip _ _,?_,?_,?_⟩⟩
  · refine Set.disjoint_left.mpr fun v ha hb=>?_
    have a := Al v ha
    have b := Br v hb
    have ne : v≠w := fun e=>A.root_not_tail (e ▸ ha)
    have tail : v∈r.support.tail := by
      exact (List.mem_cons.mp (r.cons_tail_support ▸ b)).resolve_left ne
    have nd := hp.support_nodup
    rw [lr,Walk.support_append,List.nodup_append] at nd
    exact nd.2.2 v a v tail rfl
  · exact Set.disjoint_left.mpr fun v ha hc=>
      C.root_not_tail (qh v (Cq v hc) (holder v (Al v ha)) ▸ hc)
  · exact Set.disjoint_left.mpr fun v hb hc=>
      C.root_not_tail (qh v (Cq v hc) (holdr v (Br v hb)) ▸ hc)

theorem steiner_arms_exists (conn : G.Connected) (x y z : V) :
    Nonempty (SteinerArms G x y z) := steiner_arms_exists_of_reachable (conn x y) (conn z x)

theorem minimal_steiner_arms_exists (conn : G.Connected) (x y z : V) :
    ∃ D : SteinerArms G x y z, ∀ T : SteinerArms G x y z,D.length≤T.length := by
  classical
  obtain ⟨D⟩ := steiner_arms_exists conn x y z
  have e : ∃ n : ℕ,∃ E : SteinerArms G x y z,E.length=n := ⟨_,D,rfl⟩
  obtain ⟨B,hB⟩ := Nat.find_spec e
  refine ⟨B,fun E=>?_⟩
  rw [hB]
  exact Nat.find_min' e ⟨E,rfl⟩

#print axioms minimal_steiner_arms_exists
end MaximumMatchingAugment
