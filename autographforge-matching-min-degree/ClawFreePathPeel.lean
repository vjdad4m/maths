import ClawFreeTreePath
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace MaximumMatchingAugment.ClawFreePathPeel
open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

def Outside (u v x : V) : Prop := x≠u ∧ x≠v

def deletePair (u v : V) : SimpleGraph V where
  Adj a b := Outside u v a ∧ Outside u v b ∧ G.Adj a b
  symm := ⟨fun _ _ h=>⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h=>h.2.2.ne rfl⟩

private theorem reach_to_support {u v a b : V} (q : G.Walk a b)
    (out : ∀ t∈q.support,Outside u v t) {x : V} (hx : x∈q.support) :
    (deletePair G u v).Reachable a x := by
  induction q with
  | nil =>
    simp only [Walk.support_nil,List.mem_singleton] at hx
    subst x
    exact Reachable.rfl
  | @cons a w b aw q ih =>
    simp only [Walk.support_cons,List.mem_cons] at hx
    rcases hx with e|hx
    · subst x
      exact Reachable.rfl
    · have oa := out a (by simp)
      have ow := out w (by simp [q.start_mem_support])
      have step : (deletePair G u v).Adj a w := ⟨oa,ow,aw⟩
      exact step.reachable.trans (ih (fun t ht=>out t (by simp [ht])) hx)

/-- The first two vertices of a longest path in a connected claw-free
graph can be removed without separating any of the remaining vertices,
provided the path has at least three vertices. -/
theorem peel_of_longest {u v w z : V} (uv : G.Adj u v) (vw : G.Adj v w)
    (q : G.Walk w z) (path : (Walk.cons uv (Walk.cons vw q)).IsPath)
    (longest : ∀ a b (p : G.Walk a b),p.IsPath→p.length≤q.length+2)
    (claw : ClawFreeTree.ClawFree G) (conn : G.Connected) :
    ∀ x,Outside u v x → (deletePair G u v).Reachable w x := by
  have P₁ := (Walk.cons_isPath_iff uv (.cons vw q)).mp path
  have P₂ := (Walk.cons_isPath_iff vw q).mp P₁.1
  have qo (x) (hx : x∈q.support) : Outside u v x := by
    refine ⟨?_,?_⟩
    · intro e; subst x
      exact P₁.2 (by simp [hx])
    · intro e; subst x
      exact P₂.2 hx
  have wo := qo w q.start_mem_support
  let H := deletePair G u v
  have noExt (x : V) (out : x∉(Walk.cons uv (.cons vw q)).support) : ¬G.Adj x u := by
    intro ux
    have l := longest x z (.cons ux (.cons uv (.cons vw q))) (path.cons out)
    simp only [Walk.length_cons] at l
    omega
  have possible (x : V) (o : Outside u v x) (no : ¬H.Reachable w x) :
      ¬G.Adj v x := by
    intro vx
    have xq : x∉q.support := fun h=>no (reach_to_support G q qo h)
    have xp : x∉(Walk.cons uv (.cons vw q)).support := by
      simp [Walk.support_cons,o.1,o.2,xq]
    have xu : ¬G.Adj x u := noExt x xp
    have xw : ¬G.Adj x w := by
      intro e
      have ee : H.Adj w x := ⟨wo,o,e.symm⟩
      exact no ee.reachable
    have xne : x≠w := fun h=>xq (h.symm ▸ q.start_mem_support)
    have uw : G.Adj u w := by
      rcases claw v u w x uv.symm vw vx wo.1.symm o.1.symm xne.symm with e|e|e
      · exact e
      · exact (xu e.symm).elim
      · exact (xw e.symm).elim
    have uq : u∉q.support := fun h=>(qo u h).1 rfl
    have q₁ : (Walk.cons uw q).IsPath := P₂.1.cons uq
    have q₂ : (Walk.cons uv.symm (.cons uw q)).IsPath :=
      q₁.cons (by simp [Walk.support_cons,uv.ne.symm,P₂.2])
    have q₃ : (Walk.cons vx.symm (.cons uv.symm (.cons uw q))).IsPath :=
      q₂.cons (by simp [Walk.support_cons,o.1,o.2,xq])
    have l := longest x z _ q₃
    simp only [Walk.length_cons] at l
    omega
  let S (x : V) := x=u ∨ x=v ∨ (Outside u v x ∧ H.Reachable w x)
  have closed (a b : V) (ha : S a) (ab : G.Adj a b) : S b := by
    by_cases bu : b=u
    · exact Or.inl bu
    by_cases bv : b=v
    · exact Or.inr (Or.inl bv)
    have bo : Outside u v b := ⟨bu,bv⟩
    refine Or.inr (Or.inr ⟨bo,?_⟩)
    rcases ha with e|e|⟨ao,ar⟩
    · subst a
      by_contra n
      have bq : b∉q.support := fun h=>n (reach_to_support G q qo h)
      have bp : b∉(Walk.cons uv (.cons vw q)).support := by simp [Walk.support_cons,bu,bv,bq]
      exact noExt b bp ab.symm
    · subst a
      by_contra n
      exact possible b bo n ab
    · have edge : H.Adj a b := ⟨ao,bo,ab⟩
      exact ar.trans edge.reachable
  have walk_closed {a b : V} (p : G.Walk a b) : S a → S b := by
    induction p with
    | nil => exact id
    | cons e p ih => exact fun h=>ih (closed _ _ h e)
  intro x xo
  obtain ⟨p⟩ := conn w x
  have hx := walk_closed p (Or.inr (Or.inr ⟨wo,Reachable.rfl⟩))
  exact ((hx.resolve_left xo.1).resolve_left xo.2).2

#print axioms peel_of_longest
end MaximumMatchingAugment.ClawFreePathPeel
