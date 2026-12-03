import ClawFreePathPeel

namespace MaximumMatchingAugment.ClawFreePathPeel
open SimpleGraph Finset
set_option linter.unusedSimpArgs false

variable {V : Type*} (G : SimpleGraph V)

abbrev Rem (u v : V) := {x : V | Outside u v x}

private theorem lift_walk {u v a b : V} (p : (deletePair G u v).Walk a b)
    (oa : Outside u v a) (ob : Outside u v b) :
    (G.induce (Rem u v)).Reachable ⟨a,oa⟩ ⟨b,ob⟩ := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons a w b e p ih =>
    have step : (G.induce (Rem u v)).Adj ⟨a,oa⟩ ⟨w,e.2.1⟩ := e.2.2
    exact step.reachable.trans (ih e.2.1 ob)

private theorem induced_peel {u v w z : V} (uv : G.Adj u v) (vw : G.Adj v w)
    (q : G.Walk w z) (path : (Walk.cons uv (Walk.cons vw q)).IsPath)
    (longest : ∀ a b (p : G.Walk a b),p.IsPath→p.length≤q.length+2)
    (claw : ClawFreeTree.ClawFree G) (conn : G.Connected) :
    (G.induce (Rem u v)).Connected := by
  have P₁ := (Walk.cons_isPath_iff uv (.cons vw q)).mp path
  have wo : Outside u v w := ⟨fun e => P₁.2 (by simp [←e,q.start_mem_support]),vw.ne.symm⟩
  let root : ↥(Rem u v) := ⟨w,wo⟩
  have r (b : ↥(Rem u v)) : (G.induce (Rem u v)).Reachable root b := by
    obtain ⟨p⟩ := peel_of_longest G uv vw q path longest claw conn b.val b.property
    exact lift_walk G p wo b.property
  let : Nonempty ↥(Rem u v) := ⟨root⟩
  exact ⟨fun a b=>(r a).symm.trans (r b)⟩

variable [Fintype V] [DecidableEq V]

private theorem some_path_two (conn : G.Connected) (n : 3≤Fintype.card V) :
    ∃ a b, ∃ p : G.Walk a b,p.IsPath ∧ 2≤p.length := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a⟩ := conn.nonempty
  obtain ⟨b,e⟩ := conn.preconnected.exists_adj_of_nontrivial a
  have notsub : ¬ (univ : Finset V)⊆{a,b} := by
    intro inc
    have cap := card_le_card inc
    rw [card_univ,card_pair e.ne] at cap
    omega
  obtain ⟨c,_,ci⟩ := Finset.not_subset.mp notsub
  have ca : c≠a := fun eq=>ci (by simp [eq])
  have cb : c≠b := fun eq=>ci (by simp [eq])
  by_cases ca' : G.Adj c a
  · let p : G.Walk c b := .cons ca' (.cons e .nil)
    refine ⟨c,b,p,?_ ,by simp [p]⟩
    exact (Walk.IsPath.of_adj e).cons (by simp [ca,cb])
  · obtain ⟨p,hp,len⟩ := conn.exists_path_of_dist c a
    refine ⟨c,a,p,hp,?_⟩
    have q := (conn c a).one_lt_dist_of_ne_of_not_adj ca ca'
    omega

/-- Deleting the endpoints of some edge preserves connectedness in a
finite connected claw-free graph of order at least three. -/
theorem exists_peel (conn : G.Connected) (claw : ClawFreeTree.ClawFree G)
    (n : 3≤Fintype.card V) : ∃ u v,G.Adj u v ∧ (G.induce (Rem u v)).Connected := by
  let : Nonempty V := conn.nonempty
  obtain ⟨a,b,p,path,longest⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  obtain ⟨x,y,q,qp,ql⟩ := some_path_two G conn n
  have long : 2≤p.length := ql.trans (longest x y q qp)
  cases p with
  | nil => simp at long
  | @cons u v z uv p =>
    cases p with
    | nil => simp at long
    | @cons v w z vw q =>
      refine ⟨_,_,uv,induced_peel G uv vw q path ?_ claw conn⟩
      intro i j r rp
      simpa only [Walk.length_cons,Nat.add_assoc] using longest i j r rp

#print axioms exists_peel
end MaximumMatchingAugment.ClawFreePathPeel
