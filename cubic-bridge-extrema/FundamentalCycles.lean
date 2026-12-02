import UnicyclicBridgeFormula

/-! Edges in fundamental cycles are exactly the nonbridges, with no restriction
on how many edges are outside the chosen spanning tree. -/
namespace CubicExtremalCut
open Finset SimpleGraph CubicOddDeficiency
open scoped Sym2 Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (Q : SimpleGraph V) [DecidableRel Q.Adj]

theorem nonbridge_eq_fundamental {D : Set (Sym2 V)}
    (tree : (Q.deleteEdges D).IsTree)
    {e : Sym2 V} (he : e∈Q.edgeSet) :
    ¬Q.IsBridge e ↔ e∈D ∨
      ∃ (a b : V) (w : (Q.deleteEdges D).Walk a b),
        s(a,b)∈D ∧ Q.Adj a b ∧ w.IsPath ∧ e∈w.edges := by
  classical
  let T := Q.deleteEdges D
  have cycle_for {a b : V} (ab : Q.Adj a b) (inD : s(a,b)∈D)
      (w : T.Walk a b) (wP : w.IsPath) :
      let v : Q.Walk a b := w.mapLe (deleteEdges_le _)
      (Walk.cons ab.symm v).IsCycle := by
    let v : Q.Walk a b := w.mapLe (deleteEdges_le _)
    change (Walk.cons ab.symm v).IsCycle
    have vp := (Walk.isPath_mapLe (deleteEdges_le D)).mpr wP
    apply Path.cons_isCycle ⟨v,vp⟩ ab.symm
    rw [Sym2.eq_swap]
    intro adj
    have h : s(a,b)∈w.edges := by simpa [v] using adj
    have h' := w.edges_subset_edgeSet h
    change s(a,b)∈(Q.deleteEdges D).edgeSet at h'
    rw [edgeSet_deleteEdges] at h'
    exact h'.2 inD
  constructor
  · intro non
    by_cases inD : e∈D
    · exact Or.inl inD
    apply Or.inr
    by_contra absent
    have eT : e∈T.edgeSet := by
      change e∈(Q.deleteEdges D).edgeSet
      rw [edgeSet_deleteEdges]
      exact ⟨he,inD⟩
    have brT := (isAcyclic_iff_forall_isBridge (G:=T)).mp tree.isAcyclic eT
    have jump {a b : V} (ab : Q.Adj a b) (hD : s(a,b)∈D) :
        (T.deleteEdges {e}).Reachable a b := by
      obtain ⟨w,wp,_⟩ := tree.existsUnique_path a b
      refine ⟨w.toDeleteEdges {e} ?_⟩
      intro j jIn hm
      obtain rfl : j=e := Set.mem_singleton_iff.mp hm
      exact absent ⟨a,b,w,hD,ab,wp,jIn⟩
    have transfer {x y : V} (w : (Q.deleteEdges {e}).Walk x y) :
        (T.deleteEdges {e}).Reachable x y := by
      induction w with
      | nil => exact .rfl
      | @cons a b c adj _ ih =>
        obtain ⟨ab,ne⟩ := deleteEdges_adj.mp adj
        by_cases d : s(a,b)∈D
        · exact (jump ab d).trans ih
        · have step : T.Adj a b := deleteEdges_adj.mpr ⟨ab,d⟩
          exact (deleteEdges_adj.mpr ⟨step,ne⟩ : (T.deleteEdges {e}).Adj a b).reachable.trans ih
    apply non
    induction e using Sym2.inductionOn with
    | _ a b => intro reach; exact brT (transfer reach.some)
  · rintro (inD|⟨a,b,w,inD,ab,wp,ew⟩)
    · induction e using Sym2.inductionOn with
      | _ a b =>
        have ab := Q.mem_edgeSet.mp he
        obtain ⟨w,wp,_⟩ := tree.existsUnique_path a b
        intro br
        have C := cycle_for ab inD w wp
        exact br.notMem_edges_of_isCycle C (by simp [Sym2.eq_swap])
    · intro br
      have C := cycle_for ab inD w wp
      have mem : e∈(w.mapLe (deleteEdges_le D)).edges := by simpa using ew
      exact br.notMem_edges_of_isCycle C (List.mem_cons_of_mem _ mem)

theorem bridge_count_plus_fundamental {D : Set (Sym2 V)}
    (tree : (Q.deleteEdges D).IsTree) :
    bridgeCount Q + (Q.edgeFinset.filter fun e => e∈D ∨
      ∃ (a b : V) (w : (Q.deleteEdges D).Walk a b),
        s(a,b)∈D ∧ Q.Adj a b ∧ w.IsPath ∧ e∈w.edges).card = Q.edgeFinset.card := by
  classical
  have E : (Q.edgeFinset.filter fun e=>¬Q.IsBridge e) =
      Q.edgeFinset.filter (fun e => e∈D ∨ ∃ (a b : V) (w : (Q.deleteEdges D).Walk a b),
        s(a,b)∈D ∧ Q.Adj a b ∧ w.IsPath ∧ e∈w.edges) := by
    ext e
    simp only [mem_filter]
    constructor
    · intro ⟨ed,nb⟩
      exact ⟨ed,(nonbridge_eq_fundamental Q tree (Q.mem_edgeFinset.mp ed)).mp nb⟩
    · intro ⟨ed,f⟩
      exact ⟨ed,(nonbridge_eq_fundamental Q tree (Q.mem_edgeFinset.mp ed)).mpr f⟩
  rw [←E]
  apply card_filter_add_card_filter_not

#print axioms nonbridge_eq_fundamental
#print axioms bridge_count_plus_fundamental
end CubicExtremalCut
