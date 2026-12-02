import FifteenUnrestrictedModels
import Mathlib.Data.List.Chain

/-! Exact internal bridge counts for all ten types. -/
namespace CubicAttachment.FifteenUnrestricted
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def namedBridge (m : Model) (a b : W) : Prop :=
  s(a,b)=s(bridgeLeft m,bridgeRight m) ∨ (m=9 ∧ s(a,b)=s((13:W),(14:W)))

instance (m : Model) (a b : W) : Decidable (namedBridge m a b) := by
  unfold namedBridge
  infer_instance

private def pairs : Model→Fin 22→W×W := ![![(0, 2),(0, 3),(0, 8),(1, 2),(1, 4),(1, 8),(2, 5),(3, 6),(3, 7),(4, 6),(4, 7),(5, 6),(5, 7),(8, 13),(9, 10),(9, 11),(9, 12),(10, 14),(11, 13),(11, 14),(12, 13),(12, 14)],![(0, 2),(0, 3),(0, 8),(1, 4),(1, 5),(1, 8),(2, 4),(2, 6),(3, 5),(3, 6),(4, 7),(5, 7),(6, 7),(8, 13),(9, 10),(9, 11),(9, 12),(10, 14),(11, 13),(11, 14),(12, 13),(12, 14)],![(0, 2),(0, 3),(0, 8),(1, 4),(1, 5),(1, 8),(2, 4),(2, 6),(3, 5),(3, 7),(4, 7),(5, 6),(6, 7),(8, 13),(9, 10),(9, 11),(9, 12),(10, 14),(11, 13),(11, 14),(12, 13),(12, 14)],![(0, 2),(0, 3),(0, 8),(1, 4),(1, 5),(1, 8),(2, 4),(2, 6),(3, 6),(3, 7),(4, 7),(5, 6),(5, 7),(8, 13),(9, 10),(9, 11),(9, 12),(10, 14),(11, 13),(11, 14),(12, 13),(12, 14)],![(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 6),(6, 13),(7, 8),(7, 9),(7, 10),(8, 11),(8, 12),(9, 11),(9, 12),(10, 13),(10, 14),(11, 13),(12, 14)],![(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 6),(6, 12),(7, 8),(7, 9),(7, 10),(8, 11),(8, 12),(9, 12),(9, 14),(10, 13),(10, 14),(11, 13),(11, 14)],![(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 6),(6, 11),(7, 8),(7, 9),(7, 10),(8, 11),(8, 12),(9, 12),(9, 14),(10, 13),(10, 14),(11, 14),(12, 13)],![(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 6),(6, 10),(7, 8),(7, 9),(7, 10),(8, 12),(8, 13),(9, 12),(9, 13),(10, 14),(11, 12),(11, 13),(11, 14)],![(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 6),(6, 11),(7, 8),(7, 9),(7, 10),(8, 12),(8, 13),(9, 12),(9, 14),(10, 13),(10, 14),(11, 12),(11, 13)],![(0, 4),(0, 5),(0, 6),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 6),(6, 14),(7, 11),(7, 12),(7, 13),(8, 10),(8, 11),(8, 12),(9, 10),(9, 11),(9, 12),(10, 13),(13, 14)]]
private def paths : Model→Fin 22→List W := ![![[0, 8, 1, 2],[0, 2, 5, 6, 3],[0, 2, 1, 8],[1, 8, 0, 2],[1, 2, 5, 6, 4],[1, 2, 0, 8],[2, 0, 3, 6, 5],[3, 7, 4, 6],[3, 6, 4, 7],[4, 7, 3, 6],[4, 6, 3, 7],[5, 7, 3, 6],[5, 6, 3, 7],[],[9, 11, 14, 10],[9, 10, 14, 11],[9, 10, 14, 12],[10, 9, 11, 14],[11, 9, 12, 13],[11, 9, 10, 14],[12, 9, 11, 13],[12, 9, 10, 14]],![[0, 3, 6, 2],[0, 2, 6, 3],[0, 2, 4, 1, 8],[1, 5, 7, 4],[1, 4, 7, 5],[1, 4, 2, 0, 8],[2, 6, 7, 4],[2, 0, 3, 6],[3, 6, 7, 5],[3, 0, 2, 6],[4, 1, 5, 7],[5, 1, 4, 7],[6, 2, 4, 7],[],[9, 11, 14, 10],[9, 10, 14, 11],[9, 10, 14, 12],[10, 9, 11, 14],[11, 9, 12, 13],[11, 9, 10, 14],[12, 9, 11, 13],[12, 9, 10, 14]],![[0, 8, 1, 4, 2],[0, 8, 1, 5, 3],[0, 2, 4, 1, 8],[1, 8, 0, 2, 4],[1, 8, 0, 3, 5],[1, 4, 2, 0, 8],[2, 6, 7, 4],[2, 4, 7, 6],[3, 7, 6, 5],[3, 5, 6, 7],[4, 2, 6, 7],[5, 3, 7, 6],[6, 2, 4, 7],[],[9, 11, 14, 10],[9, 10, 14, 11],[9, 10, 14, 12],[10, 9, 11, 14],[11, 9, 12, 13],[11, 9, 10, 14],[12, 9, 11, 13],[12, 9, 10, 14]],![[0, 3, 6, 2],[0, 2, 6, 3],[0, 2, 4, 1, 8],[1, 5, 7, 4],[1, 4, 7, 5],[1, 4, 2, 0, 8],[2, 6, 5, 1, 4],[2, 0, 3, 6],[3, 0, 2, 6],[3, 6, 5, 7],[4, 1, 5, 7],[5, 7, 3, 6],[5, 1, 4, 7],[],[9, 11, 14, 10],[9, 10, 14, 11],[9, 10, 14, 12],[10, 9, 11, 14],[11, 9, 12, 13],[11, 9, 10, 14],[12, 9, 11, 13],[12, 9, 10, 14]],![[0, 5, 1, 4],[0, 4, 1, 5],[0, 4, 1, 3, 6],[1, 4, 2, 3],[1, 3, 2, 4],[1, 3, 2, 5],[2, 4, 1, 3],[2, 3, 1, 4],[2, 3, 1, 5],[3, 1, 4, 0, 6],[],[7, 9, 11, 8],[7, 8, 11, 9],[7, 8, 11, 13, 10],[8, 7, 9, 11],[8, 7, 9, 12],[9, 7, 8, 11],[9, 7, 8, 12],[10, 7, 8, 11, 13],[10, 7, 8, 12, 14],[11, 8, 7, 10, 13],[12, 8, 7, 10, 14]],![[0, 5, 1, 4],[0, 4, 1, 5],[0, 4, 1, 3, 6],[1, 4, 2, 3],[1, 3, 2, 4],[1, 3, 2, 5],[2, 4, 1, 3],[2, 3, 1, 4],[2, 3, 1, 5],[3, 1, 4, 0, 6],[],[7, 9, 12, 8],[7, 8, 12, 9],[7, 9, 14, 10],[8, 7, 10, 13, 11],[8, 7, 9, 12],[9, 7, 8, 12],[9, 7, 10, 14],[10, 14, 11, 13],[10, 7, 9, 14],[11, 14, 10, 13],[11, 13, 10, 14]],![[0, 5, 1, 4],[0, 4, 1, 5],[0, 4, 1, 3, 6],[1, 4, 2, 3],[1, 3, 2, 4],[1, 3, 2, 5],[2, 4, 1, 3],[2, 3, 1, 4],[2, 3, 1, 5],[3, 1, 4, 0, 6],[],[7, 9, 12, 8],[7, 8, 12, 9],[7, 9, 14, 10],[8, 7, 9, 14, 11],[8, 7, 9, 12],[9, 7, 8, 12],[9, 7, 10, 14],[10, 7, 8, 12, 13],[10, 7, 9, 14],[11, 8, 7, 9, 14],[12, 8, 7, 10, 13]],![[0, 5, 1, 4],[0, 4, 1, 5],[0, 4, 1, 3, 6],[1, 4, 2, 3],[1, 3, 2, 4],[1, 3, 2, 5],[2, 4, 1, 3],[2, 3, 1, 4],[2, 3, 1, 5],[3, 1, 4, 0, 6],[],[7, 9, 12, 8],[7, 8, 12, 9],[7, 8, 12, 11, 14, 10],[8, 7, 9, 12],[8, 7, 9, 13],[9, 7, 8, 12],[9, 7, 8, 13],[10, 7, 8, 12, 11, 14],[11, 13, 8, 12],[11, 12, 8, 13],[11, 12, 8, 7, 10, 14]],![[0, 5, 1, 4],[0, 4, 1, 5],[0, 4, 1, 3, 6],[1, 4, 2, 3],[1, 3, 2, 4],[1, 3, 2, 5],[2, 4, 1, 3],[2, 3, 1, 4],[2, 3, 1, 5],[3, 1, 4, 0, 6],[],[7, 9, 12, 8],[7, 8, 12, 9],[7, 8, 13, 10],[8, 7, 9, 12],[8, 7, 10, 13],[9, 7, 8, 12],[9, 7, 10, 14],[10, 7, 8, 13],[10, 7, 9, 14],[11, 13, 8, 12],[11, 12, 8, 13]],![[0, 5, 1, 4],[0, 4, 1, 5],[0, 4, 1, 3, 6],[1, 4, 2, 3],[1, 3, 2, 4],[1, 3, 2, 5],[2, 4, 1, 3],[2, 3, 1, 4],[2, 3, 1, 5],[3, 1, 4, 0, 6],[],[7, 12, 8, 11],[7, 11, 8, 12],[7, 11, 8, 10, 13],[8, 11, 9, 10],[8, 10, 9, 11],[8, 10, 9, 12],[9, 11, 8, 10],[9, 10, 8, 11],[9, 10, 8, 12],[10, 8, 11, 7, 13],[]]]
private def findPair (m : Model) (a b : W) : Fin 22 :=
  ((List.finRange 22).find? fun i=>pairs m i==(a,b) || pairs m i==(b,a)).getD 0

private theorem finds (m : Model) : ∀ a b : W,(model m).Adj a b→
    pairs m (findPair m a b)=(a,b)∨pairs m (findPair m a b)=(b,a) := by fin_cases m <;> decide

private def decidChain (p : W→W→Prop) [DecidableRel p] :
    (l : List W)→Decidable (l.IsChain p)
  | [] => isTrue List.isChain_nil
  | [a] => isTrue (List.isChain_singleton a)
  | a::b::t =>
    letI := decidChain p (b::t)
    decidable_of_iff (p a b ∧ (b::t).IsChain p) List.isChain_cons_cons.symm

private instance (p : W→W→Prop) [DecidableRel p] (l : List W) : Decidable (l.IsChain p) :=
  decidChain p l

private def deleted (m : Model) (i : Fin 22) : SimpleGraph W :=
  (model m).deleteEdges {s((pairs m i).1,(pairs m i).2)}

private instance (m : Model) (i : Fin 22) : DecidableRel (deleted m i).Adj :=
  fun a b => decidable_of_iff ((model m).Adj a b ∧ s(a,b)≠s((pairs m i).1,(pairs m i).2))
    (SimpleGraph.deleteEdges_adj.trans (by simp)).symm

private theorem pathCheck (m : Model) : ∀ i : Fin 22,
    ¬namedBridge m (pairs m i).1 (pairs m i).2 →
      (paths m i).head?=some (pairs m i).1 ∧
      (paths m i).getLast?=some (pairs m i).2 ∧
      (paths m i).IsChain (deleted m i).Adj := by fin_cases m <;> decide

private theorem bypass (m : Model) (i : Fin 22) (ne : ¬namedBridge m (pairs m i).1 (pairs m i).2) :
    ¬(model m).IsBridge s((pairs m i).1,(pairs m i).2) := by
  intro br
  obtain ⟨H,T,C⟩ := pathCheck m i ne
  have hn : paths m i≠[] := by intro nil; simp [nil] at H
  have hh : (paths m i).head hn=(pairs m i).1 := by rwa [List.head?_eq_some_head hn,Option.some.injEq] at H
  have ht : (paths m i).getLast hn=(pairs m i).2 := by rwa [List.getLast?_eq_some_getLast hn,Option.some.injEq] at T
  have W := SimpleGraph.Walk.ofSupport (paths m i) hn C
  exact SimpleGraph.isBridge_iff.mp br ⟨W.copy hh ht⟩

private def secondarySide (v : W) : Bool := decide (7≤v.val ∧ v.val<14)
private theorem ordinary_secondary : ∀ a b : W,(model 9).Adj a b →
    s(a,b)≠s((13:W),(14:W))→secondarySide a=secondarySide b := by decide

theorem second_bridge : (model 9).IsBridge s((13:W),(14:W)) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  have stay {a b : W} (p : ((model 9).deleteEdges {s((13:W),(14:W))}).Walk a b) :
      secondarySide a=secondarySide b := by
    induction p with
    | nil => rfl
    | cons h p ih =>
      have e := SimpleGraph.deleteEdges_adj.mp h
      exact (ordinary_secondary _ _ e.1 (by simpa using e.2)).trans ih
  exact (by decide : secondarySide 13≠secondarySide 14) (stay w)

theorem all_bridges (m : Model) (a b : W) (ab : (model m).Adj a b) :
    (model m).IsBridge s(a,b) ↔ namedBridge m a b := by
  constructor
  · intro br
    by_contra hn
    rcases finds m a b ab with e|e
    · exact bypass m (findPair m a b) (by rwa [e]) (by rwa [e])
    · exact bypass m (findPair m a b)
        (by rwa [e,namedBridge,Sym2.eq_swap])
        (by rwa [e,Sym2.eq_swap])
  · rintro (e|⟨rfl,e⟩)
    · rw [e]; exact internal_bridge m
    · rw [e]; exact second_bridge

#print axioms second_bridge
#print axioms all_bridges
end CubicAttachment.FifteenUnrestricted
