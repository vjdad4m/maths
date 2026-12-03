import NineteenBridgeCountsCheck0
import NineteenBridgeCountsCheck1
import NineteenBridgeCountsCheck2
import NineteenBridgeCountsCheck3
import NineteenBridgeCountsCheck4
import NineteenBridgeCountsCheck5
import NineteenBridgeCountsCheck6
import NineteenBridgeCountsCheck7

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem finds (m : Model) : ∀ a b : W,(model m).Adj a b→
    pairs m (findPair m a b)=(a,b)∨pairs m (findPair m a b)=(b,a) := by
  fin_cases m
  · exact finds0
  · exact finds1
  · exact finds2
  · exact finds3
  · exact finds4
  · exact finds5
  · exact finds6
  · exact finds7
  · exact finds8
  · exact finds9
  · exact finds10
  · exact finds11
  · exact finds12
  · exact finds13
  · exact finds14
  · exact finds15
  · exact finds16
  · exact finds17
  · exact finds18
  · exact finds19
  · exact finds20
  · exact finds21
  · exact finds22
  · exact finds23
  · exact finds24
  · exact finds25
  · exact finds26
  · exact finds27
  · exact finds28

private theorem pathCheck (m : Model) : ∀ i : Fin 28,
    ¬namedBridge m (pairs m i).1 (pairs m i).2 →
      (paths m i).head?=some (pairs m i).1 ∧
      (paths m i).getLast?=some (pairs m i).2 ∧
      (paths m i).IsChain (deleted m i).Adj := by
  fin_cases m
  · exact pathCheck0
  · exact pathCheck1
  · exact pathCheck2
  · exact pathCheck3
  · exact pathCheck4
  · exact pathCheck5
  · exact pathCheck6
  · exact pathCheck7
  · exact pathCheck8
  · exact pathCheck9
  · exact pathCheck10
  · exact pathCheck11
  · exact pathCheck12
  · exact pathCheck13
  · exact pathCheck14
  · exact pathCheck15
  · exact pathCheck16
  · exact pathCheck17
  · exact pathCheck18
  · exact pathCheck19
  · exact pathCheck20
  · exact pathCheck21
  · exact pathCheck22
  · exact pathCheck23
  · exact pathCheck24
  · exact pathCheck25
  · exact pathCheck26
  · exact pathCheck27
  · exact pathCheck28

private theorem bypass (m : Model) (i : Fin 28) (ne : ¬namedBridge m (pairs m i).1 (pairs m i).2) :
    ¬(model m).IsBridge s((pairs m i).1,(pairs m i).2) := by
  intro br
  obtain ⟨H,T,C⟩ := pathCheck m i ne
  have hn : paths m i≠[] := by intro nil; simp [nil] at H
  have hh : (paths m i).head hn=(pairs m i).1 := by rwa [List.head?_eq_some_head hn,Option.some.injEq] at H
  have ht : (paths m i).getLast hn=(pairs m i).2 := by rwa [List.getLast?_eq_some_getLast hn,Option.some.injEq] at T
  have W := SimpleGraph.Walk.ofSupport (paths m i) hn C
  exact SimpleGraph.isBridge_iff.mp br ⟨W.copy hh ht⟩

private def secondarySide (v : W) : Bool := decide (9≤v.val ∧ v.val<18)
private theorem ordinary_secondary : ∀ a b : W,(model 11).Adj a b →
    s(a,b)≠s((17:W),(18:W))→secondarySide a=secondarySide b := by decide

theorem second_bridge : (model 11).IsBridge s((17:W),(18:W)) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨w⟩
  have stay {a b : W} (p : ((model 11).deleteEdges {s((17:W),(18:W))}).Walk a b) :
      secondarySide a=secondarySide b := by
    induction p with
    | nil => rfl
    | cons h p ih =>
      have e := SimpleGraph.deleteEdges_adj.mp h
      exact (ordinary_secondary _ _ e.1 (by simpa using e.2)).trans ih
  exact (by decide : secondarySide 17≠secondarySide 18) (stay w)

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
end CubicAttachment.NineteenBridge
