import DagSevenFastSwap0
import DagSevenFastSwap1
import DagSevenFastSwap2
import DagSevenFastSwap3
import DagSevenFastSwap4
import DagSevenFastSwap5

open DagPathSquare
namespace DagSeven

theorem fast_swap_action (m : Mask) (i : Fin 6)
    (miss : graph m i.castSucc i.succ=false) :
    graph (fastSwapMask m i)=rename (graph m) (swapAdjacent i) := by
  fin_cases i
  · exact fast_swap_0_action m miss
  · exact fast_swap_1_action m miss
  · exact fast_swap_2_action m miss
  · exact fast_swap_3_action m miss
  · exact fast_swap_4_action m miss
  · exact fast_swap_5_action m miss

theorem fast_swap_iso (m : Mask) (i : Fin 6) (miss : graph m i.castSucc i.succ=false) :
    Iso (graph m) (graph (fastSwapMask m i)) := by
  rw [fast_swap_action m i miss]
  refine ⟨swapAdjacent i,fun a b=>?_⟩
  simp only [rename,swapAdjacent,Equiv.swap_apply_self]

def IsFastMinimum (m : Mask) : Prop :=
  ∀ i : Fin 6, graph m i.castSucc i.succ=false → m≤fastSwapMask m i

instance (m : Mask) : Decidable (IsFastMinimum m) := by unfold IsFastMinimum; infer_instance

theorem fast_minima_suffice (decodeKey : Nat→Mask)
    (cert : ∀ m : Mask, IsFastMinimum m → Iso (graph m) (graph (decodeKey (key (graph m)))))
    (m : Mask) : Iso (graph m) (graph (decodeKey (key (graph m)))) := by
  classical
  induction m using Fin.strong_induction_on with
  | h m ih =>
    by_cases low : IsFastMinimum m
    · exact cert m low
    · unfold IsFastMinimum at low
      push Not at low
      obtain ⟨i,miss,lt⟩ := low
      have iso := fast_swap_iso m i miss
      have same := key_eq (sameDeck_of_iso iso)
      obtain ⟨p,hp⟩ := iso
      obtain ⟨q,hq⟩ := ih (fastSwapMask m i) lt
      rw [←same] at hq
      exact ⟨p.trans q,fun u v=>(hp u v).trans (hq _ _)⟩

#print axioms fast_minima_suffice
end DagSeven
