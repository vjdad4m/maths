import BurningHeight
import PortablePrisms

namespace BurningObstructionTail
open Finset SimpleGraph CubicAttachment BurningHeight
set_option maxHeartbeats 250000
set_option linter.unusedSimpArgs false

abbrev K := Prisms.p0
instance : NeZero K.size := ⟨by decide⟩
abbrev Core := Fin K.size
abbrev Tail := Fin 211
abbrev V := Core ⊕ Tail
def c (i : Core) : V := .inl i
def t (i : Tail) : V := .inr i

def edges : V → V → Prop
  | .inl i,.inl j => K.G.Adj i j
  | .inl i,.inr j => i=0 ∧ j=0
  | .inr j,.inl i => i=0 ∧ j=0
  | .inr i,.inr j => i.val+1=j.val ∨ j.val+1=i.val

instance : DecidableRel edges := by
  intro u v
  cases u with
  | inl i =>
    cases v with
    | inl j => exact inferInstanceAs (Decidable (K.G.Adj i j))
    | inr j => exact inferInstanceAs (Decidable (i=0 ∧ j=0))
  | inr i =>
    cases v with
    | inl j => exact inferInstanceAs (Decidable (j=0 ∧ i=0))
    | inr j => exact inferInstanceAs (Decidable (i.val+1=j.val ∨ j.val+1=i.val))

def graph : SimpleGraph V where
  Adj := edges
  symm := ⟨by
    intro u v e
    cases u <;> cases v
    · exact SimpleGraph.Adj.symm (G:=K.G) e
    · exact e
    · exact e
    · exact (Or.symm e)⟩
  loopless := ⟨by
    intro u
    cases u
    · exact K.aLoop _
    · simp [edges]⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel edges)

private theorem reach_tail (i : ℕ) (hi : i<211) :
    graph.Reachable (t 0) (t ⟨i,hi⟩) := by
  induction i with
  | zero => exact Reachable.rfl
  | succ i ih =>
    apply (ih (by omega)).trans
    apply Adj.reachable
    exact Or.inl rfl

private theorem reach_zero_core (i : Core) : graph.Reachable (c 0) (c i) := by
  have E (a b : Core) (e : K.bit a b=true) : graph.Reachable (c a) (c b) :=
    Adj.reachable (G:=graph) e
  have p3 := (E 0 6 (by decide)).trans (E 6 3 (by decide))
  fin_cases i
  · exact Reachable.rfl
  · exact p3.trans (E 3 1 (by decide))
  · exact p3.trans (E 3 2 (by decide))
  · exact p3
  · exact E 0 4 (by decide)
  · exact E 0 5 (by decide)
  · exact E 0 6 (by decide)

theorem connected : graph.Connected := by
  have all (v : V) : graph.Reachable (c 0) v := by
    cases v with
    | inl i => exact reach_zero_core i
    | inr i =>
      exact (Adj.reachable (G:=graph) (u:=c 0) (v:=t 0) ⟨rfl,rfl⟩).trans (reach_tail i.val i.isLt)
  exact ⟨fun u v => (all u).symm.trans (all v)⟩

def coreN (i : Core) : Finset V :=
  (K.G.neighborFinset i).map ⟨c,Sum.inl_injective⟩

private theorem coreN_subset (i : Core) : coreN i ⊆ graph.neighborFinset (c i) := by
  intro v hv
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
  exact (graph.mem_neighborFinset _ _).mpr ((K.G.mem_neighborFinset _ _).mp hj)

private theorem core_cap (i : Core) : graph.degree (c i) ≤ 4 := by
  rw [←graph.card_neighborFinset_eq_degree]
  have sub : graph.neighborFinset (c i) ⊆ insert (t 0) (coreN i) := by
    intro v hv
    have e := (graph.mem_neighborFinset _ _).mp hv
    cases v with
    | inl j =>
      apply Finset.mem_insert_of_mem
      exact Finset.mem_map.mpr ⟨j,(K.G.mem_neighborFinset _ _).mpr e,rfl⟩
    | inr j =>
      change i=0 ∧ j=0 at e
      rw [e.2]
      exact Finset.mem_insert_self _ _
  have x := Finset.card_le_card sub
  have y := Finset.card_insert_le (t 0) (coreN i)
  have w : (coreN i).card ≤ 3 := by
    rw [coreN,Finset.card_map,K.G.card_neighborFinset_eq_degree,K.deg]
    split <;> omega
  omega

private def prev (i : Tail) : Tail := ⟨i.val-1,by omega⟩
private def next (i : Tail) : Tail := if h : i.val+1<211 then ⟨i.val+1,h⟩ else i

private theorem tail_cap (i : Tail) : graph.degree (t i) ≤ 4 := by
  rw [←graph.card_neighborFinset_eq_degree]
  have sub : graph.neighborFinset (t i) ⊆ {c 0,t (prev i),t (next i)} := by
    intro v hv
    have e := (graph.mem_neighborFinset _ _).mp hv
    cases v with
    | inl j =>
      change j=0 ∧ i=0 at e
      rw [e.1]
      exact Finset.mem_insert_self _ _
    | inr j =>
      change i.val+1=j.val ∨ j.val+1=i.val at e
      rcases e with e|e
      · have w : j=next i := by
          unfold next
          rw [dif_pos (show i.val+1<211 by omega)]
          exact Fin.ext e.symm
        rw [w]
        simp [t]
      · have w : j=prev i := by apply Fin.ext; change j.val=i.val-1; omega
        rw [w]
        simp [t]
  have k := Finset.card_le_card sub
  have q := Finset.card_insert_le (c 0) ({t (prev i),t (next i)} : Finset V)
  have w := Finset.card_insert_le (t (prev i)) ({t (next i)} : Finset V)
  simp only [Finset.card_singleton] at w
  omega

theorem degree_cap (v : V) : graph.degree v ≤ 4 := by
  cases v
  · exact core_cap _
  · exact tail_cap _

theorem not_subcubic : ¬ graph.maxDegree≤3 := by
  intro h
  have cap := (graph.degree_le_maxDegree (c 0)).trans h
  rw [←graph.card_neighborFinset_eq_degree] at cap
  have sub : insert (t 0) (coreN 0) ⊆ graph.neighborFinset (c 0) := by
    apply Finset.insert_subset_iff.mpr
    exact ⟨(graph.mem_neighborFinset _ _).mpr ⟨rfl,rfl⟩,coreN_subset 0⟩
  have z : t 0 ∉ coreN 0 := by
    intro hv
    obtain ⟨_,_,e⟩ := Finset.mem_map.mp hv
    change Sum.inl _ = Sum.inr _ at e
    cases e
  have r := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem z,coreN,Finset.card_map,K.G.card_neighborFinset_eq_degree,K.deg] at r
  have p : (0 : Core) ≠ K.port := by decide
  simp only [if_neg p] at r
  omega

def height : V → ℕ
  | .inl _ => 0
  | .inr i => i.val

theorem burning_gt_ten : 10 < burningNumber graph := by
  let f (i : Fin 11) : V := t ⟨i.val*21,by omega⟩
  refine burning_gt_of_height graph connected height ?_ 10 f (fun _=>rfl)
  intro u v e
  cases u with
  | inl i =>
    cases v with
    | inl j => simp [height]
    | inr j =>
      change i=0 ∧ j=0 at e
      rw [e.2]
      simp [height]
  | inr i =>
    cases v with
    | inl j =>
      change j=0 ∧ i=0 at e
      rw [e.2]
      simp [height]
    | inr j =>
      change i.val+1=j.val ∨ j.val+1=i.val at e
      change i.val≤j.val+1 ∧ j.val≤i.val+1
      omega

end BurningObstructionTail
