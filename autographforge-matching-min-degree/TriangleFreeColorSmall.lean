import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace TriangleFreeColorSmall
set_option linter.unusedSimpArgs false
open SimpleGraph Finset
def NoTriangle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c,G.Adj a b → G.Adj a c → ¬G.Adj b c

private def ix (a b : Fin 4) : Fin 6 :=
  if a=0 ∧ b=1 then 0 else if a=0 ∧ b=2 then 1 else if a=0 ∧ b=3 then 2
  else if a=1 ∧ b=2 then 3 else if a=1 ∧ b=3 then 4 else 5
private def adj4 (s : Fin 6→Bool) (a b : Fin 4) : Prop :=
  a≠b ∧ s (ix (min a b) (max a b))=true
private instance (s : Fin 6→Bool) (a b : Fin 4) : Decidable (adj4 s a b) := by
  unfold adj4; infer_instance

private theorem finite_two : ∀ s : Fin 6→Bool,
    (∀ a b c,adj4 s a b → adj4 s a c → ¬adj4 s b c) →
    ∃ f : Fin 4→Fin 2,∀ a b,adj4 s a b → f a≠f b := by decide +kernel

private def weights (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] : Fin 6→Bool :=
  ![decide (G.Adj 0 1), decide (G.Adj 0 2), decide (G.Adj 0 3),
    decide (G.Adj 1 2), decide (G.Adj 1 3), decide (G.Adj 2 3)]

private theorem weights_ok (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (a b : Fin 4) :
    adj4 (weights G) a b ↔ G.Adj a b := by
  fin_cases a <;> fin_cases b <;>
  simp [adj4,weights,ix,min_def,max_def] <;> exact adj_comm G _ _

theorem color_four (G : SimpleGraph (Fin 4)) (no : NoTriangle G) : G.Colorable 2 := by
  classical
  have t : ∀ a b c,adj4 (weights G) a b → adj4 (weights G) a c → ¬adj4 (weights G) b c := by
    simpa only [weights_ok,NoTriangle] using no
  obtain ⟨f,valid⟩ := finite_two (weights G) t
  exact ⟨Coloring.mk f (fun {a b} e=>valid a b ((weights_ok G a b).mpr e))⟩

theorem color_small {V : Type*} [Fintype V] (G : SimpleGraph V) (no : NoTriangle G)
    (sm : Fintype.card V≤4) : G.Colorable 2 := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V≤Fintype.card (Fin 4) by simpa using sm)
  let H := G.map f
  have prop : NoTriangle H := by
    intro a b c ab ac bc
    obtain ⟨u,v,e,eqU,eqV⟩ := (map_adj f G a b).mp ab
    obtain ⟨u',w,e',eqU',eqW⟩ := (map_adj f G a c).mp ac
    have d : u=u' := f.injective (eqU.trans eqU'.symm)
    subst u'
    have h : G.Adj v w := SimpleGraph.map_adj_apply.mp (eqV.symm ▸ eqW.symm ▸ bc)
    exact no u v w e e' h
  obtain ⟨C⟩ := color_four H prop
  exact ⟨Coloring.mk (fun v=>C (f v)) (fun {_ _} e=>C.valid (SimpleGraph.map_adj_apply.mpr e))⟩

#print axioms color_small
end TriangleFreeColorSmall
