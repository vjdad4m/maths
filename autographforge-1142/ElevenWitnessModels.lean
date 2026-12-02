import AttachmentDrawing
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases

/-! Three explicit planar, connected eleven-vertex one-port models. -/
namespace CubicAttachment.ElevenWitnessPort
open Finset SimpleGraph PlanarCertificates PlaneDiagram
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev V := Fin 11
abbrev Model := Fin 3

def masks (m : Model) : V→ℕ := ![![1036,1044,35,193,322,388,536,552,560,448,3],![1036,1072,81,161,262,522,388,584,592,416,3],![1036,1104,49,161,262,524,386,584,592,416,3]] m
def parent (m : Model) : V→V := ![![10,10,0,0,1,2,3,3,4,6,10],![10,10,0,0,1,1,2,3,4,5,10],![10,10,0,0,1,2,1,3,4,5,10]] m
def level (m : Model) : V→ℕ := ![![1,1,2,2,2,3,3,3,3,4,0],![1,1,2,2,2,2,3,3,3,3,0],![1,1,2,2,2,3,2,3,3,4,0]] m

def bit (m : Model) (a b : V) : Bool := (masks m a).testBit b.val

def model (m : Model) : SimpleGraph V where
  Adj a b := bit m a b=true
  symm := ⟨by
    have A : ∀ a b : V,bit m a b=bit m b a := by
      fin_cases m <;> decide
    intro a b h
    rw [A]
    exact h⟩
  loopless := ⟨by
    have A : ∀ a : V,bit m a a=false := by
      fin_cases m <;> decide
    intro a e
    rw [A] at e
    contradiction⟩

instance (m : Model) : DecidableRel (model m).Adj :=
  fun a b=>inferInstanceAs (Decidable (bit m a b=true))

theorem model_degree (m : Model) : ∀ a : V,(model m).degree a=if a=10 then 2 else 3 := by
  fin_cases m <;> decide

theorem model_triangle_free (m : Model) :
    ∀ a b c : V,(model m).Adj a b→(model m).Adj a c→¬(model m).Adj b c := by
  fin_cases m <;> decide

private theorem next (m : Model) : ∀ a : V,a≠10→
    (model m).Adj a (parent m a) ∧ level m (parent m a)<level m a := by
  fin_cases m <;> decide

theorem model_connected (m : Model) : (model m).Connected := by
  have reached (a : V) : (model m).Reachable a 10 := by
    induction a using (measure (level m)).wf.induction with
    | h a ih =>
      by_cases endp : a=10
      · exact endp ▸ .rfl
      · have j := next m a endp
        exact j.1.reachable.trans (ih (parent m a) j.2)
  exact ⟨fun a b=>(reached a).trans (reached b).symm⟩
def kit (m : Model) : Kit where
  size := 11
  port := 10
  bit := bit m
  bsymm a b h := (model m).adj_symm h
  bloop a := by
    cases e : bit m a a
    · rfl
    · exact ((model m).loopless.irrefl a e).elim
  btri a b c ab ac := by
    cases e : bit m b c
    · rfl
    · exact (model_triangle_free m a b c ab ac e).elim
  degreeOK a := by
    have H := model_degree m a
    rw [←card_neighborFinset_eq_degree] at H
    have E : (model m).neighborFinset a=(univ.filter fun b=>bit m a b=true) := by
      ext b
      simp only [mem_neighborFinset,mem_filter,mem_univ,true_and]
      rfl
    rwa [E] at H
  parent := parent m
  level := level m
  parentOK a h :=
    let j := next m a h
    ⟨(model m).adj_symm j.1,j.2⟩

theorem kit_graph (m : Model) : (kit m).G = model m := by
  ext a b
  rfl

end CubicAttachment.ElevenWitnessPort
