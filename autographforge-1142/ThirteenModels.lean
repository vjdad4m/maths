import AttachmentDrawing
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases

/-! Eleven explicit planar, connected thirteen-vertex one-port models. -/
namespace CubicAttachment.ThirteenPort
open Finset SimpleGraph PlanarCertificates PlaneDiagram
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev V := Fin 13
abbrev Model := Fin 11

def masks (m : Model) : V→ℕ := ![![4108,4144,145,2305,518,3074,3328,772,200,1168,608,104,3],![4108,4144,273,2305,518,3074,896,3136,76,1104,672,168,3],![4108,4144,273,545,1030,2058,896,3136,1092,2120,400,672,3],![4108,4144,273,545,1030,2058,1408,2624,580,392,2128,1184,3],![4108,4144,529,769,2054,3074,896,3136,1096,76,416,176,3],![4108,4144,769,1281,2562,3074,896,3136,76,84,168,176,3],![4108,4116,35,769,1058,2068,896,3136,1096,2120,400,672,3],![4108,4116,35,273,522,3076,896,3136,1096,2128,416,672,3],![4108,4116,35,769,2562,3076,896,3136,1096,88,416,176,3],![4108,4116,35,1281,2562,3076,1408,2624,584,400,104,176,3],![4108,4108,19,259,548,3088,896,3136,1096,2128,416,672,3]] m
def parent (m : Model) : V→V := ![![12,12,0,0,1,1,8,2,3,4,5,3,12],![12,12,0,0,1,1,8,11,2,4,5,3,12],![12,12,0,0,1,1,8,10,2,3,4,5,12],![12,12,0,0,1,1,8,9,2,3,4,5,12],![12,12,0,0,1,1,9,11,3,2,5,4,12],![12,12,0,0,1,1,8,10,2,2,3,4,12],![12,12,0,0,1,2,8,10,3,3,4,5,12],![12,12,0,0,1,2,8,10,3,4,5,5,12],![12,12,0,0,1,2,8,11,3,3,5,4,12],![12,12,0,0,1,2,8,9,3,4,3,4,12],![12,12,0,0,2,4,8,6,3,4,8,5,12]] m
def level (m : Model) : V→ℕ := ![![1,1,2,2,2,2,4,3,3,3,3,3,0],![1,1,2,2,2,2,4,4,3,3,3,3,0],![1,1,2,2,2,2,4,4,3,3,3,3,0],![1,1,2,2,2,2,4,4,3,3,3,3,0],![1,1,2,2,2,2,4,4,3,3,3,3,0],![1,1,2,2,2,2,4,4,3,3,3,3,0],![1,1,2,2,2,3,4,4,3,3,3,4,0],![1,1,2,2,2,3,4,5,3,3,4,4,0],![1,1,2,2,2,3,4,4,3,3,4,3,0],![1,1,2,2,2,3,4,4,3,3,3,3,0],![1,1,2,2,3,4,4,5,3,4,4,5,0]] m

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

theorem model_degree (m : Model) : ∀ a : V,(model m).degree a=if a=12 then 2 else 3 := by
  fin_cases m <;> decide

theorem model_triangle_free (m : Model) :
    ∀ a b c : V,(model m).Adj a b→(model m).Adj a c→¬(model m).Adj b c := by
  fin_cases m <;> decide

private theorem next (m : Model) : ∀ a : V,a≠12→
    (model m).Adj a (parent m a) ∧ level m (parent m a)<level m a := by
  fin_cases m <;> decide

theorem model_connected (m : Model) : (model m).Connected := by
  have reached (a : V) : (model m).Reachable a 12 := by
    induction a using (measure (level m)).wf.induction with
    | h a ih =>
      by_cases endp : a=12
      · exact endp ▸ .rfl
      · have j := next m a endp
        exact j.1.reachable.trans (ih (parent m a) j.2)
  exact ⟨fun a b=>(reached a).trans (reached b).symm⟩
def kit (m : Model) : Kit where
  size := 13
  port := 12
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

end CubicAttachment.ThirteenPort
