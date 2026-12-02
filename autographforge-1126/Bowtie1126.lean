import ExactClawZ
import Mathlib.Tactic.FinCases

/-! The two-unit gap is attained on two triangles sharing one vertex. -/
namespace PlanarComplementForcing.Bowtie
open Finset SimpleGraph

abbrev V := Fin 5

def bit (a b : V) : Bool :=
  if a=b then false
  else decide (a=0∨b=0∨(a=1∧b=2)∨(a=2∧b=1)∨(a=3∧b=4)∨(a=4∧b=3))

private theorem sym : ∀ a b,bit a b=bit b a := by decide
private theorem loop : ∀ a,bit a a=false := by decide

def G : SimpleGraph V where
  Adj a b := bit a b=true
  symm := ⟨fun a b h=>by rw [sym]; exact h⟩
  loopless := ⟨fun a h=>by rw [loop] at h; contradiction⟩

instance : DecidableRel G.Adj := fun a b=>inferInstanceAs (Decidable (bit a b=true))

theorem cograph : CographBurning.Cograph G := by unfold CographBurning.Cograph; decide
theorem claw : ClawFree G := by unfold ClawFree; decide

private theorem center : ∀ a : V,a≠0→G.Adj 0 a := by decide

theorem connected : G.Connected := by
  have P (v : V) : G.Reachable 0 v := by
    by_cases h : v=0
    · rw [h]
    · exact (center v h).reachable
  exact ⟨fun a b=>(P a).symm.trans (P b)⟩

theorem sharp : number G=3 ∧ TriangleForcing.forcingNumber G 2=1 := by
  classical
  constructor
  · rw [connected_zero_exact G connected claw cograph]
    have h : ∃ a b,Gᶜ.Adj a b := ⟨1,3,by decide⟩
    rw [if_pos h]
    decide
  · rw [normalized_exact G 2 connected claw cograph]
    decide

theorem numberTwo_agrees (H : SimpleGraph V) [DecidableRel H.Adj] :
    numberTwo H=TriangleForcing.forcingNumber H 2 := by
  unfold numberTwo TriangleForcing.forcingNumber
  apply congrArg sInf
  ext n
  simp [and_comm]

theorem normalized_1126_sharp : number G=numberTwo G+2 := by
  rw [numberTwo_agrees,sharp.1,sharp.2]

#print axioms sharp
#print axioms normalized_1126_sharp
end PlanarComplementForcing.Bowtie
