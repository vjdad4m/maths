import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! The seven-bit board for a triangle-free six-vertex graph with a degree-three pivot. -/
namespace CubicAttachment.SixTwoExit
open Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 35000

abbrev V := Fin 6
abbrev Word := Fin 128

private def fixed (a b : V) : Bool :=
  decide ((a=0 ∧ 0<b.val ∧ b.val≤3) ∨ (b=0 ∧ 0<a.val ∧ a.val≤3))
def index (a b : V) : Fin 8 := ![![7,7,7,7,7,7],![7,7,7,7,0,3],![7,7,7,7,1,4],![7,7,7,7,2,5],![7,0,1,2,7,6],![7,3,4,5,6,7]] a b

def bit (w : Word) (a b : V) : Bool :=
  fixed a b || (if index a b=7 then false else w.val.testBit (index a b).val)
private theorem index_symm : ∀ a b,index a b=index b a := by decide
private theorem fixed_symm : ∀ a b,fixed a b=fixed b a := by decide
private theorem loop : ∀ a,fixed a a=false ∧ index a a=7 := by decide

def model (w : Word) : SimpleGraph V where
  Adj a b := bit w a b=true
  symm := ⟨by intro a b h; simpa [bit,index_symm b a,fixed_symm b a] using h⟩
  loopless := ⟨by intro a h; simp [bit,(loop a).1,(loop a).2] at h⟩

instance (w : Word) : DecidableRel (model w).Adj :=
  fun a b => inferInstanceAs (Decidable (bit w a b=true))

def Good (w : Word) : Prop :=
  (∀ a,(model w).degree a≤3) ∧ (∑ a,(model w).degree a)=16 ∧
  (∀ a b c,(model w).Adj a b→(model w).Adj a c→¬(model w).Adj b c)

instance (w : Word) : Decidable (Good w) := by unfold Good; infer_instance

theorem board_exact : ∀ w : Word,Good w ↔
    w=62 ∨ w=61 ∨ w=59 ∨ w=55 ∨ w=47 ∨ w=31 := by decide +kernel

#print axioms board_exact
end CubicAttachment.SixTwoExit
