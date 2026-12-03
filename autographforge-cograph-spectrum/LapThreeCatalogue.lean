import LapThreeComponents
import LapThresholdPlanarity
import LapDegreeThresholdClique

open Finset Matrix Polynomial SimpleGraph
namespace CographSpectrum
open LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def cycleConsecutive {k : ℕ} (i j : Fin k) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨
    (i.val=0 ∧ j.val+1=k) ∨ (j.val=0 ∧ i.val+1=k)

def IsChordal {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ k,4≤k → ¬∃ f : Fin k ↪ V,∀ i j,G.Adj (f i) (f j) ↔ cycleConsecutive i j

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev LapCapThree := ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤3

theorem row5037 (h : LapCapThree G) : IsChordal G := by
  intro k hk
  rintro ⟨f,hf⟩
  let g (i : Fin 4) : Fin k := ⟨i.val, i.isLt.trans_le hk⟩
  have gi : Function.Injective g := fun i j eq=>Fin.ext (congrArg (fun v : Fin k=>v.val) eq)
  let e : Fin 4 ↪ V := ⟨fun i=>f (g i),f.injective.comp gi⟩
  have edges (i j : Fin 4) (p : pathFour.Adj i j) : G.Adj (e i) (e j) := by
    apply (hf (g i) (g j)).mpr
    change i.val+1=j.val ∨ j.val+1=i.val at p
    exact p.imp_right Or.inl
  have bad := lap_bound_of_four_path G e edges 3 h
  norm_num at bad

theorem row5044 (h : LapCapThree G) : IsCograph G := lap_le_three_is_cograph G h

private theorem lt_four (h : LapCapThree G) :
    ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a<4 :=
  fun a r=>(h a r).trans_lt (by norm_num)

theorem row5036 (h : LapCapThree G) : G.CliqueFree 4 ∧ IsCograph G :=
  ⟨(row5025 G (lt_four G h)).1,row5044 G h⟩

theorem row5038 (h : LapCapThree G) : IsChordal G ∧ G.CliqueFree 4 :=
  ⟨row5037 G h,(row5036 G h).1⟩

theorem row5039 (h : LapCapThree G) : IsChordal G ∧ ClawFreeTree.ClawFree G :=
  ⟨row5037 G h,(row5025 G (lt_four G h)).2⟩

theorem row5040 (h : LapCapThree G) : IsChordal G ∧ IsCograph G := ⟨row5037 G h,row5044 G h⟩

theorem row5041 (h : LapCapThree G) : IsChordal G ∧ Planar G :=
  ⟨row5037 G h,planar_of_lap_lt_four G (lt_four G h)⟩

theorem row5042 (h : LapCapThree G) : IsChordal G ∧ G.maxDegree≤3 :=
  ⟨row5037 G h,(row5029 G (lt_four G h)).1⟩

theorem row5043 (h : LapCapThree G) : ClawFreeTree.ClawFree G ∧ IsCograph G :=
  ⟨(row5025 G (lt_four G h)).2,row5044 G h⟩

theorem row5045 (h : LapCapThree G) : Planar G ∧ IsCograph G :=
  ⟨(row5041 G h).2,row5044 G h⟩

theorem row5046 (h : LapCapThree G) : G.maxDegree≤3 ∧ IsCograph G :=
  ⟨(row5042 G h).2,row5044 G h⟩

#print axioms row5037
#print axioms row5041
#print axioms row5046
end CographSpectrum
