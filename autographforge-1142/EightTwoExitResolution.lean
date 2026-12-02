import EightTwoExitResolutionCheck0
import EightTwoExitResolutionCheck1
import EightTwoExitResolutionCheck2
import EightTwoExitResolutionCheck3
import EightTwoExitResolutionCheck4
import EightTwoExitResolutionCheck5
import EightTwoExitResolutionCheck6

namespace CubicAttachment.EightTwoExit
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem checks_all (i : ℕ) (h : i<certProgram.count) : RupLite.checks certProgram i=true := by
  change i<785 at h
  have B (b : Fin 50) (r : Fin 16) (e : b.val*16+r.val<785) :
      RupLite.checks certProgram (b.val*16+r.val)=true := by
    fin_cases b
    · exact checkedStep0 r
    · exact checkedStep1 r
    · exact checkedStep2 r
    · exact checkedStep3 r
    · exact checkedStep4 r
    · exact checkedStep5 r
    · exact checkedStep6 r
    · exact checkedStep7 r
    · exact checkedStep8 r
    · exact checkedStep9 r
    · exact checkedStep10 r
    · exact checkedStep11 r
    · exact checkedStep12 r
    · exact checkedStep13 r
    · exact checkedStep14 r
    · exact checkedStep15 r
    · exact checkedStep16 r
    · exact checkedStep17 r
    · exact checkedStep18 r
    · exact checkedStep19 r
    · exact checkedStep20 r
    · exact checkedStep21 r
    · exact checkedStep22 r
    · exact checkedStep23 r
    · exact checkedStep24 r
    · exact checkedStep25 r
    · exact checkedStep26 r
    · exact checkedStep27 r
    · exact checkedStep28 r
    · exact checkedStep29 r
    · exact checkedStep30 r
    · exact checkedStep31 r
    · exact checkedStep32 r
    · exact checkedStep33 r
    · exact checkedStep34 r
    · exact checkedStep35 r
    · exact checkedStep36 r
    · exact checkedStep37 r
    · exact checkedStep38 r
    · exact checkedStep39 r
    · exact checkedStep40 r
    · exact checkedStep41 r
    · exact checkedStep42 r
    · exact checkedStep43 r
    · exact checkedStep44 r
    · exact checkedStep45 r
    · exact checkedStep46 r
    · exact checkedStep47 r
    · exact checkedStep48 r
    · have lt : r.val<1 := by change 784+r.val<785 at e; omega
      exact checkedStep49 ⟨r,lt⟩
  let b : Fin 50 := ⟨i/16,by omega⟩
  let r : Fin 16 := ⟨i%16,by omega⟩
  have E : b.val*16+r.val=i := by dsimp [b,r]; omega
  rw [←E]
  exact B b r (E.symm ▸ h)

theorem contradiction_of_inputs (w : Word)
    (sat : ∀ i<certProgram.inputCount, CNF.Clause.eval (bitAssign w) (certProgram.input i)=true) : False := by
  have H := RupLite.all_proved sat checks_all 1140 (by decide)
  have last : RupLite.get certProgram 1140=[] := by decide
  rw [last,CNF.Clause.eval_nil] at H
  contradiction

#print axioms contradiction_of_inputs

end CubicAttachment.EightTwoExit
