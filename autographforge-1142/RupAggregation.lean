import RupChecks0
import RupChecks1
import RupChecks2
import RupChecks3
import RupChecks4
import RupChecks5

import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card

namespace PlanarObstructionData
open Std.Sat PlanarCertificates
set_option maxHeartbeats 6000000
set_option maxRecDepth 35000

theorem certificate_valid : ∀ i<certificate.count,RupLite.checks certificate i=true := by
  intro i hi
  change i<1533 at hi
  have B (b : Fin 24) (r : Fin 64) (h : b.val*64+r.val<1533) :
      RupLite.checks certificate (b.val*64+r.val)=true := by
    fin_cases b
    · exact checked0 r
    · exact checked1 r
    · exact checked2 r
    · exact checked3 r
    · exact checked4 r
    · exact checked5 r
    · exact checked6 r
    · exact checked7 r
    · exact checked8 r
    · exact checked9 r
    · exact checked10 r
    · exact checked11 r
    · exact checked12 r
    · exact checked13 r
    · exact checked14 r
    · exact checked15 r
    · exact checked16 r
    · exact checked17 r
    · exact checked18 r
    · exact checked19 r
    · exact checked20 r
    · exact checked21 r
    · exact checked22 r
    · have h' : r.val<61 := by
        change 23*64+r.val<1533 at h
        omega
      exact checked23 (⟨r.val,h'⟩ : Fin 61)
  let b : Fin 24 := ⟨i/64,by omega⟩
  let r : Fin 64 := ⟨i%64,by omega⟩
  have eq : b.val*64+r.val=i := by dsimp [b,r]; omega
  rw [←eq]
  exact B b r (eq.symm ▸ hi)

theorem no_generic_diagram (p : V→Point) (hp : Generic p) (nc : NoCross p) : False := by
  have sz : 1854+1532 < certificate.inputCount+certificate.count := by decide
  have H := RupLite.all_proved (P:=certificate) (a:=assign p) (indexedSat p hp nc)
    certificate_valid _ sz
  rw [final_empty,CNF.Clause.eval_nil] at H
  contradiction

#print axioms certificate_valid
#print axioms no_generic_diagram
end PlanarObstructionData
