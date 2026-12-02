import TenPortCert2validPart0
import TenPortCert2validPart1
import TenPortCert2validPart2
import TenPortCert2checkedPart0
import TenPortCert2checkedPart1
import TenPortCert2checkedPart2
import TenPortCert2checkedPart3
import TenPortCert2checkedPart4
import TenPortCert2checkedPart5

namespace CubicAttachment.TenTwoExit.Cert2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem valid_all (i : ℕ) (h : i<P.inputCount) : (input (i)).Valid 2 := by
  change i<282 at h
  have B (b : Fin 18) (r : Fin 16) (e : b.val*16+r.val<282) :
      (input (b.val*16+r.val)).Valid 2 := by
    fin_cases b
    · exact valid0 r
    · exact valid1 r
    · exact valid2 r
    · exact valid3 r
    · exact valid4 r
    · exact valid5 r
    · exact valid6 r
    · exact valid7 r
    · exact valid8 r
    · exact valid9 r
    · exact valid10 r
    · exact valid11 r
    · exact valid12 r
    · exact valid13 r
    · exact valid14 r
    · exact valid15 r
    · exact valid16 r
    · have lt : r.val<10 := by change 272+r.val<282 at e; omega
      exact valid17 ⟨r,lt⟩

  let b : Fin 18 := ⟨i/16,by omega⟩
  let r : Fin 16 := ⟨i%16,by omega⟩
  have E : b.val*16+r.val=i := by dsimp [b,r]; omega
  rw [←E]
  exact B b r (E.symm ▸ h)

private theorem checked_all (i : ℕ) (h : i<P.count) : RupLite.checks P (i)=true := by
  change i<699 at h
  have B (b : Fin 44) (r : Fin 16) (e : b.val*16+r.val<699) :
      RupLite.checks P (b.val*16+r.val)=true := by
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
    · exact checked23 r
    · exact checked24 r
    · exact checked25 r
    · exact checked26 r
    · exact checked27 r
    · exact checked28 r
    · exact checked29 r
    · exact checked30 r
    · exact checked31 r
    · exact checked32 r
    · exact checked33 r
    · exact checked34 r
    · exact checked35 r
    · exact checked36 r
    · exact checked37 r
    · exact checked38 r
    · exact checked39 r
    · exact checked40 r
    · exact checked41 r
    · exact checked42 r
    · have lt : r.val<11 := by change 688+r.val<699 at e; omega
      exact checked43 ⟨r,lt⟩

  let b : Fin 44 := ⟨i/16,by omega⟩
  let r : Fin 16 := ⟨i%16,by omega⟩
  have E : b.val*16+r.val=i := by dsimp [b,r]; omega
  rw [←E]
  exact B b r (E.symm ▸ h)

theorem contradiction_at (a : Atom→Bool)
    (sat : ∀ O : Origin,O.Valid 2→CNF.Clause.eval a (O.clause 2)=true) : False := by
  have sf : ∀ i<P.inputCount,CNF.Clause.eval a (P.input i)=true := by
    intro i hi
    exact sat (input i) (valid_all i hi)
  have H := RupLite.all_proved sf checked_all 980 (by decide)
  have last : RupLite.get P 980=[] := by decide
  rw [last,CNF.Clause.eval_nil] at H
  contradiction
#print axioms contradiction_at

end CubicAttachment.TenTwoExit.Cert2
