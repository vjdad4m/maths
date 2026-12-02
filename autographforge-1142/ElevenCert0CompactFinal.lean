import ElevenCert0Compact0
import ElevenCert0Compact1
import ElevenCert0Compact2
import ElevenCert0Compact3
import ElevenCert0Compact4
import ElevenCert0Compact5
import ElevenCert0Compact6

namespace CubicAttachment.ElevenPort.Cert0Split
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false


private theorem ins_all (i : ℕ) (hi : i<760) : (origin i).Valid 0 ∧ raw i=(origin i).clause 0 := by
  have B (b : Fin 48) (r : Fin 16) (h : b.val*16+r.val<760) :
      (origin (b.val*16+r.val)).Valid 0 ∧ raw (b.val*16+r.val)=(origin (b.val*16+r.val)).clause 0 := by
    fin_cases b
    · exact ins0 r
    · exact ins1 r
    · exact ins2 r
    · exact ins3 r
    · exact ins4 r
    · exact ins5 r
    · exact ins6 r
    · exact ins7 r
    · exact ins8 r
    · exact ins9 r
    · exact ins10 r
    · exact ins11 r
    · exact ins12 r
    · exact ins13 r
    · exact ins14 r
    · exact ins15 r
    · exact ins16 r
    · exact ins17 r
    · exact ins18 r
    · exact ins19 r
    · exact ins20 r
    · exact ins21 r
    · exact ins22 r
    · exact ins23 r
    · exact ins24 r
    · exact ins25 r
    · exact ins26 r
    · exact ins27 r
    · exact ins28 r
    · exact ins29 r
    · exact ins30 r
    · exact ins31 r
    · exact ins32 r
    · exact ins33 r
    · exact ins34 r
    · exact ins35 r
    · exact ins36 r
    · exact ins37 r
    · exact ins38 r
    · exact ins39 r
    · exact ins40 r
    · exact ins41 r
    · exact ins42 r
    · exact ins43 r
    · exact ins44 r
    · exact ins45 r
    · exact ins46 r
    · have h' : r.val<8 := by change 752+r.val<760 at h; omega
      exact ins47 ⟨r.val,h'⟩
  let b : Fin 48 := ⟨i/16,by omega⟩
  let r : Fin 16 := ⟨i%16,by omega⟩
  have E : b.val*16+r.val=i := by dsimp [b,r]; omega
  rw [←E]
  exact B b r (E.symm ▸ hi)


private theorem steps_all (i : ℕ) (hi : i<1070) : RupLite.checks P i=true := by
  have B (b : Fin 67) (r : Fin 16) (h : b.val*16+r.val<1070) :
      RupLite.checks P (b.val*16+r.val)=true := by
    fin_cases b
    · exact steps0 r
    · exact steps1 r
    · exact steps2 r
    · exact steps3 r
    · exact steps4 r
    · exact steps5 r
    · exact steps6 r
    · exact steps7 r
    · exact steps8 r
    · exact steps9 r
    · exact steps10 r
    · exact steps11 r
    · exact steps12 r
    · exact steps13 r
    · exact steps14 r
    · exact steps15 r
    · exact steps16 r
    · exact steps17 r
    · exact steps18 r
    · exact steps19 r
    · exact steps20 r
    · exact steps21 r
    · exact steps22 r
    · exact steps23 r
    · exact steps24 r
    · exact steps25 r
    · exact steps26 r
    · exact steps27 r
    · exact steps28 r
    · exact steps29 r
    · exact steps30 r
    · exact steps31 r
    · exact steps32 r
    · exact steps33 r
    · exact steps34 r
    · exact steps35 r
    · exact steps36 r
    · exact steps37 r
    · exact steps38 r
    · exact steps39 r
    · exact steps40 r
    · exact steps41 r
    · exact steps42 r
    · exact steps43 r
    · exact steps44 r
    · exact steps45 r
    · exact steps46 r
    · exact steps47 r
    · exact steps48 r
    · exact steps49 r
    · exact steps50 r
    · exact steps51 r
    · exact steps52 r
    · exact steps53 r
    · exact steps54 r
    · exact steps55 r
    · exact steps56 r
    · exact steps57 r
    · exact steps58 r
    · exact steps59 r
    · exact steps60 r
    · exact steps61 r
    · exact steps62 r
    · exact steps63 r
    · exact steps64 r
    · exact steps65 r
    · have h' : r.val<14 := by change 1056+r.val<1070 at h; omega
      exact steps66 ⟨r.val,h'⟩
  let b : Fin 67 := ⟨i/16,by omega⟩
  let r : Fin 16 := ⟨i%16,by omega⟩
  have E : b.val*16+r.val=i := by dsimp [b,r]; omega
  rw [←E]
  exact B b r (E.symm ▸ hi)


theorem contradiction_at (a : Atom→Bool)
    (sat : ∀ o : Origin,o.Valid 0 → CNF.Clause.eval a (o.clause 0)=true) : False := by
  have sf : ∀ i<P.inputCount,CNF.Clause.eval a (P.input i)=true := by
    intro i hi
    change i<760 at hi
    change CNF.Clause.eval a (raw i)=true
    obtain ⟨v,e⟩ := ins_all i hi
    rw [e]
    exact sat _ v
  have st : ∀ i<P.count,RupLite.checks P i=true := steps_all
  have q : 1829<P.inputCount+P.count := by decide
  have final : RupLite.get P 1829=[] := by decide +kernel
  have h := RupLite.all_proved (P:=P) (a:=a) sf st _ q
  rw [final,CNF.Clause.eval_nil] at h
  contradiction

#print axioms contradiction_at
end CubicAttachment.ElevenPort.Cert0Split
