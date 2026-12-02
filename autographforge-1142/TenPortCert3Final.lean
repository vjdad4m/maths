import TenPortCert3validPart0
import TenPortCert3validPart1
import TenPortCert3validPart2
import TenPortCert3validPart3
import TenPortCert3validPart4
import TenPortCert3checkedPart0
import TenPortCert3checkedPart1
import TenPortCert3checkedPart2
import TenPortCert3checkedPart3
import TenPortCert3checkedPart4
import TenPortCert3checkedPart5
import TenPortCert3checkedPart6
import TenPortCert3checkedPart7
import TenPortCert3checkedPart8
import TenPortCert3checkedPart9
import TenPortCert3checkedPart10
import TenPortCert3checkedPart11
import TenPortCert3checkedPart12
import TenPortCert3checkedPart13
import TenPortCert3checkedPart14
import TenPortCert3checkedPart15
import TenPortCert3checkedPart16
import TenPortCert3checkedPart17
import TenPortCert3checkedPart18
import TenPortCert3checkedPart19
import TenPortCert3checkedPart20
import TenPortCert3checkedPart21
import TenPortCert3checkedPart22
import TenPortCert3checkedPart23
import TenPortCert3checkedPart24
import TenPortCert3checkedPart25

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem valid_all (i : ℕ) (h : i<P.inputCount) : (input (i)).Valid 3 := by
  change i<624 at h
  have B (b : Fin 39) (r : Fin 16) (e : b.val*16+r.val<624) :
      (input (b.val*16+r.val)).Valid 3 := by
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
    · exact valid17 r
    · exact valid18 r
    · exact valid19 r
    · exact valid20 r
    · exact valid21 r
    · exact valid22 r
    · exact valid23 r
    · exact valid24 r
    · exact valid25 r
    · exact valid26 r
    · exact valid27 r
    · exact valid28 r
    · exact valid29 r
    · exact valid30 r
    · exact valid31 r
    · exact valid32 r
    · exact valid33 r
    · exact valid34 r
    · exact valid35 r
    · exact valid36 r
    · exact valid37 r
    · exact valid38 r

  let b : Fin 39 := ⟨i/16,by omega⟩
  let r : Fin 16 := ⟨i%16,by omega⟩
  have E : b.val*16+r.val=i := by dsimp [b,r]; omega
  rw [←E]
  exact B b r (E.symm ▸ h)

private theorem checked_all (i : ℕ) (h : i<P.count) : RupLite.checks P (i)=true := by
  change i<3224 at h
  have B (b : Fin 202) (r : Fin 16) (e : b.val*16+r.val<3224) :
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
    · exact checked43 r
    · exact checked44 r
    · exact checked45 r
    · exact checked46 r
    · exact checked47 r
    · exact checked48 r
    · exact checked49 r
    · exact checked50 r
    · exact checked51 r
    · exact checked52 r
    · exact checked53 r
    · exact checked54 r
    · exact checked55 r
    · exact checked56 r
    · exact checked57 r
    · exact checked58 r
    · exact checked59 r
    · exact checked60 r
    · exact checked61 r
    · exact checked62 r
    · exact checked63 r
    · exact checked64 r
    · exact checked65 r
    · exact checked66 r
    · exact checked67 r
    · exact checked68 r
    · exact checked69 r
    · exact checked70 r
    · exact checked71 r
    · exact checked72 r
    · exact checked73 r
    · exact checked74 r
    · exact checked75 r
    · exact checked76 r
    · exact checked77 r
    · exact checked78 r
    · exact checked79 r
    · exact checked80 r
    · exact checked81 r
    · exact checked82 r
    · exact checked83 r
    · exact checked84 r
    · exact checked85 r
    · exact checked86 r
    · exact checked87 r
    · exact checked88 r
    · exact checked89 r
    · exact checked90 r
    · exact checked91 r
    · exact checked92 r
    · exact checked93 r
    · exact checked94 r
    · exact checked95 r
    · exact checked96 r
    · exact checked97 r
    · exact checked98 r
    · exact checked99 r
    · exact checked100 r
    · exact checked101 r
    · exact checked102 r
    · exact checked103 r
    · exact checked104 r
    · exact checked105 r
    · exact checked106 r
    · exact checked107 r
    · exact checked108 r
    · exact checked109 r
    · exact checked110 r
    · exact checked111 r
    · exact checked112 r
    · exact checked113 r
    · exact checked114 r
    · exact checked115 r
    · exact checked116 r
    · exact checked117 r
    · exact checked118 r
    · exact checked119 r
    · exact checked120 r
    · exact checked121 r
    · exact checked122 r
    · exact checked123 r
    · exact checked124 r
    · exact checked125 r
    · exact checked126 r
    · exact checked127 r
    · exact checked128 r
    · exact checked129 r
    · exact checked130 r
    · exact checked131 r
    · exact checked132 r
    · exact checked133 r
    · exact checked134 r
    · exact checked135 r
    · exact checked136 r
    · exact checked137 r
    · exact checked138 r
    · exact checked139 r
    · exact checked140 r
    · exact checked141 r
    · exact checked142 r
    · exact checked143 r
    · exact checked144 r
    · exact checked145 r
    · exact checked146 r
    · exact checked147 r
    · exact checked148 r
    · exact checked149 r
    · exact checked150 r
    · exact checked151 r
    · exact checked152 r
    · exact checked153 r
    · exact checked154 r
    · exact checked155 r
    · exact checked156 r
    · exact checked157 r
    · exact checked158 r
    · exact checked159 r
    · exact checked160 r
    · exact checked161 r
    · exact checked162 r
    · exact checked163 r
    · exact checked164 r
    · exact checked165 r
    · exact checked166 r
    · exact checked167 r
    · exact checked168 r
    · exact checked169 r
    · exact checked170 r
    · exact checked171 r
    · exact checked172 r
    · exact checked173 r
    · exact checked174 r
    · exact checked175 r
    · exact checked176 r
    · exact checked177 r
    · exact checked178 r
    · exact checked179 r
    · exact checked180 r
    · exact checked181 r
    · exact checked182 r
    · exact checked183 r
    · exact checked184 r
    · exact checked185 r
    · exact checked186 r
    · exact checked187 r
    · exact checked188 r
    · exact checked189 r
    · exact checked190 r
    · exact checked191 r
    · exact checked192 r
    · exact checked193 r
    · exact checked194 r
    · exact checked195 r
    · exact checked196 r
    · exact checked197 r
    · exact checked198 r
    · exact checked199 r
    · exact checked200 r
    · have lt : r.val<8 := by change 3216+r.val<3224 at e; omega
      exact checked201 ⟨r,lt⟩

  let b : Fin 202 := ⟨i/16,by omega⟩
  let r : Fin 16 := ⟨i%16,by omega⟩
  have E : b.val*16+r.val=i := by dsimp [b,r]; omega
  rw [←E]
  exact B b r (E.symm ▸ h)

theorem contradiction_at (a : Atom→Bool)
    (sat : ∀ O : Origin,O.Valid 3→CNF.Clause.eval a (O.clause 3)=true) : False := by
  have sf : ∀ i<P.inputCount,CNF.Clause.eval a (P.input i)=true := by
    intro i hi
    exact sat (input i) (valid_all i hi)
  have H := RupLite.all_proved sf checked_all 3847 (by decide)
  have last : RupLite.get P 3847=[] := by decide
  rw [last,CNF.Clause.eval_nil] at H
  contradiction
#print axioms contradiction_at

end CubicAttachment.TenTwoExit.Cert3
