import TenPortCert3input0
import TenPortCert3input1
import TenPortCert3input2
import TenPortCert3input3
import TenPortCert3input4
import TenPortCert3resolution0
import TenPortCert3resolution1
import TenPortCert3resolution2
import TenPortCert3resolution3
import TenPortCert3resolution4
import TenPortCert3resolution5
import TenPortCert3resolution6
import TenPortCert3resolution7
import TenPortCert3resolution8
import TenPortCert3resolution9
import TenPortCert3resolution10
import TenPortCert3resolution11
import TenPortCert3resolution12
import TenPortCert3resolution13
import TenPortCert3resolution14
import TenPortCert3resolution15
import TenPortCert3resolution16
import TenPortCert3resolution17
import TenPortCert3resolution18
import TenPortCert3resolution19
import TenPortCert3resolution20
import TenPortCert3resolution21
import TenPortCert3resolution22
import TenPortCert3resolution23
import TenPortCert3resolution24
import TenPortCert3resolution25

namespace CubicAttachment.TenTwoExit.Cert3
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def input (i : ℕ) : Origin :=
  let r := i%128
  if i/128=0 then input0[r]! else
  if i/128=1 then input1[r]! else
  if i/128=2 then input2[r]! else
  if i/128=3 then input3[r]! else
  if i/128=4 then input4[r]! else
  default

def resolution (i : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let r := i%128
  if i/128=0 then resolution0[r]! else
  if i/128=1 then resolution1[r]! else
  if i/128=2 then resolution2[r]! else
  if i/128=3 then resolution3[r]! else
  if i/128=4 then resolution4[r]! else
  if i/128=5 then resolution5[r]! else
  if i/128=6 then resolution6[r]! else
  if i/128=7 then resolution7[r]! else
  if i/128=8 then resolution8[r]! else
  if i/128=9 then resolution9[r]! else
  if i/128=10 then resolution10[r]! else
  if i/128=11 then resolution11[r]! else
  if i/128=12 then resolution12[r]! else
  if i/128=13 then resolution13[r]! else
  if i/128=14 then resolution14[r]! else
  if i/128=15 then resolution15[r]! else
  if i/128=16 then resolution16[r]! else
  if i/128=17 then resolution17[r]! else
  if i/128=18 then resolution18[r]! else
  if i/128=19 then resolution19[r]! else
  if i/128=20 then resolution20[r]! else
  if i/128=21 then resolution21[r]! else
  if i/128=22 then resolution22[r]! else
  if i/128=23 then resolution23[r]! else
  if i/128=24 then resolution24[r]! else
  if i/128=25 then resolution25[r]! else
  default


def maskClause (t f : ℕ) : List (Literal Atom) :=
  (List.finRange 28).filterMap fun i =>
    if t.testBit i.val then some (i,false) else
    if f.testBit i.val then some (i,true) else none
def P : RupLite.Program Atom := ⟨624,
  fun i => (input i).clause 3,
  fun i => let row := resolution i
           ⟨maskClause row.1.1 row.1.2,[row.2.1,row.2.2]⟩,
  3224⟩

end CubicAttachment.TenTwoExit.Cert3
