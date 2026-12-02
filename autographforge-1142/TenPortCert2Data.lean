import TenPortCert2input0
import TenPortCert2input1
import TenPortCert2input2
import TenPortCert2resolution0
import TenPortCert2resolution1
import TenPortCert2resolution2
import TenPortCert2resolution3
import TenPortCert2resolution4
import TenPortCert2resolution5

namespace CubicAttachment.TenTwoExit.Cert2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def input (i : ℕ) : Origin :=
  let r := i%128
  if i/128=0 then input0[r]! else
  if i/128=1 then input1[r]! else
  if i/128=2 then input2[r]! else
  default

def resolution (i : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let r := i%128
  if i/128=0 then resolution0[r]! else
  if i/128=1 then resolution1[r]! else
  if i/128=2 then resolution2[r]! else
  if i/128=3 then resolution3[r]! else
  if i/128=4 then resolution4[r]! else
  if i/128=5 then resolution5[r]! else
  default


def maskClause (t f : ℕ) : List (Literal Atom) :=
  (List.finRange 28).filterMap fun i =>
    if t.testBit i.val then some (i,false) else
    if f.testBit i.val then some (i,true) else none
def P : RupLite.Program Atom := ⟨282,
  fun i => (input i).clause 2,
  fun i => let row := resolution i
           ⟨maskClause row.1.1 row.1.2,[row.2.1,row.2.2]⟩,
  699⟩

end CubicAttachment.TenTwoExit.Cert2
