import DagSixDecodeData00
import DagSixDecodeData01
import DagSixDecodeData02
import DagSixDecodeData03
import DagSixDecodeData04
import DagSixDecodeData05
import DagSixDecodeData06
import DagSixDecodeData07

namespace DagSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def decodeBucket (k : Nat) : Nat :=
  let i := k%32
  match k/32 with
  | 0 => decodeBucket00 i
  | 1 => decodeBucket01 i
  | 2 => decodeBucket02 i
  | 3 => decodeBucket03 i
  | 4 => decodeBucket04 i
  | 5 => decodeBucket05 i
  | 6 => decodeBucket06 i
  | 7 => decodeBucket07 i
  | _ => 0

def select (packed tag : Nat) : Nat → Nat
  | 0 => 0
  | fuel+1 =>
    let w := packed % 2^40
    if w = 0 then 0
    else if w / 2^15 = tag then w % 2^15
    else select (packed >>> 40) tag fuel

def decode (key : Nat) : Mask :=
  Fin.ofNat (2^15) (select (decodeBucket (key%256)) (key/256+1) 40)

end DagSix
