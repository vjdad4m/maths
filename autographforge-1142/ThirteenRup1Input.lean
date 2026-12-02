import ThirteenRup1Din0
import ThirteenRup1Din1
import ThirteenRup1Din2
import ThirteenRup1Din3
import ThirteenRup1Din4
import ThirteenRup1Din5
import ThirteenRup1Din6
import ThirteenRup1Din7
import ThirteenRup1Din8
import ThirteenRup1Din9
import ThirteenRup1Din10
import ThirteenRup1Din11
import ThirteenRup1Din12
import ThirteenRup1Din13
import ThirteenRup1Din14
import ThirteenRup1Din15
import ThirteenRup1Din16
import ThirteenRup1Din17
import ThirteenRup1Din18
import ThirteenRup1Din19
import ThirteenRup1Din20
import ThirteenRup1Din21

namespace CubicAttachment.ThirteenPort.Normalize.R1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def inBlock (i : ℕ) : Array Origin :=
  if i=0 then in0 else
  if i=1 then in1 else
  if i=2 then in2 else
  if i=3 then in3 else
  if i=4 then in4 else
  if i=5 then in5 else
  if i=6 then in6 else
  if i=7 then in7 else
  if i=8 then in8 else
  if i=9 then in9 else
  if i=10 then in10 else
  if i=11 then in11 else
  if i=12 then in12 else
  if i=13 then in13 else
  if i=14 then in14 else
  if i=15 then in15 else
  if i=16 then in16 else
  if i=17 then in17 else
  if i=18 then in18 else
  if i=19 then in19 else
  if i=20 then in20 else
  if i=21 then in21 else
  #[]

def origin (i : ℕ) : Origin := (inBlock (i/128))[i%128]!

end CubicAttachment.ThirteenPort.Normalize.R1
