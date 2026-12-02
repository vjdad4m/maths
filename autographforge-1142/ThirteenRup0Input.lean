import ThirteenRup0Din0
import ThirteenRup0Din1
import ThirteenRup0Din2
import ThirteenRup0Din3
import ThirteenRup0Din4
import ThirteenRup0Din5
import ThirteenRup0Din6
import ThirteenRup0Din7
import ThirteenRup0Din8
import ThirteenRup0Din9
import ThirteenRup0Din10
import ThirteenRup0Din11
import ThirteenRup0Din12
import ThirteenRup0Din13
import ThirteenRup0Din14
import ThirteenRup0Din15
import ThirteenRup0Din16
import ThirteenRup0Din17
import ThirteenRup0Din18
import ThirteenRup0Din19
import ThirteenRup0Din20
import ThirteenRup0Din21
import ThirteenRup0Din22
import ThirteenRup0Din23
import ThirteenRup0Din24
import ThirteenRup0Din25
import ThirteenRup0Din26
import ThirteenRup0Din27
import ThirteenRup0Din28

namespace CubicAttachment.ThirteenPort.Normalize.R0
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
  if i=22 then in22 else
  if i=23 then in23 else
  if i=24 then in24 else
  if i=25 then in25 else
  if i=26 then in26 else
  if i=27 then in27 else
  if i=28 then in28 else
  #[]

def origin (i : ℕ) : Origin := (inBlock (i/128))[i%128]!

end CubicAttachment.ThirteenPort.Normalize.R0
