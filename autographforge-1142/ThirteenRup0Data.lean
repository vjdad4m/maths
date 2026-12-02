import ThirteenRup0Input
import ThirteenRup0Dpk0
import ThirteenRup0Dpk1
import ThirteenRup0Dpk2
import ThirteenRup0Dpk3
import ThirteenRup0Dpk4
import ThirteenRup0Dpk5
import ThirteenRup0Dpk6
import ThirteenRup0Dpk7
import ThirteenRup0Dpk8
import ThirteenRup0Dpk9
import ThirteenRup0Dpk10
import ThirteenRup0Dpk11
import ThirteenRup0Dpk12
import ThirteenRup0Dpk13
import ThirteenRup0Dpk14
import ThirteenRup0Dpk15
import ThirteenRup0Dpk16
import ThirteenRup0Dpk17
import ThirteenRup0Dpk18
import ThirteenRup0Dpk19
import ThirteenRup0Dpk20
import ThirteenRup0Dpk21
import ThirteenRup0Dpk22
import ThirteenRup0Dpk23
import ThirteenRup0Dpk24
import ThirteenRup0Dpk25
import ThirteenRup0Dpk26
import ThirteenRup0Dpk27
import ThirteenRup0Dpk28
import ThirteenRup0Dpk29
import ThirteenRup0Dpk30
import ThirteenRup0Dpk31
import ThirteenRup0Dpk32
import ThirteenRup0Dpk33
import ThirteenRup0Dpk34
import ThirteenRup0Dpk35
import ThirteenRup0Dpk36
import ThirteenRup0Dpk37
import ThirteenRup0Dpk38
import ThirteenRup0Dpk39
import ThirteenRup0Dpk40
import ThirteenRup0Dpk41
import ThirteenRup0Dpk42
import ThirteenRup0Dpk43
import ThirteenRup0Dpk44
import ThirteenRup0Dpk45
import ThirteenRup0Dpk46
import ThirteenRup0Dpk47
import ThirteenRup0Dpk48
import ThirteenRup0Dpk49
import ThirteenRup0Dpk50
import ThirteenRup0Dpk51
import ThirteenRup0Dpk52
import ThirteenRup0Dpk53
import ThirteenRup0Dpk54
import ThirteenRup0Dpk55
import ThirteenRup0Dpk56
import ThirteenRup0Dpk57
import ThirteenRup0Dpk58
import ThirteenRup0Dpk59
import ThirteenRup0Dpk60
import ThirteenRup0Dpk61
import ThirteenRup0Dpk62
import ThirteenRup0Dpk63
import ThirteenRup0Dpk64

namespace CubicAttachment.ThirteenPort.Normalize.R0
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000
def pkBlock (i : ℕ) : Array (ℕ × ℕ) :=
  if i=0 then pk0 else
  if i=1 then pk1 else
  if i=2 then pk2 else
  if i=3 then pk3 else
  if i=4 then pk4 else
  if i=5 then pk5 else
  if i=6 then pk6 else
  if i=7 then pk7 else
  if i=8 then pk8 else
  if i=9 then pk9 else
  if i=10 then pk10 else
  if i=11 then pk11 else
  if i=12 then pk12 else
  if i=13 then pk13 else
  if i=14 then pk14 else
  if i=15 then pk15 else
  if i=16 then pk16 else
  if i=17 then pk17 else
  if i=18 then pk18 else
  if i=19 then pk19 else
  if i=20 then pk20 else
  if i=21 then pk21 else
  if i=22 then pk22 else
  if i=23 then pk23 else
  if i=24 then pk24 else
  if i=25 then pk25 else
  if i=26 then pk26 else
  if i=27 then pk27 else
  if i=28 then pk28 else
  if i=29 then pk29 else
  if i=30 then pk30 else
  if i=31 then pk31 else
  if i=32 then pk32 else
  if i=33 then pk33 else
  if i=34 then pk34 else
  if i=35 then pk35 else
  if i=36 then pk36 else
  if i=37 then pk37 else
  if i=38 then pk38 else
  if i=39 then pk39 else
  if i=40 then pk40 else
  if i=41 then pk41 else
  if i=42 then pk42 else
  if i=43 then pk43 else
  if i=44 then pk44 else
  if i=45 then pk45 else
  if i=46 then pk46 else
  if i=47 then pk47 else
  if i=48 then pk48 else
  if i=49 then pk49 else
  if i=50 then pk50 else
  if i=51 then pk51 else
  if i=52 then pk52 else
  if i=53 then pk53 else
  if i=54 then pk54 else
  if i=55 then pk55 else
  if i=56 then pk56 else
  if i=57 then pk57 else
  if i=58 then pk58 else
  if i=59 then pk59 else
  if i=60 then pk60 else
  if i=61 then pk61 else
  if i=62 then pk62 else
  if i=63 then pk63 else
  if i=64 then pk64 else
  #[]

def unpack (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, num => if num=0 then [] else (num % (2^w)) :: unpack w k (num / (2^w))
def lit (x : ℕ) : Literal Atom :=
  (⟨(x-1)%45,Nat.mod_lt _ (by decide)⟩,decide (x≤45))
def step (i : ℕ) : RupLite.Step Atom :=
  let q := (pkBlock (i/128))[i%128]!
  ⟨(unpack 7 64 q.1).map lit,(unpack 14 128 q.2).map (fun d => d-1)⟩
def P : RupLite.Program Atom := ⟨3631,fun i => (origin i).clause 0,step,8260⟩

end CubicAttachment.ThirteenPort.Normalize.R0
