import ThirteenRup2Input
import ThirteenRup2Dpk0
import ThirteenRup2Dpk1
import ThirteenRup2Dpk2
import ThirteenRup2Dpk3
import ThirteenRup2Dpk4
import ThirteenRup2Dpk5
import ThirteenRup2Dpk6
import ThirteenRup2Dpk7
import ThirteenRup2Dpk8
import ThirteenRup2Dpk9
import ThirteenRup2Dpk10
import ThirteenRup2Dpk11
import ThirteenRup2Dpk12
import ThirteenRup2Dpk13
import ThirteenRup2Dpk14
import ThirteenRup2Dpk15
import ThirteenRup2Dpk16
import ThirteenRup2Dpk17
import ThirteenRup2Dpk18
import ThirteenRup2Dpk19
import ThirteenRup2Dpk20
import ThirteenRup2Dpk21
import ThirteenRup2Dpk22
import ThirteenRup2Dpk23
import ThirteenRup2Dpk24
import ThirteenRup2Dpk25
import ThirteenRup2Dpk26
import ThirteenRup2Dpk27
import ThirteenRup2Dpk28
import ThirteenRup2Dpk29
import ThirteenRup2Dpk30
import ThirteenRup2Dpk31
import ThirteenRup2Dpk32
import ThirteenRup2Dpk33
import ThirteenRup2Dpk34
import ThirteenRup2Dpk35
import ThirteenRup2Dpk36
import ThirteenRup2Dpk37

namespace CubicAttachment.ThirteenPort.Normalize.R2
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
  #[]

def unpack (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, num => if num=0 then [] else (num % (2^w)) :: unpack w k (num / (2^w))
def lit (x : ℕ) : Literal Atom :=
  (⟨(x-1)%45,Nat.mod_lt _ (by decide)⟩,decide (x≤45))
def step (i : ℕ) : RupLite.Step Atom :=
  let q := (pkBlock (i/128))[i%128]!
  ⟨(unpack 7 64 q.1).map lit,(unpack 14 128 q.2).map (fun d => d-1)⟩
def P : RupLite.Program Atom := ⟨2629,fun i => (origin i).clause 2,step,4840⟩

end CubicAttachment.ThirteenPort.Normalize.R2
