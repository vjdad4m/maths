import ElevenCert0Block0
import ElevenCert0Block1
import ElevenCert0Block2
import ElevenCert0Block3
import ElevenCert0Block4
import ElevenCert0Block5
import ElevenCert0Block6
import ElevenCert0Block7
import ElevenCert0Block8
import ElevenCert0Block9
import ElevenCert0Block10
import ElevenCert0Block11

namespace CubicAttachment.ElevenPort.Cert0Split
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def lit (x : Int) : Literal Atom :=
  (⟨(x.natAbs-1)%28,Nat.mod_lt _ (by decide)⟩, decide (0<x))

def inBlock (i : ℕ) : Array (Origin × List Int) :=
  if i=0 then in0 else
  if i=1 then in1 else
  if i=2 then in2 else
  if i=3 then in3 else
  if i=4 then in4 else
  if i=5 then in5 else
  if i=6 then in6 else
  if i=7 then in7 else #[]
def roBlock (i : ℕ) : Array (List Int × List ℕ) :=
  if i=0 then ro0 else
  if i=1 then ro1 else
  if i=2 then ro2 else
  if i=3 then ro3 else
  if i=4 then ro4 else
  if i=5 then ro5 else
  if i=6 then ro6 else
  if i=7 then ro7 else
  if i=8 then ro8 else
  if i=9 then ro9 else
  if i=10 then ro10 else
  if i=11 then ro11 else #[]

def initialRow (i : ℕ) : Origin × List Int := (inBlock (i/96))[i%96]!
def proofRow (i : ℕ) : List Int × List ℕ := (roBlock (i/96))[i%96]!
def origin (i : ℕ) : Origin := (initialRow i).1
def raw (i : ℕ) : List (Literal Atom) := (initialRow i).2.map lit
def P : RupLite.Program Atom :=
  ⟨760,raw,(fun i=>⟨(proofRow i).1.map lit,(proofRow i).2⟩),1070⟩
end CubicAttachment.ElevenPort.Cert0Split
