import CardinalitySevenBandBoard0
import CardinalitySevenBandBoard1
import CardinalitySevenBandBoard2
import CardinalitySevenBandBoard3
import CardinalitySevenBandBoard4
import CardinalitySevenBandBoard5
import CardinalitySevenBandBoard6
import CardinalitySevenBandBoard7
import CardinalitySevenBandBoard8
import CardinalitySevenBandBoard9
import CardinalitySevenBandBoard10
import CardinalitySevenBandBoard11
import CardinalitySevenBandBoard12
import CardinalitySevenBandBoard13
import CardinalitySevenBandBoard14
import CardinalitySevenBandBoard15
import CardinalitySevenBandBoard16
import CardinalitySevenBandBoard17
import CardinalitySevenBandBoard18
import CardinalitySevenBandBoard19
import CardinalitySevenBandBoard20
import CardinalitySevenBandBoard21
import CardinalitySevenBandBoard22
import CardinalitySevenBandBoard23
import CardinalitySevenBandBoard24
import CardinalitySevenBandBoard25
import CardinalitySevenBandBoard26
import CardinalitySevenBandBoard27
import CardinalitySevenBandBoard28
import CardinalitySevenBandBoard29
import CardinalitySevenBandBoard30
import CardinalitySevenBandBoard31
import CardinalitySevenBandBoard32
import CardinalitySevenBandBoard33
import CardinalitySevenBandBoard34
import CardinalitySevenBandBoard35
import CardinalitySevenBandBoard36
import CardinalitySevenBandBoard37
import CardinalitySevenBandBoard38
import CardinalitySevenBandBoard39
import CardinalitySevenBandBoard40
import CardinalitySevenBandBoard41
import CardinalitySevenBandBoard42
import CardinalitySevenBandBoard43
import CardinalitySevenBandBoard44
import CardinalitySevenBandBoard45
import CardinalitySevenBandBoard46
import CardinalitySevenBandBoard47
import CardinalitySevenBandBoard48
import CardinalitySevenBandBoard49
import CardinalitySevenBandBoard50
import CardinalitySevenBandBoard51
import CardinalitySevenBandBoard52
import CardinalitySevenBandBoard53
import CardinalitySevenBandBoard54
import CardinalitySevenBandBoard55
import CardinalitySevenBandBoard56
import CardinalitySevenBandBoard57
import CardinalitySevenBandBoard58
import CardinalitySevenBandBoard59
import CardinalitySevenBandBoard60
import CardinalitySevenBandBoard61
import CardinalitySevenBandBoard62
import CardinalitySevenBandBoard63
import CardinalitySevenBandBoard64

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 48000
set_option maxHeartbeats 23000000
set_option synthInstance.maxSize 256

theorem sevenBandCheck_all (a b : Fin 65) : sevenBandCheck a b := by
  rcases (show a=0∨a=1∨a=2∨a=3∨a=4∨a=5∨a=6∨a=7∨a=8∨a=9∨a=10∨a=11∨a=12∨a=13∨a=14∨a=15∨a=16∨a=17∨a=18∨a=19∨a=20∨a=21∨a=22∨a=23∨a=24∨a=25∨a=26∨a=27∨a=28∨a=29∨a=30∨a=31∨a=32∨a=33∨a=34∨a=35∨a=36∨a=37∨a=38∨a=39∨a=40∨a=41∨a=42∨a=43∨a=44∨a=45∨a=46∨a=47∨a=48∨a=49∨a=50∨a=51∨a=52∨a=53∨a=54∨a=55∨a=56∨a=57∨a=58∨a=59∨a=60∨a=61∨a=62∨a=63∨a=64 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sevenBandBoard0 b
  · exact sevenBandBoard1 b
  · exact sevenBandBoard2 b
  · exact sevenBandBoard3 b
  · exact sevenBandBoard4 b
  · exact sevenBandBoard5 b
  · exact sevenBandBoard6 b
  · exact sevenBandBoard7 b
  · exact sevenBandBoard8 b
  · exact sevenBandBoard9 b
  · exact sevenBandBoard10 b
  · exact sevenBandBoard11 b
  · exact sevenBandBoard12 b
  · exact sevenBandBoard13 b
  · exact sevenBandBoard14 b
  · exact sevenBandBoard15 b
  · exact sevenBandBoard16 b
  · exact sevenBandBoard17 b
  · exact sevenBandBoard18 b
  · exact sevenBandBoard19 b
  · exact sevenBandBoard20 b
  · exact sevenBandBoard21 b
  · exact sevenBandBoard22 b
  · exact sevenBandBoard23 b
  · exact sevenBandBoard24 b
  · exact sevenBandBoard25 b
  · exact sevenBandBoard26 b
  · exact sevenBandBoard27 b
  · exact sevenBandBoard28 b
  · exact sevenBandBoard29 b
  · exact sevenBandBoard30 b
  · exact sevenBandBoard31 b
  · exact sevenBandBoard32 b
  · exact sevenBandBoard33 b
  · exact sevenBandBoard34 b
  · exact sevenBandBoard35 b
  · exact sevenBandBoard36 b
  · exact sevenBandBoard37 b
  · exact sevenBandBoard38 b
  · exact sevenBandBoard39 b
  · exact sevenBandBoard40 b
  · exact sevenBandBoard41 b
  · exact sevenBandBoard42 b
  · exact sevenBandBoard43 b
  · exact sevenBandBoard44 b
  · exact sevenBandBoard45 b
  · exact sevenBandBoard46 b
  · exact sevenBandBoard47 b
  · exact sevenBandBoard48 b
  · exact sevenBandBoard49 b
  · exact sevenBandBoard50 b
  · exact sevenBandBoard51 b
  · exact sevenBandBoard52 b
  · exact sevenBandBoard53 b
  · exact sevenBandBoard54 b
  · exact sevenBandBoard55 b
  · exact sevenBandBoard56 b
  · exact sevenBandBoard57 b
  · exact sevenBandBoard58 b
  · exact sevenBandBoard59 b
  · exact sevenBandBoard60 b
  · exact sevenBandBoard61 b
  · exact sevenBandBoard62 b
  · exact sevenBandBoard63 b
  · exact sevenBandBoard64 b

#print axioms sevenBandCheck_all

end UnionClosedBoundary.FiniteMask
