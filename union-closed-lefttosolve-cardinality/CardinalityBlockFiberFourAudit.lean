import CardinalityBlockFiberFourSweep0
import CardinalityBlockFiberFourSweep1
import CardinalityBlockFiberFourSweep2
import CardinalityBlockFiberFourSweep3
import CardinalityBlockFiberFourSweep4
import CardinalityBlockFiberFourSweep5
import CardinalityBlockFiberFourSweep6
import CardinalityBlockFiberFourSweep7
import CardinalityBlockFiberFourSweep8
import CardinalityBlockFiberFourSweep9
import CardinalityBlockFiberFourSweep10
import CardinalityBlockFiberFourSweep11
import CardinalityBlockFiberFourSweep12
import CardinalityBlockFiberFourSweep13
import CardinalityBlockFiberFourSweep14
import CardinalityBlockFiberFourSweep15
import CardinalityBlockFiberFourSweep16
import CardinalityBlockFiberFourSweep17
import CardinalityBlockFiberFourSweep18
import CardinalityBlockFiberFourSweep19
import CardinalityBlockFiberFourSweep20
import CardinalityBlockFiberFourSweep21Part0
import CardinalityBlockFiberFourSweep21Part1
import CardinalityBlockFiberFourSweep21Part2
import CardinalityBlockFiberFourSweep21Part3
import CardinalityBlockFiberFourSweep22
import CardinalityBlockFiberFourSweep23
import CardinalityBlockFiberFourSweep24
import CardinalityBlockFiberFourSweep25
import CardinalityBlockFiberFourSweep26
import CardinalityBlockFiberFourSweep27
import CardinalityBlockFiberFourSweep28
import CardinalityBlockFiberFourSweep29
import CardinalityBlockFiberFourSweep30
import CardinalityBlockFiberFourSweep31

namespace UnionClosedBoundary
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

theorem checked_fourFiberCounter (m : ℕ) (lo : 32768≤m) (hi : m<65536) :
    fourFiberCounter m=false := by
  by_cases h0 : m<33792
  · exact fourFiberSweep_restrict fourFiberSweep0 (by omega) (by omega)
  by_cases h1 : m<34816
  · exact fourFiberSweep_restrict fourFiberSweep1 (by omega) (by omega)
  by_cases h2 : m<35840
  · exact fourFiberSweep_restrict fourFiberSweep2 (by omega) (by omega)
  by_cases h3 : m<36864
  · exact fourFiberSweep_restrict fourFiberSweep3 (by omega) (by omega)
  by_cases h4 : m<37888
  · exact fourFiberSweep_restrict fourFiberSweep4 (by omega) (by omega)
  by_cases h5 : m<38912
  · exact fourFiberSweep_restrict fourFiberSweep5 (by omega) (by omega)
  by_cases h6 : m<39936
  · exact fourFiberSweep_restrict fourFiberSweep6 (by omega) (by omega)
  by_cases h7 : m<40960
  · exact fourFiberSweep_restrict fourFiberSweep7 (by omega) (by omega)
  by_cases h8 : m<41984
  · exact fourFiberSweep_restrict fourFiberSweep8 (by omega) (by omega)
  by_cases h9 : m<43008
  · exact fourFiberSweep_restrict fourFiberSweep9 (by omega) (by omega)
  by_cases h10 : m<44032
  · exact fourFiberSweep_restrict fourFiberSweep10 (by omega) (by omega)
  by_cases h11 : m<45056
  · exact fourFiberSweep_restrict fourFiberSweep11 (by omega) (by omega)
  by_cases h12 : m<46080
  · exact fourFiberSweep_restrict fourFiberSweep12 (by omega) (by omega)
  by_cases h13 : m<47104
  · exact fourFiberSweep_restrict fourFiberSweep13 (by omega) (by omega)
  by_cases h14 : m<48128
  · exact fourFiberSweep_restrict fourFiberSweep14 (by omega) (by omega)
  by_cases h15 : m<49152
  · exact fourFiberSweep_restrict fourFiberSweep15 (by omega) (by omega)
  by_cases h16 : m<50176
  · exact fourFiberSweep_restrict fourFiberSweep16 (by omega) (by omega)
  by_cases h17 : m<51200
  · exact fourFiberSweep_restrict fourFiberSweep17 (by omega) (by omega)
  by_cases h18 : m<52224
  · exact fourFiberSweep_restrict fourFiberSweep18 (by omega) (by omega)
  by_cases h19 : m<53248
  · exact fourFiberSweep_restrict fourFiberSweep19 (by omega) (by omega)
  by_cases h20 : m<54272
  · exact fourFiberSweep_restrict fourFiberSweep20 (by omega) (by omega)
  by_cases h21_0 : m<54528
  · exact fourFiberSweep_restrict fourFiberSweep21Part0 (by omega) (by omega)
  by_cases h21_1 : m<54784
  · exact fourFiberSweep_restrict fourFiberSweep21Part1 (by omega) (by omega)
  by_cases h21_2 : m<55040
  · exact fourFiberSweep_restrict fourFiberSweep21Part2 (by omega) (by omega)
  by_cases h21_3 : m<55296
  · exact fourFiberSweep_restrict fourFiberSweep21Part3 (by omega) (by omega)
  by_cases h22 : m<56320
  · exact fourFiberSweep_restrict fourFiberSweep22 (by omega) (by omega)
  by_cases h23 : m<57344
  · exact fourFiberSweep_restrict fourFiberSweep23 (by omega) (by omega)
  by_cases h24 : m<58368
  · exact fourFiberSweep_restrict fourFiberSweep24 (by omega) (by omega)
  by_cases h25 : m<59392
  · exact fourFiberSweep_restrict fourFiberSweep25 (by omega) (by omega)
  by_cases h26 : m<60416
  · exact fourFiberSweep_restrict fourFiberSweep26 (by omega) (by omega)
  by_cases h27 : m<61440
  · exact fourFiberSweep_restrict fourFiberSweep27 (by omega) (by omega)
  by_cases h28 : m<62464
  · exact fourFiberSweep_restrict fourFiberSweep28 (by omega) (by omega)
  by_cases h29 : m<63488
  · exact fourFiberSweep_restrict fourFiberSweep29 (by omega) (by omega)
  by_cases h30 : m<64512
  · exact fourFiberSweep_restrict fourFiberSweep30 (by omega) (by omega)
  exact fourFiberSweep_restrict fourFiberSweep31 (by omega) (by omega)

#print axioms checked_fourFiberCounter
end UnionClosedBoundary
