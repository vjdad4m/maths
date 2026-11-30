import CardinalitySixTripleAtlasShard0
import CardinalitySixTripleAtlasShard1
import CardinalitySixTripleAtlasShard2
import CardinalitySixTripleAtlasShard3
import CardinalitySixTripleAtlasShard4
import CardinalitySixTripleAtlasShard5
import CardinalitySixTripleAtlasShard6
import CardinalitySixTripleAtlasShard7
import CardinalitySixTripleAtlasShard8
import CardinalitySixTripleAtlasShard9
import CardinalitySixTripleAtlasShard10
import CardinalitySixTripleAtlasShard11
import CardinalitySixTripleAtlasShard12
import CardinalitySixTripleAtlasShard13
import CardinalitySixTripleAtlasShard14
import CardinalitySixTripleAtlasShard15
import CardinalitySixTripleAtlasShard16
import CardinalitySixTripleAtlasShard17
import CardinalitySixTripleAtlasShard18
import CardinalitySixTripleAtlasShard19
import CardinalitySixTripleAtlasShard20
import CardinalitySixTripleAtlasShard21
import CardinalitySixTripleAtlasShard22
import CardinalitySixTripleAtlasShard23
import CardinalitySixTripleAtlasShard24
import CardinalitySixTripleAtlasShard25
import CardinalitySixTripleAtlasShard26
import CardinalitySixTripleAtlasShard27
import CardinalitySixTripleAtlasShard28
import CardinalitySixTripleAtlasShard29
import CardinalitySixTripleAtlasShard30
import CardinalitySixTripleAtlasShard31
import CardinalitySixTripleAtlasShard32
import CardinalitySixTripleAtlasShard33
import CardinalitySixTripleAtlasShard34
import CardinalitySixTripleAtlasShard35
import CardinalitySixTripleAtlasShard36
import CardinalitySixTripleAtlasShard37
import CardinalitySixTripleAtlasShard38
import CardinalitySixTripleAtlasShard39
import CardinalitySixTripleAtlasShard40
import CardinalitySixTripleAtlasShard41
import CardinalitySixTripleAtlasShard42
import CardinalitySixTripleAtlasShard43
import CardinalitySixTripleAtlasShard44
import CardinalitySixTripleAtlasShard45
import CardinalitySixTripleAtlasShard46
import CardinalitySixTripleAtlasShard47
import CardinalitySixTripleAtlasShard48
import CardinalitySixTripleAtlasShard49

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 49000
set_option maxHeartbeats 18000000

theorem sixTripleJoin0 : UpperAtlasSound sixTripleRawAtlas 3900735488 65823 :=
  upperAtlas_split 5 sixTripleShard0 sixTripleShard1

theorem sixTripleJoin1 : UpperAtlasSound sixTripleRawAtlas 3900735496 65847 :=
  upperAtlas_split 6 sixTripleShard2 sixTripleShard3

theorem sixTripleJoin2 : UpperAtlasSound sixTripleRawAtlas 3900735496 65815 :=
  upperAtlas_split 5 sixTripleJoin1 sixTripleShard4

theorem sixTripleJoin3 : UpperAtlasSound sixTripleRawAtlas 3900735488 65815 :=
  upperAtlas_split 3 sixTripleJoin0 sixTripleJoin2

theorem sixTripleJoin4 : UpperAtlasSound sixTripleRawAtlas 3900801024 279 :=
  upperAtlas_split 3 sixTripleShard5 sixTripleShard6

theorem sixTripleJoin5 : UpperAtlasSound sixTripleRawAtlas 3900735488 279 :=
  upperAtlas_split 16 sixTripleJoin3 sixTripleJoin4

theorem sixTripleJoin6 : UpperAtlasSound sixTripleRawAtlas 3900735752 65559 :=
  upperAtlas_split 5 sixTripleShard8 sixTripleShard9

theorem sixTripleJoin7 : UpperAtlasSound sixTripleRawAtlas 3900735744 65559 :=
  upperAtlas_split 3 sixTripleShard7 sixTripleJoin6

theorem sixTripleJoin8 : UpperAtlasSound sixTripleRawAtlas 3900735744 23 :=
  upperAtlas_split 16 sixTripleJoin7 sixTripleShard10

theorem sixTripleJoin9 : UpperAtlasSound sixTripleRawAtlas 3900735488 23 :=
  upperAtlas_split 8 sixTripleJoin5 sixTripleJoin8

theorem sixTripleJoin10 : UpperAtlasSound sixTripleRawAtlas 3900735512 65799 :=
  upperAtlas_split 5 sixTripleShard12 sixTripleShard13

theorem sixTripleJoin11 : UpperAtlasSound sixTripleRawAtlas 3900735504 65799 :=
  upperAtlas_split 3 sixTripleShard11 sixTripleJoin10

theorem sixTripleJoin12 : UpperAtlasSound sixTripleRawAtlas 3900735504 263 :=
  upperAtlas_split 16 sixTripleJoin11 sixTripleShard14

theorem sixTripleJoin13 : UpperAtlasSound sixTripleRawAtlas 3900735760 65543 :=
  upperAtlas_split 3 sixTripleShard15 sixTripleShard16

theorem sixTripleJoin14 : UpperAtlasSound sixTripleRawAtlas 3900735760 7 :=
  upperAtlas_split 16 sixTripleJoin13 sixTripleShard17

theorem sixTripleJoin15 : UpperAtlasSound sixTripleRawAtlas 3900735504 7 :=
  upperAtlas_split 8 sixTripleJoin12 sixTripleJoin14

theorem sixTripleJoin16 : UpperAtlasSound sixTripleRawAtlas 3900735488 7 :=
  upperAtlas_split 4 sixTripleJoin9 sixTripleJoin15

theorem sixTripleJoin17 : UpperAtlasSound sixTripleRawAtlas 3900735492 65819 :=
  upperAtlas_split 5 sixTripleShard18 sixTripleShard19

theorem sixTripleJoin18 : UpperAtlasSound sixTripleRawAtlas 3900735500 65843 :=
  upperAtlas_split 6 sixTripleShard20 sixTripleShard21

theorem sixTripleJoin19 : UpperAtlasSound sixTripleRawAtlas 3900735532 65811 :=
  upperAtlas_split 6 sixTripleShard22 sixTripleShard23

theorem sixTripleJoin20 : UpperAtlasSound sixTripleRawAtlas 3900735500 65811 :=
  upperAtlas_split 5 sixTripleJoin18 sixTripleJoin19

theorem sixTripleJoin21 : UpperAtlasSound sixTripleRawAtlas 3900735492 65811 :=
  upperAtlas_split 3 sixTripleJoin17 sixTripleJoin20

theorem sixTripleJoin22 : UpperAtlasSound sixTripleRawAtlas 3900801028 275 :=
  upperAtlas_split 3 sixTripleShard24 sixTripleShard25

theorem sixTripleJoin23 : UpperAtlasSound sixTripleRawAtlas 3900735492 275 :=
  upperAtlas_split 16 sixTripleJoin21 sixTripleJoin22

theorem sixTripleJoin24 : UpperAtlasSound sixTripleRawAtlas 3900735756 65555 :=
  upperAtlas_split 5 sixTripleShard27 sixTripleShard28

theorem sixTripleJoin25 : UpperAtlasSound sixTripleRawAtlas 3900735748 65555 :=
  upperAtlas_split 3 sixTripleShard26 sixTripleJoin24

theorem sixTripleJoin26 : UpperAtlasSound sixTripleRawAtlas 3900735748 19 :=
  upperAtlas_split 16 sixTripleJoin25 sixTripleShard29

theorem sixTripleJoin27 : UpperAtlasSound sixTripleRawAtlas 3900735492 19 :=
  upperAtlas_split 8 sixTripleJoin23 sixTripleJoin26

theorem sixTripleJoin28 : UpperAtlasSound sixTripleRawAtlas 3900735516 65795 :=
  upperAtlas_split 5 sixTripleShard31 sixTripleShard32

theorem sixTripleJoin29 : UpperAtlasSound sixTripleRawAtlas 3900735508 65795 :=
  upperAtlas_split 3 sixTripleShard30 sixTripleJoin28

theorem sixTripleJoin30 : UpperAtlasSound sixTripleRawAtlas 3900735508 259 :=
  upperAtlas_split 16 sixTripleJoin29 sixTripleShard33

theorem sixTripleJoin31 : UpperAtlasSound sixTripleRawAtlas 3900735508 3 :=
  upperAtlas_split 8 sixTripleJoin30 sixTripleShard34

theorem sixTripleJoin32 : UpperAtlasSound sixTripleRawAtlas 3900735492 3 :=
  upperAtlas_split 4 sixTripleJoin27 sixTripleJoin31

theorem sixTripleJoin33 : UpperAtlasSound sixTripleRawAtlas 3900735488 3 :=
  upperAtlas_split 2 sixTripleJoin16 sixTripleJoin32

theorem sixTripleJoin34 : UpperAtlasSound sixTripleRawAtlas 3900735490 65821 :=
  upperAtlas_split 5 sixTripleShard35 sixTripleShard36

theorem sixTripleJoin35 : UpperAtlasSound sixTripleRawAtlas 3900735498 65845 :=
  upperAtlas_split 6 sixTripleShard37 sixTripleShard38

theorem sixTripleJoin36 : UpperAtlasSound sixTripleRawAtlas 3900735530 65813 :=
  upperAtlas_split 6 sixTripleShard39 sixTripleShard40

theorem sixTripleJoin37 : UpperAtlasSound sixTripleRawAtlas 3900735498 65813 :=
  upperAtlas_split 5 sixTripleJoin35 sixTripleJoin36

theorem sixTripleJoin38 : UpperAtlasSound sixTripleRawAtlas 3900735490 65813 :=
  upperAtlas_split 3 sixTripleJoin34 sixTripleJoin37

theorem sixTripleJoin39 : UpperAtlasSound sixTripleRawAtlas 3900801026 277 :=
  upperAtlas_split 3 sixTripleShard41 sixTripleShard42

theorem sixTripleJoin40 : UpperAtlasSound sixTripleRawAtlas 3900735490 277 :=
  upperAtlas_split 16 sixTripleJoin38 sixTripleJoin39

theorem sixTripleJoin41 : UpperAtlasSound sixTripleRawAtlas 3900735754 65557 :=
  upperAtlas_split 5 sixTripleShard44 sixTripleShard45

theorem sixTripleJoin42 : UpperAtlasSound sixTripleRawAtlas 3900735746 65557 :=
  upperAtlas_split 3 sixTripleShard43 sixTripleJoin41

theorem sixTripleJoin43 : UpperAtlasSound sixTripleRawAtlas 3900735746 21 :=
  upperAtlas_split 16 sixTripleJoin42 sixTripleShard46

theorem sixTripleJoin44 : UpperAtlasSound sixTripleRawAtlas 3900735490 21 :=
  upperAtlas_split 8 sixTripleJoin40 sixTripleJoin43

theorem sixTripleJoin45 : UpperAtlasSound sixTripleRawAtlas 3900735546 65797 :=
  upperAtlas_split 6 sixTripleShard49 sixTripleShard50

theorem sixTripleJoin46 : UpperAtlasSound sixTripleRawAtlas 3900735514 65797 :=
  upperAtlas_split 5 sixTripleShard48 sixTripleJoin45

theorem sixTripleJoin47 : UpperAtlasSound sixTripleRawAtlas 3900735506 65797 :=
  upperAtlas_split 3 sixTripleShard47 sixTripleJoin46

theorem sixTripleJoin48 : UpperAtlasSound sixTripleRawAtlas 3900735506 261 :=
  upperAtlas_split 16 sixTripleJoin47 sixTripleShard51

theorem sixTripleJoin49 : UpperAtlasSound sixTripleRawAtlas 3900735506 5 :=
  upperAtlas_split 8 sixTripleJoin48 sixTripleShard52

theorem sixTripleJoin50 : UpperAtlasSound sixTripleRawAtlas 3900735490 5 :=
  upperAtlas_split 4 sixTripleJoin44 sixTripleJoin49

theorem sixTripleJoin51 : UpperAtlasSound sixTripleRawAtlas 3900735502 65905 :=
  upperAtlas_split 9 sixTripleShard54 sixTripleShard55

theorem sixTripleJoin52 : UpperAtlasSound sixTripleRawAtlas 3900735566 65841 :=
  upperAtlas_split 9 sixTripleShard56 sixTripleShard57

theorem sixTripleJoin53 : UpperAtlasSound sixTripleRawAtlas 3900735502 65841 :=
  upperAtlas_split 6 sixTripleJoin51 sixTripleJoin52

theorem sixTripleJoin54 : UpperAtlasSound sixTripleRawAtlas 3900735534 65873 :=
  upperAtlas_split 9 sixTripleShard58 sixTripleShard59

theorem sixTripleJoin55 : UpperAtlasSound sixTripleRawAtlas 3900735598 65809 :=
  upperAtlas_split 9 sixTripleShard60 sixTripleShard61

theorem sixTripleJoin56 : UpperAtlasSound sixTripleRawAtlas 3900735534 65809 :=
  upperAtlas_split 6 sixTripleJoin54 sixTripleJoin55

theorem sixTripleJoin57 : UpperAtlasSound sixTripleRawAtlas 3900735502 65809 :=
  upperAtlas_split 5 sixTripleJoin53 sixTripleJoin56

theorem sixTripleJoin58 : UpperAtlasSound sixTripleRawAtlas 3900735494 65809 :=
  upperAtlas_split 3 sixTripleShard53 sixTripleJoin57

theorem sixTripleJoin59 : UpperAtlasSound sixTripleRawAtlas 3900735494 273 :=
  upperAtlas_split 16 sixTripleJoin58 sixTripleShard62

theorem sixTripleJoin60 : UpperAtlasSound sixTripleRawAtlas 3900735758 65553 :=
  upperAtlas_split 5 sixTripleShard64 sixTripleShard65

theorem sixTripleJoin61 : UpperAtlasSound sixTripleRawAtlas 3900735750 65553 :=
  upperAtlas_split 3 sixTripleShard63 sixTripleJoin60

theorem sixTripleJoin62 : UpperAtlasSound sixTripleRawAtlas 3900735750 17 :=
  upperAtlas_split 16 sixTripleJoin61 sixTripleShard66

theorem sixTripleJoin63 : UpperAtlasSound sixTripleRawAtlas 3900735494 17 :=
  upperAtlas_split 8 sixTripleJoin59 sixTripleJoin62

theorem sixTripleJoin64 : UpperAtlasSound sixTripleRawAtlas 3900735614 65793 :=
  upperAtlas_split 9 sixTripleShard70 sixTripleShard71

theorem sixTripleJoin65 : UpperAtlasSound sixTripleRawAtlas 3900735550 65793 :=
  upperAtlas_split 6 sixTripleShard69 sixTripleJoin64

theorem sixTripleJoin66 : UpperAtlasSound sixTripleRawAtlas 3900735518 65793 :=
  upperAtlas_split 5 sixTripleShard68 sixTripleJoin65

theorem sixTripleJoin67 : UpperAtlasSound sixTripleRawAtlas 3900735510 65793 :=
  upperAtlas_split 3 sixTripleShard67 sixTripleJoin66

theorem sixTripleJoin68 : UpperAtlasSound sixTripleRawAtlas 3900735510 257 :=
  upperAtlas_split 16 sixTripleJoin67 sixTripleShard72

theorem sixTripleJoin69 : UpperAtlasSound sixTripleRawAtlas 3900735510 1 :=
  upperAtlas_split 8 sixTripleJoin68 sixTripleShard73

theorem sixTripleJoin70 : UpperAtlasSound sixTripleRawAtlas 3900735494 1 :=
  upperAtlas_split 4 sixTripleJoin63 sixTripleJoin69

theorem sixTripleJoin71 : UpperAtlasSound sixTripleRawAtlas 3900735490 1 :=
  upperAtlas_split 2 sixTripleJoin50 sixTripleJoin70

theorem sixTripleJoin72 : UpperAtlasSound sixTripleRawAtlas 3900735488 1 :=
  upperAtlas_split 1 sixTripleJoin33 sixTripleJoin71

theorem sixTripleJoin73 : UpperAtlasSound sixTripleRawAtlas 3900735489 65854 :=
  upperAtlas_split 6 sixTripleShard74 sixTripleShard75

theorem sixTripleJoin74 : UpperAtlasSound sixTripleRawAtlas 3900735489 65822 :=
  upperAtlas_split 5 sixTripleJoin73 sixTripleShard76

theorem sixTripleJoin75 : UpperAtlasSound sixTripleRawAtlas 3900735497 65846 :=
  upperAtlas_split 6 sixTripleShard77 sixTripleShard78

theorem sixTripleJoin76 : UpperAtlasSound sixTripleRawAtlas 3900735529 65814 :=
  upperAtlas_split 6 sixTripleShard79 sixTripleShard80

theorem sixTripleJoin77 : UpperAtlasSound sixTripleRawAtlas 3900735497 65814 :=
  upperAtlas_split 5 sixTripleJoin75 sixTripleJoin76

theorem sixTripleJoin78 : UpperAtlasSound sixTripleRawAtlas 3900735489 65814 :=
  upperAtlas_split 3 sixTripleJoin74 sixTripleJoin77

theorem sixTripleJoin79 : UpperAtlasSound sixTripleRawAtlas 3900801025 278 :=
  upperAtlas_split 3 sixTripleShard81 sixTripleShard82

theorem sixTripleJoin80 : UpperAtlasSound sixTripleRawAtlas 3900735489 278 :=
  upperAtlas_split 16 sixTripleJoin78 sixTripleJoin79

theorem sixTripleJoin81 : UpperAtlasSound sixTripleRawAtlas 3900735745 65566 :=
  upperAtlas_split 5 sixTripleShard83 sixTripleShard84

theorem sixTripleJoin82 : UpperAtlasSound sixTripleRawAtlas 3900735753 65590 :=
  upperAtlas_split 6 sixTripleShard85 sixTripleShard86

theorem sixTripleJoin83 : UpperAtlasSound sixTripleRawAtlas 3900735785 65558 :=
  upperAtlas_split 6 sixTripleShard87 sixTripleShard88

theorem sixTripleJoin84 : UpperAtlasSound sixTripleRawAtlas 3900735753 65558 :=
  upperAtlas_split 5 sixTripleJoin82 sixTripleJoin83

theorem sixTripleJoin85 : UpperAtlasSound sixTripleRawAtlas 3900735745 65558 :=
  upperAtlas_split 3 sixTripleJoin81 sixTripleJoin84

theorem sixTripleJoin86 : UpperAtlasSound sixTripleRawAtlas 3900735745 22 :=
  upperAtlas_split 16 sixTripleJoin85 sixTripleShard89

theorem sixTripleJoin87 : UpperAtlasSound sixTripleRawAtlas 3900735489 22 :=
  upperAtlas_split 8 sixTripleJoin80 sixTripleJoin86

theorem sixTripleJoin88 : UpperAtlasSound sixTripleRawAtlas 3900735505 65806 :=
  upperAtlas_split 5 sixTripleShard90 sixTripleShard91

theorem sixTripleJoin89 : UpperAtlasSound sixTripleRawAtlas 3900735513 65830 :=
  upperAtlas_split 6 sixTripleShard92 sixTripleShard93

theorem sixTripleJoin90 : UpperAtlasSound sixTripleRawAtlas 3900735545 65798 :=
  upperAtlas_split 6 sixTripleShard94 sixTripleShard95

theorem sixTripleJoin91 : UpperAtlasSound sixTripleRawAtlas 3900735513 65798 :=
  upperAtlas_split 5 sixTripleJoin89 sixTripleJoin90

theorem sixTripleJoin92 : UpperAtlasSound sixTripleRawAtlas 3900735505 65798 :=
  upperAtlas_split 3 sixTripleJoin88 sixTripleJoin91

theorem sixTripleJoin93 : UpperAtlasSound sixTripleRawAtlas 3900801041 262 :=
  upperAtlas_split 3 sixTripleShard96 sixTripleShard97

theorem sixTripleJoin94 : UpperAtlasSound sixTripleRawAtlas 3900735505 262 :=
  upperAtlas_split 16 sixTripleJoin92 sixTripleJoin93

theorem sixTripleJoin95 : UpperAtlasSound sixTripleRawAtlas 3900735761 65542 :=
  upperAtlas_split 3 sixTripleShard98 sixTripleShard99

theorem sixTripleJoin96 : UpperAtlasSound sixTripleRawAtlas 3900735761 6 :=
  upperAtlas_split 16 sixTripleJoin95 sixTripleShard100

theorem sixTripleJoin97 : UpperAtlasSound sixTripleRawAtlas 3900735505 6 :=
  upperAtlas_split 8 sixTripleJoin94 sixTripleJoin96

theorem sixTripleJoin98 : UpperAtlasSound sixTripleRawAtlas 3900735489 6 :=
  upperAtlas_split 4 sixTripleJoin87 sixTripleJoin97

theorem sixTripleJoin99 : UpperAtlasSound sixTripleRawAtlas 3900735557 65850 :=
  upperAtlas_split 9 sixTripleShard102 sixTripleShard103

theorem sixTripleJoin100 : UpperAtlasSound sixTripleRawAtlas 3900735493 65850 :=
  upperAtlas_split 6 sixTripleShard101 sixTripleJoin99

theorem sixTripleJoin101 : UpperAtlasSound sixTripleRawAtlas 3900735525 65818 :=
  upperAtlas_split 6 sixTripleShard104 sixTripleShard105

theorem sixTripleJoin102 : UpperAtlasSound sixTripleRawAtlas 3900735493 65818 :=
  upperAtlas_split 5 sixTripleJoin100 sixTripleJoin101

theorem sixTripleJoin103 : UpperAtlasSound sixTripleRawAtlas 3900735501 66418 :=
  upperAtlas_split 10 sixTripleShard106 sixTripleShard107

theorem sixTripleJoin104 : UpperAtlasSound sixTripleRawAtlas 3900735501 65906 :=
  upperAtlas_split 9 sixTripleJoin103 sixTripleShard108

theorem sixTripleJoin105 : UpperAtlasSound sixTripleRawAtlas 3900735565 65842 :=
  upperAtlas_split 9 sixTripleShard109 sixTripleShard110

theorem sixTripleJoin106 : UpperAtlasSound sixTripleRawAtlas 3900735501 65842 :=
  upperAtlas_split 6 sixTripleJoin104 sixTripleJoin105

theorem sixTripleJoin107 : UpperAtlasSound sixTripleRawAtlas 3900735533 65874 :=
  upperAtlas_split 9 sixTripleShard111 sixTripleShard112

theorem sixTripleJoin108 : UpperAtlasSound sixTripleRawAtlas 3900735533 65810 :=
  upperAtlas_split 6 sixTripleJoin107 sixTripleShard113

theorem sixTripleJoin109 : UpperAtlasSound sixTripleRawAtlas 3900735501 65810 :=
  upperAtlas_split 5 sixTripleJoin106 sixTripleJoin108

theorem sixTripleJoin110 : UpperAtlasSound sixTripleRawAtlas 3900735493 65810 :=
  upperAtlas_split 3 sixTripleJoin102 sixTripleJoin109

theorem sixTripleJoin111 : UpperAtlasSound sixTripleRawAtlas 3900801029 274 :=
  upperAtlas_split 3 sixTripleShard114 sixTripleShard115

theorem sixTripleJoin112 : UpperAtlasSound sixTripleRawAtlas 3900735493 274 :=
  upperAtlas_split 16 sixTripleJoin110 sixTripleJoin111

theorem sixTripleJoin113 : UpperAtlasSound sixTripleRawAtlas 3900735749 65562 :=
  upperAtlas_split 5 sixTripleShard116 sixTripleShard117

theorem sixTripleJoin114 : UpperAtlasSound sixTripleRawAtlas 3900735757 65554 :=
  upperAtlas_split 5 sixTripleShard118 sixTripleShard119

theorem sixTripleJoin115 : UpperAtlasSound sixTripleRawAtlas 3900735749 65554 :=
  upperAtlas_split 3 sixTripleJoin113 sixTripleJoin114

theorem sixTripleJoin116 : UpperAtlasSound sixTripleRawAtlas 3900735749 18 :=
  upperAtlas_split 16 sixTripleJoin115 sixTripleShard120

theorem sixTripleJoin117 : UpperAtlasSound sixTripleRawAtlas 3900735493 18 :=
  upperAtlas_split 8 sixTripleJoin112 sixTripleJoin116

theorem sixTripleJoin118 : UpperAtlasSound sixTripleRawAtlas 3900735509 65802 :=
  upperAtlas_split 5 sixTripleShard121 sixTripleShard122

theorem sixTripleJoin119 : UpperAtlasSound sixTripleRawAtlas 3900735581 65826 :=
  upperAtlas_split 9 sixTripleShard124 sixTripleShard125

theorem sixTripleJoin120 : UpperAtlasSound sixTripleRawAtlas 3900735517 65826 :=
  upperAtlas_split 6 sixTripleShard123 sixTripleJoin119

theorem sixTripleJoin121 : UpperAtlasSound sixTripleRawAtlas 3900735517 65794 :=
  upperAtlas_split 5 sixTripleJoin120 sixTripleShard126

theorem sixTripleJoin122 : UpperAtlasSound sixTripleRawAtlas 3900735509 65794 :=
  upperAtlas_split 3 sixTripleJoin118 sixTripleJoin121

theorem sixTripleJoin123 : UpperAtlasSound sixTripleRawAtlas 3900735509 258 :=
  upperAtlas_split 16 sixTripleJoin122 sixTripleShard127

theorem sixTripleJoin124 : UpperAtlasSound sixTripleRawAtlas 3900735509 2 :=
  upperAtlas_split 8 sixTripleJoin123 sixTripleShard128

theorem sixTripleJoin125 : UpperAtlasSound sixTripleRawAtlas 3900735493 2 :=
  upperAtlas_split 4 sixTripleJoin117 sixTripleJoin124

theorem sixTripleJoin126 : UpperAtlasSound sixTripleRawAtlas 3900735489 2 :=
  upperAtlas_split 2 sixTripleJoin98 sixTripleJoin125

theorem sixTripleJoin127 : UpperAtlasSound sixTripleRawAtlas 3900735491 65852 :=
  upperAtlas_split 6 sixTripleShard129 sixTripleShard130

theorem sixTripleJoin128 : UpperAtlasSound sixTripleRawAtlas 3900735523 65884 :=
  upperAtlas_split 9 sixTripleShard131 sixTripleShard132

theorem sixTripleJoin129 : UpperAtlasSound sixTripleRawAtlas 3900735523 65820 :=
  upperAtlas_split 6 sixTripleJoin128 sixTripleShard133

theorem sixTripleJoin130 : UpperAtlasSound sixTripleRawAtlas 3900735491 65820 :=
  upperAtlas_split 5 sixTripleJoin127 sixTripleJoin129

theorem sixTripleJoin131 : UpperAtlasSound sixTripleRawAtlas 3900735499 66420 :=
  upperAtlas_split 10 sixTripleShard134 sixTripleShard135

theorem sixTripleJoin132 : UpperAtlasSound sixTripleRawAtlas 3900735499 65908 :=
  upperAtlas_split 9 sixTripleJoin131 sixTripleShard136

theorem sixTripleJoin133 : UpperAtlasSound sixTripleRawAtlas 3900735563 65844 :=
  upperAtlas_split 9 sixTripleShard137 sixTripleShard138

theorem sixTripleJoin134 : UpperAtlasSound sixTripleRawAtlas 3900735499 65844 :=
  upperAtlas_split 6 sixTripleJoin132 sixTripleJoin133

theorem sixTripleJoin135 : UpperAtlasSound sixTripleRawAtlas 3900735531 66388 :=
  upperAtlas_split 10 sixTripleShard139 sixTripleShard140

theorem sixTripleJoin136 : UpperAtlasSound sixTripleRawAtlas 3900735531 65876 :=
  upperAtlas_split 9 sixTripleJoin135 sixTripleShard141

theorem sixTripleJoin137 : UpperAtlasSound sixTripleRawAtlas 3900735531 65812 :=
  upperAtlas_split 6 sixTripleJoin136 sixTripleShard142

theorem sixTripleJoin138 : UpperAtlasSound sixTripleRawAtlas 3900735499 65812 :=
  upperAtlas_split 5 sixTripleJoin134 sixTripleJoin137

theorem sixTripleJoin139 : UpperAtlasSound sixTripleRawAtlas 3900735491 65812 :=
  upperAtlas_split 3 sixTripleJoin130 sixTripleJoin138

theorem sixTripleJoin140 : UpperAtlasSound sixTripleRawAtlas 3900801027 276 :=
  upperAtlas_split 3 sixTripleShard143 sixTripleShard144

theorem sixTripleJoin141 : UpperAtlasSound sixTripleRawAtlas 3900735491 276 :=
  upperAtlas_split 16 sixTripleJoin139 sixTripleJoin140

theorem sixTripleJoin142 : UpperAtlasSound sixTripleRawAtlas 3900735747 65564 :=
  upperAtlas_split 5 sixTripleShard145 sixTripleShard146

theorem sixTripleJoin143 : UpperAtlasSound sixTripleRawAtlas 3900735755 65556 :=
  upperAtlas_split 5 sixTripleShard147 sixTripleShard148

theorem sixTripleJoin144 : UpperAtlasSound sixTripleRawAtlas 3900735747 65556 :=
  upperAtlas_split 3 sixTripleJoin142 sixTripleJoin143

theorem sixTripleJoin145 : UpperAtlasSound sixTripleRawAtlas 3900735747 20 :=
  upperAtlas_split 16 sixTripleJoin144 sixTripleShard149

theorem sixTripleJoin146 : UpperAtlasSound sixTripleRawAtlas 3900735491 20 :=
  upperAtlas_split 8 sixTripleJoin141 sixTripleJoin145

theorem sixTripleJoin147 : UpperAtlasSound sixTripleRawAtlas 3900735539 65804 :=
  upperAtlas_split 6 sixTripleShard151 sixTripleShard152

theorem sixTripleJoin148 : UpperAtlasSound sixTripleRawAtlas 3900735507 65804 :=
  upperAtlas_split 5 sixTripleShard150 sixTripleJoin147

theorem sixTripleJoin149 : UpperAtlasSound sixTripleRawAtlas 3900735547 65860 :=
  upperAtlas_split 9 sixTripleShard154 sixTripleShard155

theorem sixTripleJoin150 : UpperAtlasSound sixTripleRawAtlas 3900735547 65796 :=
  upperAtlas_split 6 sixTripleJoin149 sixTripleShard156

theorem sixTripleJoin151 : UpperAtlasSound sixTripleRawAtlas 3900735515 65796 :=
  upperAtlas_split 5 sixTripleShard153 sixTripleJoin150

theorem sixTripleJoin152 : UpperAtlasSound sixTripleRawAtlas 3900735507 65796 :=
  upperAtlas_split 3 sixTripleJoin148 sixTripleJoin151

theorem sixTripleJoin153 : UpperAtlasSound sixTripleRawAtlas 3900735507 260 :=
  upperAtlas_split 16 sixTripleJoin152 sixTripleShard157

theorem sixTripleJoin154 : UpperAtlasSound sixTripleRawAtlas 3900735507 4 :=
  upperAtlas_split 8 sixTripleJoin153 sixTripleShard158

theorem sixTripleJoin155 : UpperAtlasSound sixTripleRawAtlas 3900735491 4 :=
  upperAtlas_split 4 sixTripleJoin146 sixTripleJoin154

theorem sixTripleJoin156 : UpperAtlasSound sixTripleRawAtlas 3900735503 71536 :=
  upperAtlas_split 17 sixTripleShard160 sixTripleShard161

theorem sixTripleJoin157 : UpperAtlasSound sixTripleRawAtlas 3900735503 67440 :=
  upperAtlas_split 12 sixTripleJoin156 sixTripleShard162

theorem sixTripleJoin158 : UpperAtlasSound sixTripleRawAtlas 3900736527 66416 :=
  upperAtlas_split 12 sixTripleShard163 sixTripleShard164

theorem sixTripleJoin159 : UpperAtlasSound sixTripleRawAtlas 3900735503 66416 :=
  upperAtlas_split 10 sixTripleJoin157 sixTripleJoin158

theorem sixTripleJoin160 : UpperAtlasSound sixTripleRawAtlas 3900736015 66928 :=
  upperAtlas_split 12 sixTripleShard165 sixTripleShard166

theorem sixTripleJoin161 : UpperAtlasSound sixTripleRawAtlas 3900736015 65904 :=
  upperAtlas_split 10 sixTripleJoin160 sixTripleShard167

theorem sixTripleJoin162 : UpperAtlasSound sixTripleRawAtlas 3900735503 65904 :=
  upperAtlas_split 9 sixTripleJoin159 sixTripleJoin161

theorem sixTripleJoin163 : UpperAtlasSound sixTripleRawAtlas 3900735567 71472 :=
  upperAtlas_split 17 sixTripleShard168 sixTripleShard169

theorem sixTripleJoin164 : UpperAtlasSound sixTripleRawAtlas 3900735567 67376 :=
  upperAtlas_split 12 sixTripleJoin163 sixTripleShard170

theorem sixTripleJoin165 : UpperAtlasSound sixTripleRawAtlas 3900735567 66352 :=
  upperAtlas_split 10 sixTripleJoin164 sixTripleShard171

theorem sixTripleJoin166 : UpperAtlasSound sixTripleRawAtlas 3900736079 70960 :=
  upperAtlas_split 17 sixTripleShard172 sixTripleShard173

theorem sixTripleJoin167 : UpperAtlasSound sixTripleRawAtlas 3900736079 66864 :=
  upperAtlas_split 12 sixTripleJoin166 sixTripleShard174

theorem sixTripleJoin168 : UpperAtlasSound sixTripleRawAtlas 3900736079 65840 :=
  upperAtlas_split 10 sixTripleJoin167 sixTripleShard175

theorem sixTripleJoin169 : UpperAtlasSound sixTripleRawAtlas 3900735567 65840 :=
  upperAtlas_split 9 sixTripleJoin165 sixTripleJoin168

theorem sixTripleJoin170 : UpperAtlasSound sixTripleRawAtlas 3900735503 65840 :=
  upperAtlas_split 6 sixTripleJoin162 sixTripleJoin169

theorem sixTripleJoin171 : UpperAtlasSound sixTripleRawAtlas 3900735535 71504 :=
  upperAtlas_split 17 sixTripleShard176 sixTripleShard177

theorem sixTripleJoin172 : UpperAtlasSound sixTripleRawAtlas 3900735535 67408 :=
  upperAtlas_split 12 sixTripleJoin171 sixTripleShard178

theorem sixTripleJoin173 : UpperAtlasSound sixTripleRawAtlas 3900736559 70480 :=
  upperAtlas_split 17 sixTripleShard179 sixTripleShard180

theorem sixTripleJoin174 : UpperAtlasSound sixTripleRawAtlas 3900736559 66384 :=
  upperAtlas_split 12 sixTripleJoin173 sixTripleShard181

theorem sixTripleJoin175 : UpperAtlasSound sixTripleRawAtlas 3900735535 66384 :=
  upperAtlas_split 10 sixTripleJoin172 sixTripleJoin174

theorem sixTripleJoin176 : UpperAtlasSound sixTripleRawAtlas 3900736047 65872 :=
  upperAtlas_split 10 sixTripleShard182 sixTripleShard183

theorem sixTripleJoin177 : UpperAtlasSound sixTripleRawAtlas 3900735535 65872 :=
  upperAtlas_split 9 sixTripleJoin175 sixTripleJoin176

theorem sixTripleJoin178 : UpperAtlasSound sixTripleRawAtlas 3900735599 66320 :=
  upperAtlas_split 10 sixTripleShard184 sixTripleShard185

theorem sixTripleJoin179 : UpperAtlasSound sixTripleRawAtlas 3900735599 65808 :=
  upperAtlas_split 9 sixTripleJoin178 sixTripleShard186

theorem sixTripleJoin180 : UpperAtlasSound sixTripleRawAtlas 3900735535 65808 :=
  upperAtlas_split 6 sixTripleJoin177 sixTripleJoin179

theorem sixTripleJoin181 : UpperAtlasSound sixTripleRawAtlas 3900735503 65808 :=
  upperAtlas_split 5 sixTripleJoin170 sixTripleJoin180

theorem sixTripleJoin182 : UpperAtlasSound sixTripleRawAtlas 3900735495 65808 :=
  upperAtlas_split 3 sixTripleShard159 sixTripleJoin181

theorem sixTripleJoin183 : UpperAtlasSound sixTripleRawAtlas 3900735495 272 :=
  upperAtlas_split 16 sixTripleJoin182 sixTripleShard187

theorem sixTripleJoin184 : UpperAtlasSound sixTripleRawAtlas 3900735759 65552 :=
  upperAtlas_split 5 sixTripleShard189 sixTripleShard190

theorem sixTripleJoin185 : UpperAtlasSound sixTripleRawAtlas 3900735751 65552 :=
  upperAtlas_split 3 sixTripleShard188 sixTripleJoin184

theorem sixTripleJoin186 : UpperAtlasSound sixTripleRawAtlas 3900735751 16 :=
  upperAtlas_split 16 sixTripleJoin185 sixTripleShard191

theorem sixTripleJoin187 : UpperAtlasSound sixTripleRawAtlas 3900735495 16 :=
  upperAtlas_split 8 sixTripleJoin183 sixTripleJoin186

theorem sixTripleJoin188 : UpperAtlasSound sixTripleRawAtlas 3900735615 65792 :=
  upperAtlas_split 9 sixTripleShard195 sixTripleShard196

theorem sixTripleJoin189 : UpperAtlasSound sixTripleRawAtlas 3900735551 65792 :=
  upperAtlas_split 6 sixTripleShard194 sixTripleJoin188

theorem sixTripleJoin190 : UpperAtlasSound sixTripleRawAtlas 3900735519 65792 :=
  upperAtlas_split 5 sixTripleShard193 sixTripleJoin189

theorem sixTripleJoin191 : UpperAtlasSound sixTripleRawAtlas 3900735511 65792 :=
  upperAtlas_split 3 sixTripleShard192 sixTripleJoin190

theorem sixTripleJoin192 : UpperAtlasSound sixTripleRawAtlas 3900735511 256 :=
  upperAtlas_split 16 sixTripleJoin191 sixTripleShard197

theorem sixTripleJoin193 : UpperAtlasSound sixTripleRawAtlas 3900735511 0 :=
  upperAtlas_split 8 sixTripleJoin192 sixTripleShard198

theorem sixTripleJoin194 : UpperAtlasSound sixTripleRawAtlas 3900735495 0 :=
  upperAtlas_split 4 sixTripleJoin187 sixTripleJoin193

theorem sixTripleJoin195 : UpperAtlasSound sixTripleRawAtlas 3900735491 0 :=
  upperAtlas_split 2 sixTripleJoin155 sixTripleJoin194

theorem sixTripleJoin196 : UpperAtlasSound sixTripleRawAtlas 3900735489 0 :=
  upperAtlas_split 1 sixTripleJoin126 sixTripleJoin195

theorem sixTripleJoin197 : UpperAtlasSound sixTripleRawAtlas 3900735488 0 :=
  upperAtlas_split 0 sixTripleJoin72 sixTripleJoin196

theorem sixTripleAtlas_covers (S : Finset ℕ)
    (lim : ∀ a∈S, a<32) (hu : ∀ a∈S, ∀ b∈S, a|||b∈S)
    (known : ∀ a∈sixUpperKnown, a∈S)
    (bad : ∀ i : Fin 3, (∑ a∈S, sixUpperScore (i.val+2) a)<0) :
    UpperInAtlas S sixTripleRawAtlas := by
  apply sixTripleJoin197 S lim hu bad
  refine ⟨?_,?_⟩
  · intro a al q
    exact known a (sixTripleInitial_mem ⟨a,al⟩ q)
  · intro a _ q
    simp at q

#print axioms sixTripleAtlas_covers

end UnionClosedBoundary.FiniteMask
