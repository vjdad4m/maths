import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.ModEq

namespace SquareSuffix16Sieve

set_option maxHeartbeats 0
set_option maxRecDepth 40000

private def Check (p per mask a b : Nat) : Bool :=
  mask.testBit ((100*(10^(a%per)+10^(b%per))+16)%p)

private theorem powerPeriod {p per : Nat} (h : Nat.ModEq p (10^per) 1) (a : Nat) :
    Nat.ModEq p (10^a) (10^(a%per)) := by
  have hh : Nat.ModEq p ((10^per)^(a/per)) (1^(a/per)) := h.pow _
  have hx := (Nat.ModEq.refl ((10:Nat)^(a%per))).mul hh
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at hx
  exact hx

private theorem checkOne {p per mask N n a b : Nat} (hp : 0 < p) (hper : per ∣ N)
    (h10 : Nat.ModEq p (10^per) 1)
    (hbits : ∀ i : Fin p, mask.testBit (i.val^2%p) = true)
    (h : n^2 = 100*(10^a+10^b)+16) : Check p per mask (a%N) (b%N) = true := by
  have ha := powerPeriod h10 a
  have hb := powerPeriod h10 b
  have hf := ((Nat.ModEq.refl 100).mul (ha.add hb)).add (Nat.ModEq.refl 16)
  have hn : Nat.ModEq p (n%p) n := by simp [Nat.ModEq]
  have hq : Nat.ModEq p ((n%p)^2) (100*(10^(a%per)+10^(b%per))+16) := by
    apply (hn.pow 2).trans
    rw [h]
    exact hf
  change (n%p)^2%p = (100*(10^(a%per)+10^(b%per))+16)%p at hq
  unfold Check
  rw [Nat.mod_mod_of_dvd _ hper, Nat.mod_mod_of_dvd _ hper, ← hq]
  exact hbits ⟨n%p, Nat.mod_lt _ hp⟩

private def passes (a b : Nat) : Bool :=
  Check 3 1 3 a b &&
  Check 7 6 23 a b &&
  Check 11 2 571 a b &&
  Check 13 6 5659 a b &&
  Check 31 15 303908791 a b &&
  Check 37 3 96068509339 a b &&
  Check 41 5 1870503675703 a b &&
  Check 61 60 1662926210933060155 a b &&
  Check 73 8 9059857384996697084767 a b &&
  Check 101 4 1550432784880709368503235994227 a b &&
  Check 137 8 144045494737659012533968429665233398647703 a b &&
  Check 211 30 1276851644109113882183330310376468972669945505335701621656087155 a b &&
  Check 241 30 3503677951953348316105854456354073289344456812647089274464254465766954879 a b &&
  Check 271 5 535085064958530634767033622085250785900246216994172156630855133189881184858361783 a b &&
  Check 2161 30 332955785667280145432403486909847486282395061617480960541553905365809308106773548289273373407810592819281661659774762336055287263638735539984329006191973857033646904408138802273907413625563651080308768587102815692862814814739769926427995421513555253059314346298406049113355473239657434696096138606557694121937197973922980733845124887849580541726643145418636747204596067129026443931007429426074335440215542528134087836267302113046066440515460666663185813051201499263895556826662487482492006395289973488523829993020755474611188583523814594653806617187525971193976929831528587534622181255191625127314783028016498223865874145719987660529740704265457352575 a b &&
  Check 3541 20 6385345212174770843101274609666449169522057600565930164552642900341792924931311139129367109176290517827674546258126094302134262154995285690653657687021243928091334489186510917345645202819265259107371602151967804438499153405819540597221299729826223620613519712488538606062050646454753322676335169559830504794480614664376941721722575922169126659296920123779491942695001855718633141083591291875516313746776671122816575187944624554504019445126742306075444796750388187543209593422103868492686342231679553087578842518008933105735252655164867247182729776764939837886232263823320374409190240821574563998997961853595314078271193152033139550385026681617577638522838213274716478218732729314408100819792700318995059771333069303084325290692252710212417970359186999750033296455568394221137246979676874275119798148281685670063820856858186595956843005039674217179174209254841307525709037191720602466431237555019953472041831891908728696721946620191825792757140633222803662614723797392894201247906482009694796780180918144607666670951950494792083367566260077204556977001761074604266043 a b

private def survivor (a b : Nat) : Bool :=
  [(29, 89), (29, 119), (59, 59), (59, 119), (89, 29), (116, 119), (119, 29), (119, 59), (119, 116), (119, 119)].contains (a,b)

private theorem necessary {n a b : Nat}
    (h : n^2 = 100*(10^a+10^b)+16) : passes (a%120) (b%120) = true := by
  unfold passes
  have h3 : Check 3 1 3 (a%120) (b%120) = true :=
    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h
  have h7 : Check 7 6 23 (a%120) (b%120) = true :=
    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h
  have h11 : Check 11 2 571 (a%120) (b%120) = true :=
    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h
  have h13 : Check 13 6 5659 (a%120) (b%120) = true :=
    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h
  have h31 : Check 31 15 303908791 (a%120) (b%120) = true :=
    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h
  have h37 : Check 37 3 96068509339 (a%120) (b%120) = true :=
    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h
  have h41 : Check 41 5 1870503675703 (a%120) (b%120) = true :=
    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h
  have h61 : Check 61 60 1662926210933060155 (a%120) (b%120) = true :=
    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h
  have h73 : Check 73 8 9059857384996697084767 (a%120) (b%120) = true :=
    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h
  have h101 : Check 101 4 1550432784880709368503235994227 (a%120) (b%120) = true :=
    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h
  have h137 : Check 137 8 144045494737659012533968429665233398647703 (a%120) (b%120) = true :=
    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h
  have h211 : Check 211 30 1276851644109113882183330310376468972669945505335701621656087155 (a%120) (b%120) = true :=
    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h
  have h241 : Check 241 30 3503677951953348316105854456354073289344456812647089274464254465766954879 (a%120) (b%120) = true :=
    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h
  have h271 : Check 271 5 535085064958530634767033622085250785900246216994172156630855133189881184858361783 (a%120) (b%120) = true :=
    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h
  have h2161 : Check 2161 30 332955785667280145432403486909847486282395061617480960541553905365809308106773548289273373407810592819281661659774762336055287263638735539984329006191973857033646904408138802273907413625563651080308768587102815692862814814739769926427995421513555253059314346298406049113355473239657434696096138606557694121937197973922980733845124887849580541726643145418636747204596067129026443931007429426074335440215542528134087836267302113046066440515460666663185813051201499263895556826662487482492006395289973488523829993020755474611188583523814594653806617187525971193976929831528587534622181255191625127314783028016498223865874145719987660529740704265457352575 (a%120) (b%120) = true :=
    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h
  have h3541 : Check 3541 20 6385345212174770843101274609666449169522057600565930164552642900341792924931311139129367109176290517827674546258126094302134262154995285690653657687021243928091334489186510917345645202819265259107371602151967804438499153405819540597221299729826223620613519712488538606062050646454753322676335169559830504794480614664376941721722575922169126659296920123779491942695001855718633141083591291875516313746776671122816575187944624554504019445126742306075444796750388187543209593422103868492686342231679553087578842518008933105735252655164867247182729776764939837886232263823320374409190240821574563998997961853595314078271193152033139550385026681617577638522838213274716478218732729314408100819792700318995059771333069303084325290692252710212417970359186999750033296455568394221137246979676874275119798148281685670063820856858186595956843005039674217179174209254841307525709037191720602466431237555019953472041831891908728696721946620191825792757140633222803662614723797392894201247906482009694796780180918144607666670951950494792083367566260077204556977001761074604266043 (a%120) (b%120) = true :=
    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h
  simp only [h3, h7, h11, h13, h31, h37, h41, h61, h73, h101, h137, h211, h241, h271, h2161, h3541, Bool.and_self]

private theorem row000 : ∀ b : Fin 120, passes 0 b.val = true → survivor 0 b.val = true := by decide
private theorem row001 : ∀ b : Fin 120, passes 1 b.val = true → survivor 1 b.val = true := by decide
private theorem row002 : ∀ b : Fin 120, passes 2 b.val = true → survivor 2 b.val = true := by decide
private theorem row003 : ∀ b : Fin 120, passes 3 b.val = true → survivor 3 b.val = true := by decide
private theorem row004 : ∀ b : Fin 120, passes 4 b.val = true → survivor 4 b.val = true := by decide
private theorem row005 : ∀ b : Fin 120, passes 5 b.val = true → survivor 5 b.val = true := by decide
private theorem row006 : ∀ b : Fin 120, passes 6 b.val = true → survivor 6 b.val = true := by decide
private theorem row007 : ∀ b : Fin 120, passes 7 b.val = true → survivor 7 b.val = true := by decide
private theorem row008 : ∀ b : Fin 120, passes 8 b.val = true → survivor 8 b.val = true := by decide
private theorem row009 : ∀ b : Fin 120, passes 9 b.val = true → survivor 9 b.val = true := by decide
private theorem row010 : ∀ b : Fin 120, passes 10 b.val = true → survivor 10 b.val = true := by decide
private theorem row011 : ∀ b : Fin 120, passes 11 b.val = true → survivor 11 b.val = true := by decide
private theorem row012 : ∀ b : Fin 120, passes 12 b.val = true → survivor 12 b.val = true := by decide
private theorem row013 : ∀ b : Fin 120, passes 13 b.val = true → survivor 13 b.val = true := by decide
private theorem row014 : ∀ b : Fin 120, passes 14 b.val = true → survivor 14 b.val = true := by decide
private theorem row015 : ∀ b : Fin 120, passes 15 b.val = true → survivor 15 b.val = true := by decide
private theorem row016 : ∀ b : Fin 120, passes 16 b.val = true → survivor 16 b.val = true := by decide
private theorem row017 : ∀ b : Fin 120, passes 17 b.val = true → survivor 17 b.val = true := by decide
private theorem row018 : ∀ b : Fin 120, passes 18 b.val = true → survivor 18 b.val = true := by decide
private theorem row019 : ∀ b : Fin 120, passes 19 b.val = true → survivor 19 b.val = true := by decide
private theorem row020 : ∀ b : Fin 120, passes 20 b.val = true → survivor 20 b.val = true := by decide
private theorem row021 : ∀ b : Fin 120, passes 21 b.val = true → survivor 21 b.val = true := by decide
private theorem row022 : ∀ b : Fin 120, passes 22 b.val = true → survivor 22 b.val = true := by decide
private theorem row023 : ∀ b : Fin 120, passes 23 b.val = true → survivor 23 b.val = true := by decide
private theorem row024 : ∀ b : Fin 120, passes 24 b.val = true → survivor 24 b.val = true := by decide
private theorem row025 : ∀ b : Fin 120, passes 25 b.val = true → survivor 25 b.val = true := by decide
private theorem row026 : ∀ b : Fin 120, passes 26 b.val = true → survivor 26 b.val = true := by decide
private theorem row027 : ∀ b : Fin 120, passes 27 b.val = true → survivor 27 b.val = true := by decide
private theorem row028 : ∀ b : Fin 120, passes 28 b.val = true → survivor 28 b.val = true := by decide
private theorem row029 : ∀ b : Fin 120, passes 29 b.val = true → survivor 29 b.val = true := by decide
private theorem row030 : ∀ b : Fin 120, passes 30 b.val = true → survivor 30 b.val = true := by decide
private theorem row031 : ∀ b : Fin 120, passes 31 b.val = true → survivor 31 b.val = true := by decide
private theorem row032 : ∀ b : Fin 120, passes 32 b.val = true → survivor 32 b.val = true := by decide
private theorem row033 : ∀ b : Fin 120, passes 33 b.val = true → survivor 33 b.val = true := by decide
private theorem row034 : ∀ b : Fin 120, passes 34 b.val = true → survivor 34 b.val = true := by decide
private theorem row035 : ∀ b : Fin 120, passes 35 b.val = true → survivor 35 b.val = true := by decide
private theorem row036 : ∀ b : Fin 120, passes 36 b.val = true → survivor 36 b.val = true := by decide
private theorem row037 : ∀ b : Fin 120, passes 37 b.val = true → survivor 37 b.val = true := by decide
private theorem row038 : ∀ b : Fin 120, passes 38 b.val = true → survivor 38 b.val = true := by decide
private theorem row039 : ∀ b : Fin 120, passes 39 b.val = true → survivor 39 b.val = true := by decide
private theorem row040 : ∀ b : Fin 120, passes 40 b.val = true → survivor 40 b.val = true := by decide
private theorem row041 : ∀ b : Fin 120, passes 41 b.val = true → survivor 41 b.val = true := by decide
private theorem row042 : ∀ b : Fin 120, passes 42 b.val = true → survivor 42 b.val = true := by decide
private theorem row043 : ∀ b : Fin 120, passes 43 b.val = true → survivor 43 b.val = true := by decide
private theorem row044 : ∀ b : Fin 120, passes 44 b.val = true → survivor 44 b.val = true := by decide
private theorem row045 : ∀ b : Fin 120, passes 45 b.val = true → survivor 45 b.val = true := by decide
private theorem row046 : ∀ b : Fin 120, passes 46 b.val = true → survivor 46 b.val = true := by decide
private theorem row047 : ∀ b : Fin 120, passes 47 b.val = true → survivor 47 b.val = true := by decide
private theorem row048 : ∀ b : Fin 120, passes 48 b.val = true → survivor 48 b.val = true := by decide
private theorem row049 : ∀ b : Fin 120, passes 49 b.val = true → survivor 49 b.val = true := by decide
private theorem row050 : ∀ b : Fin 120, passes 50 b.val = true → survivor 50 b.val = true := by decide
private theorem row051 : ∀ b : Fin 120, passes 51 b.val = true → survivor 51 b.val = true := by decide
private theorem row052 : ∀ b : Fin 120, passes 52 b.val = true → survivor 52 b.val = true := by decide
private theorem row053 : ∀ b : Fin 120, passes 53 b.val = true → survivor 53 b.val = true := by decide
private theorem row054 : ∀ b : Fin 120, passes 54 b.val = true → survivor 54 b.val = true := by decide
private theorem row055 : ∀ b : Fin 120, passes 55 b.val = true → survivor 55 b.val = true := by decide
private theorem row056 : ∀ b : Fin 120, passes 56 b.val = true → survivor 56 b.val = true := by decide
private theorem row057 : ∀ b : Fin 120, passes 57 b.val = true → survivor 57 b.val = true := by decide
private theorem row058 : ∀ b : Fin 120, passes 58 b.val = true → survivor 58 b.val = true := by decide
private theorem row059 : ∀ b : Fin 120, passes 59 b.val = true → survivor 59 b.val = true := by decide
private theorem row060 : ∀ b : Fin 120, passes 60 b.val = true → survivor 60 b.val = true := by decide
private theorem row061 : ∀ b : Fin 120, passes 61 b.val = true → survivor 61 b.val = true := by decide
private theorem row062 : ∀ b : Fin 120, passes 62 b.val = true → survivor 62 b.val = true := by decide
private theorem row063 : ∀ b : Fin 120, passes 63 b.val = true → survivor 63 b.val = true := by decide
private theorem row064 : ∀ b : Fin 120, passes 64 b.val = true → survivor 64 b.val = true := by decide
private theorem row065 : ∀ b : Fin 120, passes 65 b.val = true → survivor 65 b.val = true := by decide
private theorem row066 : ∀ b : Fin 120, passes 66 b.val = true → survivor 66 b.val = true := by decide
private theorem row067 : ∀ b : Fin 120, passes 67 b.val = true → survivor 67 b.val = true := by decide
private theorem row068 : ∀ b : Fin 120, passes 68 b.val = true → survivor 68 b.val = true := by decide
private theorem row069 : ∀ b : Fin 120, passes 69 b.val = true → survivor 69 b.val = true := by decide
private theorem row070 : ∀ b : Fin 120, passes 70 b.val = true → survivor 70 b.val = true := by decide
private theorem row071 : ∀ b : Fin 120, passes 71 b.val = true → survivor 71 b.val = true := by decide
private theorem row072 : ∀ b : Fin 120, passes 72 b.val = true → survivor 72 b.val = true := by decide
private theorem row073 : ∀ b : Fin 120, passes 73 b.val = true → survivor 73 b.val = true := by decide
private theorem row074 : ∀ b : Fin 120, passes 74 b.val = true → survivor 74 b.val = true := by decide
private theorem row075 : ∀ b : Fin 120, passes 75 b.val = true → survivor 75 b.val = true := by decide
private theorem row076 : ∀ b : Fin 120, passes 76 b.val = true → survivor 76 b.val = true := by decide
private theorem row077 : ∀ b : Fin 120, passes 77 b.val = true → survivor 77 b.val = true := by decide
private theorem row078 : ∀ b : Fin 120, passes 78 b.val = true → survivor 78 b.val = true := by decide
private theorem row079 : ∀ b : Fin 120, passes 79 b.val = true → survivor 79 b.val = true := by decide
private theorem row080 : ∀ b : Fin 120, passes 80 b.val = true → survivor 80 b.val = true := by decide
private theorem row081 : ∀ b : Fin 120, passes 81 b.val = true → survivor 81 b.val = true := by decide
private theorem row082 : ∀ b : Fin 120, passes 82 b.val = true → survivor 82 b.val = true := by decide
private theorem row083 : ∀ b : Fin 120, passes 83 b.val = true → survivor 83 b.val = true := by decide
private theorem row084 : ∀ b : Fin 120, passes 84 b.val = true → survivor 84 b.val = true := by decide
private theorem row085 : ∀ b : Fin 120, passes 85 b.val = true → survivor 85 b.val = true := by decide
private theorem row086 : ∀ b : Fin 120, passes 86 b.val = true → survivor 86 b.val = true := by decide
private theorem row087 : ∀ b : Fin 120, passes 87 b.val = true → survivor 87 b.val = true := by decide
private theorem row088 : ∀ b : Fin 120, passes 88 b.val = true → survivor 88 b.val = true := by decide
private theorem row089 : ∀ b : Fin 120, passes 89 b.val = true → survivor 89 b.val = true := by decide
private theorem row090 : ∀ b : Fin 120, passes 90 b.val = true → survivor 90 b.val = true := by decide
private theorem row091 : ∀ b : Fin 120, passes 91 b.val = true → survivor 91 b.val = true := by decide
private theorem row092 : ∀ b : Fin 120, passes 92 b.val = true → survivor 92 b.val = true := by decide
private theorem row093 : ∀ b : Fin 120, passes 93 b.val = true → survivor 93 b.val = true := by decide
private theorem row094 : ∀ b : Fin 120, passes 94 b.val = true → survivor 94 b.val = true := by decide
private theorem row095 : ∀ b : Fin 120, passes 95 b.val = true → survivor 95 b.val = true := by decide
private theorem row096 : ∀ b : Fin 120, passes 96 b.val = true → survivor 96 b.val = true := by decide
private theorem row097 : ∀ b : Fin 120, passes 97 b.val = true → survivor 97 b.val = true := by decide
private theorem row098 : ∀ b : Fin 120, passes 98 b.val = true → survivor 98 b.val = true := by decide
private theorem row099 : ∀ b : Fin 120, passes 99 b.val = true → survivor 99 b.val = true := by decide
private theorem row100 : ∀ b : Fin 120, passes 100 b.val = true → survivor 100 b.val = true := by decide
private theorem row101 : ∀ b : Fin 120, passes 101 b.val = true → survivor 101 b.val = true := by decide
private theorem row102 : ∀ b : Fin 120, passes 102 b.val = true → survivor 102 b.val = true := by decide
private theorem row103 : ∀ b : Fin 120, passes 103 b.val = true → survivor 103 b.val = true := by decide
private theorem row104 : ∀ b : Fin 120, passes 104 b.val = true → survivor 104 b.val = true := by decide
private theorem row105 : ∀ b : Fin 120, passes 105 b.val = true → survivor 105 b.val = true := by decide
private theorem row106 : ∀ b : Fin 120, passes 106 b.val = true → survivor 106 b.val = true := by decide
private theorem row107 : ∀ b : Fin 120, passes 107 b.val = true → survivor 107 b.val = true := by decide
private theorem row108 : ∀ b : Fin 120, passes 108 b.val = true → survivor 108 b.val = true := by decide
private theorem row109 : ∀ b : Fin 120, passes 109 b.val = true → survivor 109 b.val = true := by decide
private theorem row110 : ∀ b : Fin 120, passes 110 b.val = true → survivor 110 b.val = true := by decide
private theorem row111 : ∀ b : Fin 120, passes 111 b.val = true → survivor 111 b.val = true := by decide
private theorem row112 : ∀ b : Fin 120, passes 112 b.val = true → survivor 112 b.val = true := by decide
private theorem row113 : ∀ b : Fin 120, passes 113 b.val = true → survivor 113 b.val = true := by decide
private theorem row114 : ∀ b : Fin 120, passes 114 b.val = true → survivor 114 b.val = true := by decide
private theorem row115 : ∀ b : Fin 120, passes 115 b.val = true → survivor 115 b.val = true := by decide
private theorem row116 : ∀ b : Fin 120, passes 116 b.val = true → survivor 116 b.val = true := by decide
private theorem row117 : ∀ b : Fin 120, passes 117 b.val = true → survivor 117 b.val = true := by decide
private theorem row118 : ∀ b : Fin 120, passes 118 b.val = true → survivor 118 b.val = true := by decide
private theorem row119 : ∀ b : Fin 120, passes 119 b.val = true → survivor 119 b.val = true := by decide

private theorem grid (a b : Fin 120) : passes a.val b.val = true → survivor a.val b.val = true := by
  fin_cases a
  · exact row000 b
  · exact row001 b
  · exact row002 b
  · exact row003 b
  · exact row004 b
  · exact row005 b
  · exact row006 b
  · exact row007 b
  · exact row008 b
  · exact row009 b
  · exact row010 b
  · exact row011 b
  · exact row012 b
  · exact row013 b
  · exact row014 b
  · exact row015 b
  · exact row016 b
  · exact row017 b
  · exact row018 b
  · exact row019 b
  · exact row020 b
  · exact row021 b
  · exact row022 b
  · exact row023 b
  · exact row024 b
  · exact row025 b
  · exact row026 b
  · exact row027 b
  · exact row028 b
  · exact row029 b
  · exact row030 b
  · exact row031 b
  · exact row032 b
  · exact row033 b
  · exact row034 b
  · exact row035 b
  · exact row036 b
  · exact row037 b
  · exact row038 b
  · exact row039 b
  · exact row040 b
  · exact row041 b
  · exact row042 b
  · exact row043 b
  · exact row044 b
  · exact row045 b
  · exact row046 b
  · exact row047 b
  · exact row048 b
  · exact row049 b
  · exact row050 b
  · exact row051 b
  · exact row052 b
  · exact row053 b
  · exact row054 b
  · exact row055 b
  · exact row056 b
  · exact row057 b
  · exact row058 b
  · exact row059 b
  · exact row060 b
  · exact row061 b
  · exact row062 b
  · exact row063 b
  · exact row064 b
  · exact row065 b
  · exact row066 b
  · exact row067 b
  · exact row068 b
  · exact row069 b
  · exact row070 b
  · exact row071 b
  · exact row072 b
  · exact row073 b
  · exact row074 b
  · exact row075 b
  · exact row076 b
  · exact row077 b
  · exact row078 b
  · exact row079 b
  · exact row080 b
  · exact row081 b
  · exact row082 b
  · exact row083 b
  · exact row084 b
  · exact row085 b
  · exact row086 b
  · exact row087 b
  · exact row088 b
  · exact row089 b
  · exact row090 b
  · exact row091 b
  · exact row092 b
  · exact row093 b
  · exact row094 b
  · exact row095 b
  · exact row096 b
  · exact row097 b
  · exact row098 b
  · exact row099 b
  · exact row100 b
  · exact row101 b
  · exact row102 b
  · exact row103 b
  · exact row104 b
  · exact row105 b
  · exact row106 b
  · exact row107 b
  · exact row108 b
  · exact row109 b
  · exact row110 b
  · exact row111 b
  · exact row112 b
  · exact row113 b
  · exact row114 b
  · exact row115 b
  · exact row116 b
  · exact row117 b
  · exact row118 b
  · exact row119 b

/-- Necessary exponent residue-pair list. -/
theorem exponent_pair {n a b : Nat}
    (h : n^2 = 100*(10^a+10^b)+16) :
    [(29, 89), (29, 119), (59, 59), (59, 119), (89, 29), (116, 119), (119, 29), (119, 59), (119, 116), (119, 119)].contains (a%120, b%120) = true :=
  grid ⟨a%120, Nat.mod_lt _ (by decide)⟩ ⟨b%120, Nat.mod_lt _ (by decide)⟩ (necessary h)

#print axioms exponent_pair
end SquareSuffix16Sieve
