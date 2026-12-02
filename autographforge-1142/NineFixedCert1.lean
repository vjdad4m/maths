import NineFixedInput
import Mathlib.Tactic.FinCases

namespace CubicAttachment.NinePort.FixedCert1
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private def lit (x : Int) : Literal Atom :=
  (⟨(x.natAbs-1)%27,Nat.mod_lt _ (by decide)⟩, decide (0<x))

private def initial : Array (ℕ×List Int) := #[
(34,[-1,-2,3,4,5,-6]),
(76,[-7,8,-9,10,11,-12]),
(165,[-1,-7,13,14,15,-16,-17]),
(166,[-1,-7,13,14,-15,16,-17]),
(167,[-1,-7,13,14,-15,-16,17]),
(168,[-1,-7,13,14,-15,-16,-17]),
(236,[-2,8,13,18,19,20,-21]),
(237,[-2,8,13,18,19,-20,21]),
(238,[-2,8,13,18,-19,20,21]),
(243,[-2,8,13,-18,-19,-20,21]),
(307,[3,-9,14,18,22,23,-24]),
(308,[3,-9,14,18,22,-23,24]),
(309,[3,-9,14,18,-22,23,24]),
(377,[4,10,15,19,22,25,26]),
(378,[4,10,15,19,22,25,-26]),
(379,[4,10,15,19,22,-25,26]),
(380,[4,10,15,19,22,-25,-26]),
(381,[4,10,15,19,-22,25,26]),
(382,[4,10,15,19,-22,25,-26]),
(383,[4,10,15,19,-22,-25,26]),
(384,[4,10,15,-19,22,25,26]),
(385,[4,10,15,-19,22,25,-26]),
(386,[4,10,15,-19,22,-25,26]),
(387,[4,10,15,-19,-22,25,26]),
(389,[4,10,-15,19,22,25,26]),
(390,[4,10,-15,19,22,25,-26]),
(392,[4,10,-15,19,-22,25,26]),
(396,[4,10,-15,-19,-22,25,-26]),
(471,[5,11,16,20,23,25,-27]),
(472,[5,11,16,20,23,-25,27]),
(473,[5,11,16,20,23,-25,-27]),
(475,[5,11,16,20,-23,25,-27]),
(476,[5,11,16,20,-23,-25,27]),
(478,[5,11,16,-20,23,25,-27]),
(479,[5,11,16,-20,23,-25,27]),
(483,[5,11,-16,20,23,25,-27]),
(489,[5,11,-16,-20,-23,25,-27]),
(563,[6,12,17,21,24,26,27]),
(564,[6,12,17,21,24,26,-27]),
(565,[6,12,17,21,24,-26,27]),
(566,[6,12,17,21,24,-26,-27]),
(567,[6,12,17,21,-24,26,27]),
(568,[6,12,17,21,-24,26,-27]),
(569,[6,12,17,21,-24,-26,27]),
(570,[6,12,17,-21,24,26,27]),
(571,[6,12,17,-21,24,26,-27]),
(572,[6,12,17,-21,24,-26,27]),
(573,[6,12,17,-21,-24,26,27]),
(577,[6,12,-17,21,24,-26,27]),
(579,[6,12,-17,21,-24,-26,-27]),
(656,[-1,-2,-13]),
(672,[-7,-9,-14]),
(693,[-15,-16,-25]),
(695,[-16,-17,-27]),
(696,[-18,-19,-22]),
(697,[-18,-20,-23]),
(698,[-18,-21,-24]),
(699,[-19,-20,-25]),
(700,[-19,-21,-26]),
(701,[-20,-21,-27]),
(702,[-22,-23,-25]),
(703,[-22,-24,-26]),
(704,[-23,-24,-27]),
(705,[-25,-26,-27]),
(706,[-1,-2,3,4,5,6,-7,8,-9,10,11,12,13,14,-15,16,17,18,19,-20,-21,22,-23,-24,-25,-26,27]),
(707,[-1,-2,3,4,5,6,-7,8,-9,10,11,12,13,14,15,-16,17,18,-19,20,-21,-22,23,-24,-25,26,-27]),
(708,[-1,-2,3,4,5,6,-7,8,-9,10,11,12,13,14,15,16,-17,18,-19,-20,21,-22,-23,24,25,-26,-27]),
(2506,[1]),
(2507,[2]),
(2508,[-3]),
(2509,[-4]),
(2510,[-5]),
(2512,[7]),
(2513,[-8]),
(2514,[9]),
(2515,[-10]),
(2516,[-11])
]
private def proofRows : Array (List Int × List ℕ) := #[
([-13],[68,67,50]),
([-6],[71,67,68,69,70,0]),
([-14],[74,72,51]),
([-12],[76,72,73,74,75,1]),
([-20,-24,-26,-27],[69,74,78,80,76,71,73,68,79,72,77,67,75,70,62,61,10,56,49,63,33,9,4,14]),
([20,23,-27,25],[71,76,35,28]),
([-24,-26,-27],[63,62,81,82]),
([23,-26,-27],[76,71,80,78,83,63,82,59,33,40,53]),
([-20,-26,-27],[80,76,79,77,75,74,73,72,78,71,70,69,68,67,84,83,63,55,59,36,7,11,40,27,66]),
([19,-26,15,25],[70,75,14,18]),
([-26,-27],[78,80,67,77,72,79,71,76,63,83,84,85,31,53,4,40,58,86]),
([15,19,26,25],[70,75,13,17]),
([-15,19,26,25],[70,75,24,26]),
([19,25,26],[88,89]),
([-16,-15,-27],[79,72,77,67,53,4]),
([-23,-15,25,-27],[67,77,72,79,76,71,80,78,91,3,87,62,31,59,38]),
([16,23,-27,25],[71,76,33,82]),
([-15,25,-27],[91,92,93]),
([15,-19,26,25],[70,75,23,20]),
([25,-27],[87,90,94,95]),
([-19,15,-27],[80,76,79,77,75,74,73,72,78,71,70,69,68,67,96,87,57,22,60,54,30,12,8,53,65]),
([19,15,26,-25],[70,75,15,19]),
([15,-27],[96,87,97,98]),
([21,-27,17,26],[78,80,38,42]),
([-27],[79,72,77,67,80,78,76,71,87,96,99,52,3,100,59,45,30,62]),
([-24,17,26],[78,80,101,47,41]),
([24,17,26],[78,80,101,37,44]),
([17,26],[102,103]),
([-17,-15],[67,77,72,79,3,5]),
([24,-26,17],[78,80,101,39,46]),
([17,-15],[67,68,69,70,71,78,72,73,74,75,77,79,76,80,101,4,104,106,61,43,58,56,25,10,6,64]),
([-15],[105,107]),
([-26,17],[70,75,108,78,80,101,106,61,43,58,86,16]),
([17],[104,109]),
([-16],[110,67,77,72,79,108,2]),
([20,-25],[71,76,111,101,29,32]),
([-19,-25],[57,112]),
([-25,22,-26],[70,75,108,16,113]),
([22,-26],[70,75,108,114,86,21]),
([-22,-26],[71,76,111,101,108,78,80,110,61,48,58,86,112,60,34]),
([-26],[115,116]),
([-25],[117,108,113,98]),
([19],[118,117,90]),
([],[119,118,117,108,95])
]

private def raw (i : ℕ) : List (Literal Atom) := initial[i]!.2.map lit
private def index (i : ℕ) : ℕ := initial[i]!.1

private def P : RupLite.Program Atom :=
  ⟨77,raw,(fun i=>⟨proofRows[i]!.1.map lit,proofRows[i]!.2⟩),44⟩

private theorem step0 : ∀ u : Fin 8,RupLite.checks P (0+u.val)=true := by decide +kernel
private theorem step1 : ∀ u : Fin 8,RupLite.checks P (8+u.val)=true := by decide +kernel
private theorem step2 : ∀ u : Fin 8,RupLite.checks P (16+u.val)=true := by decide +kernel
private theorem step3 : ∀ u : Fin 8,RupLite.checks P (24+u.val)=true := by decide +kernel
private theorem step4 : ∀ u : Fin 8,RupLite.checks P (32+u.val)=true := by decide +kernel
private theorem step5 : ∀ u : Fin 4,RupLite.checks P (40+u.val)=true := by decide +kernel

private theorem step_all (i : ℕ) (hi : i<44) :
    RupLite.checks P i=true := by
  have B (b : Fin 6) (r : Fin 8) (h : b.val*8+r.val<44) :
      RupLite.checks P (b.val*8+r.val)=true := by
    fin_cases b
    · exact step0 r
    · exact step1 r
    · exact step2 r
    · exact step3 r
    · exact step4 r
    · have h' : r.val<4 := by change 5*8+r.val<44 at h; omega
      exact step5 ⟨r.val,h'⟩
  let b : Fin 6 := ⟨i/8,by omega⟩
  let r : Fin 8 := ⟨i%8,by omega⟩
  have E : b.val*8+r.val=i := by dsimp [b,r]; omega
  rw [←E]
  exact B b r (E.symm ▸ hi)

private theorem in0 : ∀ u : Fin 8,index (0+u.val)<2518 ∧ raw (0+u.val)=indexedFixed 1 (index (0+u.val)) := by decide +kernel
private theorem in1 : ∀ u : Fin 8,index (8+u.val)<2518 ∧ raw (8+u.val)=indexedFixed 1 (index (8+u.val)) := by decide +kernel
private theorem in2 : ∀ u : Fin 8,index (16+u.val)<2518 ∧ raw (16+u.val)=indexedFixed 1 (index (16+u.val)) := by decide +kernel
private theorem in3 : ∀ u : Fin 8,index (24+u.val)<2518 ∧ raw (24+u.val)=indexedFixed 1 (index (24+u.val)) := by decide +kernel
private theorem in4 : ∀ u : Fin 8,index (32+u.val)<2518 ∧ raw (32+u.val)=indexedFixed 1 (index (32+u.val)) := by decide +kernel
private theorem in5 : ∀ u : Fin 8,index (40+u.val)<2518 ∧ raw (40+u.val)=indexedFixed 1 (index (40+u.val)) := by decide +kernel
private theorem in6 : ∀ u : Fin 8,index (48+u.val)<2518 ∧ raw (48+u.val)=indexedFixed 1 (index (48+u.val)) := by decide +kernel
private theorem in7 : ∀ u : Fin 8,index (56+u.val)<2518 ∧ raw (56+u.val)=indexedFixed 1 (index (56+u.val)) := by decide +kernel
private theorem in8 : ∀ u : Fin 8,index (64+u.val)<2518 ∧ raw (64+u.val)=indexedFixed 1 (index (64+u.val)) := by decide +kernel
private theorem in9 : ∀ u : Fin 5,index (72+u.val)<2518 ∧ raw (72+u.val)=indexedFixed 1 (index (72+u.val)) := by decide +kernel

private theorem in_all (i : ℕ) (hi : i<77) :
    index i<2518 ∧ raw i=indexedFixed 1 (index i) := by
  have B (b : Fin 10) (r : Fin 8) (h : b.val*8+r.val<77) :
      index (b.val*8+r.val)<2518 ∧ raw (b.val*8+r.val)=indexedFixed 1 (index (b.val*8+r.val)) := by
    fin_cases b
    · exact in0 r
    · exact in1 r
    · exact in2 r
    · exact in3 r
    · exact in4 r
    · exact in5 r
    · exact in6 r
    · exact in7 r
    · exact in8 r
    · have h' : r.val<5 := by change 9*8+r.val<77 at h; omega
      exact in9 ⟨r.val,h'⟩
  let b : Fin 10 := ⟨i/8,by omega⟩
  let r : Fin 8 := ⟨i%8,by omega⟩
  have E : b.val*8+r.val=i := by dsimp [b,r]; omega
  rw [←E]
  exact B b r (E.symm ▸ hi)

theorem contradiction_at (a : Atom→Bool)
    (sat : ∀ i<2518,CNF.Clause.eval a (indexedFixed 1 i)=true) : False := by
  have sf : ∀ i<P.inputCount,CNF.Clause.eval a (P.input i)=true := by
    intro i hi
    change i<77 at hi
    change CNF.Clause.eval a (raw i)=true
    obtain ⟨h,e⟩ := in_all i hi
    rw [e]
    exact sat _ h
  have St : ∀ i<P.count,RupLite.checks P i=true := step_all
  have q : 120<P.inputCount+P.count := by decide
  have final : RupLite.get P 120=[] := by decide +kernel
  have h := RupLite.all_proved (P:=P) (a:=a) sf St _ q
  rw [final,CNF.Clause.eval_nil] at h
  contradiction

#print axioms contradiction_at
end CubicAttachment.NinePort.FixedCert1
