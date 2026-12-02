import NineFixedInput
import Mathlib.Tactic.FinCases

namespace CubicAttachment.NinePort.FixedCert2
open Std.Sat
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private def lit (x : Int) : Literal Atom :=
  (⟨(x.natAbs-1)%27,Nat.mod_lt _ (by decide)⟩, decide (0<x))

private def initial : Array (ℕ×List Int) := #[
(34,[-1,-2,3,4,5,-6]),
(83,[-7,-8,9,10,11,-12]),
(167,[-1,-7,13,14,-15,-16,17]),
(258,[-2,-8,13,18,19,-20,-21]),
(259,[-2,-8,13,18,-19,20,-21]),
(260,[-2,-8,13,18,-19,-20,21]),
(261,[-2,-8,13,18,-19,-20,-21]),
(262,[-2,-8,13,-18,19,20,-21]),
(263,[-2,-8,13,-18,19,-20,21]),
(264,[-2,-8,13,-18,19,-20,-21]),
(265,[-2,-8,13,-18,-19,20,21]),
(266,[-2,-8,13,-18,-19,20,-21]),
(267,[-2,-8,13,-18,-19,-20,21]),
(268,[-2,-8,13,-18,-19,-20,-21]),
(285,[3,9,14,18,22,23,-24]),
(286,[3,9,14,18,22,-23,24]),
(287,[3,9,14,18,22,-23,-24]),
(289,[3,9,14,18,-22,23,-24]),
(298,[3,9,-14,18,22,-23,24]),
(378,[4,10,15,19,22,25,-26]),
(379,[4,10,15,19,22,-25,26]),
(380,[4,10,15,19,22,-25,-26]),
(382,[4,10,15,19,-22,25,-26]),
(383,[4,10,15,19,-22,-25,26]),
(390,[4,10,-15,19,22,25,-26]),
(391,[4,10,-15,19,22,-25,26]),
(470,[5,11,16,20,23,25,27]),
(471,[5,11,16,20,23,25,-27]),
(472,[5,11,16,20,23,-25,27]),
(473,[5,11,16,20,23,-25,-27]),
(474,[5,11,16,20,-23,25,27]),
(475,[5,11,16,20,-23,25,-27]),
(476,[5,11,16,20,-23,-25,27]),
(482,[5,11,-16,20,23,25,27]),
(483,[5,11,-16,20,23,25,-27]),
(484,[5,11,-16,20,23,-25,27]),
(485,[5,11,-16,20,-23,25,27]),
(563,[6,12,17,21,24,26,27]),
(564,[6,12,17,21,24,26,-27]),
(565,[6,12,17,21,24,-26,27]),
(566,[6,12,17,21,24,-26,-27]),
(567,[6,12,17,21,-24,26,27]),
(568,[6,12,17,21,-24,26,-27]),
(569,[6,12,17,21,-24,-26,27]),
(571,[6,12,17,-21,24,26,-27]),
(574,[6,12,17,-21,-24,-26,-27]),
(575,[6,12,-17,21,24,26,27]),
(576,[6,12,-17,21,24,26,-27]),
(577,[6,12,-17,21,24,-26,27]),
(578,[6,12,-17,21,-24,26,27]),
(584,[6,12,-17,-21,-24,-26,-27]),
(656,[-1,-2,-13]),
(690,[-14,-15,-22]),
(692,[-14,-17,-24]),
(693,[-15,-16,-25]),
(694,[-15,-17,-26]),
(695,[-16,-17,-27]),
(698,[-18,-21,-24]),
(700,[-19,-21,-26]),
(701,[-20,-21,-27]),
(702,[-22,-23,-25]),
(703,[-22,-24,-26]),
(704,[-23,-24,-27]),
(705,[-25,-26,-27]),
(2506,[1]),
(2507,[2]),
(2508,[-3]),
(2509,[-4]),
(2510,[-5]),
(2512,[7]),
(2513,[8]),
(2514,[-9]),
(2515,[-10]),
(2516,[-11])
]
private def proofRows : Array (List Int × List ℕ) := #[
([-13],[65,64,51]),
([-6],[68,64,65,66,67,0]),
([-12],[73,69,70,71,72,1]),
([-21,-24,-27,-26],[75,76,45,50]),
([20,23,-27,25],[68,73,34,27]),
([19,22,-26,25],[67,72,24,19]),
([-19,21,-20],[65,74,70,5,12]),
([-24,-26,-27],[63,61,62,77,78,79,80]),
([-19,-26,-27],[76,75,73,68,81,63,58,40,80,56,78,31]),
([-26,-27],[68,73,64,74,69,75,76,67,72,63,81,82,79,22,55,52,40,2,59,78,31]),
([25,16,20,-27],[73,68,78,31]),
([22,24,-23,18],[66,71,15,18]),
([24,18,-21,20,-27],[76,75,73,68,83,44,56,84,29,60,85]),
([15,-25,26,19],[67,72,20,23]),
([23,20,19,-27],[73,68,83,78,29,54,87]),
([-25,-23,19,26],[72,67,87,60,25]),
([17,24,-27,26],[75,76,38,44]),
([20,19,-27],[73,68,83,88,62,89,31,56,90]),
([24,21,-27],[76,75,83,90,47]),
([14,23,-24,18],[66,71,14,17]),
([19,-27],[70,74,65,76,75,83,91,59,8,92,62,42,53,93]),
([18,-24,-27],[76,75,70,74,65,62,94,83,93,53,42,59,4]),
([-18,21,-19],[65,74,70,10,80]),
([-24,-27],[94,95,57,96]),
([-27],[70,74,65,94,97,92,59,86,11]),
([-19,-21,-18],[65,74,70,11,13]),
([19,-21,-18],[65,74,70,7,9]),
([-21,-18],[99,100]),
([26,24,21],[75,76,98,37,46]),
([-26,24,21],[75,76,98,39,48]),
([24,21],[102,103]),
([-26,-18],[98,76,75,72,67,101,104,96,61,43,79,55,21]),
([26,-24,21],[75,76,98,41,49]),
([-18],[101,104,105,106]),
([-24,21],[66,71,107,75,76,98,106,61,43,53,93,16]),
([21],[104,108]),
([16,20,-25],[68,73,98,28,32]),
([20,-23,25],[68,73,98,36,30]),
([-20],[107,109,70,74,65,3,6]),
([-19],[112,65,74,70,109,107,4]),
([23,25],[68,73,112,98,26,33]),
([25],[112,111,114]),
([16],[115,112,110]),
([23],[116,68,73,115,112,98,35]),
([-15],[116,115,54]),
([26],[117,113,115,89]),
([-22],[117,115,60]),
([],[118,120,67,72,115,113,119,21])
]

private def raw (i : ℕ) : List (Literal Atom) := initial[i]!.2.map lit
private def index (i : ℕ) : ℕ := initial[i]!.1

private def P : RupLite.Program Atom :=
  ⟨74,raw,(fun i=>⟨proofRows[i]!.1.map lit,proofRows[i]!.2⟩),48⟩

private theorem step0 : ∀ u : Fin 8,RupLite.checks P (0+u.val)=true := by decide +kernel
private theorem step1 : ∀ u : Fin 8,RupLite.checks P (8+u.val)=true := by decide +kernel
private theorem step2 : ∀ u : Fin 8,RupLite.checks P (16+u.val)=true := by decide +kernel
private theorem step3 : ∀ u : Fin 8,RupLite.checks P (24+u.val)=true := by decide +kernel
private theorem step4 : ∀ u : Fin 8,RupLite.checks P (32+u.val)=true := by decide +kernel
private theorem step5 : ∀ u : Fin 8,RupLite.checks P (40+u.val)=true := by decide +kernel

private theorem step_all (i : ℕ) (hi : i<48) :
    RupLite.checks P i=true := by
  have B (b : Fin 6) (r : Fin 8) (h : b.val*8+r.val<48) :
      RupLite.checks P (b.val*8+r.val)=true := by
    fin_cases b
    · exact step0 r
    · exact step1 r
    · exact step2 r
    · exact step3 r
    · exact step4 r
    · exact step5 r
  let b : Fin 6 := ⟨i/8,by omega⟩
  let r : Fin 8 := ⟨i%8,by omega⟩
  have E : b.val*8+r.val=i := by dsimp [b,r]; omega
  rw [←E]
  exact B b r (E.symm ▸ hi)

private theorem in0 : ∀ u : Fin 8,index (0+u.val)<2518 ∧ raw (0+u.val)=indexedFixed 2 (index (0+u.val)) := by decide +kernel
private theorem in1 : ∀ u : Fin 8,index (8+u.val)<2518 ∧ raw (8+u.val)=indexedFixed 2 (index (8+u.val)) := by decide +kernel
private theorem in2 : ∀ u : Fin 8,index (16+u.val)<2518 ∧ raw (16+u.val)=indexedFixed 2 (index (16+u.val)) := by decide +kernel
private theorem in3 : ∀ u : Fin 8,index (24+u.val)<2518 ∧ raw (24+u.val)=indexedFixed 2 (index (24+u.val)) := by decide +kernel
private theorem in4 : ∀ u : Fin 8,index (32+u.val)<2518 ∧ raw (32+u.val)=indexedFixed 2 (index (32+u.val)) := by decide +kernel
private theorem in5 : ∀ u : Fin 8,index (40+u.val)<2518 ∧ raw (40+u.val)=indexedFixed 2 (index (40+u.val)) := by decide +kernel
private theorem in6 : ∀ u : Fin 8,index (48+u.val)<2518 ∧ raw (48+u.val)=indexedFixed 2 (index (48+u.val)) := by decide +kernel
private theorem in7 : ∀ u : Fin 8,index (56+u.val)<2518 ∧ raw (56+u.val)=indexedFixed 2 (index (56+u.val)) := by decide +kernel
private theorem in8 : ∀ u : Fin 8,index (64+u.val)<2518 ∧ raw (64+u.val)=indexedFixed 2 (index (64+u.val)) := by decide +kernel
private theorem in9 : ∀ u : Fin 2,index (72+u.val)<2518 ∧ raw (72+u.val)=indexedFixed 2 (index (72+u.val)) := by decide +kernel

private theorem in_all (i : ℕ) (hi : i<74) :
    index i<2518 ∧ raw i=indexedFixed 2 (index i) := by
  have B (b : Fin 10) (r : Fin 8) (h : b.val*8+r.val<74) :
      index (b.val*8+r.val)<2518 ∧ raw (b.val*8+r.val)=indexedFixed 2 (index (b.val*8+r.val)) := by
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
    · have h' : r.val<2 := by change 9*8+r.val<74 at h; omega
      exact in9 ⟨r.val,h'⟩
  let b : Fin 10 := ⟨i/8,by omega⟩
  let r : Fin 8 := ⟨i%8,by omega⟩
  have E : b.val*8+r.val=i := by dsimp [b,r]; omega
  rw [←E]
  exact B b r (E.symm ▸ hi)

theorem contradiction_at (a : Atom→Bool)
    (sat : ∀ i<2518,CNF.Clause.eval a (indexedFixed 2 i)=true) : False := by
  have sf : ∀ i<P.inputCount,CNF.Clause.eval a (P.input i)=true := by
    intro i hi
    change i<74 at hi
    change CNF.Clause.eval a (raw i)=true
    obtain ⟨h,e⟩ := in_all i hi
    rw [e]
    exact sat _ h
  have St : ∀ i<P.count,RupLite.checks P i=true := step_all
  have q : 121<P.inputCount+P.count := by decide
  have final : RupLite.get P 121=[] := by decide +kernel
  have h := RupLite.all_proved (P:=P) (a:=a) sf St _ q
  rw [final,CNF.Clause.eval_nil] at h
  contradiction

#print axioms contradiction_at
end CubicAttachment.NinePort.FixedCert2
