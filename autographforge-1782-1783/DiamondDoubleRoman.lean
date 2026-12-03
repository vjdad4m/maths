import DiamondMeanDistance
import RomanDiameter

namespace ClawFreeDiamondWitness
open SimpleGraph Finset CompleteCycle
set_option maxRecDepth 30000
set_option maxHeartbeats 22000000

private def dom : Finset V := {0,6,10,14,15,21}
private def label (v : V) : ℕ := if v∈dom then 3 else 0

private theorem label_valid : RomanDiameter.DoubleRoman graph label := by
  unfold RomanDiameter.DoubleRoman
  decide +kernel

theorem doubleRoman_upper : RomanDiameter.doubleRomanNumber graph≤18 :=
  Nat.sInf_le ⟨label,by decide +kernel,label_valid⟩

private def s (a b c : V) : ℕ := entry a b+entry b c+entry a c

theorem tri_exact : triameter graph=27 := by
  have high : ∀ a b c : V,s a b c≤27 := by
    intro a
    fin_cases a <;> decide +kernel
  have e : score graph (1:V) 20 21=27 := by
    unfold score
    simp_rw [exact_entry]
    decide +kernel
  unfold triameter
  let A := {n | ∃ a b c : V, score graph a b c=n}
  have cap : ∀ n∈A,n≤27 := by
    rintro n ⟨a,b,c,rfl⟩
    unfold score
    simp_rw [exact_entry]
    exact high a b c
  exact le_antisymm (csSup_le ⟨27,1,20,21,e⟩ cap) (le_csSup ⟨27,cap⟩ ⟨1,20,21,e⟩)

theorem normalized1784_false : graph.Connected ∧ (∀ v : V,graph.degree v=3) ∧
    (∀ v x y z : V,graph.Adj v x → graph.Adj v y → graph.Adj v z →
      x≠y → x≠z → y≠z → graph.Adj x y ∨ graph.Adj x z ∨ graph.Adj y z) ∧
    ¬2*triameter graph≤3*RomanDiameter.doubleRomanNumber graph-3 := by
  refine ⟨connected,cubic,claw_free,?_⟩
  have h := doubleRoman_upper
  rw [tri_exact]
  omega

#print axioms normalized1784_false
end ClawFreeDiamondWitness
