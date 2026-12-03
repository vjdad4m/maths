import DiamondDoubleRoman

namespace ClawFreeDiamondWitness
open Finset SimpleGraph CompleteCycle
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

def RainbowTwo (f : V → Fin 3) : Prop := ∀ v,f v=0 →
  (∃ a,graph.Adj v a ∧ f a=1) ∧ ∃ b,graph.Adj v b ∧ f b=2

noncomputable def rainbowTwo : ℕ :=
  sInf {w | ∃ f,RainbowTwo f ∧ (univ.filter fun v=>f v≠0).card=w}

private def labels : Array (Fin 3) := #[0,0,1,2,0,2,0,1,2,0,0,1,0,0,2,0,0,1,2,1,0,0]
private def label (v : V) : Fin 3 := labels[v.val]!

private theorem valid : RainbowTwo label := by unfold RainbowTwo; decide +kernel

theorem rainbow_upper : rainbowTwo≤10 :=
  Nat.sInf_le ⟨label,valid,by decide +kernel⟩

theorem normalized1805_false : graph.Connected ∧ (∀ v : V,graph.degree v=3) ∧
    (∀ v x y z : V,graph.Adj v x → graph.Adj v y → graph.Adj v z →
      x≠y → x≠z → y≠z → graph.Adj x y ∨ graph.Adj x z ∨ graph.Adj y z) ∧
    ¬6*triameter graph+10≤17*rainbowTwo := by
  refine ⟨connected,cubic,claw_free,?_⟩
  have h := rainbow_upper
  rw [tri_exact]
  omega

#print axioms normalized1805_false
end ClawFreeDiamondWitness
