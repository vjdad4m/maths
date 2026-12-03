import ParametricClawFreeDistance

namespace ClawFreeChain
open Finset SimpleGraph CompleteCycle
set_option maxRecDepth 16000

def RainbowTwo {V : Type*} (G : SimpleGraph V) (f : V → Fin 3) : Prop :=
  ∀ v,f v=0 → (∃ a,G.Adj v a ∧ f a=1) ∧ ∃ b,G.Adj v b ∧ f b=2

noncomputable def rainbowTwo {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {w | ∃ f,RainbowTwo G f ∧ ∑ v,(if f v≠0 then 1 else (0:ℕ))=w}

private def leftColor (v : Fin 7) : Fin 3 :=
  (#[0,0,1,2,0,2,0] : Array (Fin 3))[v.val]!
private def rightColor (v : Fin 7) : Fin 3 :=
  (#[0,0,1,2,0,2,1] : Array (Fin 3))[v.val]!
private def diamondColor (v : Fin 4) : Fin 3 :=
  (#[1,2,0,0] : Array (Fin 3))[v.val]!

def armColor : (m : ℕ)→Arm m→Fin 3
  | 0,v=>rightColor v
  | _+1,.inl v=>diamondColor v
  | m+1,.inr v=>armColor m v

theorem portColor (m : ℕ) : armColor m (port m)=1 := by cases m <;> rfl

theorem arm_rainbow (m : ℕ) : RainbowTwo (arm m) (armColor m) := by
  induction m with
  | zero => unfold RainbowTwo; decide +kernel
  | succ m ih =>
    rintro (x|x) z
    · have zd : diamondColor x=0 := z
      by_cases atPort : x=3
      · subst x
        exact ⟨⟨.inr (port m),⟨rfl,rfl⟩,portColor m⟩,
          ⟨.inl 1,(by decide +kernel : diamond.Adj 3 1),rfl⟩⟩
      · have alt := (by decide +kernel : ∀ v : Fin 4,v≠3 → diamondColor v=0 →
          diamond.Adj v 0 ∧ diamond.Adj v 1) x atPort zd
        exact ⟨⟨.inl 0,alt.1,rfl⟩,⟨.inl 1,alt.2,rfl⟩⟩
    · obtain ⟨⟨a,ea,ca⟩,b,eb,cb⟩ := ih x z
      exact ⟨⟨.inr a,ea,ca⟩,⟨.inr b,eb,cb⟩⟩

def chainColor (m : ℕ) : Whole m→Fin 3 := Sum.elim leftColor (armColor m)

theorem chain_rainbow (m : ℕ) : RainbowTwo (chain m) (chainColor m) := by
  rintro (x|x) z
  · have zl : leftColor x=0 := z
    by_cases atPort : x=6
    · subst x
      exact ⟨⟨.inr (port m),⟨rfl,rfl⟩,portColor m⟩,
        ⟨.inl 5,(by decide +kernel : cap.Adj 6 5),rfl⟩⟩
    · obtain ⟨⟨a,ea,ca⟩,b,eb,cb⟩ := (by decide +kernel :
         ∀ v : Fin 7,v≠6 → leftColor v=0 →
          (∃ a,cap.Adj v a ∧ leftColor a=1) ∧ ∃ b,cap.Adj v b ∧ leftColor b=2) x atPort zl
      exact ⟨⟨.inl a,ea,ca⟩,⟨.inl b,eb,cb⟩⟩
  · obtain ⟨⟨a,ea,ca⟩,b,eb,cb⟩ := arm_rainbow m x z
    exact ⟨⟨.inr a,ea,ca⟩,⟨.inr b,eb,cb⟩⟩

private def cost (c : Fin 3) : ℕ := if c≠0 then 1 else 0

theorem arm_cost (m : ℕ) : (∑ x : Arm m,cost (armColor m x))=2*m+4 := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    apply (Fintype.sum_sum_type (fun x : Fin 4⊕Arm m=>cost (armColor (m+1) x))).trans
    change (∑ x : Fin 4,cost (diamondColor x))+(∑ x : Arm m,cost (armColor m x))=_
    rw [ih,show (∑ x : Fin 4,cost (diamondColor x))=2 by decide +kernel]
    omega

theorem rainbow_upper (m : ℕ) : rainbowTwo (chain m)≤2*m+7 := by
  apply Nat.sInf_le
  refine ⟨chainColor m,chain_rainbow m,?_⟩
  apply (Fintype.sum_sum_type (fun x : Fin 7⊕Arm m=>cost (chainColor m x))).trans
  change (∑ x : Fin 7,cost (leftColor x))+(∑ x : Arm m,cost (armColor m x))=_
  rw [arm_cost,show (∑ x : Fin 7,cost (leftColor x))=3 by decide +kernel]
  omega

theorem normalized1805_unbounded (k : ℕ) :
    ∃ m,17*rainbowTwo (chain m)+k<6*triameter (chain m) := by
  refine ⟨k+20,?_⟩
  have a := rainbow_upper (k+20)
  have b := tri_lower (k+20)
  omega

theorem no_two_rainbow_affine_slope_below_three (a b k : ℕ) (slope : a<3*b) :
    ∃ m,a*rainbowTwo (chain m)+k<b*triameter (chain m) := by
  let m := 7*a+k+1
  refine ⟨m,?_⟩
  have up := Nat.mul_le_mul_left a (rainbow_upper m)
  have low := Nat.mul_le_mul_left b (tri_lower m)
  have diff := Nat.mul_le_mul_right m (show 2*a+1≤6*b by omega)
  have mEq : m=7*a+k+1 := rfl
  nlinarith

#print axioms normalized1805_unbounded
#print axioms no_two_rainbow_affine_slope_below_three
end ClawFreeChain
