import ElevenClassLogic

/-! The three planar models are pairwise nonisomorphic. -/
namespace CubicAttachment.ElevenPort
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def TwoPath (H : SimpleGraph V) (a b p : V) : Prop :=
  ∃ x,x≠p ∧ H.Adj a x ∧ H.Adj x b

def ThreePath (H : SimpleGraph V) (a b p : V) (x y : V) : Prop :=
  x≠p ∧ y≠p ∧ x≠b ∧ y≠a ∧ H.Adj a x ∧ H.Adj x y ∧ H.Adj y b

def DoubleThree (H : SimpleGraph V) (a b p : V) : Prop :=
  ∃ x y u v,((x,y):V×V)≠(u,v) ∧ ThreePath H a b p x y ∧ ThreePath H a b p u v

instance (H : SimpleGraph V) [DecidableRel H.Adj] (a b p : V) : Decidable (TwoPath H a b p) := by
  unfold TwoPath; infer_instance
instance (H : SimpleGraph V) [DecidableRel H.Adj] (a b p x y : V) :
    Decidable (ThreePath H a b p x y) := by unfold ThreePath; infer_instance
instance (H : SimpleGraph V) [DecidableRel H.Adj] (a b p : V) : Decidable (DoubleThree H a b p) := by
  unfold DoubleThree; infer_instance

private theorem degrees : ∀ i : Model,DegreeAnchored (model i) := by
  intro i
  fin_cases i <;> unfold DegreeAnchored <;> decide

private theorem ports : ∀ i : Model,PortAnchored (model i) := by
  intro i
  fin_cases i <;> unfold PortAnchored <;> decide

private theorem map_degree {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G ≃g H) (v : V) : H.degree (f v)=G.degree v := by
  rw [←card_neighborSet_eq_degree,←card_neighborSet_eq_degree]
  let e : H.neighborSet (f v) ≃ G.neighborSet v :=
    { toFun := fun x=>⟨f.symm x,by
        have h:=f.symm.map_rel_iff.mpr x.prop
        rw [f.symm_apply_apply] at h
        exact h⟩
      invFun := fun x=>⟨f x,f.map_rel_iff.mpr x.prop⟩
      left_inv := fun x=>Subtype.ext (f.apply_symm_apply x)
      right_inv := fun x=>Subtype.ext (f.symm_apply_apply x) }
  exact Fintype.card_congr e

private theorem anchors {i j : Model} (f : model i≃g model j) :
    f 10=10 ∧ ((f 0=0 ∧ f 1=1) ∨ (f 0=1 ∧ f 1=0)) := by
  have P := map_degree f 10
  rw [degrees j,degrees i,if_pos rfl] at P
  have p : f 10=10 := by by_contra x; rw [if_neg x] at P; omega
  have a : (model j).Adj 10 (f 0) := p ▸ f.map_rel_iff.mpr ((ports i 0).mpr (Or.inl rfl))
  have b : (model j).Adj 10 (f 1) := p ▸ f.map_rel_iff.mpr ((ports i 1).mpr (Or.inr rfl))
  have X := (ports j _).mp a
  have Y := (ports j _).mp b
  refine ⟨p,?_⟩
  rcases X with a|a <;> rcases Y with b|b
  · exact ((by decide : (0:V)≠1) (f.injective (a.trans b.symm))).elim
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨a,b⟩
  · exact ((by decide : (0:V)≠1) (f.injective (a.trans b.symm))).elim

private theorem two_transfer {G H : SimpleGraph V} (f : G ≃g H) {a b p : V}
    (h : TwoPath G a b p) : TwoPath H (f a) (f b) (f p) := by
  obtain ⟨x,ne,l,r⟩ := h
  exact ⟨f x,fun e=>ne (f.injective e),f.map_rel_iff.mpr l,f.map_rel_iff.mpr r⟩

private theorem two_reverse {H : SimpleGraph V} {a b p : V} (h : TwoPath H a b p) :
    TwoPath H b a p := by
  obtain ⟨x,d,l,r⟩ := h
  exact ⟨x,d,r.symm,l.symm⟩

private theorem three_transfer {G H : SimpleGraph V} (f : G ≃g H) {a b p x y : V}
    (h : ThreePath G a b p x y) : ThreePath H (f a) (f b) (f p) (f x) (f y) := by
  obtain ⟨xp,yp,xb,ya,L,M,R⟩ := h
  exact ⟨fun e=>xp (f.injective e),fun e=>yp (f.injective e),fun e=>xb (f.injective e),
    fun e=>ya (f.injective e),f.map_rel_iff.mpr L,f.map_rel_iff.mpr M,f.map_rel_iff.mpr R⟩

private theorem three_reverse {G : SimpleGraph V} {a b p x y : V}
    (h : ThreePath G a b p x y) : ThreePath G b a p y x := by
  obtain ⟨xp,yp,xb,ya,L,M,R⟩ := h
  exact ⟨yp,xp,ya,xb,R.symm,M.symm,L.symm⟩

private theorem double_transfer {G H : SimpleGraph V} (f : G ≃g H) {a b p : V}
    (h : DoubleThree G a b p) : DoubleThree H (f a) (f b) (f p) := by
  obtain ⟨x,y,u,v,d,A,B⟩ := h
  exact ⟨f x,f y,f u,f v,fun e=>d (Prod.ext (f.injective (congrArg Prod.fst e))
    (f.injective (congrArg Prod.snd e))),three_transfer f A,three_transfer f B⟩

private theorem double_reverse {G : SimpleGraph V} {a b p : V} (h : DoubleThree G a b p) :
    DoubleThree G b a p := by
  obtain ⟨x,y,u,v,d,A,B⟩ := h
  exact ⟨y,x,v,u,fun e=>d (Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)),
    three_reverse A,three_reverse B⟩

private theorem two_model {i j : Model} (f : model i≃g model j) :
    TwoPath (model i) 0 1 10 → TwoPath (model j) 0 1 10 := by
  intro h
  obtain ⟨p,⟨a,b⟩|⟨a,b⟩⟩ := anchors f
  · simpa only [a,b,p] using two_transfer f h
  · apply two_reverse
    simpa only [a,b,p] using two_transfer f h

private theorem double_model {i j : Model} (f : model i≃g model j) :
    DoubleThree (model i) 0 1 10 → DoubleThree (model j) 0 1 10 := by
  intro h
  obtain ⟨p,⟨a,b⟩|⟨a,b⟩⟩ := anchors f
  · simpa only [a,b,p] using double_transfer f h
  · apply double_reverse
    simpa only [a,b,p] using double_transfer f h

theorem distinct_3_8 : IsEmpty (model 3≃g model 8) :=
  ⟨fun f=>(by decide : ¬TwoPath (model 8) 0 1 10) (two_model f (by decide))⟩

theorem distinct_3_9 : IsEmpty (model 3≃g model 9) :=
  ⟨fun f=>(by decide : ¬TwoPath (model 9) 0 1 10) (two_model f (by decide))⟩

theorem distinct_8_9 : IsEmpty (model 8≃g model 9) :=
  ⟨fun f=>(by decide : ¬DoubleThree (model 9) 0 1 10) (double_model f (by decide))⟩

#print axioms distinct_3_8
#print axioms distinct_3_9
#print axioms distinct_8_9
end CubicAttachment.ElevenPort
