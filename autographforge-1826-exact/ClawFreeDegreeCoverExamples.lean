import BlockCoverLower

namespace ClawFreeDegreeCoverExamples
open Finset SimpleGraph ClawFreeRemovableEdge ClawFreeEdgeCover ClawFreeDegreeCoverBound
open scoped BigOperators Sym2
set_option maxHeartbeats 0
set_option maxRecDepth 25000
set_option linter.unusedSimpArgs false

def cap (a b : ℕ) : Prop :=
  a≠b ∧ ((a<4 ∧ b<4 ∧ ¬(a=0 ∧ b=1) ∧ ¬(a=1 ∧ b=0)) ∨
    (a=4 ∧ b<2) ∨ (b=4 ∧ a<2))

instance (a b : ℕ) : Decidable (cap a b) := by unfold cap; infer_instance

theorem cap_symm : Std.Symm cap := ⟨by
  intro a b h
  unfold cap at *
  tauto⟩

def capBlock (v : Fin (5*(k+1))) : Fin (k+1) := ⟨v.val/5,by have := v.isLt; omega⟩

def Caps (k : ℕ) : SimpleGraph (Fin (5*(k+1))) where
  Adj a b := capBlock a=capBlock b ∧ cap (a.val%5) (b.val%5)
  symm := ⟨fun _ _ e=>⟨e.1.symm,cap_symm.symm _ _ e.2⟩⟩
  loopless := ⟨fun _ h=>h.2.1 rfl⟩

instance (k : ℕ) : DecidableRel (Caps k).Adj := fun a b=>
  inferInstanceAs (Decidable (capBlock a=capBlock b ∧ cap (a.val%5) (b.val%5)))

private abbrev W := Fin 15
private abbrev X := Caps 2

theorem cap_clawfree : ClawFree X := by
  unfold ClawFree
  intro v
  fin_cases v <;> decide +kernel

theorem cap_degrees : ∀ v : W,0<X.degree v ∧ X.degree v≤3 := by decide +kernel

private def capCover : Finset (Sym2 W) :=
  {s(0,2),s(1,3),s(0,4),s(5,7),s(6,8),s(5,9),s(10,12),s(11,13),s(10,14)}

theorem cap_cover_exact : edgeCover X=9 := by
  have good : 9∈CoverSizes X := ⟨capCover,by decide +kernel,by unfold Covered; decide +kernel,
    by decide +kernel⟩
  apply le_antisymm (Nat.sInf_le good)
  obtain ⟨E,h,c,e⟩ := Nat.sInf_mem (show (CoverSizes X).Nonempty from ⟨9,good⟩)
  change E.card=edgeCover X at e
  have z := BlockCoverLower.size_bound (capBlock (k:=2)) (fun a b h=>(show (Caps 2).Adj a b from h).1) E h c
  have k : (∑ j : Fin 3,((BlockCoverLower.block (capBlock (k:=2)) j).card+1)/2)=9 := by decide +kernel
  rwa [k,e] at z

theorem cap_subtotal_exact : subtotal X=5 := by
  have good : 5∈SubtotalSizes X := ⟨{0,1,2,3,5},by decide +kernel,by decide +kernel⟩
  refine le_antisymm (show subtotal X≤5 from Nat.sInf_le good) ?_
  have q := three_subtotal X ⟨5,good⟩ (fun v=>(cap_degrees v).2)
  rw [Fintype.card_fin] at q
  omega

theorem row1826_disconnected_false :
    ClawFree X ∧ (∀ v : W,0<X.degree v ∧ X.degree v≤3) ∧ 5*subtotal X<3*edgeCover X := by
  refine ⟨cap_clawfree,cap_degrees,?_⟩
  rw [cap_subtotal_exact,cap_cover_exact]
  decide

private abbrev U := Fin 9

private def ring (a b : U) : Prop :=
  a.val%3=1 ∧ b.val%3=0 ∧ (a.val/3+1)%3=b.val/3

private instance (a b : U) : Decidable (ring a b) := by unfold ring; infer_instance

def Y : SimpleGraph U where
  Adj a b := a≠b ∧ (a.val/3=b.val/3 ∨ ring a b ∨ ring b a)
  symm := ⟨fun _ _ e=>⟨e.1.symm,e.2.elim (fun h=>.inl h.symm) (fun h=>.inr h.symm)⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

instance : DecidableRel Y.Adj := fun a b=>
  inferInstanceAs (Decidable (a≠b ∧ (a.val/3=b.val/3 ∨ ring a b ∨ ring b a)))

theorem ring_clawfree : ClawFree Y := by unfold ClawFree; decide +kernel

theorem ring_degree : ∀ v : U,Y.degree v≤3 := by decide +kernel

private def parent (v : U) : U :=
  if v=3 then 1 else if v=6 then 4 else ⟨v.val-1,by have := v.isLt; omega⟩

private theorem parent_ok : ∀ v : U,v≠0→Y.Adj v (parent v) ∧ (parent v).val<v.val := by decide +kernel

theorem ring_connected : Y.Connected := by
  have sub (n : ℕ) : ∀ v : U,v.val=n → Y.Reachable v 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v eq
      by_cases z : v=0
      · subst v; exact Reachable.refl _
      · obtain ⟨r,s⟩ := parent_ok v z
        exact r.reachable.trans (ih _ (eq ▸ s) _ rfl)
  exact ⟨fun v w=>(sub _ v rfl).trans (sub _ w rfl).symm⟩

theorem ring_sharp : edgeCover Y=5 ∧ subtotal Y=3 := by
  have e := exact_edge_cover Y (by decide) ring_connected ring_clawfree
  refine ⟨e,?_⟩
  have good : 3∈SubtotalSizes Y := ⟨{0,1,3},by decide +kernel,by decide +kernel⟩
  have q := three_subtotal Y ⟨3,good⟩ ring_degree
  rw [Fintype.card_fin] at q
  exact le_antisymm (Nat.sInf_le good) (by omega)

#print axioms row1826_disconnected_false
#print axioms ring_sharp
end ClawFreeDegreeCoverExamples
