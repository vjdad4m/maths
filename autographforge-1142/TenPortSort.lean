import TenPortNormalize
import Mathlib.Data.Finset.Sort

/-! Sort the free labels, preserving both ports and their fixed neighborhoods. -/
namespace CubicAttachment.TenTwoExit
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

def firstFree : Profile→ℕ := ![2,2,3,4]
def Free (m : Profile) (a : V) : Prop := firstFree m≤a.val ∧ a.val<8
instance (m : Profile) (a : V) : Decidable (Free m a) := by unfold Free; infer_instance

def major : Profile→List V := ![[0,1],[0,1],[0,1,2],[0,1,2,3]]
def bitsKey : List Bool→ℕ
  | [] => 0
  | b::t => b.toNat+2*bitsKey t

def key (G : SimpleGraph V) [DecidableRel G.Adj] (m : Profile) (a : V) : ℕ :=
  bitsKey ((major m).map (fun v=>decide (G.Adj v a)))

def SortedKeys (G : SimpleGraph V) [DecidableRel G.Adj] (m : Profile) : Prop :=
  ∀ a b,Free m a→Free m b→a.val<b.val→key G m a≤key G m b

private theorem fixed_major (m : Profile) : ∀ a,a∈major m→¬Free m a := by
  fin_cases m <;> decide
private theorem notPort8 (m : Profile) : ¬Free m 8 := by
  fin_cases m <;> decide
private theorem notPort9 (m : Profile) : ¬Free m 9 := by
  fin_cases m <;> decide
private theorem notTargets8 (m : Profile) : ¬Free m (targets8 m).1 ∧ ¬Free m (targets8 m).2 := by
  fin_cases m <;> decide
private theorem notTargets9 (m : Profile) : ¬Free m (targets9 m).1 ∧ ¬Free m (targets9 m).2 := by
  fin_cases m <;> decide

theorem sort_keys (H : SimpleGraph V) [DecidableRel H.Adj] (m : Profile) (fixed : Layout H m) :
    ∃ P : Equiv.Perm V,P 8=8 ∧ P 9=9 ∧ Layout (H.comap P) m ∧ SortedKeys (H.comap P) m := by
  classical
  let S := (univ : Finset V).filter (Free m)
  let code (v : V) := 16*key H m v+v.val
  have inj : Function.Injective code := by
    intro x y e
    have X := x.isLt
    have Y := y.isLt
    apply Fin.ext
    dsimp [code] at e
    omega
  let f : V ↪ ℕ := ⟨code,inj⟩
  let D := S.map f
  let ord := S.orderIsoOfFin (rfl : S.card=S.card)
  let ordD := D.orderIsoOfFin (card_map (f:=f) : D.card=S.card)
  let e1 : S≃D := S.equivMap f
  let perm : Equiv.Perm S := ord.symm.toEquiv.trans (ordD.toEquiv.trans e1.symm)
  let P : Equiv.Perm V := perm.subtypeCongr (Equiv.refl {v : V // v∉S})
  have outside {v : V} (h : ¬Free m v) : P v=v := by
    apply Equiv.Perm.subtypeCongr.right_apply
    simpa [S] using h
  have eq_const (v : V) (h : ¬Free m v) (x : V) : P x=v ↔ x=v :=
    ⟨fun e=>P.injective (e.trans (outside h).symm),fun e=>e.symm ▸ outside h⟩
  refine ⟨P,outside (notPort8 m),outside (notPort9 m),?_,?_⟩
  · constructor
    · intro v
      change H.Adj (P 8) (P v) ↔ _
      rw [outside (notPort8 m),fixed.1,eq_const _ (notTargets8 m).1,
        eq_const _ (notTargets8 m).2]
    · intro v
      change H.Adj (P 9) (P v) ↔ _
      rw [outside (notPort9 m),fixed.2,eq_const _ (notTargets9 m).1,
        eq_const _ (notTargets9 m).2]
  · intro v w hv hw lt
    have eq_key (x : V) : key (H.comap P) m x=key H m (P x) := by
      unfold key
      apply congrArg bitsKey
      apply List.map_congr_left
      intro a ha
      change decide (H.Adj (P a) (P x)) = decide (H.Adj a (P x))
      have ea := outside (fixed_major m a ha)
      simp only [ea]
    rw [eq_key,eq_key]
    have vs : v∈S := by simp [S,hv]
    have ws : w∈S := by simp [S,hw]
    have Papp (x : S) : P x.val=(perm x : V) := Equiv.Perm.subtypeCongr.left_apply _ _ x.prop
    have lo : ord.symm ⟨v,vs⟩ ≤ ord.symm ⟨w,ws⟩ := ord.symm.monotone (show v≤w from le_of_lt lt)
    have h := ordD.monotone lo
    have fP (x : S) : code (P x.val)=(ordD (ord.symm x)).val := by
      rw [Papp]
      have T := e1.apply_symm_apply (ordD (ord.symm x))
      exact congrArg Subtype.val T
    change (ordD (ord.symm ⟨v,vs⟩)).val≤(ordD (ord.symm ⟨w,ws⟩)).val at h
    rw [←fP ⟨v,vs⟩,←fP ⟨w,ws⟩] at h
    change code (P v)≤code (P w) at h
    have vp := (P v).isLt
    have wp := (P w).isLt
    dsimp [code] at h
    omega

#print axioms sort_keys
end CubicAttachment.TenTwoExit
