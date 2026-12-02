import ThirteenNormalize
import Mathlib.Data.Finset.Sort

/-! Order four free labels for the eight-vertex two-exit board. -/
namespace CubicAttachment.EightTwoExit
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

abbrev V := Fin 8
def Anchored (G : SimpleGraph V) : Prop := ∀ j,G.Adj 0 j ↔ j=1∨j=2∨j=3
def Free (a : V) : Prop := 4 ≤ a.val
instance (a : V) : Decidable (Free a) := by unfold Free; infer_instance

def major : List V := [1,2,3]
def bitsKey : List Bool→ℕ
  | [] => 0
  | b::t => b.toNat+2*bitsKey t
def key (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) : ℕ :=
  bitsKey (major.map (fun v=>decide (G.Adj v a)))
def SortedKeys (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ a b,Free a→Free b→a.val<b.val→key G a≤key G b
private theorem fixed_major : ∀ a,a∈major→¬Free a := by decide

theorem sort_keys (H : SimpleGraph V) [DecidableRel H.Adj] (fixed : Anchored H) :
    ∃ P : Equiv.Perm V, Anchored (H.comap P) ∧ SortedKeys (H.comap P) := by
  classical
  let S := (univ : Finset V).filter (Free)
  let code (v : V) := 8*key H v+v.val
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
  have outside {v : V} (h : ¬Free v) : P v=v := by
    apply Equiv.Perm.subtypeCongr.right_apply
    simpa [S] using h
  have eq_const (v : V) (h : ¬Free v) (x : V) : P x=v ↔ x=v :=
    ⟨fun e=>P.injective (e.trans (outside h).symm),fun e=>e.symm ▸ outside h⟩
  refine ⟨P,?_,?_⟩
  · intro v
    change H.Adj (P 0) (P v) ↔ _
    rw [outside (by decide : ¬Free 0),fixed,eq_const _ (by decide : ¬Free 1),
      eq_const _ (by decide : ¬Free 2),eq_const _ (by decide : ¬Free 3)]
  · intro v w hv hw lt
    have eq_key (x : V) : key (H.comap P) x=key H (P x) := by
      unfold key
      apply congrArg bitsKey
      apply List.map_congr_left
      intro a ha
      change decide (H.Adj (P a) (P x)) = decide (H.Adj a (P x))
      have ea := outside (fixed_major a ha)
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
end CubicAttachment.EightTwoExit
