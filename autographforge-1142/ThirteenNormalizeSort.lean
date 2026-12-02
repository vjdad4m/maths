import ThirteenNormalize

namespace CubicAttachment.ThirteenPort.Normalize
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000

def pivot (_c : Fin 3) : ℕ := 6

def major (_c : Fin 3) : List V := [2,3,4,5]

def bitsKey : List Bool→ℕ
  | [] => 0
  | b::t => (if b then 1 else 0)+2*bitsKey t

def key (H : SimpleGraph V) [DecidableRel H.Adj] (c : Fin 3) (v : V) : ℕ :=
  bitsKey ((major c).map (fun a=>decide (H.Adj a v)))

def Free (c : Fin 3) (v : V) : Prop := pivot c≤v.val ∧ v.val<12
instance (c : Fin 3) (v : V) : Decidable (Free c v) := by unfold Free; infer_instance

def SortedKeys (H : SimpleGraph V) [DecidableRel H.Adj] (c : Fin 3) : Prop :=
  ∀ v w,Free c v→Free c w→v.val<w.val→key H c v≤key H c w

private theorem fixed_zero (c : Fin 3) : ¬Free c 0 := by decide +revert
private theorem fixed_one (c : Fin 3) : ¬Free c 1 := by decide +revert
private theorem fixed_port (c : Fin 3) : ¬Free c 12 := by decide +revert
private theorem fixed_two (c : Fin 3) : ¬Free c 2 := by decide +revert
private theorem fixed_three (c : Fin 3) : ¬Free c 3 := by decide +revert
private theorem fixed_major : ∀ c v,v∈major c→¬Free c v := by decide
private theorem fixed_targets : ∀ c,¬Free c (BTargets c).1 ∧ ¬Free c (BTargets c).2 := by decide

theorem sort_keys (H : SimpleGraph V) [DecidableRel H.Adj] (c : Fin 3) (fixed : Fixed H c) :
    ∃ P : Equiv.Perm V,P 12=12 ∧ P 0=0 ∧ P 1=1 ∧
      Fixed (H.comap P) c ∧ SortedKeys (H.comap P) c := by
  classical
  let S := (univ : Finset V).filter (Free c)
  let code (v : V) := 13*key H c v+v.val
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
  have outside {v : V} (h : ¬Free c v) : P v=v := by
    apply Equiv.Perm.subtypeCongr.right_apply
    simpa [S] using h
  have eq_const (v : V) (h : ¬Free c v) (x : V) : P x=v ↔ x=v :=
    ⟨fun e=>P.injective (e.trans (outside h).symm),fun e=>e.symm ▸ outside h⟩
  refine ⟨P,outside (fixed_port c),outside (fixed_zero c),outside (fixed_one c),?_,?_⟩
  · constructor
    · intro v
      change H.Adj (P 0) (P v) ↔ _
      rw [outside (fixed_zero c),fixed.1,
        eq_const _ (fixed_port c),eq_const _ (fixed_two c),eq_const _ (fixed_three c)]
    · intro v
      change H.Adj (P 1) (P v) ↔ _
      rw [outside (fixed_one c),fixed.2,eq_const _ (fixed_port c),
        eq_const _ (fixed_targets c).1,eq_const _ (fixed_targets c).2]
  · intro v w hv hw lt
    have eq_key (x : V) : key (H.comap P) c x=key H c (P x) := by
      unfold key
      apply congrArg bitsKey
      apply List.map_congr_left
      intro a ha
      change decide (H.Adj (P a) (P x)) = decide (H.Adj a (P x))
      have ea := outside (fixed_major c a ha)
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

theorem normalized_board {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (size : Fintype.card W=13) {port : W}
    (degree : ∀ v,G.degree v=if v=port then 2 else 3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c) :
    ∃ (c : Fin 3) (E : V≃W), E 12=port ∧ PortAnchored (G.comap E) ∧
      DegreeAnchored (G.comap E) ∧
      (∀ a b c,(G.comap E).Adj a b→(G.comap E).Adj a c→¬(G.comap E).Adj b c) ∧
      Fixed (G.comap E) c ∧ SortedKeys (G.comap E) c := by
  obtain ⟨R,RP,portR,degR⟩ := normalize G size degree
  let H:=G.comap R
  have triH : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c := fun a b c=>tri (R a) (R b) (R c)
  obtain ⟨c,P,p12,p0,p1,F⟩ := fixed_labels H portR degR triH
  let J:=H.comap P
  obtain ⟨Q,q12,q0,q1,F',sorted⟩ := sort_keys J c F
  let E := (Q.trans P).trans R
  have port' : E 12=port := by change R (P (Q 12))=port; rw [q12,p12,RP]
  have hp := pullback_port H portR P p12 p0 p1
  have dp := pullback_degree H degR P p12
  have hq := pullback_port J hp Q q12 q0 q1
  have dq := pullback_degree J dp Q q12
  exact ⟨c,E,port',hq,dq,(fun a b c=>tri (E a) (E b) (E c)),F',sorted⟩

#print axioms normalized_board
#print axioms sort_keys
end CubicAttachment.ThirteenPort.Normalize
