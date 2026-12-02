import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

namespace CubicAttachment.ThirteenPort.Normalize
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 6000000

abbrev V := Fin 13

def PortAnchored (H : SimpleGraph V) : Prop :=
  ∀ i,H.Adj 12 i ↔ i=0∨i=1
def DegreeAnchored (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  ∀ i,H.degree i=if i=12 then 2 else 3

section Anchoring
variable {W : Type*} [Fintype W] [DecidableEq W]
variable (H : SimpleGraph W) [DecidableRel H.Adj]

theorem perm_three {α : Type*} [DecidableEq α] (a b c u v w : α)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (uv : u≠v) (uw : u≠w) (vw : v≠w) :
    ∃ E : Equiv.Perm α,E a=u ∧ E b=v ∧ E c=w := by
  let f := Equiv.swap a u
  have fa : f a=u := Equiv.swap_apply_left a u
  let y := f.symm v
  have yb : f y=v := f.apply_symm_apply _
  have ay : a≠y := fun e=>uv (fa.symm.trans ((congrArg f e).trans yb))
  let p := Equiv.swap b y
  let g := p.trans f
  have ga : g a=u := by change f (p a)=u; rw [show p a=a from Equiv.swap_apply_of_ne_of_ne ab ay,fa]
  have gb : g b=v := by change f (p b)=v; rw [show p b=y from Equiv.swap_apply_left b y,yb]
  let z := g.symm w
  have zw : g z=w := g.apply_symm_apply _
  have az : a≠z := fun e=>uw (ga.symm.trans ((congrArg g e).trans zw))
  have bz : b≠z := fun e=>vw (gb.symm.trans ((congrArg g e).trans zw))
  let q := Equiv.swap c z
  exact ⟨q.trans g,
    by change g (q a)=u; rw [show q a=a from Equiv.swap_apply_of_ne_of_ne ac az,ga],
    by change g (q b)=v; rw [show q b=b from Equiv.swap_apply_of_ne_of_ne bc bz,gb],
    by change g (q c)=w; rw [show q c=z from Equiv.swap_apply_left c z,zw]⟩

theorem normalize (size : Fintype.card W=13) {port : W}
    (deg : ∀ a,H.degree a=if a=port then 2 else 3) :
    ∃ E : V ≃ W, E 12=port ∧ PortAnchored (H.comap E) ∧ DegreeAnchored (H.comap E) := by
  classical
  have dp : (H.neighborFinset port).card=2 := by rw [card_neighborFinset_eq_degree,deg,if_pos rfl]
  obtain ⟨a,b,ab,neighbor⟩ := card_eq_two.mp dp
  have eA : H.Adj port a := by
    apply (H.mem_neighborFinset port a).mp
    rw [neighbor]
    exact mem_insert_self _ _
  have eB : H.Adj port b := by
    apply (H.mem_neighborFinset port b).mp
    rw [neighbor]
    exact mem_insert_of_mem (mem_singleton_self _)
  let L : V ≃ W := Fintype.equivOfCardEq (by simpa using size.symm)
  obtain ⟨F,F10,F0,F1⟩ := perm_three (12:V) 0 1 (L.symm port) (L.symm a) (L.symm b)
    (by decide) (by decide) (by decide) (fun q=>eA.ne (L.symm.injective q))
    (fun q=>eB.ne (L.symm.injective q)) (fun q=>ab (L.symm.injective q))
  let E := F.trans L
  have p10 : E 12=port := by change L (F 12)=port; rw [F10,L.apply_symm_apply]
  have p0 : E 0=a := by change L (F 0)=a; rw [F0,L.apply_symm_apply]
  have p1 : E 1=b := by change L (F 1)=b; rw [F1,L.apply_symm_apply]
  refine ⟨E,p10,?_,?_⟩
  · intro j
    change H.Adj (E 12) (E j) ↔ _
    rw [p10,←H.mem_neighborFinset,neighbor,mem_insert,mem_singleton,←p0,←p1,E.injective.eq_iff,E.injective.eq_iff]
  · intro j
    have d : (H.comap E).degree j=H.degree (E j) := by
      rw [←card_neighborSet_eq_degree,←card_neighborSet_eq_degree]
      let e : (H.comap E).neighborSet j ≃ H.neighborSet (E j) := {
        toFun x := ⟨E x.val,x.prop⟩
        invFun y := ⟨E.symm y.val,by
          change H.Adj (E j) (E (E.symm y.val))
          rw [E.apply_symm_apply]
          exact y.prop⟩
        left_inv x := Subtype.ext (E.symm_apply_apply x.val)
        right_inv y := Subtype.ext (E.apply_symm_apply y.val) }
      exact Fintype.card_congr e
    rw [d,deg]
    have eq : E j=port ↔ j=12 := by rw [←p10]; exact E.injective.eq_iff
    simp [eq]

end Anchoring

theorem perm_extends {α : Type*} [DecidableEq α] {n : ℕ}
    (f g : Fin n→α) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ P : Equiv.Perm α,∀ i,P (f i)=g i := by
  induction n with
  | zero => exact ⟨Equiv.refl _,fun i=>Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨P,hP⟩ := ih (f ∘ Fin.castSucc) (g ∘ Fin.castSucc)
      (hf.comp (Fin.castSucc_injective n)) (hg.comp (Fin.castSucc_injective n))
    let K := Equiv.swap (P (f (Fin.last n))) (g (Fin.last n))
    refine ⟨P.trans K,fun i=>?_⟩
    refine Fin.lastCases ?_ (fun j=>?_) i
    · exact Equiv.swap_apply_left _ _
    · change K (P (f j.castSucc))=g j.castSucc
      have A : g j.castSucc≠P (f (Fin.last n)) := by
        intro E
        have h : P (f j.castSucc)=g j.castSucc := hP j
        exact Fin.castSucc_ne_last j (hf (P.injective (h.trans E)))
      have B : g j.castSucc≠g (Fin.last n) := fun h=>Fin.castSucc_ne_last j (hg h)
      rw [show P (f j.castSucc)=g j.castSucc from hP j]
      exact Equiv.swap_apply_of_ne_of_ne A B

def BTargets (c : Fin 3) : V×V :=
  if c=0 then (4,5) else if c=1 then (2,4) else (2,3)

def Fixed (H : SimpleGraph V) (c : Fin 3) : Prop :=
  (∀ i,H.Adj 0 i ↔ i=12 ∨ i=2 ∨ i=3) ∧
  (∀ i,H.Adj 1 i ↔ i=12 ∨ i=(BTargets c).1 ∨ i=(BTargets c).2)

private theorem pairEq {A : Finset V} (card : A.card=2) {a b : V} (ha : a∈A) (hb : b∈A) (ne : a≠b) :
    A={a,b} := by
  have sub : ({a,b}:Finset V)⊆A := by
    intro x h
    rcases mem_insert.mp h with rfl|h
    · exact ha
    · simpa only [mem_singleton.mp h] using hb
  have cmp : A.card≤({a,b}:Finset V).card := by rw [card_pair ne,card]
  exact (eq_of_subset_of_card_le sub cmp).symm

theorem fixed_labels (H : SimpleGraph V) [DecidableRel H.Adj] (port : PortAnchored H)
    (degree : DegreeAnchored H) (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c) :
    ∃ i : Fin 3,∃ P : Equiv.Perm V, P 12=12 ∧ P 0=0 ∧ P 1=1 ∧ Fixed (H.comap P) i := by
  classical
  let A := (H.neighborFinset 0).erase 12
  let B := (H.neighborFinset 1).erase 12
  have porta : H.Adj 0 12 := ((port 0).mpr (Or.inl rfl)).symm
  have portb : H.Adj 1 12 := ((port 1).mpr (Or.inr rfl)).symm
  have non : ¬ H.Adj 0 1 := tri 12 0 1 porta.symm portb.symm
  have aCard : A.card=2 := by
    dsimp only [A]
    rw [card_erase_of_mem ((H.mem_neighborFinset 0 12).mpr porta),card_neighborFinset_eq_degree,degree]
    decide
  have bCard : B.card=2 := by
    dsimp only [B]
    rw [card_erase_of_mem ((H.mem_neighborFinset 1 12).mpr portb),card_neighborFinset_eq_degree,degree]
    decide
  have Aprofile (v : V) : H.Adj 0 v ↔ v=12∨v∈A := by
    by_cases h : v=12
    · simpa [h] using porta
    · simp [A,h]
  have Bprofile (v : V) : H.Adj 1 v ↔ v=12∨v∈B := by
    by_cases h : v=12
    · simpa [h] using portb
    · simp [B,h]
  have dis (u : V) (h : u∈A∨u∈B) : u≠0 ∧ u≠1 ∧ u≠12 := by
    rcases h with h|h
    · have ad : H.Adj 0 u := (Aprofile u).mpr (Or.inr h)
      exact ⟨ad.ne.symm,fun eq=>non (eq ▸ ad), (mem_erase.mp h).1⟩
    · have ad : H.Adj 1 u := (Bprofile u).mpr (Or.inr h)
      exact ⟨fun eq=>non (eq ▸ ad.symm),ad.ne.symm,(mem_erase.mp h).1⟩
  have finish (i : Fin 3) (P : Equiv.Perm V)
      (P10 : P 12=12) (P0 : P 0=0) (P1 : P 1=1)
      (Ap : A={P 2,P 3}) (Bp : B={P (BTargets i).1,P (BTargets i).2}) :
      ∃ i : Fin 3,∃ Q : Equiv.Perm V,Q 12=12 ∧ Q 0=0 ∧ Q 1=1 ∧ Fixed (H.comap Q) i := by
    refine ⟨i,P,P10,P0,P1,?_,?_⟩
    · intro v
      change H.Adj (P 0) (P v) ↔ _
      have q : P v=12 ↔ v=12 := ⟨fun h=>P.injective (h.trans P10.symm),fun h=>by rw [h,P10]⟩
      rw [P0,Aprofile,Ap,mem_insert,mem_singleton,q]
      simp only [P.injective.eq_iff]
    · intro v
      change H.Adj (P 1) (P v) ↔ _
      have q : P v=12 ↔ v=12 := ⟨fun h=>P.injective (h.trans P10.symm),fun h=>by rw [h,P10]⟩
      rw [P1,Bprofile,Bp,mem_insert,mem_singleton,q]
      simp only [P.injective.eq_iff]
  obtain ⟨a,b,ab,Aq⟩ := card_eq_two.mp aCard
  have ha : a∈A := Aq.symm ▸ mem_insert_self _ _
  have hb : b∈A := Aq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨a0,a1,a8⟩ := dis a (Or.inl ha)
  obtain ⟨b0,b1,b8⟩ := dis b (Or.inl hb)
  have both (aa : a∈B) (bb : b∈B) :
      ∃ i : Fin 3,∃ Q : Equiv.Perm V,Q 12=12 ∧ Q 0=0 ∧ Q 1=1 ∧ Fixed (H.comap Q) i := by
    let x : Fin 5→V := ![12,0,1,2,3]
    let row : List V := [12,0,1,a,b]
    let y : Fin 5→V := fun i=>row.get i
    have nd : row.Nodup := by
      simp only [row,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
      repeat' constructor
      all_goals first | assumption | (apply Ne.symm; assumption) | decide
    have yin : Function.Injective y := nd.injective_get
    obtain ⟨P,p⟩ := perm_extends x y (by decide : Function.Injective x) yin
    have d := pairEq bCard aa bb ab
    apply finish 2 P (p 0) (p 1) (p 2)
    · rw [show P 2=a from p 3,show P 3=b from p 4]
      exact Aq
    · change B={P 2,P 3}
      rw [show P 2=a from p 3,show P 3=b from p 4]
      exact d
  have one (u v : V) (uv : u≠v) (hu : u∈A) (hv : v∈A) (ub : u∈B) (vb : v∉B) :
      ∃ i : Fin 3,∃ Q : Equiv.Perm V,Q 12=12 ∧ Q 0=0 ∧ Q 1=1 ∧ Fixed (H.comap Q) i := by
    have er : (B.erase u).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem ub,bCard]
      decide
    obtain ⟨w,hw⟩ := er
    obtain ⟨wu,wb⟩ := mem_erase.mp hw
    have wv : w≠v := fun e=>vb (e ▸ wb)
    obtain ⟨u0,u1,u8⟩ := dis u (Or.inl hu)
    obtain ⟨v0,v1,v8⟩ := dis v (Or.inl hv)
    obtain ⟨w0,w1,w8⟩ := dis w (Or.inr wb)
    let x : Fin 6→V := ![12,0,1,2,3,4]
    let row : List V := [12,0,1,u,v,w]
    let y : Fin 6→V := fun i=>row.get i
    have nd : row.Nodup := by
      simp only [row,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
      repeat' constructor
      all_goals first | assumption | (apply Ne.symm; assumption) | decide
    have yin : Function.Injective y := nd.injective_get
    obtain ⟨P,p⟩ := perm_extends x y (by decide : Function.Injective x) yin
    apply finish 1 P (p 0) (p 1) (p 2)
    · rw [show P 2=u from p 3,show P 3=v from p 4]
      exact pairEq aCard hu hv uv
    · change B={P 2,P 4}
      rw [show P 2=u from p 3,show P 4=w from p 5]
      exact pairEq bCard ub wb wu.symm
  by_cases aa : a∈B
  · by_cases bb : b∈B
    · exact both aa bb
    · exact one a b ab ha hb aa bb
  · by_cases bb : b∈B
    · exact one b a ab.symm hb ha bb aa
    · obtain ⟨c,d,cd,Bq⟩ := card_eq_two.mp bCard
      have hc : c∈B := Bq.symm ▸ mem_insert_self _ _
      have hd : d∈B := Bq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      obtain ⟨c0,c1,c8⟩ := dis c (Or.inr hc)
      obtain ⟨d0,d1,d8⟩ := dis d (Or.inr hd)
      have ac : a≠c := fun eq=>aa (eq.symm ▸ hc)
      have ad : a≠d := fun eq=>aa (eq.symm ▸ hd)
      have bc : b≠c := fun eq=>bb (eq.symm ▸ hc)
      have bd : b≠d := fun eq=>bb (eq.symm ▸ hd)
      let x : Fin 7→V := ![12,0,1,2,3,4,5]
      let row : List V := [12,0,1,a,b,c,d]
      let y : Fin 7→V := fun i=>row.get i
      have nd : row.Nodup := by
        simp only [row,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
        repeat' constructor
        all_goals first | assumption | (apply Ne.symm; assumption) | decide
      have yin : Function.Injective y := nd.injective_get
      obtain ⟨P,p⟩ := perm_extends x y (by decide : Function.Injective x) yin
      apply finish 0 P (p 0) (p 1) (p 2)
      · rw [show P 2=a from p 3,show P 3=b from p 4]
        exact Aq
      · change B={P 4,P 5}
        rw [show P 4=c from p 5,show P 5=d from p 6]
        exact Bq

theorem pullback_degree (H : SimpleGraph V) [DecidableRel H.Adj]
    (degree : DegreeAnchored H) (P : Equiv.Perm V) (p10 : P 12=12) :
    DegreeAnchored (H.comap P) := by
  intro j
  have d : (H.comap P).degree j=H.degree (P j) := by
    rw [←card_neighborSet_eq_degree,←card_neighborSet_eq_degree]
    let e : (H.comap P).neighborSet j ≃ H.neighborSet (P j) :=
      { toFun x := ⟨P x.val,x.prop⟩
        invFun y := ⟨P.symm y.val,by
          change H.Adj (P j) (P (P.symm y.val))
          rw [P.apply_symm_apply]
          exact y.prop⟩
        left_inv x := Subtype.ext (P.symm_apply_apply x.val)
        right_inv y := Subtype.ext (P.apply_symm_apply y.val) }
    exact Fintype.card_congr e
  rw [d,degree]
  have eq : P j=12 ↔ j=12 := ⟨fun h=>P.injective (h.trans p10.symm),fun h=>by rw [h,p10]⟩
  simp [eq]

theorem pullback_port (H : SimpleGraph V) (port : PortAnchored H)
    (P : Equiv.Perm V) (p10 : P 12=12) (p0 : P 0=0) (p1 : P 1=1) :
    PortAnchored (H.comap P) := by
  intro i
  change H.Adj (P 12) (P i) ↔ _
  have q0 : P i=0 ↔ i=0 := ⟨fun h=>P.injective (h.trans p0.symm),fun h=>by rw [h,p0]⟩
  have q1 : P i=1 ↔ i=1 := ⟨fun h=>P.injective (h.trans p1.symm),fun h=>by rw [h,p1]⟩
  rw [p10,port,q0,q1]


end CubicAttachment.ThirteenPort.Normalize
