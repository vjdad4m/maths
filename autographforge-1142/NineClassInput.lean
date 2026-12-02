import NineClassData
import Mathlib.Tactic.FinCases

namespace CubicAttachment.NinePort
open Finset SimpleGraph Std.Sat
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def lookup (a b : V) : Atom := (![![0,0,0,1,2,3,4,5,0],![0,0,6,7,8,9,10,11,0],![0,0,0,12,13,14,15,16,0],![0,0,0,0,17,18,19,20,0],![0,0,0,0,0,21,22,23,0],![0,0,0,0,0,0,24,25,0],![0,0,0,0,0,0,0,26,0],![0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0]]) a b

theorem lookupOK : ∀ a b : V,a.val<b.val → b.val<8 → (a,b)≠(0,1) → e (lookup a b)=(a,b) := by decide

private theorem degreesOK : ∀ i,(dSpec i).1≠8 ∧
    (incident (dSpec i).1).length=(dSpec i).2.length ∧ summ (dSpec i).2≠target (dSpec i).1 := by decide +kernel

def triOrder (a b c : V) : Prop :=
  a.val<b.val ∧ b.val<c.val ∧ c.val<8 ∧ (a,b)≠(0,1) ∧ (a,c)≠(0,1) ∧ (b,c)≠(0,1)

instance (a b c : V) : Decidable (triOrder a b c) := by unfold triOrder; infer_instance

private theorem trianglesOK : ∀ i,triOrder (tSpec i).1 (tSpec i).2.1 (tSpec i).2.2 := by decide

def triangleClause (i : Fin 50) : List (Literal Atom) :=
  let (a,b,c) := tSpec i
  [(lookup a b,false),(lookup a c,false),(lookup b c,false)]

def Label.Valid (l : Label) : Prop :=
  Function.Injective l.toModel ∧ l.toModel 8=8 ∧
    ∀ x,l.toModel x=0∨l.toModel x=1 ↔ x=0∨x=1

instance (l : Label) : Decidable l.Valid := by unfold Label.Valid; infer_instance

def Label.bits (l : Label) (i : Atom) : Bool :=
  bit l.modelId (l.toModel (e i).1) (l.toModel (e i).2)

def indexedClass (u : Nat) : List (Literal Atom) :=
  if h : u<656 then
    let l := dSpec ⟨u,h⟩
    ban (incident l.1) l.2
  else if h : u<706 then triangleClause ⟨u-656,by omega⟩
  else
    let l := label (u-706)
    if l.Valid then ban (List.finRange 27) ((List.finRange 27).map l.bits)
    else [(0,false),(0,true)]

theorem modelPort : ∀ c v,bit c 8 v=true ↔ v=0∨v=1 := by decide
theorem modelNot01 : ∀ c,bit c 0 1=false := by decide

theorem iso_of_bits (H : SimpleGraph V) [DecidableRel H.Adj] (port : PortAnchored H)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    (l : Label) (ok : l.Valid) (bits : ∀ i,assignment H i=l.bits i) :
    Nonempty (H ≃g model l.modelId) := by
  let L : Equiv.Perm V := Equiv.ofBijective l.toModel ⟨ok.1,Finite.injective_iff_surjective.mp ok.1⟩
  have symmetry (a b : V) :
      ((model l.modelId).Adj (L a) (L b) ↔ H.Adj a b) ↔
      ((model l.modelId).Adj (L b) (L a) ↔ H.Adj b a) := by
    rw [H.adj_comm a b, (model l.modelId).adj_comm (L a) (L b)]
  have right (v : V) : (model l.modelId).Adj (L 8) (L v) ↔ H.Adj 8 v := by
    change (bit l.modelId (l.toModel 8) (l.toModel v)=true) ↔ H.Adj 8 v
    rw [ok.2.1,modelPort,port,ok.2.2]
  have smaller (a b : V) (lt : a.val<b.val) : (model l.modelId).Adj (L a) (L b) ↔ H.Adj a b := by
    by_cases bv : b=8
    · subst b
      exact (symmetry 8 a).mp (right a)
    have below : b.val<8 := by
      have B:=b.isLt
      have N : b.val≠8 := fun h=>bv (Fin.ext h)
      omega
    by_cases small : (a,b)=(0,1)
    · have h0 : a=0 := congrArg Prod.fst small
      have h1 : b=1 := congrArg Prod.snd small
      subst a b
      have two0 := (ok.2.2 0).mpr (Or.inl rfl)
      have two1 := (ok.2.2 1).mpr (Or.inr rfl)
      have ne : l.toModel 0≠l.toModel 1 := fun e=> (by decide : (0:V)≠1) (ok.1 e)
      have Hneq : ¬ H.Adj 0 1 := tri 8 0 1 ((port 0).mpr (Or.inl rfl)) ((port 1).mpr (Or.inr rfl))
      have Gneq : ¬ (model l.modelId).Adj (L 0) (L 1) := by
        change ¬ bit l.modelId (l.toModel 0) (l.toModel 1)=true
        rcases two0 with z|z <;> rcases two1 with w|w
        · exact (ne (z.trans w.symm)).elim
        · rw [z,w,modelNot01]; decide
        · intro h
          have e : (model l.modelId).Adj 1 0 := by
            change bit l.modelId 1 0=true
            simpa only [z,w] using h
          have f := e.symm
          change bit l.modelId 0 1=true at f
          rw [modelNot01] at f
          contradiction
        · exact (ne (z.trans w.symm)).elim
      exact iff_of_false Gneq Hneq
    have q := bits (lookup a b)
    unfold assignment Label.bits at q
    rw [lookupOK a b lt below small] at q
    dsimp only at q
    change (bit l.modelId (l.toModel a) (l.toModel b)=true) ↔ H.Adj a b
    rw [←q,decide_eq_true_eq]
  refine ⟨⟨L,?_⟩⟩
  intro a b
  rcases lt_trichotomy a.val b.val with ab|eq|ba
  · exact smaller a b ab
  · have eq' : a=b := Fin.ext eq
    subst b
    simp
  · exact (symmetry b a).mp (smaller b a ba)

theorem assignment_satisfies (H : SimpleGraph V) [DecidableRel H.Adj]
    (port : PortAnchored H) (degree : DegreeAnchored H)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    (n : ¬∃ c : Fin 4, Nonempty (H ≃g model c)) :
    ∀ u<2506,CNF.Clause.eval (assignment H) (indexedClass u)=true := by
  intro u hu
  unfold indexedClass
  by_cases hd : u<656
  · rw [dif_pos hd]
    dsimp only
    have valid := degreesOK ⟨u,hd⟩
    apply clause_if_ne _ valid.2.1
    intro e
    exact valid.2.2 (e ▸ tally H port degree tri valid.1)
  · rw [dif_neg hd]
    by_cases ht : u<706
    · rw [dif_pos ht]
      let t := tSpec ⟨u-656,by omega⟩
      obtain ⟨ab,bc,cz,eab,eac,ebc⟩ := trianglesOK ⟨u-656,by omega⟩
      change CNF.Clause.eval (assignment H)
        [(lookup t.1 t.2.1,false),(lookup t.1 t.2.2,false),(lookup t.2.1 t.2.2,false)]=true
      change t.1.val<t.2.1.val at ab
      change t.2.1.val<t.2.2.val at bc
      change t.2.2.val<8 at cz
      have pq := lookupOK t.1 t.2.1 ab (by omega) eab
      have pr := lookupOK t.1 t.2.2 (by omega) cz eac
      have qr := lookupOK t.2.1 t.2.2 bc cz ebc
      apply RupLite.sat_lit.mpr
      by_cases a : H.Adj t.1 t.2.1
      · by_cases b : H.Adj t.1 t.2.2
        · refine ⟨(lookup t.2.1 t.2.2,false),by simp,?_⟩
          change (assignment H (lookup t.2.1 t.2.2) == false)=true
          simp [assignment,qr,tri _ _ _ a b]
        · refine ⟨(lookup t.1 t.2.2,false),by simp,?_⟩
          change (assignment H (lookup t.1 t.2.2) == false)=true
          simp [assignment,pr,b]
      · refine ⟨(lookup t.1 t.2.1,false),by simp,?_⟩
        change (assignment H (lookup t.1 t.2.1) == false)=true
        simp [assignment,pq,a]
    · rw [dif_neg ht]
      set l := label (u-706)
      by_cases valid : l.Valid
      · rw [if_pos valid]
        apply clause_if_ne _ (by simp)
        intro eq
        have values : ∀ i : Atom,assignment H i=l.bits i := by
          intro i
          exact (List.map_inj_left.mp eq) i (List.mem_finRange _)
        exact n ⟨l.modelId,iso_of_bits H port tri l valid values⟩
      · rw [if_neg valid]
        apply RupLite.sat_lit.mpr
        exact ⟨(0,assignment H 0),by cases assignment H 0 <;> simp,by simp [RupLite.hit]⟩

#print axioms assignment_satisfies
end CubicAttachment.NinePort
