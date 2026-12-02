import NineFixedLabels
import NineClassInput

namespace CubicAttachment.NinePort
open Finset SimpleGraph Std.Sat
set_option linter.unusedSimpArgs false

def fixedAtoms : Fin 12→Atom := ![0,1,2,3,4,5,6,7,8,9,10,11]
def desired (c : Fin 3) (q : Fin 12) : Bool :=
  let v := e (fixedAtoms q)
  if v.1=0 then decide (v.2=2∨v.2=3)
  else decide (v.2=(BTargets c).1∨v.2=(BTargets c).2)

def indexedFixed (c : Fin 3) (u : Nat) : List (Literal Atom) :=
  if u<2506 then indexedClass u
  else if h : u<2518 then
    let j : Fin 12 := ⟨u-2506,by omega⟩
    [(fixedAtoms j,desired c j)]
  else []

private theorem fixedOK : ∀ q : Fin 12,
    ((e (fixedAtoms q)).1=0∨(e (fixedAtoms q)).1=1) ∧ (e (fixedAtoms q)).2≠8 := by decide

private theorem fixed_assignment (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : Fin 3) (f : Fixed H c) (q : Fin 12) :
    assignment H (fixedAtoms q)=desired c q := by
  obtain ⟨first,second⟩ := fixedOK q
  let v := e (fixedAtoms q)
  change decide (H.Adj v.1 v.2) =
    if v.1=0 then decide (v.2=2∨v.2=3)
    else decide (v.2=(BTargets c).1∨v.2=(BTargets c).2)
  change (v.1=0∨v.1=1) at first
  change v.2≠8 at second
  rcases first with z|w
  · rw [if_pos z]
    have iff' : H.Adj v.1 v.2 ↔ v.2=2∨v.2=3 := by
      simpa only [z,second,false_or] using f.1 v.2
    by_cases g : H.Adj v.1 v.2
    · simp [g,iff'.mp g]
    · simp [g,mt iff'.mpr g]
  · have ne : v.1≠0 := fun p=>(by decide : (1:V)≠0) (w.symm.trans p)
    rw [if_neg ne]
    have iff' : H.Adj v.1 v.2 ↔ v.2=(BTargets c).1∨v.2=(BTargets c).2 := by
      simpa only [w,second,false_or] using f.2 v.2
    by_cases g : H.Adj v.1 v.2
    · simp [g,iff'.mp g]
    · simp [g,mt iff'.mpr g]

theorem satisfies_fixed (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : Fin 3) (f : Fixed H c) (port : PortAnchored H) (degree : DegreeAnchored H)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c)
    (n : ¬∃ c : Fin 4,Nonempty (H ≃g model c)) :
    ∀ u<2518,CNF.Clause.eval (assignment H) (indexedFixed c u)=true := by
  intro u hu
  by_cases h : u<2506
  · rw [indexedFixed,if_pos h]
    exact assignment_satisfies H port degree tri n u h
  · rw [indexedFixed,if_neg h,dif_pos hu]
    let q : Fin 12 := ⟨u-2506,by omega⟩
    change CNF.Clause.eval (assignment H) [(fixedAtoms q,desired c q)]=true
    exact RupLite.sat_lit.mpr
      ⟨(fixedAtoms q,desired c q),by simp,by simp [RupLite.hit,fixed_assignment H c f q]⟩

#print axioms satisfies_fixed
end CubicAttachment.NinePort
