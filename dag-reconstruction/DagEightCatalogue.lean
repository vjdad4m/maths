import DagRecognize
import Mathlib.Tactic.FinCases

open DagPathSquare
namespace DagEightCatalogue

/-- Adjacency records decoded from McKay's ten order-eight exceptions.
The catalogue exhaustiveness is not a Lean theorem in this module. -/
def exceptionMask (i : Fin 10) : Nat := (![0x3395560fe0894c2a,
  0x71174b2dc2a8940e,
  0x36934d2bc4512c8a,
  0x69331e8754c18c2a,
  0x36a9194605030802,
  0x39a6164905030802,
  0x6f3f1f8f55a3a852,
  0x3f9f4f2f55a3a852,
  0x3936478bc1c22c1c,
  0x53a31e2d54a88946] : Fin 10 → Nat) i

def exceptionGraph (i : Fin 10) : Graph 8 := fun a b=>
  (exceptionMask i).testBit (8*a.val+b.val)

private theorem cycle2 {G : Graph n} {a b : Fin n} (e : G a b=true) (f : G b a=true) :
    ¬WellFounded (fun x y=>G x y=true) := by
  intro wf
  exact wf.transGen.irrefl.irrefl a (.tail (.single e) f)

private theorem cycle3 {G : Graph n} {a b c : Fin n}
    (e : G a b=true) (f : G b c=true) (g : G c a=true) :
    ¬WellFounded (fun x y=>G x y=true) := by
  intro wf
  exact wf.transGen.irrefl.irrefl a (.tail (.tail (.single e) f) g)

theorem listed_exceptions_cyclic (i : Fin 10) :
    ¬WellFounded (fun x y=>exceptionGraph i x y=true) := by
  fin_cases i
  · exact cycle3 (a:=0) (b:=1) (c:=2) (by decide) (by decide) (by decide)
  · exact cycle3 (a:=0) (b:=1) (c:=4) (by decide) (by decide) (by decide)
  · exact cycle3 (a:=0) (b:=1) (c:=2) (by decide) (by decide) (by decide)
  · exact cycle3 (a:=0) (b:=1) (c:=2) (by decide) (by decide) (by decide)
  · exact cycle3 (a:=0) (b:=1) (c:=3) (by decide) (by decide) (by decide)
  · exact cycle3 (a:=0) (b:=1) (c:=3) (by decide) (by decide) (by decide)
  · exact cycle2 (a:=0) (b:=4) (by decide) (by decide)
  · exact cycle2 (a:=0) (b:=4) (by decide) (by decide)
  · exact cycle2 (a:=0) (b:=3) (by decide) (by decide)
  · exact cycle2 (a:=0) (b:=1) (by decide) (by decide)

/-- This implication treats the externally published completeness of the
list as an explicit premise, not as an axiom or a kernel-checked enumeration. -/
theorem order_eight_from_complete_catalogue
    (classification : ∀ G H : Graph 8, SameDeck G H → ¬Iso G H →
      ∃ i,Iso G (exceptionGraph i))
    {G H : Graph 8} (deck : SameDeck G H) (acyc : WellFounded (fun x y=>G x y=true)) :
    Iso G H := by
  by_contra fail
  obtain ⟨i,e⟩ := classification G H deck fail
  exact (listed_exceptions_cyclic i) (wf_of_iso acyc e)

#print axioms listed_exceptions_cyclic
#print axioms order_eight_from_complete_catalogue
end DagEightCatalogue
