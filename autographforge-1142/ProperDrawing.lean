import PlanarPerturbation
import PlanarTheorem
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace CubicAttachment.ProperDrawing
open PlanarCertificates OrientationGeometry Finset

/-- All vertices are distinct, nonincident edges are disjoint, no vertex
lies on a nonincident edge, and incident edges meet only at their shared vertex. -/
def HasGeometricDrawing {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ p : V→Point, Function.Injective p ∧ PlanarPerturbation.Independent G p ∧
    (∀ a b c, G.Adj a b → c≠a → c≠b → ¬Segment (p a) (p b) (p c)) ∧
    ∀ a b c x, G.Adj a b → G.Adj a c → b≠c →
      Segment (p a) (p b) x → Segment (p a) (p c) x → x=p a

theorem segment_orientation {a b x : Point} (h : Segment a b x) : D a b x=0 := by
  obtain ⟨t,t0,t1,e⟩ := h
  change x=Mix a b t at e
  rw [e]
  simp [D,Mix]
  ring

theorem sharedEndpoint {a b c x : Point} (g : D a b c≠0)
    (h : Segment a b x) (j : Segment a c x) : x=a := by
  have E := segment_orientation j
  obtain ⟨t,t0,t1,e⟩ := h
  change x=Mix a b t at e
  have F : D a c x=t*D a c b := by rw [e]; simp [D,Mix]; ring
  have N : D a c b≠0 := by rw [swapLast]; exact neg_ne_zero.mpr g
  have T : t=0 := (mul_eq_zero.mp (F.symm.trans E)).resolve_right N
  simp [e,T,Mix]

theorem improve {V : Type*} [Fintype V] (G : SimpleGraph V)
    (atLeast3 : 3≤Fintype.card V) (w : PlanarTheorem.HasIndependentEdgeDrawing G) :
    HasGeometricDrawing G := by
  classical
  obtain ⟨p,hp⟩ := w
  let e := Fintype.equivFin V
  let H := G.comap e.symm
  have h : PlanarPerturbation.Independent H (fun x=>p (e.symm x)) := by
    intro a b c d ab cd ac ad bc bd
    exact hp _ _ _ _ ab cd (mt (fun h => e.symm.injective h) ac) (mt (fun h => e.symm.injective h) ad)
      (mt (fun h => e.symm.injective h) bc) (mt (fun h => e.symm.injective h) bd)
  obtain ⟨r,R,I⟩ := PlanarPerturbation.perturb_graph H _ h
  let q : V→Point := fun a=>r (e a)
  have gen : PlanarPerturbation.InGeneralPosition q := by
    intro a b c ab ac bc
    exact R _ _ _ (mt (fun h => e.injective h) ab) (mt (fun h => e.injective h) ac) (mt (fun h => e.injective h) bc)
  refine ⟨q,?_,?_,?_,?_⟩
  · intro a b E
    by_contra ab
    have T : ∃ c : V,c≠a ∧ c≠b := by
      by_contra no
      have inc : (univ:Finset V)⊆{a,b} := by
        intro c _
        by_contra n
        simp at n
        exact no ⟨c,n⟩
      have C := card_le_card inc
      rw [card_univ,card_pair ab] at C
      omega
    obtain ⟨c,ca,cb⟩ := T
    exact gen a b c ab ca.symm cb.symm (by rw [E]; simp [D])
  · intro a b c d ab cd ac ad bc bd
    have hab : H.Adj (e a) (e b) := by change G.Adj (e.symm (e a)) (e.symm (e b)); simpa only [e.symm_apply_apply]
    have hcd : H.Adj (e c) (e d) := by change G.Adj (e.symm (e c)) (e.symm (e d)); simpa only [e.symm_apply_apply]
    exact I _ _ _ _ hab hcd (mt (fun h => e.injective h) ac) (mt (fun h => e.injective h) ad)
      (mt (fun h => e.injective h) bc) (mt (fun h => e.injective h) bd)
  · intro a b c ab ca cb P
    exact gen a b c ab.ne ca.symm cb.symm (segment_orientation P)
  · intro a b c x ab ac bc
    exact sharedEndpoint (gen a b c ab.ne ac.ne bc)

theorem weaker {V : Type*} {G : SimpleGraph V} (h : HasGeometricDrawing G) :
    PlanarTheorem.HasIndependentEdgeDrawing G :=
  h.imp fun _ x=>x.2.1

#print axioms improve
end CubicAttachment.ProperDrawing
