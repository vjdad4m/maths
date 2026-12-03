import SegmentComponentCoordinates

open Finset SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (L : ∀ C : G.ConnectedComponent,SegmentLayout C.toSimpleGraph)

private theorem component_eq_of_band_point {x : ℝ} {a b : V}
    (h : (componentBand G (G.connectedComponentMk a):ℝ)≤x ∧
      x<((componentBand G (G.connectedComponentMk a)+1:ℕ):ℝ))
    (q : (componentBand G (G.connectedComponentMk b):ℝ)≤x ∧
      x<((componentBand G (G.connectedComponentMk b)+1:ℕ):ℝ)) :
    G.connectedComponentMk a=G.connectedComponentMk b := by
  apply componentBand_injective G
  apply half_open_bands_disjoint (stride:=1) (x:=x)
  all_goals first | simpa only [Nat.mul_one] using h.1 | simpa only [Nat.mul_one] using h.2 |
      simpa only [Nat.mul_one] using q.1 | simpa only [Nat.mul_one] using q.2

private theorem edge_mix_band {a b : V} (e : G.Adj a b) {s : ℝ} (hs : 0≤s) (ht : s≤1) :
    let k := componentBand G (G.connectedComponentMk a)
    (k:ℝ)≤(planeMix (gluedPoint G L a) (gluedPoint G L b) s).1 ∧
      (planeMix (gluedPoint G L a) (gluedPoint G L b) s).1<((k+1:ℕ):ℝ) := by
  have ab := ConnectedComponent.sound e.reachable
  have p := gluedPoint_in_band G L a
  have q := gluedPoint_in_band G L b
  rw [←ab] at q
  exact mix_in_half_open p.1 q.1 p.2 q.2 hs ht

theorem gluedPoint_injective : Function.Injective (gluedPoint G L) := by
  intro a b eq
  have p := gluedPoint_in_band G L a
  have q := gluedPoint_in_band G L b
  rw [←eq] at q
  have ab := component_eq_of_band_point G p q
  let C := G.connectedComponentMk a
  let u : C.supp := ⟨a,rfl⟩
  let v : C.supp := ⟨b,ab.symm⟩
  change gluedPoint G L u.val=gluedPoint G L v.val at eq
  rw [gluedPoint_read G L C u,gluedPoint_read G L C v] at eq
  exact congrArg Subtype.val
    ((L C).inj (placeBand_inj (pieceRadius_pos G L) (componentBand G C) eq))

private theorem glued_read_mix (C : G.ConnectedComponent) (u v : C.supp) (s : ℝ) :
    planeMix (gluedPoint G L u.val) (gluedPoint G L v.val) s =
    placeBand (pieceRadius G L) (componentBand G C) (planeMix ((L C).point u) ((L C).point v) s) := by
  rw [gluedPoint_read G L C u,gluedPoint_read G L C v,placeBand_mix]

theorem gluedPoint_avoids {a b : V} (e : G.Adj a b) (v : V) (s : ℝ) (hs : 0<s) (ht : s<1) :
    planeMix (gluedPoint G L a) (gluedPoint G L b) s≠gluedPoint G L v := by
  intro eq
  have band := edge_mix_band G L e hs.le ht.le
  have p := gluedPoint_in_band G L v
  dsimp only at band
  rw [eq] at band
  have av := component_eq_of_band_point G band p
  let C := G.connectedComponentMk a
  let u : C.supp := ⟨a,rfl⟩
  let w : C.supp := ⟨b,(ConnectedComponent.sound e.reachable).symm⟩
  let z : C.supp := ⟨v,av.symm⟩
  change planeMix (gluedPoint G L u.val) (gluedPoint G L w.val) s=gluedPoint G L z.val at eq
  rw [glued_read_mix G L C u w s,gluedPoint_read G L C z] at eq
  exact (L C).avoids (a:=u) (b:=w) e z s hs ht
    (placeBand_inj (pieceRadius_pos G L) (componentBand G C) eq)

theorem gluedPoint_apart {a b c d : V} (e : G.Adj a b) (f : G.Adj c d) (s t : ℝ)
    (hs : 0<s) (ht : s<1) (hs' : 0<t) (ht' : t<1)
    (eq : planeMix (gluedPoint G L a) (gluedPoint G L b) s=
      planeMix (gluedPoint G L c) (gluedPoint G L d) t) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have p := edge_mix_band G L e hs.le ht.le
  have q := edge_mix_band G L f hs'.le ht'.le
  dsimp only at p q
  rw [eq] at p
  have ac := component_eq_of_band_point G p q
  let C := G.connectedComponentMk a
  let u : C.supp := ⟨a,rfl⟩
  let v : C.supp := ⟨b,(ConnectedComponent.sound e.reachable).symm⟩
  let w : C.supp := ⟨c,ac.symm⟩
  let z : C.supp := ⟨d,(ConnectedComponent.sound f.reachable).symm.trans ac.symm⟩
  change planeMix (gluedPoint G L u.val) (gluedPoint G L v.val) s=
    planeMix (gluedPoint G L w.val) (gluedPoint G L z.val) t at eq
  rw [glued_read_mix G L C u v s,glued_read_mix G L C w z t] at eq
  have r := (L C).apart (a:=u) (b:=v) (c:=w) (d:=z) e f s t hs ht hs' ht'
    (placeBand_inj (pieceRadius_pos G L) (componentBand G C) eq)
  exact r.imp (fun h=>⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩)
    (fun h=>⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩)

noncomputable def gluedSegmentLayout : SegmentLayout G where
  point := gluedPoint G L
  inj := gluedPoint_injective G L
  avoids := gluedPoint_avoids G L
  apart := gluedPoint_apart G L

#print axioms gluedSegmentLayout
end LapComplement
