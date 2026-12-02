import SixTwoExitBoard
import ThirteenNormalize
import Mathlib.Tactic.NormNum

/-! Every six-vertex triangle-free graph with degree at most three and
eight edges is K₃,₃ minus one edge. -/
namespace CubicAttachment.SixTwoExit
open Finset SimpleGraph
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option linter.unusedSimpArgs false

def Anchored (G : SimpleGraph V) : Prop := ∀ j,G.Adj 0 j ↔ j=1∨j=2∨j=3
def TriFree (G : SimpleGraph V) : Prop := ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c

private def code (a b c d e f g : Bool) : Word :=
  ⟨(a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat+64*g.toNat)%128,
    Nat.mod_lt _ (by decide)⟩
private theorem code_correct (a b c d e f g : Bool) : ∀ i : Fin 7,
    (code a b c d e f g).val.testBit i.val=(![a,b,c,d,e,f,g] : Fin 7→Bool) i := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

private def encode (G : SimpleGraph V) [DecidableRel G.Adj] : Word :=
  code (decide (G.Adj 1 4)) (decide (G.Adj 2 4)) (decide (G.Adj 3 4))
    (decide (G.Adj 1 5)) (decide (G.Adj 2 5)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5))

theorem anchored_model (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Anchored G) (tri : TriFree G) : G=model (encode G) := by
  have K := code_correct (decide (G.Adj 1 4)) (decide (G.Adj 2 4)) (decide (G.Adj 3 4))
    (decide (G.Adj 1 5)) (decide (G.Adj 2 5)) (decide (G.Adj 3 5)) (decide (G.Adj 4 5))
  have N1 := (a 1).2 (by decide)
  have N2 := (a 2).2 (by decide)
  have N3 := (a 3).2 (by decide)
  have neg12 := tri 0 1 2 N1 N2
  have neg13 := tri 0 1 3 N1 N3
  have neg23 := tri 0 2 3 N2 N3
  have one (u v : V) (lt : u.val<v.val) : G.Adj u v↔(model (encode G)).Adj u v := by
    fin_cases u <;> fin_cases v <;> norm_num at lt
    · change G.Adj 0 1 ↔ bit (encode G) 0 1=true
      rw [show bit (encode G) 0 1=true by rfl]
      exact iff_of_true N1 rfl
    · change G.Adj 0 2 ↔ bit (encode G) 0 2=true
      rw [show bit (encode G) 0 2=true by rfl]
      exact iff_of_true N2 rfl
    · change G.Adj 0 3 ↔ bit (encode G) 0 3=true
      rw [show bit (encode G) 0 3=true by rfl]
      exact iff_of_true N3 rfl
    · change G.Adj 0 4 ↔ bit (encode G) 0 4=true
      rw [show bit (encode G) 0 4=false by rfl]
      have z : ¬G.Adj 0 4 := fun h => (by decide : ¬(((4:V)=1)∨(4:V)=2∨(4:V)=3)) ((a 4).1 h)
      simp [z]
    · change G.Adj 0 5 ↔ bit (encode G) 0 5=true
      rw [show bit (encode G) 0 5=false by rfl]
      have z : ¬G.Adj 0 5 := fun h => (by decide : ¬(((5:V)=1)∨(5:V)=2∨(5:V)=3)) ((a 5).1 h)
      simp [z]
    · change G.Adj 1 2 ↔ bit (encode G) 1 2=true
      rw [show bit (encode G) 1 2=false by rfl]
      simp [neg12]
    · change G.Adj 1 3 ↔ bit (encode G) 1 3=true
      rw [show bit (encode G) 1 3=false by rfl]
      simp [neg13]
    · change G.Adj 1 4 ↔ bit (encode G) 1 4=true
      change G.Adj 1 4 ↔ (encode G).val.testBit 0=true
      have E : (encode G).val.testBit 0=decide (G.Adj 1 4) := K 0
      simp only [E,decide_eq_true_eq]
    · change G.Adj 1 5 ↔ bit (encode G) 1 5=true
      change G.Adj 1 5 ↔ (encode G).val.testBit 3=true
      have E : (encode G).val.testBit 3=decide (G.Adj 1 5) := K 3
      simp only [E,decide_eq_true_eq]
    · change G.Adj 2 3 ↔ bit (encode G) 2 3=true
      rw [show bit (encode G) 2 3=false by rfl]
      simp [neg23]
    · change G.Adj 2 4 ↔ bit (encode G) 2 4=true
      change G.Adj 2 4 ↔ (encode G).val.testBit 1=true
      have E : (encode G).val.testBit 1=decide (G.Adj 2 4) := K 1
      simp only [E,decide_eq_true_eq]
    · change G.Adj 2 5 ↔ bit (encode G) 2 5=true
      change G.Adj 2 5 ↔ (encode G).val.testBit 4=true
      have E : (encode G).val.testBit 4=decide (G.Adj 2 5) := K 4
      simp only [E,decide_eq_true_eq]
    · change G.Adj 3 4 ↔ bit (encode G) 3 4=true
      change G.Adj 3 4 ↔ (encode G).val.testBit 2=true
      have E : (encode G).val.testBit 2=decide (G.Adj 3 4) := K 2
      simp only [E,decide_eq_true_eq]
    · change G.Adj 3 5 ↔ bit (encode G) 3 5=true
      change G.Adj 3 5 ↔ (encode G).val.testBit 5=true
      have E : (encode G).val.testBit 5=decide (G.Adj 3 5) := K 5
      simp only [E,decide_eq_true_eq]
    · change G.Adj 4 5 ↔ bit (encode G) 4 5=true
      change G.Adj 4 5 ↔ (encode G).val.testBit 6=true
      have E : (encode G).val.testBit 6=decide (G.Adj 4 5) := K 6
      simp only [E,decide_eq_true_eq]

  ext u v
  rcases lt_trichotomy u.val v.val with h|h|h
  · exact one u v h
  · obtain rfl : u=v := Fin.ext h
    simp
  · rw [G.adj_comm,(model (encode G)).adj_comm]
    exact one v u h

private def perm0 : V→V := ![0,1,2,3,4,5]
private theorem inj0 : Function.Injective perm0 := by decide
private theorem check0 : ∀ a b : V,
    (model 62).Adj (perm0 a) (perm0 b)↔(model 62).Adj a b := by decide
private theorem iso0 : Nonempty (model 62 ≃g model 62) :=
  ⟨{toEquiv := Equiv.ofBijective perm0 ⟨inj0,Finite.surjective_of_injective inj0⟩,
    map_rel_iff' := check0 _ _}⟩

private def perm1 : V→V := ![0,2,1,3,4,5]
private theorem inj1 : Function.Injective perm1 := by decide
private theorem check1 : ∀ a b : V,
    (model 62).Adj (perm1 a) (perm1 b)↔(model 61).Adj a b := by decide
private theorem iso1 : Nonempty (model 61 ≃g model 62) :=
  ⟨{toEquiv := Equiv.ofBijective perm1 ⟨inj1,Finite.surjective_of_injective inj1⟩,
    map_rel_iff' := check1 _ _}⟩

private def perm2 : V→V := ![0,2,3,1,4,5]
private theorem inj2 : Function.Injective perm2 := by decide
private theorem check2 : ∀ a b : V,
    (model 62).Adj (perm2 a) (perm2 b)↔(model 59).Adj a b := by decide
private theorem iso2 : Nonempty (model 59 ≃g model 62) :=
  ⟨{toEquiv := Equiv.ofBijective perm2 ⟨inj2,Finite.surjective_of_injective inj2⟩,
    map_rel_iff' := check2 _ _}⟩

private def perm3 : V→V := ![0,1,2,3,5,4]
private theorem inj3 : Function.Injective perm3 := by decide
private theorem check3 : ∀ a b : V,
    (model 62).Adj (perm3 a) (perm3 b)↔(model 55).Adj a b := by decide
private theorem iso3 : Nonempty (model 55 ≃g model 62) :=
  ⟨{toEquiv := Equiv.ofBijective perm3 ⟨inj3,Finite.surjective_of_injective inj3⟩,
    map_rel_iff' := check3 _ _}⟩

private def perm4 : V→V := ![0,2,1,3,5,4]
private theorem inj4 : Function.Injective perm4 := by decide
private theorem check4 : ∀ a b : V,
    (model 62).Adj (perm4 a) (perm4 b)↔(model 47).Adj a b := by decide
private theorem iso4 : Nonempty (model 47 ≃g model 62) :=
  ⟨{toEquiv := Equiv.ofBijective perm4 ⟨inj4,Finite.surjective_of_injective inj4⟩,
    map_rel_iff' := check4 _ _}⟩

private def perm5 : V→V := ![0,2,3,1,5,4]
private theorem inj5 : Function.Injective perm5 := by decide
private theorem check5 : ∀ a b : V,
    (model 62).Adj (perm5 a) (perm5 b)↔(model 31).Adj a b := by decide
private theorem iso5 : Nonempty (model 31 ≃g model 62) :=
  ⟨{toEquiv := Equiv.ofBijective perm5 ⟨inj5,Finite.surjective_of_injective inj5⟩,
    map_rel_iff' := check5 _ _}⟩


theorem valid_board_is_k33_minus_edge (w : Word) (h : Good w) :
    Nonempty (model w ≃g model 62) := by
  rcases (board_exact w).1 h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact iso0
  · exact iso1
  · exact iso2
  · exact iso3
  · exact iso4
  · exact iso5

theorem has_anchoring (H : SimpleGraph V) [DecidableRel H.Adj] (d : ∃ o,H.degree o=3) :
    ∃ P : Equiv.Perm V, Anchored (H.comap P) := by
  obtain ⟨o,o3⟩ := d
  have nz : (H.neighborFinset o).card=3 := (H.card_neighborFinset_eq_degree o).trans o3
  obtain ⟨x,y,z,xy,xz,yz,nei⟩ := Finset.card_eq_three.mp nz
  have member (k : V) : H.Adj o k ↔ k=x∨k=y∨k=z := by
    rw [←H.mem_neighborFinset,nei]
    simp
  have ox : o≠x := ((member x).2 (by simp)).ne
  have oy : o≠y := ((member y).2 (by simp)).ne
  have oz : o≠z := ((member z).2 (by simp)).ne
  let f : Fin 4→V := ![0,1,2,3]
  let g : Fin 4→V := ![o,x,y,z]
  have fi : Function.Injective f := by decide +revert
  have gi : Function.Injective g := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [g,ne_comm]
  obtain ⟨P,hP⟩ := CubicAttachment.ThirteenPort.Normalize.perm_extends f g fi gi
  refine ⟨P,?_⟩
  intro i
  have p0 : P 0=o := hP 0
  have p1 : P 1=x := hP 1
  have p2 : P 2=y := hP 2
  have p3 : P 3=z := hP 3
  change H.Adj (P 0) (P i) ↔ _
  rw [p0,member,←p1,←p2,←p3]
  simp only [P.injective.eq_iff]

theorem six_tri_edge_eight (H : SimpleGraph V) [DecidableRel H.Adj]
    (deg : ∀ a,H.degree a≤3) (edges : H.edgeFinset.card=8) (tri : TriFree H) :
    Nonempty (H ≃g model 62) := by
  have sum : (∑ a,H.degree a)=16 := by rw [H.sum_degrees_eq_twice_card_edges,edges]
  have d : ∃ o,H.degree o=3 := by
    by_contra! h
    have B : (∑ a,H.degree a)≤∑ _a : V,(2:ℕ) :=
      sum_le_sum fun a _=>by have x := deg a; have y := h a; omega
    rw [sum] at B
    norm_num at B
  obtain ⟨P,anchor⟩ := has_anchoring H d
  let Q := H.comap P
  let back : Q ≃g H := SimpleGraph.Iso.comap P H
  have Qtri : TriFree Q := fun a b c=>tri (P a) (P b) (P c)
  have Qdeg (a : V) : Q.degree a=H.degree (P a) := (back.degree_eq a).symm
  have Qsum : (∑ a,Q.degree a)=16 := by
    calc
      (∑ a,Q.degree a)=(∑ a,H.degree (P a)) := sum_congr rfl fun a _=>Qdeg a
      _=(∑ a,H.degree a) := Equiv.sum_comp P (fun a : V => H.degree a)
      _=16 := sum
  have E := anchored_model Q anchor Qtri
  let dIso : Q ≃g model (encode Q) :=
    { toEquiv := Equiv.refl V
      map_rel_iff' := fun {a b} => (Iff.of_eq (congrArg (fun Z : SimpleGraph V=>Z.Adj a b) E)).symm }
  have mDeg (a : V) : (model (encode Q)).degree a=Q.degree a := dIso.degree_eq a
  have good : Good (encode Q) := by
    refine ⟨?_,?_,?_⟩
    · intro a
      rw [mDeg,Qdeg]
      exact deg _
    · simp_rw [mDeg]
      exact Qsum
    · intro a b c ab ac bc
      exact Qtri a b c (dIso.map_rel_iff.mp ab) (dIso.map_rel_iff.mp ac) (dIso.map_rel_iff.mp bc)
  obtain ⟨f⟩ := valid_board_is_k33_minus_edge (encode Q) good
  exact ⟨back.symm.trans (dIso.trans f)⟩

theorem triangle_free_eight_edges_six {X : Type*} [Fintype X] [DecidableEq X]
    (H : SimpleGraph X) [DecidableRel H.Adj] (size : Fintype.card X=6)
    (deg : ∀ a,H.degree a≤3) (edges : H.edgeFinset.card=8)
    (tri : ∀ a b c,H.Adj a b→H.Adj a c→¬H.Adj b c) :
    Nonempty (H ≃g model 62) := by
  let P : V≃X := (Fintype.equivFinOfCardEq size).symm
  let Q : SimpleGraph V := H.comap P
  let back : Q≃g H := SimpleGraph.Iso.comap P H
  have qdeg (a : V) : Q.degree a=H.degree (P a) := (back.degree_eq a).symm
  have tsum : (∑ a,Q.degree a)=(∑ a,H.degree a) := by
    calc
      (∑ a,Q.degree a)=(∑ a,H.degree (P a)) := sum_congr rfl fun a _=>qdeg a
      _=_ := Equiv.sum_comp P (fun a : X => H.degree a)
  have qe : Q.edgeFinset.card=8 := by
    rw [Q.sum_degrees_eq_twice_card_edges,H.sum_degrees_eq_twice_card_edges,edges] at tsum
    omega
  obtain ⟨f⟩ := six_tri_edge_eight Q (fun a=>by rw [qdeg]; exact deg _) qe
    (fun a b c=>tri (P a) (P b) (P c))
  exact ⟨back.symm.trans f⟩

#print axioms triangle_free_eight_edges_six
#print axioms six_tri_edge_eight
end CubicAttachment.SixTwoExit
