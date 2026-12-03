import TwentyOneTwoBridgeCells
import ThreeCellLinking

/-! Canonical ordering of the cells and unique placement of the three links. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph CubicLocalCut CubicExtremalCut ThreeCell
open scoped Sym2
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

structure Partition (A a b c : Finset V) : Prop where
  cover : A=a∪b∪c
  ab : Disjoint a b
  ac : Disjoint a c
  bc : Disjoint b c

def Serial (A a b c : Finset V) : Prop :=
  CellTag G 0 a ∧ CellTag G 2 b ∧ CellTag G 2 c ∧
  nlinks G a b=1 ∧ nlinks G a c=0 ∧ nlinks G b c=1 ∧ nlinks G c (univ\A)=1

def Forked (A a b c : Finset V) : Prop :=
  CellTag G 0 a ∧ CellTag G 1 b ∧ CellTag G 3 c ∧
  nlinks G a b=0 ∧ nlinks G a c=1 ∧ nlinks G b c=1 ∧ nlinks G c (univ\A)=1

theorem twenty_one_two_bridge_links (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (one : crossing G A=1) (size : A.card=21) {E : Finset (Sym2 V)}
    (marks : ∀ e∈E,Marked G A e) (two : E.card=2) :
    ∃ a b c : Finset V,Partition A a b c ∧ (Serial G A a b c ∨ Forked G A a b c) := by
  obtain ⟨C,a,b,c,per,kinds⟩ := twenty_one_two_bridge_cells G cub tri plane one size marks two
  have conn := (twenty_one_two_bridge_decomposition G cub tri plane one size marks two).1
  have cover : A=a∪b∪c := by
    ext x
    rw [C.cover]
    simp only [mem_union]
    constructor
    · rintro ⟨T,mem,h⟩
      rcases (show T=a ∨ T=b ∨ T=c by simpa using per.mem_iff.mp mem) with rfl|rfl|rfl
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((p|p)|p)
      · exact ⟨a,per.mem_iff.mpr (by simp),p⟩
      · exact ⟨b,per.mem_iff.mpr (by simp),p⟩
      · exact ⟨c,per.mem_iff.mpr (by simp),p⟩
  have d : [a,b,c].Pairwise Disjoint := (per.pairwise_iff (fun {_ _} e=>e.symm)).mp C.disjoint
  have dAB : Disjoint a b := (List.pairwise_cons.mp d).1 b (by simp)
  have dAC : Disjoint a c := (List.pairwise_cons.mp d).1 c (by simp)
  have dBC : Disjoint b c := (List.pairwise_cons.mp (List.pairwise_cons.mp d).2).1 c (by simp)
  have ne (T : Finset V) (m : T∈[a,b,c]) : T.Nonempty := (C.positive T (per.mem_iff.mpr m)).1
  have ha := kinds.elim And.left And.left
  have hpattern : (crossing G b=2 ∧ crossing G c=2) ∨ (crossing G b=1 ∧ crossing G c=3) := by
    rcases kinds with k|k
    · exact Or.inl ⟨k.2.1.1,k.2.2.1⟩
    · exact Or.inr ⟨k.2.1.1,k.2.2.1⟩
  have links := links_classification G cover dAB dAC dBC (ne a (by simp)) (ne b (by simp))
    (ne c (by simp)) conn one ha.1 hpattern
  rcases kinds with serial|forked
  · rcases links with ⟨_,this⟩|⟨bad,_⟩
    · rcases this with h|h
      · exact ⟨a,b,c,⟨cover,dAB,dAC,dBC⟩,Or.inl ⟨ha,serial.2.1,serial.2.2,h⟩⟩
      · have alt : A=a∪c∪b := by rw [cover]; ac_rfl
        exact ⟨a,c,b,⟨alt,dAC,dAB,dBC.symm⟩,Or.inl
          ⟨ha,serial.2.2,serial.2.1,h.2.1,h.1,(nlinks_symm G b c).trans h.2.2.1,h.2.2.2⟩⟩
    · have x : crossing G b=2 := serial.2.1.1
      omega
  · rcases links with ⟨bad,_⟩|⟨_,h⟩
    · have x : crossing G b=1 := forked.2.1.1
      omega
    · exact ⟨a,b,c,⟨cover,dAB,dAC,dBC⟩,Or.inr ⟨ha,forked.2.1,forked.2.2,h⟩⟩

#print axioms twenty_one_two_bridge_links
end CubicAttachment.BridgeWeight
