import ThirteenBoardInputs

/-! A checked row-to-model isomorphism for the thirteen-vertex search. -/
namespace CubicAttachment.ThirteenPort.Normalize
open SimpleGraph

structure Binding where
  board : Array Nat
  perm : Array Nat
  deriving Inhabited

def Binding.raw (B : Binding) (a b : V) : Bool := B.board[a.val]!.testBit b.val

def Binding.bit (B : Binding) (a b : V) : Bool :=
  (B.raw a b && B.raw b a) && decide (a≠b)

def Binding.graph (B : Binding) : SimpleGraph V where
  Adj a b := B.bit a b=true
  symm := ⟨by intro a b h; simpa [Binding.bit,Bool.and_comm,ne_comm] using h⟩
  loopless := ⟨by intro a; simp [Binding.bit]⟩

instance (B : Binding) : DecidableRel B.graph.Adj :=
  fun a b => inferInstanceAs (Decidable (B.bit a b=true))

def Binding.map (B : Binding) (a : V) : V :=
  ⟨B.perm[a.val]!%13,Nat.mod_lt _ (by decide)⟩

def Binding.Good (c : Fin 3) (B : Binding) (J : SimpleGraph V) [DecidableRel J.Adj]
    (o : Origin) : Prop :=
  Fixed B.graph c ∧ PortAnchored B.graph ∧
  (match o with | .excluded f => flags B.graph=f | _ => False) ∧
  (∀ a b : V,B.map a=B.map b→a=b) ∧
  (∀ a b : V,J.Adj (B.map a) (B.map b)↔B.graph.Adj a b)

instance (c : Fin 3) (B : Binding) (J : SimpleGraph V) [DecidableRel J.Adj] (o : Origin) :
    Decidable (B.Good c J o) := by
  cases o <;> unfold Binding.Good Fixed PortAnchored <;> infer_instance

theorem Binding.iso_of_flags (B : Binding) (H J : SimpleGraph V)
    [DecidableRel H.Adj] [DecidableRel J.Adj] {c : Fin 3} {f : List Bool}
    (fx : Fixed H c) (hp : PortAnchored H) (eq : flags H=f)
    (good : B.Good c J (.excluded f)) : Nonempty (H ≃g J) := by
  obtain ⟨fx',hp',eq',inj,adj⟩ := good
  have E := anchored_adj_eq H B.graph fx fx' hp hp' (eq.trans eq'.symm)
  subst H
  let e := Equiv.ofBijective B.map ⟨inj,Finite.surjective_of_injective inj⟩
  exact ⟨{ toEquiv := e, map_rel_iff' := fun {a b} => adj a b }⟩

#print axioms Binding.iso_of_flags
end CubicAttachment.ThirteenPort.Normalize
