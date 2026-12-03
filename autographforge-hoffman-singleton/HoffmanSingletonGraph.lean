import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic

open Finset Matrix SimpleGraph
namespace HoffmanSingleton
set_option maxHeartbeats 0
set_option maxRecDepth 20000

abbrev Vertex := Fin 50

def side (u : Vertex) : ℕ := u.val/25
def row (u : Vertex) : ℕ := u.val/5%5
def col (u : Vertex) : ℕ := u.val%5

def within (s d : ℕ) (u v : Vertex) : Bool :=
  decide (side u=s) && decide (side v=s) && decide (row u=row v) &&
    (decide ((col u+d)%5=col v) || decide ((col v+d)%5=col u))

def cross (u v : Vertex) : Bool :=
  decide (side u=0 ∧ side v=1 ∧ (col u+row u*row v)%5=col v)

/-- Robertson's pentagon/pentagram description, in zero-based coordinates. -/
def edge (u v : Vertex) : Bool :=
  within 0 1 u v || within 1 2 u v || cross u v || cross v u

theorem within_symm (s d : ℕ) (u v : Vertex) : within s d u v=within s d v u := by
  unfold within
  have eq : decide (row v=row u)=decide (row u=row v) := by
    by_cases h : row v=row u
    · simp [h]
    · simp [h, Ne.symm h]
  rw [eq]
  ac_rfl

theorem edge_symm (u v : Vertex) : edge u v=edge v u := by
  simp only [edge,within_symm 0 1 v u,within_symm 1 2 v u]
  ac_rfl

theorem edge_loopless : ∀ u : Vertex,edge u u=false := by decide +kernel

def graph : SimpleGraph Vertex where
  Adj u v := edge u v=true
  symm := by
    constructor
    intro u v h
    rw [edge_symm v u]
    exact h
  loopless := by
    constructor
    intro u h
    change edge u u=true at h
    rw [edge_loopless u] at h
    contradiction

instance : DecidableRel graph.Adj := fun _ _=>inferInstanceAs (Decidable (_ = true))

def common (u v : Vertex) : ℕ :=
  (univ.filter (fun w : Vertex=>edge u w && edge v w)).card

def expected (u v : Vertex) : ℕ := if u=v then 7 else if edge u v then 0 else 1

def index (k : Fin 10) (i : Fin 5) : Vertex :=
  ⟨5*k.val+i.val,by have := k.isLt; have := i.isLt; omega⟩

theorem all_blocks (p : Vertex→Prop) (h : ∀ k i,p (index k i)) (u : Vertex) : p u := by
  let k : Fin 10 := ⟨u.val/5,by have := u.isLt; omega⟩
  let i : Fin 5 := ⟨u.val%5,Nat.mod_lt _ (by decide)⟩
  have eq : index k i=u := by apply Fin.ext; change 5*(u.val/5)+u.val%5=u.val; omega
  rw [←eq]; exact h k i

end HoffmanSingleton
