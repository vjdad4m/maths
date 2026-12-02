import BridgePortWeight
import MarkedInternalBridges

/-! General lower bounds for the order of a piece with a given number of internal bridges. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 6000000

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem region_weights (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {A : Finset V} (has : A.Nonempty) (pos : 0<crossing G A)
    {E : Finset (Sym2 V)} (marks : ∀ e∈E,Marked G A e) :
    (PlanarTheorem.HasIndependentEdgeDrawing G →
      13+5*E.card≤A.card+4*crossing G A) ∧
    (10+4*E.card+2*(1-(crossing G A+E.card)%2)≤A.card+3*crossing G A) := by
  have induction_step (n : ℕ) : ∀ {A : Finset V} {E : Finset (Sym2 V)},
      E.card=n→A.Nonempty→0<crossing G A→(∀ e∈E,Marked G A e)→
      (PlanarTheorem.HasIndependentEdgeDrawing G →
        13+5*E.card≤A.card+4*crossing G A) ∧
      (10+4*E.card+2*(1-(crossing G A+E.card)%2)≤A.card+3*crossing G A) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A E size has pos marks
      by_cases h : E.Nonempty
      · obtain ⟨e,he⟩ := h
        obtain ⟨u,v,uv,br,rfl⟩ := marks e he
        obtain ⟨B⟩ := split G uv br
        obtain ⟨pL,pR,ports⟩ := crossing_split G B
        obtain ⟨L,R,eqCount,mL,mR⟩ := divide_marked G B marks he
        have sz := card_sdiff_add_card_eq_card B.sub
        have ML := ih L.card (by omega) rfl ⟨u.val,B.xLeft⟩ pL mL
        have MR := ih R.card (by omega) rfl ⟨v.val,B.yRight⟩ pR mR
        constructor
        · intro plane
          have l := ML.1 plane
          have r := MR.1 plane
          omega
        · have l := ML.2
          have r := MR.2
          omega
      · have h0 : E=∅ := not_nonempty_iff_eq_empty.mp h
        subst E
        constructor
        · intro plane
          simpa using planar_port_weight G cub tri plane has pos
        · simpa using unrestricted_port_weight G cub tri has pos
  exact induction_step E.card rfl has pos marks

private theorem single_exit_nonempty {A : Finset V} (one : crossing G A=1) : A.Nonempty := by
  by_contra h
  have e := not_nonempty_iff_eq_empty.mp h
  subst A
  simp [crossing] at one

theorem planar_min_vertices (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (one : crossing G A=1)
    {E : Finset (Sym2 V)} (marks : ∀ e∈E,Marked G A e) :
    9+5*E.card+E.card%2≤A.card := by
  have h := (region_weights G cub tri (single_exit_nonempty G one) (by omega) marks).1 plane
  have p := crossing_parity G cub A
  rw [one] at h p
  omega

theorem unrestricted_min_vertices (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {A : Finset V} (one : crossing G A=1)
    {E : Finset (Sym2 V)} (marks : ∀ e∈E,Marked G A e) :
    7+4*E.card+2*(E.card%2)≤A.card := by
  have h := (region_weights G cub tri (single_exit_nonempty G one) (by omega) marks).2
  rw [one] at h
  omega

#print axioms region_weights
#print axioms planar_min_vertices
#print axioms unrestricted_min_vertices
end CubicAttachment.BridgeWeight
