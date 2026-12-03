import BridgeSplitCells
import BridgePortWeight

/-! Equality in the bridge-order bound fixes the possible cell sizes and exits. -/
namespace CubicAttachment.BridgeWeight
open Finset SimpleGraph CubicLocalCut
open scoped Sym2
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

private theorem member_le_sum {T : Type*} (w : T→ℕ) {l : List T} {a : T} (mem : a∈l) :
    w a≤(l.map w).sum := by
  induction l with
  | nil => simp at mem
  | cons b t ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · simp
    · have z := ih h
      simp only [List.map_cons,List.sum_cons]
      omega

private theorem two_le_sum {T : Type*} (w : T→ℕ) {l : List T} {a b : T}
    (ha : a∈l) (hb : b∈l) (ne : a≠b) :
    w a+w b≤(l.map w).sum := by
  induction l with
  | nil => simp at ha
  | cons c t ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ha with rfl|aT <;> rcases List.mem_cons.mp hb with rfl|bT
    · exact False.elim (ne rfl)
    · have z := member_le_sum w bT; omega
    · have z := member_le_sum w aT; omega
    · have z := ih aT bT; omega

private theorem sum_affine {T : Type*} (l : List T) (s d : T→ℕ) (m b : ℕ)
    (h : ∀ t∈l,b≤s t+m*d t) :
    (l.map (fun t=>s t+m*d t-b)).sum+b*l.length=(l.map s).sum+m*(l.map d).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have bre := h a List.mem_cons_self
    have i := ih (fun u hu=>h u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

private theorem sum_indicator {T : Type*} (l : List T) (f : T→ℕ)
    (r : ℕ) (P : T→Prop) [DecidablePred P]
    (h : ∀ x∈l,f x=if P x then r else 0) :
    (l.map f).sum=r*l.countP (fun x=>decide (P x)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hA := h a List.mem_cons_self
    have z := ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    by_cases hp : P a <;> simp [hA,hp,z,Nat.mul_add,Nat.add_comm]

private theorem sum_odd_mod {T : Type*} (l : List T) (f : T→ℕ)
    (h : ∀ a∈l,f a%2=1) : (l.map f).sum%2=l.length%2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have e := h a List.mem_cons_self
    have i := ih (fun a ha=>h a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
open CubicLocalCut

def ProfileOK (minimum : ℕ) (B : Finset V) : Prop :=
  (crossing G B=1 ∧ B.card=minimum) ∨ (crossing G B=2 ∧ B.card=6) ∨
  (crossing G B=3 ∧ B.card=1)

theorem planar_optimal_cells (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    (plane : PlanarTheorem.HasIndependentEdgeDrawing G)
    {A : Finset V} (one : crossing G A=1) {E : Finset (Sym2 V)}
    (marked : ∀ e∈E,Marked G A e) (order : A.card=9+5*E.card+E.card%2) :
    ∃ C : Cells G A E, (∀ B∈C.pieces, ProfileOK G 9 B) ∧
      C.pieces.countP (fun B=>decide (crossing G B=2))=E.card%2 := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨C⟩ := split_cells G hA (by omega) marked
  let D (B : Finset V) := B.card+4*crossing G B-13
  have base (B) (h : B∈C.pieces) : 13≤B.card+4*crossing G B :=
    planar_port_weight G cub tri plane (C.positive B h).1 (C.positive B h).2
  have total : (C.pieces.map D).sum=E.card%2 := by
    have S := sum_affine C.pieces Finset.card (crossing G) 4 13 base
    rw [C.length_eq,C.size_sum,C.port_sum,one,order] at S
    dsimp [D]
    omega
  have profile (B : Finset V) (h : B∈C.pieces) : ProfileOK G 9 B := by
    have d := member_le_sum D h
    rw [total] at d
    dsimp [D] at d
    have w := base B h
    have a := card_pos.mpr (C.positive B h).1
    have p := (C.positive B h).2
    have mod := crossing_parity G cub B
    by_cases h1 : crossing G B=1
    · exact Or.inl ⟨h1,by omega⟩
    · by_cases h2 : crossing G B=2
      · have l := CubicExtremalCut.two_exits_needs_six G cub tri (C.positive B h).1 h2
        exact Or.inr (Or.inl ⟨h2,by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega,by omega⟩)
  refine ⟨C,profile,?_⟩
  have n := sum_indicator C.pieces D 1 (fun B=>crossing G B=2) (by
    intro B hb
    rcases profile B hb with h|h|h <;> simp [D,h.1,h.2])
  omega

theorem unrestricted_optimal_cells (cub : ∀ x,G.degree x=3)
    (tri : ∀ a b c,G.Adj a b→G.Adj a c→¬G.Adj b c)
    {A : Finset V} (one : crossing G A=1) {E : Finset (Sym2 V)}
    (marked : ∀ e∈E,Marked G A e) (order : A.card=7+4*E.card+2*(E.card%2)) :
    ∃ C : Cells G A E, (∀ B∈C.pieces, ProfileOK G 7 B) ∧
      C.pieces.countP (fun B=>decide (crossing G B=2))=E.card%2 := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨C⟩ := split_cells G hA (by omega) marked
  let D (B : Finset V) := B.card+3*crossing G B-10
  have ub (B) (h : B∈C.pieces) : 10+2*(1-crossing G B%2)≤B.card+3*crossing G B :=
    unrestricted_port_weight G cub tri (C.positive B h).1 (C.positive B h).2
  have base (B) (h : B∈C.pieces) : 10≤B.card+3*crossing G B := by have e:=ub B h; omega
  have total : (C.pieces.map D).sum=2*(E.card%2) := by
    have S := sum_affine C.pieces Finset.card (crossing G) 3 10 base
    rw [C.length_eq,C.size_sum,C.port_sum,one,order] at S
    dsimp [D]
    omega
  have d_range (B : Finset V) (h : B∈C.pieces) : 1≤crossing G B ∧ crossing G B≤3 := by
    have a := card_pos.mpr (C.positive B h).1
    have p := (C.positive B h).2
    have d := member_le_sum D h
    rw [total] at d
    dsimp [D] at d
    omega
  have exceptional (odd : E.card%2=1) : ∃ B∈C.pieces,crossing G B=2 := by
    by_contra! hn
    have S := sum_odd_mod C.pieces (crossing G) (fun B hb=>by
      have r := d_range B hb
      have e := hn B hb
      omega)
    rw [C.port_sum,C.length_eq,one] at S
    omega
  have zero (B : Finset V) (h : B∈C.pieces) (notTwo : crossing G B≠2) : D B=0 := by
    by_cases even : E.card%2=0
    · have d := member_le_sum D h
      rw [total] at d
      omega
    · obtain ⟨Q,q,q2⟩ := exceptional (by omega)
      have ne : B≠Q := fun e=>notTwo (e.symm ▸ q2)
      have qc := CubicExtremalCut.two_exits_needs_six G cub tri (C.positive Q q).1 q2
      have lower : 2≤D Q := by dsimp [D]; omega
      have twice := two_le_sum D h q ne
      rw [total] at twice
      omega
  have profile (B : Finset V) (h : B∈C.pieces) : ProfileOK G 7 B := by
    have r := d_range B h
    by_cases h2 : crossing G B=2
    · have lower := CubicExtremalCut.two_exits_needs_six G cub tri (C.positive B h).1 h2
      have lim := member_le_sum D h
      rw [total] at lim
      dsimp [D] at lim
      exact Or.inr (Or.inl ⟨h2,by omega⟩)
    · have e := zero B h h2
      have b := base B h
      dsimp [D] at e
      by_cases h1 : crossing G B=1
      · exact Or.inl ⟨h1,by omega⟩
      · exact Or.inr (Or.inr ⟨by omega,by omega⟩)
  refine ⟨C,profile,?_⟩
  have n := sum_indicator C.pieces D 2 (fun B=>crossing G B=2) (by
    intro B hb
    rcases profile B hb with h|h|h <;> simp [D,h.1,h.2])
  omega

#print axioms planar_optimal_cells
#print axioms unrestricted_optimal_cells
end CubicAttachment.BridgeWeight
