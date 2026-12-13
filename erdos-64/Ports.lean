import Ears

/-!
Numerical restrictions on the shortest cycle longer than 512. The gap
induction checks arbitrary lists of groups, including the case of one
mixed group. The passage from graph incidences to FirstCount is on paper.
-/

namespace Erdos64.ClawFree

/-- A path with b edges returns to the rim at shorter distance d.
The complementary cycle cannot be strictly between 512 and n. -/
theorem first_distance (n d b : ℕ) (hn : 512 < n) (hd : 2*d ≤ n)
    (hb : 1 ≤ b) (h1 : permitted (d+b)) (h2 : permitted (n-d+b))
    (hmin : 512 < n-d+b → n ≤ n-d+b) :
    d ≤ b ∨ 257 ≤ d+b := by
  by_cases h : d ≤ b
  · exact Or.inl h
  have g : n-d+b ≤ 2^9 := by omega
  have := (gap h2 g).1
  have := h1 9
  omega

/-- The two crossing paths have a+b off-rim edges in total, denoted u.
A near crossing is a pentagon using one path of each kind. -/
theorem near_crossing (n δ s u : ℕ) (hn : n = 512+δ) (hs : 2 ≤ s)
    (hu : 2 ≤ u) (hv : u ≤ 4) (hr : s ≤ δ+3) (ha : permitted (s+u))
    (hb : permitted (n-s+u)) (hmin : 512 < n-s+u → n ≤ n-s+u) :
    s = 2 ∧ u = 3 := by
  have le : s ≤ u := by
    by_contra! h
    have := (gap (k := 9) hb (by omega)).1
    omega
  have hx := short_of_permitted (by omega) (by omega) ha
  unfold short at hx
  omega

/-- Distances across two nearly antipodal steps are small. -/
theorem folded_distance (δ d b : ℕ) (hs : δ ≤ 170)
    (h : d ≤ δ+6) (hd : 0 < d) (hb : b = 4 ∨ b = 5)
    (h1 : d ≤ b ∨ 257 ≤ d+b) (h2 : permitted (d+b)) :
    (b = 4 ∧ d = 1) ∨ (b = 5 ∧ (d = 4 ∨ d = 5) ∧ ¬ permitted (d+8)) := by
  have hx := short_of_permitted (by omega) (by omega) h2
  unfold short at hx
  rcases hb with rfl | rfl
  · exact Or.inl ⟨rfl, by omega⟩
  · refine Or.inr ⟨rfl,by omega,?_⟩
    intro h3
    have hy := short_of_permitted (by omega) (by omega) h3
    unfold short at hy
    omega

/-- A group at a fixed coordinate has a chord, a two-edge path, or both. -/
def weight (w : ℕ) : Prop := w = 14 ∨ w = 10 ∨ w = 24
def containsLength (w b : ℕ) : Prop :=
  (b = 1 ∧ w ≠ 10) ∨ (b = 2 ∧ w ≠ 14)

def Link (u v g : ℕ) : Prop :=
  2 ≤ g ∧ ∀ a b, containsLength u a → containsLength v b → permitted (g+a+b)

/-- A gap of two or three produces a pentagon. All larger feasible
gaps pay for one such small gap. -/
theorem link_charge {u v g : ℕ} (a : weight u) (b : weight v) (h : Link u v g) :
    (g ≤ 3 ∧ u+v ≤ 8*g+8) ∨ (4 ≤ g ∧ u+v+8 ≤ 8*g) := by
  obtain ⟨hl,hh⟩ := h
  unfold weight at a b
  by_cases large : 7 ≤ g
  · omega
  have f (i j : ℕ) (hi : containsLength u i) (hj : containsLength v j) :
      g+i+j = 5 ∨ g+i+j = 9 ∨ g+i+j = 10 := by
    have := hh i j hi hj
    unfold containsLength at hi hj
    exact short_of_permitted (by omega) (by omega) this
  have f11 (h1 : u ≠ 10) (h2 : v ≠ 10) :=
    f 1 1 (.inl ⟨rfl,h1⟩) (.inl ⟨rfl,h2⟩)
  have f12 (h1 : u ≠ 10) (h2 : v ≠ 14) :=
    f 1 2 (.inl ⟨rfl,h1⟩) (.inr ⟨rfl,h2⟩)
  have f21 (h1 : u ≠ 14) (h2 : v ≠ 10) :=
    f 2 1 (.inr ⟨rfl,h1⟩) (.inl ⟨rfl,h2⟩)
  have f22 (h1 : u ≠ 14) (h2 : v ≠ 14) :=
    f 2 2 (.inr ⟨rfl,h1⟩) (.inr ⟨rfl,h2⟩)
  clear f hh
  rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl <;> omega

/-- First coordinate and weight, last coordinate and weight, total
weight and most recent gap. A singleton has a dummy previous gap 4. -/
inductive Row : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | one (x u : ℕ) (hu : weight u) : Row x u x u u 4
  | step {x u y v t r w g : ℕ} (prev : Row x u y v t r)
      (hw : weight w) (link : Link v w g) (sep : 4 ≤ r ∨ 4 ≤ g) :
      Row x u (y+g) w (t+w) g

theorem row_sum {x u y v t r : ℕ} (h : Row x u y v t r) :
    weight u ∧ weight v ∧
    2*t+8*x ≤ 8*y+u+v+8 ∧ (4 ≤ r → 2*t+8*x ≤ 8*y+u+v) := by
  induction h with
  | one hu => exact ⟨hu,hu,by omega,by omega⟩
  | step prev hw link sep ih =>
    have := link_charge ih.2.1 hw link
    exact ⟨ih.1,hw,by omega,by omega⟩

/-- Coordinates are translated by -255. A chord must lie in the
smaller interval [1,δ+1]. -/
def EarClass (δ t : ℕ) : Prop :=
  t = 0 ∨ ∃ x u y v r, Row x u y v t r ∧ y ≤ δ+2 ∧
    (u ≠ 10 → 1 ≤ x) ∧ (v ≠ 10 → y ≤ δ+1)

theorem class_charge {δ t : ℕ} (h : EarClass δ t) : t ≤ 4*δ+28 := by
  rcases h with rfl | ⟨x,u,y,v,r,hr,hy,hx,hv⟩
  · omega
  obtain ⟨a,b,c,_⟩ := row_sum hr
  unfold weight at a b
  omega

/-- Counts of chords c, outside vertices with two, one or zero rim
neighbours (t,s,z), and short and balanced edges between singles (a,b).
For longer cycles the circumference bound already suffices. -/
def FirstCount (n m : ℕ) : Prop :=
  1024 < n ∨ ∃ δ c t s z a b u v : ℕ,
    n = 512+δ ∧ 0 < δ ∧ δ ≤ 170 ∧
    n = 2*c+2*t+s ∧ m = n+t+s+z ∧
    EarClass δ u ∧ EarClass δ v ∧ u+v = 14*c+10*t ∧
    2*s ≤ 2*(a+b)+t+3*z ∧ 4*(a+b) ≤ 3*s ∧
    3*a ≤ n ∧ (δ ≤ 58 → b+2*c+2*t ≤ 4*δ+22)

theorem port_bound {n m : ℕ} (h : FirstCount n m) (circ : 7*n < 6*m) :
    1150 ≤ m := by
  rcases h with large | ⟨δ,c,t,s,z,a,b,u,v,hn,hp,hd,hs,hm,hu,hv,he,hz,h4,h3,hb⟩
  · omega
  have wu := class_charge hu
  have wv := class_charge hv
  have hw : 14*c + 10*t ≤ 8*δ + 56 := by omega
  by_cases small : δ ≤ 58
  · have := hb small
    have low : 22*512 ≤ 9*m + 2*δ + 132 + 18*c + 12*t := by omega
    omega
  · have low : 13*512 + 5*δ ≤ 6*m + 56 := by omega
    omega

#print axioms first_distance
#print axioms near_crossing
#print axioms folded_distance
#print axioms link_charge
#print axioms row_sum
#print axioms class_charge
#print axioms port_bound
end Erdos64.ClawFree
