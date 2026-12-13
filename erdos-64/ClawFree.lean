import Mathlib.Tactic.Linarith

/-!
# Length, branching and numerical implications of the breadth-first argument in ClawFree.md

These lemmas are conditional on the combinatorial inputs. They do not formalize the graph
decomposition, the tree geometry, or the triangle expansion.
-/

namespace Erdos64.ClawFree

/-- All lengths up to 16 left by the triangle expansion test. -/
def short (x : ℕ) : Prop := x = 5 ∨ x = 9 ∨ x = 10

/-- A cycle in the contracted graph cannot lift to a power of two. -/
def permitted (m : ℕ) : Prop := ∀ j : ℕ, 2*m ≤ 2^j → 3*m < 2^j

theorem short_of_permitted {m : ℕ} (hm : 3 ≤ m) (hu : m ≤ 16)
    (hp : permitted m) : short m := by
  have h3 : 2*m ≤ 8 → 3*m < 8 := hp 3
  have h4 : 2*m ≤ 16 → 3*m < 16 := hp 4
  have h5 : 2*m ≤ 32 → 3*m < 32 := hp 5
  unfold short
  omega

/-- The cycle lengths obtained by changing turns one by one in a ring
of pentagons cannot all be permitted. No bound on ring length is used. -/
theorem ring (r : ℕ) (f : ℕ → ℕ) (hs : 4 ≤ f 0) (h0 : f 0 ≤ 3*r)
    (hr : 4*r ≤ f r) (step : ∀ i < r, f (i+1) ≤ f i + 3)
    (h : ∀ i ≤ r, permitted (f i)) : False := by
  have hex : ∃ j : ℕ, 2*f 0 ≤ 2^j := ⟨_, Nat.lt_two_pow_self.le⟩
  let j := Nat.find hex
  have lower : 2*f 0 ≤ 2^j := Nat.find_spec hex
  have upper : 2^j < 4*f 0 := by
    have hj : 0 < j := by
      by_contra! hle
      rw [show j = 0 by omega, pow_zero] at lower
      omega
    have hp : ¬ 2*f 0 ≤ 2^(j-1) := Nat.find_min hex (show j-1 < j by omega)
    rw [show j = (j-1).succ by omega, Nat.pow_succ]
    omega
  have start := h 0 (Nat.zero_le r) j lower
  have h4 : 2*f 0 ≤ 8 → 3*f 0 < 8 := h 0 (Nat.zero_le r) 3
  have bounds : ∀ i ≤ r, 3*f i < 2^j := by
    intro i hi
    induction i with
    | zero => exact start
    | succ i ih =>
      have := ih (by omega)
      have := step i hi
      apply h (i+1) hi j
      omega
  have := bounds r (le_refl r)
  omega

/-- First differing position in binary encodings of two continuations. -/
def diverge (x y : ℕ → Bool) (k : ℕ) : Prop :=
  (∀ i < k, x i = y i) ∧ x k ≠ y k

private theorem prefix_min {x y z : ℕ → Bool} {a b c : ℕ}
    (h : diverge x y a) (g : diverge x z b) (f : diverge y z c) :
    b ≤ a ∨ c ≤ a := by
  by_contra! hlt
  exact h.2 ((g.1 a hlt.1).trans (f.1 a hlt.2).symm)

private theorem div_symm {x y : ℕ → Bool} {k : ℕ}
    (h : diverge x y k) : diverge y x k :=
  ⟨fun i hi => (h.1 i hi).symm, Ne.symm h.2⟩

/-- Three chords between two binary branches cannot have constant
pairwise total prefix length. At a tree path's end, encode the non-tree
edge itself as the next choice, then pad the code arbitrarily. -/
theorem no_constant_overlap {x y z X Y Z : ℕ → Bool} {a b c d e f : ℕ}
    (xy : diverge x y a) (xz : diverge x z b) (yz : diverge y z c)
    (xy' : diverge X Y d) (xz' : diverge X Z e) (yz' : diverge Y Z f)
    (h : a+d = b+e) (g : a+d = c+f) : False := by
  have h1 := prefix_min xy xz yz
  have h2 := prefix_min xz xy (div_symm yz)
  have h3 := prefix_min yz (div_symm xy) (div_symm xz)
  have h4 := prefix_min xy' xz' yz'
  have h5 := prefix_min xz' xy' (div_symm yz')
  have h6 := prefix_min yz' (div_symm xy') (div_symm xz')
  obtain ⟨rfl, rfl⟩ : a = b ∧ a = c := by omega
  have hxy := xy.2
  have hxz := xz.2
  have hyz := yz.2
  cases hX : x a <;> cases hY : y a <;> cases hZ : z a <;> simp_all

/-- A nonempty even subgraph of at most 16 edges must split into
cycles of lengths 5, 9 or 10 in the contracted graph. -/
def packed (x : ℕ) : Prop := ∃ a b c : ℕ, x = 5*a + 9*b + 10*c ∧ 0 < x

theorem no_four_multiple {x : ℕ} (h : packed x) (hu : x ≤ 16) (hd : 4 ∣ x) : False := by
  obtain ⟨a,b,c,h,hp⟩ := h
  omega

theorem equal_nines (i : ℕ) (hi : 1 ≤ i) (h : short (18 - 2*i)) : i = 4 := by
  unfold short at h
  omega

theorem equal_tens (i : ℕ) (hi : 2 ≤ i) (h : short (20 - 2*i)) : i = 5 := by
  unfold short at h
  omega

/-- Inclusion-exclusion for three cycles of lengths 9, 9 and 10
with pair intersections 4, a and b, and triple intersection t. -/
theorem mixed (a b t x : ℕ) (ha : short (19 - 2*a)) (hb : short (19 - 2*b))
    (ht : t ≤ 4) (hx : x + 2*(4+a+b) = 28 + 4*t) (hp : packed x) : False := by
  unfold short at ha hb
  apply no_four_multiple hp <;> omega

theorem branch (q t : ℕ) (hq : q ≤ 2) (ht : t ≤ 2) (hm : q = 2 → t = 0) :
    2*q + t ≤ 4 ∧ 6*q + 4*t ≤ 14 := by omega

/-- A pentagon, a nine and a ten cannot have the same two branches.
The triple intersection consists of their two first edges. -/
theorem pentagon_mixed (i j a x : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) (hju : j < 5)
    (h1 : short (14-2*i)) (h2 : short (15-2*j)) (h3 : short (19-2*a))
    (hx : x + 2*(i+j+a) = 24 + 4*2) (hp : packed x) : False := by
  unfold short at h1 h2 h3
  apply no_four_multiple hp <;> omega

/-- At a layer-one vertex, p indicates a pentagon at the vertex,
u counts its children on link arms, and v its children topping pentagons. -/
theorem first_charge (p u v q t : ℕ) (hc : 2*p + u + v ≤ 2)
    (hq : q ≤ 2) (ht : t ≤ 2) (hm : q = 2 → t = 0)
    (hp : 0 < p → 0 < q → t = 0) (hu : 0 < u → q = 0)
    (hv : 0 < v → q = 0 ∧ t = 0) (hd : u = 2 → t = 0) :
    6*q + 4*t + 2*p + 6*u + 7*v + (if u = 2 then 2 else 0) ≤ 14 := by
  split <;> omega

/-- At a layer-two vertex, p indicates a child of a first-layer
pentagon top, u counts link-arm children and v counts pentagon tops below. -/
theorem second_charge (p u v q t : ℕ) (hc : p + u + v ≤ 2) (hu' : u ≤ 1)
    (hq : q ≤ 2) (ht : t ≤ 2) (hm : q = 2 → t = 0)
    (hu : 0 < u → q = 0) (hv : 0 < p + v → q = 0 ∧ t = 0) :
    2*q + t + 2*p + 2*u + 2*v ≤ 4 := by omega

/-- Through layer four the sizes are 1,3,6,12,24. Each of the a
branches used by a root nine saves at least two at each later step.
With no nines anywhere, take a = 3. -/
theorem plain_levels (a n5 n6 n7 n8 : ℕ)
    (h5 : (42 ≤ n5 ∧ 3 ≤ a) ∨ (2 ≤ a ∧ 40 ≤ n5) ∨ (3 ≤ a ∧ 38 ≤ n5))
    (h6 : 2*n5 + 2*a ≤ n6 + 6 + 4*3)
    (h7 : 2*n6 + 2*a ≤ n7 + 2*3 + 4*6)
    (h8 : 2*n7 + 2*a ≤ n8 + 2*6 + 4*12) :
    406 ≤ 46 + n5 + n6 + n7 + n8 := by omega

/-- For distinct pentagon branches, l = the length outside the
pentagon. The two internal arcs have lengths a and 5-a. -/
theorem crossing (l a : ℕ) (hl : 2 ≤ l) (hu : l ≤ 14) (ha : a = 1 ∨ a = 2)
    (h1 : l+a ≤ 16 → short (l+a)) (h2 : l+(5-a) ≤ 16 → short (l+(5-a))) :
    l = 7 ∧ a = 2 := by
  unfold short at h1 h2
  omega

/-- p_i counts pentagons rooted in layer i. The e links have
distinct endpoints in layer three and disjoint ancestors in layer two. -/
theorem pentagon_levels (p1 p2 p3 p4 e q1 q2 t1 t2 n4 n5 n6 n7 : ℕ)
    (leaf : p1 ≤ 1) (links : e ≤ 2) (b2 : 2*(p1+e)+p2 ≤ 10)
    (b4 : 2*p2+2*p3+p4 ≤ n4)
    (s1 : 6*q1 + 4*t1 + 12*e + 2*p1 + 7*p2 + (if e = 2 then 4 else 0) ≤ 70)
    (s2 : 2*q2 + t2 + 4*e + 4*p1 + 2*p3 ≤ 40)
    (l4 : n4 + 2*(p1+e) = 40) (l5 : n5 + 2*p2 = 2*n4)
    (l6 : n6 + 2*p3 + 2*q1 + t1 = 2*n5)
    (l7 : n7 + t1 + 2*p4 + 2*q2 + t2 = 2*n6) :
    402 ≤ 40 + n4 + n5 + n6 + n7 := by
  split at s1 <;> omega

#print axioms short_of_permitted
#print axioms ring
#print axioms no_constant_overlap
#print axioms no_four_multiple
#print axioms equal_nines
#print axioms equal_tens
#print axioms mixed
#print axioms branch
#print axioms pentagon_mixed
#print axioms first_charge
#print axioms second_charge
#print axioms plain_levels
#print axioms crossing
#print axioms pentagon_levels
end Erdos64.ClawFree
