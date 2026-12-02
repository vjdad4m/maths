import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TripleBlocks

def triple (A : Set ℕ) : Set ℕ := {n | ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x + y + z = n}
def blocks (A : Set ℕ) (r : ℕ) : Set ℕ :=
  {n | ∃ x ∈ A, ∃ u ≤ r, n = (3*r+1)*x + u}

theorem triple_blocks (A : Set ℕ) (r n : ℕ) :
    n ∈ triple (blocks A r) ↔ n / (3*r+1) ∈ triple A := by
  let k := 3*r+1
  have hk : 0 < k := by dsimp [k]; omega
  change _ ↔ n / k ∈ triple A
  constructor
  · intro hn
    obtain ⟨x, ⟨a, ha, u, hu, rfl⟩, y, ⟨b, hb, v, hv, rfl⟩, z, ⟨c, hc, w, hw, rfl⟩, h⟩ := hn
    have hform : n = (u+v+w) + k*(a+b+c) := by
      rw [← h]
      dsimp [k]
      ring
    have hl : u+v+w < k := by dsimp [k]; omega
    refine ⟨a, ha, b, hb, c, hc, ?_⟩
    rw [hform, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hl, zero_add]
  · intro hn
    obtain ⟨a,ha,b,hb,c,hc,h⟩ := hn
    let s := n % k
    have hs : s < k := Nat.mod_lt _ hk
    let u := min s r
    let v := min (s-u) r
    let w := s-u-v
    have hu : u ≤ r := min_le_right ..
    have hv : v ≤ r := min_le_right ..
    have hsum : u+v+w=s := by dsimp [u,v,w]; omega
    have hw : w ≤ r := by dsimp [u,v,w,k] at *; omega
    have hn' : s+k*(a+b+c)=n := by rw [h]; exact Nat.mod_add_div _ _
    refine ⟨k*a+u, ⟨a,ha,u,hu,rfl⟩, k*b+v, ⟨b,hb,v,hv,rfl⟩,
      k*c+w, ⟨c,hc,w,hw,rfl⟩, ?_⟩
    calc
      _ = (u+v+w) + k*(a+b+c) := by ring
      _ = n := by rw [hsum, hn']

def seed : Finset ℕ := {0, 1, 2, 5, 13, 14, 16, 17}

private def tripleFin (A : Finset ℕ) : Finset ℕ :=
  (A.product (A.product A)).image (fun p => p.1 + p.2.1 + p.2.2)

private theorem mem_tripleFin (A : Finset ℕ) (n : ℕ) :
    n ∈ tripleFin A ↔ n ∈ triple (A : Set ℕ) := by
  constructor
  · intro hn
    obtain ⟨⟨x,y,z⟩, hm, h⟩ := Finset.mem_image.mp hn
    obtain ⟨hx,hyz⟩ := Finset.mem_product.mp hm
    obtain ⟨hy,hz⟩ := Finset.mem_product.mp hyz
    exact ⟨x,hx,y,hy,z,hz,h⟩
  · rintro ⟨x,hx,y,hy,z,hz,h⟩
    exact Finset.mem_image.mpr ⟨(x,y,z),Finset.mem_product.mpr ⟨hx,Finset.mem_product.mpr ⟨hy,hz⟩⟩,h⟩

private theorem seedFin :
    tripleFin seed = (Finset.range 52).erase 25 := by decide +kernel

theorem mem_seed (n : ℕ) : n ∈ triple (seed : Set ℕ) ↔ n < 52 ∧ n ≠ 25 := by
  rw [← mem_tripleFin, seedFin, Finset.mem_erase, Finset.mem_range, and_comm]

theorem seed_lift_exact (r n : ℕ) :
    n ∈ triple (blocks (seed : Set ℕ) r) ↔
      n < 52 * (3*r+1) ∧ (n < 25*(3*r+1) ∨ 26*(3*r+1) ≤ n) := by
  rw [triple_blocks, mem_seed]
  have hk : 0 < 3*r+1 := by omega
  rw [Nat.div_lt_iff_lt_mul hk]
  have hd : n / (3*r+1) ≠ 25 ↔ n / (3*r+1) < 25 ∨ 26 ≤ n / (3*r+1) := by omega
  rw [hd, Nat.div_lt_iff_lt_mul hk, Nat.le_div_iff_mul_le hk]

/-- Two full edge bands with an arbitrarily wide gap between them. -/
theorem arbitrary_gap (r : ℕ) :
    let k := 3*r+1
    let B := 17*k+r
    let A := blocks (seed : Set ℕ) r
    A ⊆ Set.Icc 0 B ∧
    Set.Icc 0 B ∪ Set.Icc (2*B) (3*B) ⊆ triple A ∧
    ∀ n : ℕ, 25*k ≤ n → n < 26*k → n ∉ triple A := by
  dsimp only
  constructor
  · intro n hn
    obtain ⟨x,hx,u,hu,rfl⟩ := hn
    have hbound : x ≤ 17 := by
      change x ∈ seed at hx
      simp [seed] at hx
      omega
    exact ⟨Nat.zero_le _, by nlinarith⟩
  · constructor
    · intro n hn
      rw [seed_lift_exact]
      rcases hn with ⟨_,hn⟩ | ⟨hl,hr⟩
      · exact ⟨by omega, Or.inl (by omega)⟩
      · exact ⟨by omega, Or.inr (by omega)⟩
    · intro n hlo hhi hn
      rcases ((seed_lift_exact r n).mp hn).2 with h | h <;> omega

/-- Expand the seed at any radix, allowing adjacent occupied cells to overlap. -/
def stretch (A : Set ℕ) (k r : ℕ) : Set ℕ :=
  {n | ∃ x ∈ A, ∃ u ≤ r, n = k*x + u}

theorem stretch_triple (A : Set ℕ) (k r n : ℕ) :
    n ∈ triple (stretch A k r) ↔ ∃ x ∈ triple A, ∃ u ≤ 3*r, n = k*x + u := by
  constructor
  · intro hn
    obtain ⟨x,⟨a,ha,u,hu,rfl⟩,y,⟨b,hb,v,hv,rfl⟩,z,⟨c,hc,w,hw,rfl⟩, h⟩ := hn
    refine ⟨a+b+c,⟨a,ha,b,hb,c,hc,rfl⟩,u+v+w,by omega,?_⟩
    rw [← h]
    ring
  · rintro ⟨x,⟨a,ha,b,hb,c,hc,rfl⟩,t,ht,rfl⟩
    let u := min t r
    let v := min (t-u) r
    let w := t-u-v
    have hu : u ≤ r := min_le_right ..
    have hv : v ≤ r := min_le_right ..
    have hw : w ≤ r := by dsimp [u,v,w]; omega
    have hsum : u+v+w=t := by dsimp [u,v,w]; omega
    refine ⟨k*a+u, ⟨a,ha,u,hu,rfl⟩, k*b+v, ⟨b,hb,v,hv,rfl⟩,
      k*c+w, ⟨c,hc,w,hw,rfl⟩, ?_⟩
    calc
      _ = k*(a+b+c) + (u+v+w) := by ring
      _ = _ := by rw [hsum]

private theorem stretch_edges (k r : ℕ) (hk : 0 < k) (hr : r < k)
    (wide : k ≤ 3*r+1) :
    let B := 17*k+r
    let A := stretch (seed : Set ℕ) k r
    A ⊆ Set.Icc 0 B ∧
    Set.Icc 0 B ∪ Set.Icc (2*B) (3*B) ⊆ triple A ∧
    ∀ n : ℕ, 24*k+3*r < n → n < 26*k → n ∉ triple A := by
  dsimp only
  constructor
  · intro n hn
    obtain ⟨x,hx,u,hu,rfl⟩ := hn
    have hbound : x ≤ 17 := by
      change x ∈ seed at hx
      simp [seed] at hx
      omega
    exact ⟨Nat.zero_le _, by nlinarith⟩
  · constructor
    · intro n hn
      rw [stretch_triple]
      have hmod : n % k < k := Nat.mod_lt _ hk
      have hdecomp : n % k + k*(n/k) = n := Nat.mod_add_div _ _
      rcases hn with ⟨_,hn⟩ | ⟨hl,hh⟩
      · have hq : n/k<18 := (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
        exact ⟨n/k, (mem_seed _).mpr ⟨by omega, by omega⟩,
          n%k,by omega,by omega⟩
      · by_cases hq : 52 ≤ n/k
        · have lo : 52*k ≤ n := (Nat.le_div_iff_mul_le hk).mp hq
          refine ⟨51,(mem_seed _).mpr (by decide),n-51*k,by omega,by omega⟩
        · have hmin : 34 ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
          exact ⟨n/k,(mem_seed _).mpr ⟨by omega,by omega⟩,n%k,by omega,by omega⟩
    · intro n lo hi hn
      obtain ⟨x,hx,u,hu,eq⟩ := (stretch_triple _ _ _ _).mp hn
      have avoid := ((mem_seed _).mp hx).2
      have alt : x ≤ 24 ∨ 26 ≤ x := by omega
      rcases alt with a | b
      · have cmp := Nat.mul_le_mul_left k a
        omega
      · have cmp := Nat.mul_le_mul_left k b
        omega

/-- At every width at least 901 there is a counterexample with a missing
interval of length 2k−3r−1, where k=floor((3B+1)/52) and r=B−17k. -/
theorem every_large_width (B : ℕ) (hB : 901 ≤ B) :
    let k := (3*B+1)/52
    let r := B-17*k
    let A := stretch (seed : Set ℕ) k r
    A ⊆ Set.Icc 0 B ∧
    Set.Icc 0 B ∪ Set.Icc (2*B) (3*B) ⊆ triple A ∧
    24*k+3*r+1 < 26*k ∧
    ∀ n : ℕ, 24*k+3*r < n → n < 26*k → n ∉ triple A := by
  dsimp only
  let k := (3*B+1)/52
  let r := B-17*k
  have hk : 52 ≤ k := by dsimp [k]; omega
  have hk' : 0 < k := by omega
  have decomp : B = 17*k+r := by dsimp [r,k]; omega
  have hr : r < k := by dsimp [r,k]; omega
  have hwide : k ≤ 3*r+1 := by dsimp [r,k]; omega
  have hgap : 3*r+1 < 2*k := by dsimp [r,k]; omega
  obtain ⟨hA,hE,hG⟩ := stretch_edges k r hk' hr hwide
  rw [← decomp] at hA hE
  exact ⟨hA,hE,by omega,hG⟩

/-- The gap length can be chosen at least one twentieth of the ambient width. -/
theorem linear_gap_length (B : ℕ) (hB : 6800 ≤ B) :
    let k := (3*B+1)/52
    let r := B-17*k
    B/20 ≤ 2*k-(3*r+1) := by
  dsimp only
  omega

end TripleBlocks
#print axioms TripleBlocks.seed_lift_exact
#print axioms TripleBlocks.arbitrary_gap
#print axioms TripleBlocks.every_large_width
#print axioms TripleBlocks.linear_gap_length
