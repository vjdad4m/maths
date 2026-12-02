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

end TripleBlocks
#print axioms TripleBlocks.seed_lift_exact
#print axioms TripleBlocks.arbitrary_gap
