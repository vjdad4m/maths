import Chords

/-!
Numerical lemmas for the matching of chords and two-edge paths in Ears.md.
The geometry of the chosen paths is supplied by the written argument.
-/

namespace Erdos64.ClawFree

/-- At scale p, a short path of length b joins two rim points at
distance d. Charge c paths to the chosen arc, including its own. -/
theorem short_charge (d b c : ℕ) (hb : b = 1 ∨ b = 2)
    (hl : 5 ≤ d+b) (ha : d+b ≤ 16 → short (d+b)) (hc : c ≤ d)
    (h5 : d+b = 5 → c ≤ 1) (h7 : d = 7 → b = 2 → c ≤ 5)
    (h8 : d = 8 → b = 2 → c ≤ 7) :
    6*c ≤ 7*(d-b) := by
  unfold short at ha
  omega

/-- An arc crossing a chosen arc overlaps from one of its two ends.
For an overlap i the two short cycles have difference d+b+j+e-2i.
Here b = 2 and d = 7 or 8. -/
theorem overlap (d j e i : ℕ) (hj : j ≤ d)
    (he : e = 1 ∨ e = 2) (hi : 0 < i) (hi' : i < j)
    (h1 : short (j+e)) (h2 : permitted (d+2+j+e-2*i))
    (hlo : 3 ≤ d+2+j+e-2*i) :
    (d = 7 → i = 2 ∨ i = 4) ∧ (d = 8 → i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7) := by
  have small := fun h => short_of_permitted hlo h h2
  unfold short at h1 small
  omega

/-- The imbalance of one balanced path, with either one or two edges. -/
theorem ear_width (k δ n d b : ℕ) (hn : n = 2^k + δ) (hk : 0 < k)
    (hd : 2*d ≤ n) (hδ : δ+b ≤ d)
    (h1 : permitted (d+b)) (h2 : permitted (n-d+b)) :
    n - 2*d ≤ δ + 2*b - 2 ∧ 3*(n - 2*d) + 3*δ + 6*b < 2^k := by
  have even : 2 ∣ 2^k := dvd_pow_self 2 (by omega)
  have hi := (gap (k := k) h2 (by omega)).1
  have hj : 2^k < 2*(d+b) := by
    by_contra! hx
    have tmp := h1 k hx
    omega
  omega

/-- D is the maximum path length among balanced paths. -/
theorem class_scale (p δ D : ℕ) (hd : D = 1 ∨ D = 2)
    (hw : 3*δ + 6*D < p) :
    3*(δ+2*D-1) < p+δ ∧ 6*(δ+2*D-1) ≤ p+3*δ+6 := by omega

theorem ear_separation (k δ n s a D : ℕ) (hn : n = 2^k + δ) (hk : 0 < k)
    (ha : 2 ≤ a) (hu : a ≤ 2*D) (hd : D ≤ 2)
    (hs : δ+2*D-1 < s) (hs' : 2*s ≤ n)
    (h1 : permitted (s+a)) (h2 : permitted (n-s+a)) :
    2^k + 3*δ + 6 < 3*s ∧ 2^k ≤ 2*s+6 := by
  have even : 2 ∣ 2^k := dvd_pow_self 2 (by omega)
  have hi := (gap (k := k) h2 (by omega)).1
  have hj : 2^k < 2*(s+a) := by
    by_contra! hx
    have tmp := h1 k hx
    omega
  omega

/-- S and B count the endpoints of selected short and balanced paths.
Each remaining rim vertex needs its own exterior neighbour. -/
def EarCount (n m : ℕ) : Prop :=
  ∃ k δ S B T W : ℕ,
    n = 2^k+δ ∧ 0 < δ ∧ 3*δ < 2^k ∧
    3*S ≤ 7*(δ-1) ∧ 2 ∣ S ∧ 2 ∣ B ∧ 2*n ≤ m+S+B ∧
    (B = 0 ∨
      (W ≤ δ+2 ∧ 3*W + 3*δ + 6 < 2^k ∧
        ((T ≤ δ+3 ∧ B ≤ T+W+2) ∨
         (3*T + 3*δ + 12 < 2^k ∧ T ≤ δ+6 ∧ B ≤ T+2*W+4))))

theorem ear_circumference {n m : ℕ} (h : EarCount n m) : 7*n < 6*m := by
  obtain ⟨k,δ,S,B,T,W,hn,hp,hd,hs,_,_,hm,hc⟩ := h
  omega

theorem ear_cutoff {n m : ℕ} (h : EarCount n m) (large : 512 < n) :
    744 ≤ m := by
  have := ear_circumference h
  obtain ⟨k,δ,S,B,T,W,hn,hp,hd,hs,se,be,hm,hc⟩ := h
  by_cases hk : k ≤ 8
  · have lo : 2^k ≤ 256 := Nat.pow_le_pow_right (by decide) hk
    omega
  by_cases ht : 10 ≤ k
  · have hi : 1024 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) ht
    omega
  have fix : k = 9 := by omega
  subst k
  have cases : δ ≤ 81 ∨ δ = 82 ∨ δ = 83 ∨ δ = 84 ∨ 85 ≤ δ := by omega
  rcases cases with h | rfl | rfl | rfl | h <;> omega

#print axioms short_charge
#print axioms overlap
#print axioms ear_width
#print axioms class_scale
#print axioms ear_separation
#print axioms ear_circumference
#print axioms ear_cutoff
end Erdos64.ClawFree
