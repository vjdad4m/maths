import WalkCollisions

/-!
# Arithmetic for mixed pentagon components
The ordinary increments are independent copies of A = {0,3},
B = {0,1} and C = {0,3,4}. A U increment is one A plus one B.
-/
namespace Erdos64.Mixed

def Can (x y z t : ℕ) : Prop :=
  ∃ i j k l : ℕ, i ≤ x ∧ j ≤ y ∧ k+l ≤ z ∧ 3*i+j+3*k+4*l = t

theorem full (x y z t : ℕ) (hy : 2 ≤ y) (ht : t ≤ 3*x+y+4*z) :
    Can x y z t := by
  induction z generalizing t with
  | zero =>
    let i := min x (t/3)
    exact ⟨i,t-3*i,0,0,by unfold i; omega⟩
  | succ z ih =>
    by_cases small : t ≤ 3*x+y+4*z
    · obtain ⟨i,j,k,l,h⟩ := ih t small
      exact ⟨i,j,k,l,by omega⟩
    by_cases high : 4 ≤ t
    · obtain ⟨i,j,k,l,h⟩ := ih (t-4) (by omega)
      exact ⟨i,j,k,l+1,by omega⟩
    · exact ⟨0,0,1,0,by omega⟩

theorem filled (x y z t : ℕ) (hy : 2 ≤ y+z) (lo : 6 ≤ t) (ht : t ≤ 3*x+y+4*z) :
    Can x y z t := by
  by_cases h : 2 ≤ y
  · exact full x y z t h ht
  by_cases hz : 2 ≤ z
  · obtain ⟨i,j,k,l,hh⟩ := full x (y+2) (z-2) (t-6) (by omega) (by omega)
    exact ⟨i,min j y,k+(2-(j-y)),l+(j-y),by omega⟩
  obtain ⟨i,j,k,l,hh⟩ := full x (y+1) (z-1) (t-3) (by omega) (by omega)
  exact ⟨i,min j y,k+(1-(j-y)),l+(j-y),by omega⟩

/-- The final turn needs only the endpoint costs s and s+w, allowing s=1, w=0 for a singleton
and s=2, w=0 for opposite sides of an exceptional edge. -/
theorem long_hit (n a b c u s w : ℕ)
    (len : n = a+b+c+u+1) (hn : 17 ≤ n)
    (rare : 4*b ≤ n+2) (freq : a ≤ 3*(b+c+u+1)+1)
    (endpoints : 1 ≤ s ∧ w ≤ 4 ∧ s ≤ w+2) :
    ∃ e t q : ℕ, 2 ≤ e ∧ Can (a+u) (b+u) c t ∧ (q = 0 ∨ q = w) ∧
      2*a+3*b+2*c+3*u+s+t+q = 2^e := by
  let m := 2*a+3*b+2*c+3*u+s
  let W := 3*(a+u)+(b+u)+4*c
  let offset := if 2 ≤ b+u then 0 else 6
  have large : 2*(m+offset) ≤ m+W+w+1 := by unfold m W offset; split <;> omega
  have width : offset+w ≤ W := by unfold W offset; split <;> omega
  have lower : 4 ≤ m := by unfold m; omega
  have hex : ∃ e : ℕ, m+offset ≤ 2^e := ⟨_,Nat.lt_two_pow_self.le⟩
  let e := Nat.find hex
  have hlo : m+offset ≤ 2^e := Nat.find_spec hex
  have he : 2 ≤ e := by
    by_contra hl
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (show e ≤ 1 by omega)
    rw [pow_one] at this
    omega
  have hhi : 2^e ≤ m+W+w := by
    have prev : ¬ m+offset ≤ 2^(e-1) := Nat.find_min hex (show e-1 < e by omega)
    rw [show e = (e-1)+1 by omega,pow_succ]
    omega
  have good (t : ℕ) (hl : offset ≤ t) (hh : t ≤ W) : Can (a+u) (b+u) c t := by
    by_cases h : 2 ≤ b+u
    · exact full _ _ _ t h hh
    · rw [show offset = 6 from if_neg h] at hl
      exact filled _ _ _ t (by omega) hl hh
  by_cases h : 2^e ≤ m+W
  · exact ⟨e,2^e-m,0,he,good _ (by omega) (by omega),Or.inl rfl,
      by change m + _ + _ = _; omega⟩
  · exact ⟨e,2^e-m-w,w,he,good _ (by omega) (by omega),Or.inr rfl,
      by change m + _ + _ = _; omega⟩

end Erdos64.Mixed

#print axioms Erdos64.Mixed.full
#print axioms Erdos64.Mixed.filled
#print axioms Erdos64.Mixed.long_hit
