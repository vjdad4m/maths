import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SquareSuffixTogether

/-- If the allocation puts all odd and large even prime powers in the
n−4 factor, divisibility modulo the full decimal power is necessary. -/
theorem one_plus_gap (r d u : ℕ) (hr : 0 < r) (hu : 0 < u)
    (h : 10^d+1 = u * (15625 * 10^r * u + 1)) :
    3*r < d := by
  let B := 10^r
  let T := 10^d
  have B10 : 10 ≤ B := by
    exact Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ r by omega)
  change T + 1 = u * (15625 * B * u+1) at h
  have low : 15625 * B ≤ T := by
    by_contra! hbad
    nlinarith [Nat.mul_le_mul_right (15625*B) (show 1 ≤ u by omega),
      Nat.mul_le_mul_left (15625*B*u+1) (show 1 ≤ u by omega)]
  have ltr : r < d := by
    by_contra! hle
    have pr := Nat.pow_le_pow_right (by decide : 0 < 10) hle
    change T ≤ B at pr
    omega
  have dv : B ∣ T := pow_dvd_pow 10 (by omega)
  obtain ⟨v,hv⟩ := dv
  have mod : u % B = 1 := by
    have z := congrArg (· % B) h
    rw [hv, show u * (15625 * B * u+1) = u+B*(15625*u*u) by ring] at z
    rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < B),
      Nat.add_mul_mod_self_left,eq_comm] at z
  have une : u ≠ 1 := by
    intro eq
    rw [eq,one_mul,mul_one] at h
    have he : T = 15625*B := Nat.add_right_cancel h
    have hT : T = B*10^(d-r) := by
      change 10^d=10^r*10^(d-r)
      rw [←pow_add,show r+(d-r)=d by omega]
    have w : 10^(d-r)=15625 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < B)
      (hT.symm.trans (he.trans (mul_comm _ _)))
    have e : 10 ∣ 10^(d-r) := dvd_pow_self 10 (by omega)
    rw [w] at e
    norm_num at e
  have Bu : B ≤ u := by
    by_contra! hh
    rw [Nat.mod_eq_of_lt hh] at mod
    exact une mod
  by_contra! small
  have upper := Nat.pow_le_pow_right (by decide : 0 < 10) small
  rw [mul_comm 3 r,pow_mul] at upper
  change T ≤ B^3 at upper
  have u2 : B*B ≤ u*u := Nat.mul_le_mul Bu Bu
  have large : 15625*B^3 ≤ 15625*B*(u*u) := by
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left (15625*B) u2
  have pos : 0 < B^3 := pow_pos (by omega) _
  have he : T+1 = 15625*B*(u*u)+u := h.trans (by ring)
  nlinarith

/-- Same-prime-power allocation with the opposite shift. -/
theorem one_minus_gap (r d u : ℕ) (hr : 0 < r) (hu : 0 < u)
    (h : 10^d+1+u = 15625 * 10^r * (u*u)) :
    3*r < d := by
  let B := 10^r
  let T := 10^d
  have B10 : 10 ≤ B := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ r by omega)
  change T+1+u = 15625*B*(u*u) at h
  have u2 : u ≤ u*u := by
    exact (one_mul u).symm.trans_le (Nat.mul_le_mul_right u (show 1 ≤ u by omega))
  have sz : 1 ≤ B*(u*u) := Nat.mul_pos (by omega) (by nlinarith)
  have absorb : u ≤ B*(u*u) :=
    u2.trans ((one_mul (u*u)).symm.trans_le (Nat.mul_le_mul_right (u*u) (show 1≤B by omega)))
  have ht : 15624*B*(u*u) ≤ T+1 := by
    have e : 15625*B*(u*u) = 15624*(B*(u*u)) + B*(u*u) := by ring
    nlinarith
  have lt : r < d := by
    by_contra! hle
    have pr := Nat.pow_le_pow_right (by decide : 0 < 10) hle
    change T ≤ B at pr
    have hBB : B ≤ B*(u*u) := by
      exact (mul_one B).symm.trans_le (Nat.mul_le_mul_left B (show 1 ≤ u*u by omega))
    nlinarith
  have dv : B ∣ T := pow_dvd_pow 10 (by omega)
  obtain ⟨v,hv⟩ := dv
  have hm : (1+u)%B=0 := by
    have z := congrArg (· % B) h
    rw [hv, show B*v+1+u = (1+u)+B*v by ring,
      show 15625*B*(u*u)=B*(15625*u*u) by ring] at z
    rwa [Nat.add_mul_mod_self_left, Nat.mul_mod_right] at z
  have bu : B ≤ 2*u := by
    have hb : B ≤ 1+u := by
      by_contra! hh
      rw [Nat.mod_eq_of_lt hh] at hm
      omega
    omega
  by_contra! small
  have upper := Nat.pow_le_pow_right (by decide : 0 < 10) small
  rw [mul_comm 3 r,pow_mul] at upper
  change T ≤ B^3 at upper
  have quad : B*B ≤ (2*u)*(2*u) := Nat.mul_le_mul bu bu
  have cmp : 3906*B^3 ≤ 15624*B*(u*u) := by
    have e := Nat.mul_le_mul_left (3906*B) quad
    convert e using 1 <;> ring
  have pos : 0 < B^3 := pow_pos (by omega) _
  nlinarith

#print axioms one_plus_gap
end SquareSuffixTogether
#print axioms SquareSuffixTogether.one_minus_gap

namespace SquareSuffixTogether

/-- If all large powers of two and five land in one shifted factor of a
candidate square, the high exponent must exceed four times the low exponent
minus twelve. The other allocation is not addressed here. -/
theorem same_side_exponent_gap (n a b : ℕ) (hn : 4 < n) (hb : 5 ≤ b) (hab : b ≤ a)
    (hs : n^2 = 100*(10^a+10^b)+16)
    (ha : (125000*10^(b-4)) ∣ n-4 ∨ (125000*10^(b-4)) ∣ n+4) :
    4*b < a+12 := by
  let r := b-4
  let d := a-b
  let C := 15625 * 10^r
  let M := 64*C
  have ra : r+4=b := by dsimp [r]; omega
  have da : b+d=a := by dsimp [d]; omega
  have hC : 0 < C := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hM : 0 < M := Nat.mul_pos (by decide) hC
  have he : n^2 = M*(10^d+1)+16 := by
    have e1 : 10^a=10^b*10^d := by rw [←pow_add,da]
    have e2 : 10^b=10^r*10^4 := by rw [←pow_add,ra]
    rw [hs,e1,e2]
    dsimp [M,C]
    ring
  have hcrit : (8*C) ∣ n-4 ∨ (8*C) ∣ n+4 := by
    convert ha using 2 <;> dsimp [C,r] <;> ring
  have rootR : 0 < r := by dsimp [r]; omega
  have hD : 3*r < d := by
    rcases hcrit with h | h
    · obtain ⟨u,hu⟩ := h
      have un : u ≠ 0 := by
        intro e
        rw [e,mul_zero] at hu
        omega
      have hN : n =8*C*u+4 := by omega
      have hr : n^2 = M*(u*(C*u+1))+16 := by
        rw [hN]
        dsimp [M]
        ring
      have hc := Nat.add_right_cancel (he.symm.trans hr)
      exact one_plus_gap r d u rootR (Nat.pos_of_ne_zero un)
        (Nat.eq_of_mul_eq_mul_left hM hc)
    · obtain ⟨u,hu⟩ := h
      have un : u ≠ 0 := by
        intro e
        rw [e,mul_zero] at hu
        omega
      have qr : (n+4)^2+16 = n^2+8*(n+4) := by ring
      rw [hu,he] at qr
      have left : (8*C*u)^2+16 = M*(C*(u*u))+16 := by dsimp [M]; ring
      have right : M*(10^d+1)+16+8*(8*C*u) = M*(10^d+1+u)+16 := by
        dsimp [M]
        ring
      have hc := Nat.add_right_cancel (right.symm.trans (qr.symm.trans left))
      exact one_minus_gap r d u rootR (Nat.pos_of_ne_zero un)
        (Nat.eq_of_mul_eq_mul_left hM hc)
  dsimp [r,d] at hD
  omega

end SquareSuffixTogether
#print axioms SquareSuffixTogether.same_side_exponent_gap
