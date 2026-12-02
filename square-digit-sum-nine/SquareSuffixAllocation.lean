import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FactorShift

theorem pronic_reformulation (n a b : ℕ) (hb : 5 ≤ b) (hab : b ≤ a)
    (hs : n^2 = 100*(10^a+10^b)+16) :
    ∃ m : ℕ, n=8*m+4 ∧ m*(m+1)=2^(b-4)*5^(b+2)*(10^(a-b)+1) := by
  let r := b-4
  let d := a-b
  let B := 2^r*5^(b+2)*(10^d+1)
  have he : n^2=64*B+16 := by
    have e1 : 10^a=10^b*10^d := by rw [←pow_add, show b+d=a by dsimp [d]; omega]
    have e2 : 100*(10^b : ℕ)=10^(b+2) := by rw [pow_add]; ring
    have e3 : (10:ℕ)^(b+2)=64*(2^r*5^(b+2)) := by
      conv_lhs => rw [show (10:ℕ)=2*5 by decide, mul_pow]
      conv_lhs => rw [show b+2=r+6 by dsimp [r]; omega, pow_add]
      have hp : (5:ℕ)^(r+6)=5^(b+2) := by rw [show r+6=b+2 by dsimp [r]; omega]
      rw [hp]
      norm_num
      ring
    rw [hs,e1]
    calc
      _ = (100*10^b)*(10^d+1)+16 := by ring
      _ = 64*B+16 := by rw [e2,e3]; dsimp [B]; ring
  have sq : ((n%32)^2)%32=16 := by
    rw [← Nat.pow_mod,he]
    omega
  have finite : ∀ i : Fin 32, (i.val^2)%32=16 → i.val%8=4 := by decide
  have mod : n%8=4 := by
    have hh := finite ⟨n%32, Nat.mod_lt _ (by decide)⟩ sq
    change (n%32)%8=4 at hh
    omega
  let m := n/8
  have hN : n=8*m+4 := by dsimp [m]; omega
  have hbb : n^2=64*(m*(m+1))+16 := by rw [hN]; ring
  exact ⟨m,hN,Nat.eq_of_mul_eq_mul_left (by decide : 0<64) (Nat.add_right_cancel (hbb.symm.trans he))⟩

/-- Two coprime prime-power blocks in consecutive factors either land
together, or give complementary divisors of the leftover product. -/
theorem prime_power_allocation (m P Q D : ℕ) (hm : 0 < m) (hP : IsPrimePow P)
    (hQ : IsPrimePow Q) (hc : P.Coprime Q) (h : m*(m+1)=P*Q*D) :
    (P*Q∣m ∨ P*Q∣m+1) ∨ ∃ u v : ℕ, 0<u ∧ 0<v ∧ u*v=D ∧
      (P*u+1=Q*v ∨ Q*v+1=P*u) := by
  have cop : m.Coprime (m+1) := by simp
  have dvdP : P ∣ m*(m+1) := by rw [h]; exact ⟨Q*D, by ring⟩
  have dvdQ : Q ∣ m*(m+1) := by rw [h]; exact ⟨P*D, by ring⟩
  have ppos : 0<P := hP.pos
  have qpos : 0<Q := hQ.pos
  have pp := (cop.isPrimePow_dvd_mul hP).mp dvdP
  have qq := (cop.isPrimePow_dvd_mul hQ).mp dvdQ
  rcases pp with p | p <;> rcases qq with q | q
  · exact Or.inl (Or.inl (hc.mul_dvd_of_dvd_of_dvd p q))
  · obtain ⟨u,hu⟩ := p
    obtain ⟨v,hv⟩ := q
    have hu0 : 0<u := by by_contra! h0; rw [show u=0 by omega,mul_zero] at hu; omega
    have hv0 : 0<v := by by_contra! h0; rw [show v=0 by omega,mul_zero] at hv; omega
    have hmul : (P*Q)*(u*v) = P*Q*D := by
      calc
        _ = (P*u)*(Q*v) := by ring
        _ = m*(m+1) := by rw [←hu,←hv]
        _ = _ := h
    exact Or.inr ⟨u,v,hu0,hv0,Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ppos qpos) hmul,
      Or.inl (by omega)⟩
  · obtain ⟨u,hu⟩ := p
    obtain ⟨v,hv⟩ := q
    have hu0 : 0<u := by by_contra! h0; rw [show u=0 by omega,mul_zero] at hu; omega
    have hv0 : 0<v := by by_contra! h0; rw [show v=0 by omega,mul_zero] at hv; omega
    have hmul : (P*Q)*(u*v) = P*Q*D := by
      calc
        _ = (Q*v)*(P*u) := by ring
        _ = m*(m+1) := by rw [←hu,←hv]
        _ = _ := h
    exact Or.inr ⟨u,v,hu0,hv0,Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ppos qpos) hmul,
      Or.inr (by omega)⟩
  · exact Or.inl (Or.inr (hc.mul_dvd_of_dvd_of_dvd p q))

end FactorShift
#print axioms FactorShift.pronic_reformulation
#print axioms FactorShift.prime_power_allocation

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

namespace SquareSuffixOpposite

private theorem prime_fourth_plus_one (p t : ℕ) (hp : p.Prime) (ht : 0<t)
    (hd : p ∣ 10^(4*t)+1) : p%8=1 := by
  let : Fact p.Prime := ⟨hp⟩
  let z : ZMod p := 10^t
  have hh : (10 : ZMod p)^(4*t)+1=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have pow4 : z^4 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    dsimp [z]
    rwa [mul_comm 4 t,pow_mul] at hh
  have oddp : p ≠ 2 := by
    rintro rfl
    have hpos : 0 < 4*t := by omega
    have even : 2 ∣ 10^(4*t) := (show 2∣(10:ℕ) by decide).trans (dvd_pow_self _ hpos.ne')
    exact (by decide : ¬2∣(1:ℕ)) ((Nat.dvd_add_iff_right even).mpr hd)
  have nochar2 : (-1 : ZMod p) ≠ 1 := by
    intro e
    have tw : (2 : ZMod p) = 0 := by calc
      _ = (1:ZMod p)+1 := by ring
      _ = -1+1 := by rw [e]
      _ = 0 := neg_add_cancel 1
    have dv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast tw)
    exact oddp ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp dv |>.resolve_left hp.ne_one)
  have big : z^8=1 := by
    rw [show (8:ℕ)=4*2 by decide,pow_mul,pow4]
    ring
  have hz : z≠0 := by
    intro eq
    simp [eq] at big
  have od8 : orderOf z ∣ 8 := orderOf_dvd_iff_pow_eq_one.mpr big
  have od4 : ¬orderOf z ∣ 4 := fun d =>
    nochar2 (pow4.symm.trans (orderOf_dvd_iff_pow_eq_one.mp d))
  have o : orderOf z = 8 := by
    have d : orderOf z ∣ (2:ℕ)^3 := od8
    obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp d
    have ht : k = 3 := by
      by_contra h3
      have le : k≤2 := by omega
      exact od4 (h ▸ pow_dvd_pow 2 le)
    rw [h,ht]; rfl
  let w : (ZMod p)ˣ := Units.mk0 z hz
  have ho : orderOf w = 8 := (orderOf_units (y:=w)).symm.trans o
  have dv := orderOf_dvd_card (x:=w)
  rw [ho,Fintype.card_units,ZMod.card] at dv
  obtain ⟨m,hm⟩ := dv
  have hpp := hp.one_lt
  omega

/-- All positive divisors of a fourth-power-plus-one with base 10 are
1 modulo 8, unless the exponent is zero. -/
theorem divisor_fourth_plus_one (t n : ℕ) (ht : 0<t)
    (hn : 0<n) (hd : n ∣ 10^(4*t)+1) : n%8=1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n=1
    · simp [h]
    obtain ⟨p,hp,pn⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨v,hv⟩ := pn
    have dp : p ∣ 10^(4*t)+1 := (show p∣n from ⟨v,hv⟩).trans hd
    have hv0 : 0<v := by
      apply Nat.pos_of_ne_zero
      intro ez
      rw [ez,mul_zero] at hv
      omega
    have hvn : v<n := by rw [hv]; nlinarith [hp.one_lt]
    have dv : v ∣ 10^(4*t)+1 := (show v∣n from ⟨p,hv.trans (mul_comm _ _)⟩).trans hd
    rw [hv,Nat.mul_mod,prime_fourth_plus_one p t hp ht dp,ih v hvn hv0 dv]

theorem opposite_sign_mod_eight (b t u v : ℕ) (hb : 7≤b) (hodd : Odd b) (ht : 0<t)
    (hu : 0<u) (hdu : u∣10^(4*t)+1) :
    5^(b+2)*u+1 ≠ 2^(b-4)*v ∧ 2^(b-4)*v+1 ≠ 5^(b+2)*u := by
  have um : u%8=1 := divisor_fourth_plus_one t u ht hu hdu
  obtain ⟨j,hj⟩ := hodd
  have five : (5:ℕ)^(b+2)%8=5 := by
    rw [show b+2=2*(j+1)+1 by omega, pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  have right : (2^(b-4)*v)%8=0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_mul_of_dvd_left (show 8∣(2:ℕ)^(b-4) from pow_dvd_pow 2 (show 3≤b-4 by omega)) _
  have left : (5^(b+2)*u)%8=5 := by
    rw [Nat.mul_mod,five,um]
  constructor <;> intro eq <;> have wrong := congrArg (·%8) eq
  · rw [Nat.add_mod,left,right] at wrong
    norm_num at wrong
  · rw [Nat.add_mod,right,left] at wrong
    norm_num at wrong

end SquareSuffixOpposite
#print axioms SquareSuffixOpposite.opposite_sign_mod_eight

namespace FactorShift

/-- If the lower exponent is odd and the positive exponent gap is a
multiple of four, the two prime-power blocks must land in the same factor.
In this entire residue class, a putative root must have 4b < a+12. -/
theorem odd_low_four_gap (n a b t : ℕ) (hn : 4<n) (hb : 7≤b) (hodd : Odd b)
    (ht : 0<t) (gap : a-b=4*t) (hab : b≤a)
    (hs : n^2 = 100*(10^a+10^b)+16) : 4*b < a+12 := by
  obtain ⟨m,hm,hmul⟩ := pronic_reformulation n a b (by omega) hab hs
  have pm : 0<m := by omega
  let L := 2^(b-4)
  let R := 5^(b+2)
  have pl : IsPrimePow L := (isPrimePow_nat_iff _).mpr ⟨2,b-4,by decide,by omega,rfl⟩
  have pr : IsPrimePow R := (isPrimePow_nat_iff _).mpr ⟨5,b+2,by decide,by omega,rfl⟩
  have c : L.Coprime R := (by decide : (2:ℕ).Coprime 5).pow _ _
  rw [gap] at hmul
  have hx := prime_power_allocation m L R (10^(4*t)+1) pm pl pr c hmul
  rcases hx with same | ⟨u,v,_,hv,hprod,hcontra⟩
  · have e : 8*(L*R) = 125000*10^(b-4) := by
      dsimp [L,R]
      rw [show b+2=(b-4)+6 by omega, pow_add, show (10:ℕ)=2*5 by decide, mul_pow]
      norm_num
      ring
    apply SquareSuffixTogether.same_side_exponent_gap n a b hn (by omega) hab hs
    rw [←e,hm,show 8*m+4-4=8*m by omega,show 8*m+4+4=8*(m+1) by omega]
    exact same.elim (fun h => Or.inl (Nat.mul_dvd_mul_left 8 h))
      (fun h => Or.inr (Nat.mul_dvd_mul_left 8 h))
  · have dv : v ∣ 10^(4*t)+1 := ⟨u,hprod.symm.trans (mul_comm _ _)⟩
    have deny := SquareSuffixOpposite.opposite_sign_mod_eight b t v u hb hodd ht hv dv
    exact False.elim (hcontra.elim deny.2 deny.1)

end FactorShift
#print axioms FactorShift.odd_low_four_gap
