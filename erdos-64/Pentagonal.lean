import WalkCollisions

/-!
# Forcing a dyadic cycle through blocks with pentagonal path lengths
Two turn types have costs {2,5} and {3,4}, counting the incoming link.
Only disjoint interiors, the stated paths and the exit counts are needed.
-/
namespace Erdos64.Pentagonal
open SimpleGraph

def Hit (n y : ℕ) : Prop :=
  ∃ e a b : ℕ, 2 ≤ e ∧ y+a ≤ n ∧ b ≤ y ∧ 2*n+y+3*a+b = 2^e

theorem small_hit (n y : ℕ) (hn : 4 ≤ n) (hu : n ≤ 8) (hs : n ≠ 5)
    (hy : y ≤ n) (lo : n ≤ 4*y+4) (hi : 4*y ≤ n+6) : Hit n y := by
  by_cases hh : n = 4 ∧ y = 0
  · exact ⟨3,0,0,by norm_num,by omega,by omega,by norm_num; omega⟩
  have he : ∃ a b : ℕ, y+a ≤ n ∧ b ≤ y ∧ 2*n+y+3*a+b = 16 ∨
      y+a ≤ n ∧ b ≤ y ∧ 2*n+y+3*a+b = 32 := by
    have hn' : n=4 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
    have hy' : y=1 ∨ y=2 ∨ y=3 := by omega
    rcases hn' with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
      first
      | omega
      | exact ⟨2,1,by omega⟩
      | exact ⟨2,0,by omega⟩
      | exact ⟨1,0,by omega⟩
      | exact ⟨0,2,by omega⟩
      | exact ⟨0,1,by omega⟩
      | exact ⟨0,0,by omega⟩
      | exact ⟨4,3,by omega⟩
      | exact ⟨5,0,by omega⟩
      | exact ⟨4,2,by omega⟩
      | exact ⟨4,1,by omega⟩
  obtain ⟨a,b,hh'⟩ := he
  rcases hh' with h | h
  · exact ⟨4,a,b,by norm_num,h⟩
  · exact ⟨5,a,b,by norm_num,h⟩

theorem large_hit (n y : ℕ) (hn : 9 ≤ n) (lo : n ≤ 4*y+4) (hi : 4*y ≤ n+6) :
    Hit n y := by
  have exists_power : ∃ e : ℕ, 2*n+y ≤ 2^e := ⟨_,Nat.lt_two_pow_self.le⟩
  let e := Nat.find exists_power
  have hlo : 2*n+y ≤ 2^e := Nat.find_spec exists_power
  have he : 2 ≤ e := by
    by_contra hl
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (show e ≤ 1 by omega)
    rw [pow_one] at this
    omega
  have hhi : 2^e ≤ 5*n-y := by
    have prev : ¬ 2*n+y ≤ 2^(e-1) := Nat.find_min exists_power (show e-1 < e by omega)
    rw [show e = (e-1)+1 by omega,pow_succ]
    omega
  let a := min (n-y) ((2^e-(2*n+y))/3)
  refine ⟨e,a,2^e-(2*n+y+3*a),he,?_,?_,?_⟩ <;> unfold a <;> omega

theorem hit (n y : ℕ) (hn : 4 ≤ n) (hs : n ≠ 5)
    (hy : y ≤ n) (lo : n ≤ 4*y+4) (hi : 4*y ≤ n+6) : Hit n y := by
  by_cases h : n ≤ 8
  · exact small_hit n y hn h hs hy lo hi
  · exact large_hit n y (by omega) lo hi

variable {V Q : Type*} {G : SimpleGraph V} {H : SimpleGraph Q}

/-- A sufficient local path condition. Contributions include the link
into the block. The tail of each path is entirely in that block. -/
structure Scheme (G : SimpleGraph V) (H : SimpleGraph Q) where
  room : V → Q
  port : Q → Q → V
  flag : Q → Q → Q → ℕ
  binary : ∀ x y z, flag x y z ≤ 1
  start : ∃ x y, H.Adj x y
  choose : ∀ x y, H.Adj x y → ∀ t : ℕ, t ≤ 1 → ∀ avoid : Q,
    ∃ z, H.Adj y z ∧ z ≠ x ∧ z ≠ avoid ∧ flag x y z = t
  leg : ∀ x y z, H.Adj x y → H.Adj y z → x ≠ z → ∀ a b : ℕ,
    flag x y z + a ≤ 1 → b ≤ flag x y z →
    ∃ p : G.Walk (port x y) (port y z),
      p.length = 2 + flag x y z + 3*a + b ∧ p.support.tail.Nodup ∧
      ∀ v ∈ p.support.tail, room v = y

variable (S : Scheme G H) (u : ℕ → Q)

def count : ℕ → ℕ
  | 0 => 0
  | i+1 => count i + S.flag (u i) (u (i+1)) (u (i+2))

theorem count_le (n : ℕ) : count S u n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count]
    exact Nat.add_le_add ih (S.binary _ _ _)

def route (H : SimpleGraph Q) (w : ℕ → Q) (n : ℕ) : Prop :=
  ∀ i < n, H.Adj (w i) (w (i+1)) ∧ H.Adj (w (i+1)) (w (i+2)) ∧ w i ≠ w (i+2)

def distinct (w : ℕ → Q) (n : ℕ) : Prop :=
  ∀ i j, i < j → j < n → w (i+1) ≠ w (j+1)

theorem build (n : ℕ) (hr : route H u n) (hd : distinct u n)
    (a b : ℕ) (ha : count S u n + a ≤ n) (hb : b ≤ count S u n) :
    ∃ p : G.Walk (S.port (u 0) (u 1)) (S.port (u n) (u (n+1))),
      p.length = 2*n + count S u n + 3*a + b ∧ p.support.tail.Nodup ∧
      ∀ v ∈ p.support.tail, ∃ i < n, S.room v = u (i+1) := by
  induction n generalizing a b with
  | zero =>
    simp [count] at ha hb
    exact ⟨.nil,by simp [count,ha,hb]⟩
  | succ n ih =>
    let t := S.flag (u n) (u (n+1)) (u (n+2))
    have ht : t ≤ 1 := S.binary _ _ _
    have hl := count_le S u n
    change count S u n + t + a ≤ n+1 at ha
    change b ≤ count S u n + t at hb
    let x := a - (n - count S u n)
    let y := b - count S u n
    have hx : t + x ≤ 1 := by unfold x; omega
    have hy : y ≤ t := by unfold y; omega
    obtain ⟨p,hp,hpn,hpr⟩ := ih (fun i hi => hr i (by omega))
      (fun i j hij hj => hd i j hij (by omega)) (a-x) (b-y)
      (by unfold x; omega) (by unfold y; omega)
    obtain ⟨h1,h2,h3⟩ := hr n (by omega)
    obtain ⟨q,hq,hqn,hqr⟩ := S.leg _ _ _ h1 h2 h3 x y hx hy
    refine ⟨p.append q,?_,?_,?_⟩
    · rw [Walk.length_append,hp,hq,count]
      unfold x y
      omega
    · rw [Walk.tail_support_append,List.nodup_append]
      refine ⟨hpn,hqn,List.disjoint_left.mpr ?_⟩
      intro v hv hw
      obtain ⟨i,hi,he⟩ := hpr v hv
      exact hd i n hi (by omega) (he.symm.trans (hqr v hw))
    · intro v hv
      rw [Walk.tail_support_append,List.mem_append] at hv
      rcases hv with hv | hv
      · obtain ⟨i,hi,he⟩ := hpr v hv
        exact ⟨i,by omega,he⟩
      · exact ⟨n,by omega,hqr v hv⟩

def Goal (G : SimpleGraph V) : Prop :=
  ∃ (e : ℕ) (v : V) (p : G.Walk v v), 2 ≤ e ∧ p.IsCycle ∧ p.length = 2^e

theorem finish (n : ℕ) (hr : route H u n) (hd : distinct u n)
    (hx : u n = u 0) (hy : u (n+1) = u 1) (good : Hit n (count S u n)) : Goal G := by
  obtain ⟨e,a,b,he,ha,hb,hp⟩ := good
  have hh := build S u n hr hd a b ha hb
  rw [hx,hy] at hh
  obtain ⟨p,hl,hn,_⟩ := hh
  have hlen : 3 ≤ p.length := by
    rw [hl,hp]
    exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) he)
  exact ⟨e,_,p,he,Walks.close p hlen hn,hl.trans hp⟩


include S in
theorem square {a b c d : Q} (h1 : H.Adj a b) (h2 : H.Adj b c)
    (h3 : H.Adj c d) (h4 : H.Adj d a) (h5 : a ≠ c) (h6 : b ≠ d) :
    Goal G := by
  let w : ℕ → Q
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | 4 => a
    | _ => b
  have hr : route H w 4 := by
    intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hh with rfl | rfl | rfl | rfl
    · exact ⟨h1,h2,h5⟩
    · exact ⟨h2,h3,h6⟩
    · exact ⟨h3,h4,h5.symm⟩
    · exact ⟨h4,h1,h6.symm⟩
  have hd : distinct w 4 := by
    intro i j hi hj
    have hi' : i=0 ∨ i=1 ∨ i=2 := by omega
    have hj' : j=1 ∨ j=2 ∨ j=3 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
      first | omega | exact h2.ne | exact h6 | exact h1.ne.symm |
        exact h3.ne | exact h5.symm | exact h4.ne
  apply finish S w 4 hr hd rfl rfl
  have hh := count_le S w 4
  by_cases hy : count S w 4 ≤ 2
  · exact hit 4 _ (by decide) (by decide) hh (by omega) (by omega)
  · have hy' : count S w 4 = 3 ∨ count S w 4 = 4 := by omega
    rcases hy' with h | h <;> rw [h]
    · exact ⟨4,1,2,by decide⟩
    · exact ⟨4,0,4,by decide⟩

/-- A unit increment exactly every fourth step. -/
def pulse (i : ℕ) := (i+1)/4 - i/4

theorem pulse_le (i : ℕ) : pulse i ≤ 1 := by unfold pulse; omega

theorem count_exact (s n : ℕ)
    (h : ∀ i < n, S.flag (u i) (u (i+1)) (u (i+2)) = pulse (s+i)) :
    count S u n = (s+n)/4-s/4 := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,h n (by omega),ih (fun i hi => h i (by omega))]
    unfold pulse
    omega

theorem count_hit (s n : ℕ) (hn : 4 ≤ n) (hs : n ≠ 5)
    (h : ∀ i < n-1, S.flag (u i) (u (i+1)) (u (i+2)) = pulse (s+i)) :
    Hit n (count S u n) := by
  cases n with
  | zero => omega
  | succ n =>
    have hh := count_exact S u s n h
    apply hit (n+1) _ hn hs (count_le S u _)
    · rw [count,hh]
      omega
    · rw [count,hh]
      have := S.binary (u n) (u (n+1)) (u (n+2))
      omega


/-- Close a simple segment of the prescribed route. Its last turn is free. -/
theorem segment (s n : ℕ) (hn : 4 ≤ n) (hs : n ≠ 5)
    (last : u (s+n) = u s)
    (unique : ∀ i j, s ≤ i → i < j → j < s+n → u i ≠ u j)
    (adj : ∀ i, s ≤ i → i < s+n → H.Adj (u i) (u (i+1)))
    (pat : ∀ i, s ≤ i → i+1 < s+n →
      S.flag (u i) (u (i+1)) (u (i+2)) = pulse i) : Goal G := by
  let w := fun i => if i ≤ n then u (s+i) else u (s+1)
  have old (i : ℕ) (hi : i ≤ n) : w i = u (s+i) := if_pos hi
  have wrap : w n = u s := (old n le_rfl).trans last
  have over : w (n+1) = u (s+1) := if_neg (by omega)
  have hd : distinct w n := by
    intro i j hij hj
    rw [old (i+1) (by omega)]
    by_cases he : j+1 = n
    · rw [he,wrap]
      exact (unique _ _ le_rfl (by omega) (by omega)).symm
    rw [old (j+1) (by omega)]
    exact unique _ _ (by omega) (by omega) (by omega)
  have link (i : ℕ) (hi : i ≤ n) : H.Adj (w i) (w (i+1)) := by
    by_cases he : i = n
    · rw [he,wrap,over]; exact adj s le_rfl (by omega)
    rw [old i hi,old (i+1) (by omega),← Nat.add_assoc]
    exact adj _ (by omega) (by omega)
  have hr : route H w n := by
    intro i hi
    refine ⟨link i hi.le,link (i+1) (by omega),?_⟩
    rw [old i hi.le]
    by_cases he : i+2 = n+1
    · rw [he,over]; exact (unique _ _ (by omega) (by omega) (by omega)).symm
    by_cases he' : i+2 = n
    · rw [he',wrap]; exact (unique _ _ le_rfl (by omega) (by omega)).symm
    rw [old (i+2) (by omega)]
    exact unique _ _ (by omega) (by omega) (by omega)
  refine finish S w n hr hd (by rw [wrap,old 0 (by omega),Nat.add_zero])
    (by rw [over,old 1 (by omega)]) (count_hit S w s n hn hs ?_)
  intro i hi
  rw [old i (by omega),old (i+1) (by omega),old (i+2) (by omega),
    ← Nat.add_assoc,← Nat.add_assoc]
  exact pat _ (by omega) (by omega)

structure Track (S : Scheme G H) (u : ℕ → Q) (m : ℕ) : Prop where
  adj : ∀ i, i ≤ m → H.Adj (u i) (u (i+1))
  uniq : ∀ i j, i < j → j ≤ m+1 → u i ≠ u j
  pat : ∀ i, i < m → S.flag (u i) (u (i+1)) (u (i+2)) = pulse i

theorem advance (m : ℕ) (t : Track S u m) (ng : ¬ Goal G) :
    ∃ v, Track S v (m+1) := by
  classical
  let avoid := if 1 ≤ m ∧ H.Adj (u (m+1)) (u (m-1)) then u (m-1) else u (m-3)
  obtain ⟨z,hz,hne,hav,hflag⟩ := S.choose _ _ (t.adj m le_rfl) _ (pulse_le m) avoid
  have noThree (hm : 1 ≤ m) : z ≠ u (m-1) := by
    intro he
    have hh : H.Adj (u (m+1)) (u (m-1)) := he ▸ hz
    exact hav (by rw [show avoid = u (m-1) from if_pos ⟨hm,hh⟩,he])
  have noFive (hm : 3 ≤ m) : z ≠ u (m-3) := by
    intro he
    by_cases hh : 1 ≤ m ∧ H.Adj (u (m+1)) (u (m-1))
    · have h1 := t.adj (m-3) (by omega)
      have h2 := t.adj (m-2) (by omega)
      rw [show m-3+1 = m-2 by omega] at h1
      rw [show m-2+1 = m-1 by omega] at h2
      rw [he] at hz
      exact ng (square S h1 h2 hh.2.symm hz (t.uniq _ _ (by omega) (by omega))
        (t.uniq _ _ (by omega) le_rfl))
    exact hav (he.trans (show u (m-3) = avoid from (if_neg hh).symm))
  let v := fun i => if i ≤ m+1 then u i else z
  have old (i : ℕ) (hi : i ≤ m+1) : v i = u i := if_pos hi
  have new : v (m+2) = z := if_neg (by omega)
  have adj (i : ℕ) (hi : i ≤ m+1) : H.Adj (v i) (v (i+1)) := by
    rw [old i hi]
    by_cases he : i = m+1
    · subst i; rw [new]; exact hz
    rw [old (i+1) (by omega)]
    exact t.adj _ (by omega)
  have pat (i : ℕ) (hi : i < m+1) :
      S.flag (v i) (v (i+1)) (v (i+2)) = pulse i := by
    rw [old i hi.le,old (i+1) (by omega)]
    by_cases he : i = m
    · subst i; rw [new]; exact hflag
    rw [old (i+2) (by omega)]
    exact t.pat _ (by omega)
  have unique (i j : ℕ) (hi : i < j) (hj : j ≤ m+1) : v i ≠ v j := by
    rw [old i (by omega),old j hj]
    exact t.uniq _ _ hi hj
  refine ⟨v,adj,?_,pat⟩
  intro i j hij hj he
  by_cases hj' : j ≤ m+1
  · exact unique _ _ hij hj' he
  have hu : z = u i := by
    rw [show j = m+2 by omega,new,old i (by omega)] at he
    exact he.symm
  have hn : 4 ≤ j-i := by
    by_contra hl
    have hi : i = m+1 ∨ i = m ∨ (1 ≤ m ∧ i = m-1) := by omega
    rcases hi with rfl | rfl | ⟨hm,hi⟩
    · exact hz.ne hu.symm
    · exact hne hu
    · exact noThree hm (hu.trans (congrArg u hi))
  have hs : j-i ≠ 5 := by
    intro hh
    exact noFive (by omega) (hu.trans (congrArg u (by omega)))
  exact ng (segment S v i (j-i) hn hs (by rw [show i+(j-i) = j by omega,he])
    (fun a b _ hab hb => unique _ _ hab (by omega))
    (fun a _ ha => adj _ (by omega)) (fun a _ ha => pat _ (by omega)))

/-- The order of the scheme is unrestricted. -/
theorem force [Fintype Q] (S : Scheme G H) :
    ∃ (e : ℕ) (v : V) (p : G.Walk v v), 2 ≤ e ∧ p.IsCycle ∧ p.length = 2^e := by
  classical
  by_contra ng
  have long (m : ℕ) : ∃ v, Track S v m := by
    induction m with
    | zero =>
      obtain ⟨x,y,hxy⟩ := S.start
      let v := fun i : ℕ => if i=0 then x else y
      refine ⟨v,?_,?_,?_⟩
      · intro i hi
        rw [show i = 0 by omega]
        exact hxy
      · intro i j hij hj
        rw [show i = 0 by omega,show j = 1 by omega]
        exact hxy.ne
      · intro i hi; omega
    | succ n ih =>
      obtain ⟨v,hv⟩ := ih
      exact advance S v n hv ng
  obtain ⟨v,hv⟩ := long (Fintype.card Q)
  have inj : Function.Injective (fun i : Fin (Fintype.card Q+1) => v i.val) := by
    intro i j h
    rcases lt_trichotomy i.val j.val with hlt | he | hgt
    · exact (hv.uniq i.val j.val hlt j.isLt.le h).elim
    · exact Fin.ext he
    · exact (hv.uniq j.val i.val hgt i.isLt.le h.symm).elim
  have hh := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at hh
  omega

end Erdos64.Pentagonal

#print axioms Erdos64.Pentagonal.build
#print axioms Erdos64.Pentagonal.hit
#print axioms Erdos64.Pentagonal.force
