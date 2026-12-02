import PlaneDiagram

/-! Disjoint rectangular slots for pieces of a planar assembly.
Core vertices occur at integral multiples of 100 on a spine. -/
namespace PlaneSlots
open PlanarCertificates PlaneDiagram
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def bx (i : ℕ) : ℝ := 100*(i:ℝ)
structure Slot where
  key : ℕ
  sub : Fin 3
  down : Bool

def sx (s : Slot) : ℝ := bx s.key+10*(s.sub.val-1:ℝ)
def hy (s : Slot) : ℝ := if s.down then -10 else 0
def py (s : Slot) : ℝ := if s.down then -20 else 10
def owner (s : Slot) : Point := (bx s.key,hy s)
def port (s : Slot) : Point := (sx s,py s)
def localBox (s : Slot) (p : Point) : Prop :=
  sx s-1≤p.1 ∧ p.1≤sx s+1 ∧ (if s.down then p.2≤ -20 else 10≤p.2)
def link (s : Slot) (p : Point) : Prop := Segment (owner s) (port s) p
def horizontal (i : ℕ) (p : Point) : Prop := bx i≤p.1 ∧ p.1≤bx (i+1) ∧ p.2=0
def vertical (i : ℕ) (p : Point) : Prop := p.1=bx i ∧ -10≤p.2 ∧ p.2≤0

private theorem adjacent_keys (i j : ℕ) (h : i≠j) :
    bx i+22 < bx j ∨ bx j+22 < bx i := by
  rcases Nat.lt_or_gt_of_ne h with l|l
  · have L : (i:ℝ)+1≤(j:ℝ) := by exact_mod_cast l
    left; unfold bx; linarith
  · have L : (j:ℝ)+1≤(i:ℝ) := by exact_mod_cast l
    right; unfold bx; linarith

theorem slot_offset (s : Slot) : bx s.key-10 ≤ sx s ∧ sx s ≤ bx s.key+10 := by
  have P : (0:ℝ)≤s.sub.val := Nat.cast_nonneg _
  have K : (s.sub.val:ℝ)≤2 := by exact_mod_cast (show s.sub.val≤2 by omega)
  unfold sx
  constructor <;> linarith

theorem localNear {s p} (h : localBox s p) : bx s.key-11≤p.1 ∧ p.1≤bx s.key+11 := by
  obtain ⟨hl,hr,_⟩ := h
  have b := slot_offset s
  constructor <;> linarith [b.1,b.2]

theorem linkNear {s p} (h : link s p) : bx s.key-10≤p.1 ∧ p.1≤bx s.key+10 := by
  have d := slot_offset s
  refine segment_x_bounds h ?_ d.1 ?_ d.2
  all_goals linarith [show (owner s).1=bx s.key from rfl]

theorem portNear (s : Slot) : bx s.key-10≤(port s).1 ∧ (port s).1≤bx s.key+10 :=
  slot_offset s

theorem linkUp {s p} (h : link s p) (e : s.down=false) : 0≤p.2 ∧ p.2≤10 := by
  apply segment_y_bounds h <;> norm_num [owner,port,hy,py,e]
theorem linkDown {s p} (h : link s p) (e : s.down=true) : -20≤p.2 ∧ p.2≤ -10 := by
  apply segment_y_bounds h <;> norm_num [owner,port,hy,py,e]

theorem linkAtOwner {s p} (h : link s p) (e : p.2=hy s) : p=owner s := by
  apply y_at_a h _ e
  cases b:s.down <;> norm_num [owner,port,hy,py,b]
theorem linkAtPort {s p} (h : link s p) (e : p.2=py s) : p=port s := by
  apply y_at_b h _ e
  cases b:s.down <;> norm_num [owner,port,hy,py,b]

theorem localContact {s t p} (a : localBox s p) (b : localBox t p) : s=t := by
  have K : s.key=t.key := by
    by_contra q
    rcases adjacent_keys _ _ q with z|z <;>
      linarith [(localNear a).1,(localNear a).2,(localNear b).1,(localNear b).2]
  have D : s.down=t.down := by
    cases es:s.down <;> cases et:t.down
    · rfl
    · have a := a.2.2; have b := b.2.2
      simp [es,et] at a b
      linarith
    · have a := a.2.2; have b := b.2.2
      simp [es,et] at a b
      linarith
    · rfl
  have I : s.sub=t.sub := by
    by_contra q
    have ne : s.sub.val≠t.sub.val := fun h=>q (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne ne with l|l
    · have L : (s.sub.val:ℝ)+1≤(t.sub.val:ℝ) := by exact_mod_cast l
      have s1:=a.2.1; have t0:=b.1
      simp only [sx,K] at s1
      simp only [sx] at t0
      linarith
    · have L : (t.sub.val:ℝ)+1≤(s.sub.val:ℝ) := by exact_mod_cast l
      have s0:=a.1; have t1:=b.2.1
      simp only [sx,K] at s0
      simp only [sx] at t1
      linarith
  cases s; cases t; congr

theorem localLink {s t p} (a : localBox s p) (b : link t p) : s=t ∧ p=port t := by
  have Y : p.2=py t := by
    have l := a.2.2
    cases e:t.down
    · have H := linkUp b e
      cases c:s.down <;> simp [e,c,py] at l ⊢ <;> linarith [H.1,H.2]
    · have H := linkDown b e
      cases c:s.down <;> simp [e,c,py] at l ⊢ <;> linarith [H.1,H.2]
  have C := linkAtPort b Y
  have L : localBox t p := by
    rw [C]; unfold localBox
    simp only [port]
    refine ⟨by linarith, by linarith,?_⟩
    cases e:t.down <;> norm_num [e,py]
  exact ⟨localContact a L,C⟩

theorem linksContact {s t p} (a : link s p) (b : link t p) :
    s.key=t.key ∧ s.down=t.down := by
  refine ⟨?_,?_⟩
  · by_contra q
    rcases adjacent_keys _ _ q with z|z <;>
      linarith [(linkNear a).1,(linkNear a).2,(linkNear b).1,(linkNear b).2]
  · cases es:s.down <;> cases et:t.down
    · rfl
    · linarith [(linkUp a es).1,(linkDown b et).2]
    · linarith [(linkDown a es).2,(linkUp b et).1]
    · rfl

theorem noLocalHorizontal {s i p} (a : localBox s p) (b : horizontal i p) : False := by
  have l:=a.2.2
  cases e:s.down <;> simp [e] at l <;> linarith [b.2.2]
theorem noLocalVertical {s i p} (a : localBox s p) (b : vertical i p) : False := by
  have l:=a.2.2
  cases e:s.down <;> simp [e] at l <;> linarith [b.2.1,b.2.2]

theorem keyInInterval {n i : ℕ} (a : bx i≤bx n) (b : bx n≤bx (i+1)) :
    n=i ∨ n=i+1 := by
  unfold bx at a b
  have A : (i:ℝ)≤(n:ℝ) := by linarith
  have B : (n:ℝ)≤((i+1:ℕ):ℝ) := by linarith
  have aa : i≤n := by exact_mod_cast A
  have bb : n≤i+1 := by exact_mod_cast B
  omega

theorem linkHorizontal {s i p} (a : link s p) (b : horizontal i p) :
    s.down=false ∧ (s.key=i ∨ s.key=i+1) := by
  cases e:s.down
  · have Y : p.2=hy s := by simpa [hy,e] using b.2.2
    have C := linkAtOwner a Y
    have B : bx i≤bx s.key ∧ bx s.key≤bx (i+1) := by
      have B := b; rw [C] at B; exact ⟨B.1,B.2.1⟩
    exact ⟨rfl,keyInInterval B.1 B.2⟩
  · exfalso; linarith [(linkDown a e).2,b.2.2]

theorem linkVertical {s i p} (a : link s p) (b : vertical i p) : s.key=i := by
  by_contra q
  rcases adjacent_keys _ _ q with z|z <;> linarith [(linkNear a).1,(linkNear a).2,b.1]

theorem horizontalContact {i j p} (a : horizontal i p) (b : horizontal j p) :
    i=j ∨ i+1=j ∨ j+1=i := by
  have A : (i:ℝ)≤((j+1:ℕ):ℝ) := by
    have h:=a.1; have z:=b.2.1; unfold bx at h z; linarith
  have B : (j:ℝ)≤((i+1:ℕ):ℝ) := by
    have h:=b.1; have z:=a.2.1; unfold bx at h z; linarith
  have C : i≤j+1 := by exact_mod_cast A
  have D : j≤i+1 := by exact_mod_cast B
  omega
theorem verticalContact {i j p} (a : vertical i p) (b : vertical j p) : i=j := by
  have h:=a.1.symm.trans b.1
  unfold bx at h
  have e : (i:ℝ)=(j:ℝ) := by linarith
  exact_mod_cast e
theorem horizontalVertical {i j p} (a : horizontal i p) (b : vertical j p) :
    j=i ∨ j=i+1 := by
  have lo:=a.1; have hi:=a.2.1
  rw [b.1] at lo hi
  exact keyInInterval lo hi

#print axioms localLink
#print axioms linkHorizontal
end PlaneSlots
