import Mathlib.Data.Fin.Basic

/-! Labels for a chain that attains diameter 2k−1 with k outer-connected dominators. -/
namespace OuterDiameter.Tight
set_option maxHeartbeats 5000000

def off (k : ℕ) : ℕ := 1-k%2
def top (k : ℕ) : ℕ := 2*k-1
def count (k : ℕ) : ℕ := top k-off k
def raw (t : ℕ) : ℕ := 2*(t/4)+t%2
def translated {k : ℕ} (p : Fin (count k)) : ℕ := p.val+3*off k

theorem offset (k : ℕ) : off k≤1 ∧ k%2+off k=1 := by unfold off; omega
theorem count_pos {k : ℕ} (pos : 0<k) : 0<count k := by
  have h := offset k
  unfold count top
  omega

private theorem raw_bounds (t e : ℕ) (e1 : e≤1) (lo : 3*e≤t) :
    e≤raw t ∧ 2*raw t≤t+1 := by
  unfold raw
  omega

def parent {k : ℕ} (p : Fin (count k)) : Fin k :=
  ⟨raw (translated p)-off k,by
    have H := offset k
    have h := p.isLt
    have x := raw_bounds (translated p) (off k) H.1 (by unfold translated; omega)
    unfold translated at x ⊢
    unfold count top at h
    omega⟩

theorem parent_adj_ne {k : ℕ} {p q : Fin (count k)}
    (step : p.val+1=q.val) : parent p≠parent q := by
  intro e
  have E := congrArg Fin.val e
  change raw (translated p)-off k=raw (translated q)-off k at E
  have h := offset k
  have bp := (raw_bounds (translated p) (off k) h.1 (by unfold translated; omega)).1
  have bq := (raw_bounds (translated q) (off k) h.1 (by unfold translated; omega)).1
  have R : raw (translated p)=raw (translated q) := by omega
  unfold raw translated at R
  omega

def outerHeight {k : ℕ} (p : Fin (count k)) : ℕ := p.val+off k
def centerHeight {k : ℕ} (i : Fin k) : ℕ := 2*i.val+(i.val+k)%2

private theorem raw_height (t : ℕ) :
    2*raw t+(1-raw t%2)≤t+1 ∧ t≤2*raw t+(1-raw t%2)+1 := by
  unfold raw
  omega

theorem height_attachment {k : ℕ} (p : Fin (count k)) :
    outerHeight p≤centerHeight (parent p)+1 ∧ centerHeight (parent p)≤outerHeight p+1 := by
  have h := offset k
  have near := raw_height (translated p)
  have bp := (raw_bounds (translated p) (off k) h.1 (by unfold translated; omega)).1
  change p.val+off k≤2*(raw (translated p)-off k)+((raw (translated p)-off k)+k)%2+1 ∧
    2*(raw (translated p)-off k)+((raw (translated p)-off k)+k)%2≤p.val+off k+1
  unfold translated at near ⊢ bp
  omega

private def rawHome (m e : ℕ) : ℕ :=
  if m%2=0 then 2*m else if m=1∧e=1 then 3 else 2*m-1

private theorem raw_home_rec (m e : ℕ) : raw (rawHome m e)=m := by
  unfold rawHome
  split
  · unfold raw; omega
  · split
    · rename_i h
      rw [h.1]
      decide
    · unfold raw; omega

private theorem home_bounds {k : ℕ} (i : Fin k) :
    3*off k≤rawHome (i.val+off k) (off k) ∧
      rawHome (i.val+off k) (off k)<top k+2*off k := by
  have h := offset k
  have bound := i.isLt
  unfold rawHome top
  split <;> try omega
  split <;> omega

def home {k : ℕ} (i : Fin k) : Fin (count k) :=
  ⟨rawHome (i.val+off k) (off k)-3*off k,by
    have h := home_bounds i
    have n := i.isLt
    have offB := offset k
    unfold count top at *
    omega⟩

theorem home_parent {k : ℕ} (i : Fin k) : parent (home i)=i := by
  have h := home_bounds i
  apply Fin.ext
  change raw (rawHome (i.val+off k) (off k)-3*off k+3*off k)-off k=i.val
  rw [Nat.sub_add_cancel h.1,raw_home_rec,Nat.add_sub_cancel]

theorem first_height {k : ℕ} (pos : 0<k) (even : off k=1) :
    centerHeight (⟨0,pos⟩ : Fin k)=0 := by
  have h := offset k
  change 2*0+(0+k)%2=0
  omega

theorem last_height {k : ℕ} (pos : 0<k) :
    centerHeight (⟨k-1,by omega⟩ : Fin k)=top k := by
  change 2*(k-1)+((k-1)+k)%2=2*k-1
  omega

#print axioms height_attachment
#print axioms home_parent
end OuterDiameter.Tight
