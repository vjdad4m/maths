import Prefix
import Mathlib.Data.Finset.Max

/-!
# A kernel-reducible checker for small prefix refutations

This version checks all sets of possible parents without symmetry pruning.
It recognizes paths of lengths two and six. Skipping length fourteen
can only prevent the checker from returning true.
-/

namespace Erdos64.Prefix
open Finset
namespace Replay
variable {n : ℕ}
abbrev Matrix (n : ℕ) := Fin n → Fin n → Bool

def deg (s : Finset (Fin n)) (M : Matrix n) (x : Fin n) :=
  #(s.filter fun y => M x y = true)

def slots (r : Fin n) (b : Option (Fin n)) (x : Fin n) : ℕ :=
  if x = r ∨ b = some x then 2 else 3

def active (r : Fin n) (s : Finset (Fin n)) (M : Matrix n) (b : Option (Fin n)) :=
  s.filter fun x => deg s M x < slots r b x

def double (r : Fin n) (s : Finset (Fin n)) (M : Matrix n) (b : Option (Fin n)) :=
  s.filter fun x => deg s M x + 2 ≤ slots r b x

def add (M : Matrix n) (y : Fin n) (P : Finset (Fin n)) (u v : Fin n) :=
  if u = y then decide (v ∈ P) else if v = y then decide (u ∈ P) else M u v

def common (s : Finset (Fin n)) (M : Matrix n) (P : Finset (Fin n)) : Bool :=
  decide (∃ a ∈ P, ∃ c ∈ P, a ≠ c ∧ ∃ z ∈ s, a ≠ z ∧ c ≠ z ∧ M a z = true ∧ M z c = true)

set_option synthInstance.maxSize 1024 in
/-- Six old edges between two parents would close a cycle of length eight. -/
def six (s : Finset (Fin n)) (M : Matrix n) (P : Finset (Fin n)) : Bool :=
  decide (7 ≤ #s ∧ 2 ≤ #P ∧ ∃ a ∈ P, ∃ g ∈ P, a ≠ g ∧
    ∃ b ∈ s, M a b = true ∧ b ≠ a ∧ b ≠ g ∧
    ∃ c ∈ s, M b c = true ∧ c ≠ a ∧ c ≠ g ∧ c ≠ b ∧
    ∃ d ∈ s, M c d = true ∧ d ≠ a ∧ d ≠ g ∧ d ≠ b ∧ d ≠ c ∧
    ∃ e ∈ s, M d e = true ∧ e ≠ a ∧ e ≠ g ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d ∧
    ∃ f ∈ s, M e f = true ∧ M f g = true ∧ f ≠ a ∧ f ≠ g ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d ∧ f ≠ e)

def fresh (r : Fin n) (s : Finset (Fin n)) : Fin n :=
  if h : (univ \ s).Nonempty then (univ \ s).min' h else r

/-- Fuel exhaustion rejects the proof. A successful terminal graph also
rejects it. A fresh label is used only if it is outside the old prefix. -/
def check (r : Fin n) : ℕ → Finset (Fin n) → Matrix n → Option (Fin n) → Bool
  | 0, _, _, _ => false
  | k+1, s, M, b =>
    let A := active r s M b
    if 3 * (n - #s) + (if b = none then 1 else 0) < #A + #(double r s M b) then true
    else if h : A.Nonempty then
      let x := A.min' h
      let y := fresh r s
      let retired := if b = none ∧ x ≠ r ∧ deg s M x = 2 then
        check r k s M (some x) else true
      retired && (if y ∈ s then true else
        decide (∀ P ∈ A.powerset, x ∈ P → #P ≤ 3 →
          common s M P = true ∨ six s M P = true ∨ check r k (insert y s) (add M y P) b = true))
    else decide (s ≠ univ ∨ b = none)

def test (n : ℕ) (hn : 4 ≤ n) :=
  let r : Fin n := ⟨0,by omega⟩
  check r (n+1) {r} (fun _ _ => false) none

private theorem deg_eq (s : Finset (Fin n)) (M : Matrix n) (x : Fin n) :
    deg s M x = degree s (matrixEdge M) x := by
  unfold deg degree
  apply congrArg Finset.card
  ext
  simp [matrixEdge]

private theorem slots_eq (r : Fin n) (b : Option (Fin n)) (x : Fin n) :
    slots r b x = quota r b x := by
  unfold slots quota
  split <;> rfl

private theorem active_eq (r : Fin n) (s : Finset (Fin n)) (M : Matrix n) (b : Option (Fin n)) :
    active r s M b = front r s (matrixEdge M) b := by
  ext
  simp [active,front,deg_eq,slots_eq]

private theorem double_eq (r : Fin n) (s : Finset (Fin n)) (M : Matrix n) (b : Option (Fin n)) :
    double r s M b = two r s (matrixEdge M) b := by
  ext
  simp [double,two,deg_eq,slots_eq]

private theorem add_eq (M : Matrix n) (y : Fin n) (P : Finset (Fin n)) :
    matrixEdge (add M y P) = extend (matrixEdge M) y P := by
  funext a c
  apply propext
  by_cases ha : a = y <;> by_cases hc : c = y <;> simp [matrixEdge,add,extend,ha,hc]

private theorem fresh_spec (r : Fin n) (s : Finset (Fin n)) (hs : s ≠ univ) :
    fresh r s ∉ s := by
  have hn : (univ \ s).Nonempty := by
    by_contra he
    apply hs
    apply Subset.antisymm (subset_univ s)
    intro x hx
    by_contra hm
    exact he ⟨x,mem_sdiff.mpr ⟨hx,hm⟩⟩
  rw [fresh,dif_pos hn]
  exact (mem_sdiff.mp (min'_mem _ _)).2

theorem common_blocked (s : Finset (Fin n)) (M : Matrix n) (P : Finset (Fin n))
    (hp : P ⊆ s) (h : common s M P = true) : Blocked s (matrixEdge M) P := by
  obtain ⟨a,ha,c,hc,hac,z,hz,haz,hcz,ha',hc'⟩ := of_decide_eq_true h
  let f (i : Fin 3) := if i.val = 0 then a else if i.val = 1 then z else c
  refine ⟨2,Or.inl rfl,f,?_,?_,ha,hc,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,hac,haz,hcz,Ne.symm hac,Ne.symm haz,Ne.symm hcz]
  · intro i
    fin_cases i <;> simp [f,hp ha,hz,hp hc]
  · intro i
    fin_cases i
    · exact ha'
    · exact hc'

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem six_blocked (s : Finset (Fin n)) (M : Matrix n) (P : Finset (Fin n))
    (hp : P ⊆ s) (h : six s M P = true) : Blocked s (matrixEdge M) P := by
  obtain ⟨_,_,a,ha,g,hg,hag,b,hb,hab,hba,hbg,c,hc,hbc,hca,hcg,hcb,
    d,hd,hcd,hda,hdg,hdb,hdc,e,he,hde,hea,heg,heb,hec,hed,f,hf,
    hef,hfg,hfa,hfg',hfb,hfc,hfd,hfe⟩ := of_decide_eq_true h
  let w (i : Fin 7) :=
    if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c
    else if i.val = 3 then d else if i.val = 4 then e else if i.val = 5 then f else g
  have w0 : w 0 = a := rfl
  have w1 : w 1 = b := rfl
  have w2 : w 2 = c := rfl
  have w3 : w 3 = d := rfl
  have w4 : w 4 = e := rfl
  have w5 : w 5 = f := rfl
  have w6 : w 6 = g := rfl
  refine ⟨6,Or.inr (Or.inl rfl),w,?_,?_,ha,hg,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [w0,w1,w2,w3,w4,w5,w6] <;> intro eq <;>
      first | contradiction | (symm at eq; contradiction)
  · intro i
    fin_cases i <;> simp [w0,w1,w2,w3,w4,w5,w6,hp ha,hb,hc,hd,he,hf,hp hg]
  · intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
    · exact hde
    · exact hef
    · exact hfg

theorem check_sound (r : Fin n) (k : ℕ) (s : Finset (Fin n)) (M : Matrix n)
    (b : Option (Fin n)) (h : check r k s M b = true) :
    Refuted r s (matrixEdge M) b := by
  induction k generalizing s M b with
  | zero => simp [check] at h
  | succ k ih =>
    rw [check] at h
    dsimp only at h
    by_cases bad : 3 * (n - #s) + (if b = none then 1 else 0) <
        #(active r s M b) + #(double r s M b)
    · apply Refuted.overload
      rw [active_eq,double_eq] at bad
      by_cases hb : b = none <;> simpa only [Fintype.card_fin,hb,if_true,if_false] using bad
    rw [if_neg bad] at h
    split at h
    · rename_i ha
      let x := (active r s M b).min' ha
      let y := fresh r s
      have hx : x ∈ active r s M b := min'_mem _ _
      obtain ⟨hr,hg⟩ := Bool.and_eq_true_iff.mp h
      apply Refuted.split x y (by rwa [← active_eq]) (fresh_spec r s)
      · intro hb hn hd
        rw [← deg_eq] at hd
        have he : b = none ∧ x ≠ r ∧ deg s M x = 2 := ⟨hb,hn,hd⟩
        rw [if_pos he] at hr
        exact ih _ _ _ hr
      · intro hy P hp hs hl hc
        rw [if_neg hy] at hg
        have hP := of_decide_eq_true hg P (mem_powerset.mpr (by rwa [active_eq])) hp hl
        rcases hP with hP | hP | hP
        · exact (hc (common_blocked s M P (hs.trans (filter_subset _ _)) hP)).elim
        · exact (hc (six_blocked s M P (hs.trans (filter_subset _ _)) hP)).elim
        · have child := ih _ _ _ hP
          rw [add_eq] at child
          convert child using 1
          ext
          simp [y]
    · rename_i hn
      apply Refuted.sealed
      · rw [← active_eq]
        exact not_nonempty_iff_eq_empty.mp hn
      · exact of_decide_eq_true h

theorem root_of_test (n : ℕ) (hn : 4 ≤ n) (h : test n hn = true) : RootRefuted n hn := by
  let r : Fin n := ⟨0,by omega⟩
  have ht := check_sound r (n+1) {r} (fun _ _ => false) none h
  have hf : matrixEdge (n := n) (fun _ _ => false) = fun _ _ => False := by
    funext x y
    simp [matrixEdge]
  rwa [hf] at ht

/- Kernel regression tests. In the seven-vertex path, the two ends have
a simple six-edge path. The pair 0 and 4 has a six-edge walk, but only by
repeating vertices. A full, saturated state with both defects assigned
must never be certified just by the absence of an active vertex. -/
private def line : Matrix 7 := fun i j =>
  decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)

example : six univ line {0,6} = true := by decide +kernel
example : six univ line {0,4} = false := by decide +kernel
example : common univ line {0,2} = true := by decide +kernel
example : common univ line {0,1} = false := by decide +kernel

private def diamond : Matrix 4 := fun i j =>
  decide (i ≠ j ∧ (2 ≤ i.val ∨ 2 ≤ j.val))

example : check 0 1 univ diamond (some 1) = false := by decide +kernel
example : check 0 0 ({0} : Finset (Fin 4)) (fun _ _ => false) none = false := by decide +kernel

/- Both refutations use kernel reduction of the checker. -/
theorem root_four : RootRefuted 4 (by decide) :=
  root_of_test _ _ (by decide +kernel)

theorem root_six : RootRefuted 6 (by decide) :=
  root_of_test _ _ (by decide +kernel)

theorem certificates_six : Certificates 6 := by
  intro n hn he hu
  have : n = 4 ∨ n = 6 := by omega
  rcases this with rfl | rfl
  · exact root_four
  · exact root_six

theorem labelled_six : LabelledSearch 6 := certificates_labelled certificates_six

/-- The still missing proof trees for the 144-vertex bound. -/
def Remaining34 : Prop :=
  ∀ n : ℕ, ∀ hn : 8 ≤ n, n % 2 = 0 → n ≤ 34 → RootRefuted n (by omega)

theorem finish (rest : Remaining34) : Certificates 34 := by
  intro n hn he hu
  by_cases hlo : 8 ≤ n
  · exact rest n hlo he hu
  · exact certificates_six n hn he (by omega)

theorem remaining_bipartite_144 {V : Type} [Fintype V] [Nonempty V]
    (rest : Remaining34) (E : V → V → Prop) (hs : ∀ v w, E v w → E w v)
    (hbi : Bipartite E) (hd : ∀ v, degree univ E v = 3)
    (hfree : ¬ HasPowerCycle univ E) : 144 ≤ Fintype.card V :=
  certificates_bipartite_144 (finish rest) E hs hbi hd hfree

#print axioms common_blocked
#print axioms six_blocked
#print axioms check_sound
#print axioms root_of_test
#print axioms root_four
#print axioms root_six
#print axioms labelled_six
#print axioms remaining_bipartite_144

end Replay
end Erdos64.Prefix
