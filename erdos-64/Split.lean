import Replay
import Mathlib.Data.List.Sublists

/-!
# Small, independently reducible pieces of the induced-prefix proof

The external generator supplies a list of open vertices, a list of parent
sets and paths justifying some omissions. Every node has its own theorem.
Only its immediate child theorems are used to discharge its obligations.
No node recursively evaluates an entire search in the kernel.
-/

namespace Erdos64.Prefix.Split
open Finset Replay
variable {n : ℕ}

/-- A proposed simple six-edge path. The seven labels are untrusted. -/
structure Path (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  e : Fin n
  f : Fin n
  g : Fin n

set_option synthInstance.maxSize 1024 in
def onPath (s : Finset (Fin n)) (M : Matrix n) (P : Finset (Fin n)) (w : Path n) : Bool :=
  let ⟨a,b,c,d,e,f,g⟩ := w
  decide (a ∈ P ∧ g ∈ P ∧ 7 ≤ #s ∧ 2 ≤ #P ∧ a ≠ g ∧
    b ∈ s ∧ M a b = true ∧ b ≠ a ∧ b ≠ g ∧
    c ∈ s ∧ M b c = true ∧ c ≠ a ∧ c ≠ g ∧ c ≠ b ∧
    d ∈ s ∧ M c d = true ∧ d ≠ a ∧ d ≠ g ∧ d ≠ b ∧ d ≠ c ∧
    e ∈ s ∧ M d e = true ∧ e ≠ a ∧ e ≠ g ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d ∧
    f ∈ s ∧ M e f = true ∧ M f g = true ∧ f ≠ a ∧ f ≠ g ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d ∧ f ≠ e)

set_option synthInstance.maxSize 1024 in
theorem onPath_sound {s : Finset (Fin n)} {M : Matrix n} {P : Finset (Fin n)}
    (w : Path n) (h : onPath s M P w = true) : six s M P = true := by
  obtain ⟨a,b,c,d,e,f,g⟩ := w
  obtain ⟨ha,hg,hs,hp,hag,hb,hab,hba,hbg,hc,hbc,hca,hcg,hcb,
    hd,hcd,hda,hdg,hdb,hdc,he,hde,hea,heg,heb,hec,hed,hf,rest⟩ := of_decide_eq_true h
  apply decide_eq_true
  exact ⟨hs,hp,a,ha,g,hg,hag,b,hb,hab,hba,hbg,c,hc,hbc,hca,hcg,hcb,
    d,hd,hcd,hda,hdg,hdb,hdc,e,he,hde,hea,heg,heb,hec,hed,f,hf,rest⟩

structure State (n : ℕ) where
  r : Fin n
  s : Finset (Fin n)
  M : Matrix n
  b : Option (Fin n)

def start (r : Fin n) : State n := ⟨r, {r}, fun _ _ => false, none⟩

namespace State
variable (a : State n)

def closed : Prop := Refuted a.r a.s (matrixEdge a.M) a.b

def grow (y : Fin n) (P : Finset (Fin n)) : State n :=
  ⟨a.r, insert y a.s, add a.M y P, a.b⟩

def retire (x : Fin n) : State n := {a with b := some x}

def terminal : Bool :=
  let A := active a.r a.s a.M a.b
  decide (3 * (n - #a.s) + (if a.b = none then 1 else 0) < #A + #(double a.r a.s a.M a.b) ∨
    A = ∅ ∧ (a.s ≠ univ ∨ a.b = none))

theorem leaf (h : a.terminal = true) : a.closed := by
  unfold closed
  rcases of_decide_eq_true h with bad | ⟨empty, unfinished⟩
  · apply Refuted.overload
    rw [active_eq,double_eq] at bad
    by_cases hb : a.b = none <;> simpa only [Fintype.card_fin,hb,if_true,if_false] using bad
  · exact Refuted.sealed (by rwa [← active_eq]) unfinished

/-- Check the claimed frontier and every possible parent set. Membership
in the child list is useful only together with the corresponding proof.
An omitted choice must be blocked by a two- or six-edge path. -/
def covers (x y : Fin n) (A : List (Fin n)) (children : List (List (Fin n)))
    (hints : List (Path n)) : Bool :=
  decide (A.toFinset = active a.r a.s a.M a.b ∧ x ∈ A.toFinset ∧ (y ∉ a.s ∨ a.s = univ)) &&
    (if y ∈ a.s then true else
      A.sublists.all fun p =>
        if x ∈ p ∧ p.length ≤ 3 then
          decide (p ∈ children) || common a.s a.M p.toFinset || hints.any (onPath a.s a.M p.toFinset)
        else true)

/-- A conjunction of immediate child proofs in the supplied order. -/
def obligations (y : Fin n) : List (List (Fin n)) → Prop
  | [] => True
  | P :: rest => (a.grow y P.toFinset).closed ∧ obligations y rest

private theorem each (y : Fin n) (ps : List (List (Fin n))) (h : a.obligations y ps)
    (P : List (Fin n)) (hp : P ∈ ps) : (a.grow y P.toFinset).closed := by
  induction ps with
  | nil => simp at hp
  | cons Q qs ih =>
    rw [obligations] at h
    rcases List.mem_cons.mp hp with he | hm
    · exact he.symm ▸ h.1
    · exact ih h.2 hm

def retirement (x : Fin n) : Prop :=
  if a.b = none ∧ x ≠ a.r ∧ deg a.s a.M x = 2 then (a.retire x).closed else True

/-- The sublist check covers every set of eligible parents, even if the
input list has repeated labels. Retirement is a separate obligation. -/
theorem branch (x y : Fin n) (A : List (Fin n)) (ps : List (List (Fin n)))
    (hints : List (Path n)) (h : a.covers x y A ps hints = true)
    (hr : a.retirement x) (hg : a.obligations y ps) : a.closed := by
  obtain ⟨h,hp⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,hx,hy⟩ := of_decide_eq_true h
  unfold closed
  apply Refuted.split x y (by rwa [← active_eq,← ha]) (fun h => hy.resolve_right h)
  · intro hb hn hd
    rw [← deg_eq] at hd
    rw [retirement,if_pos (show a.b = none ∧ x ≠ a.r ∧ deg a.s a.M x = 2 from
      ⟨hb,hn,hd⟩)] at hr
    exact hr
  · intro hy P hpx hs hl hn
    rw [if_neg hy] at hp
    -- Extract exactly P in the order of the certified frontier list.
    let l := A.dedup.filter (fun v => decide (v ∈ P))
    have sub : List.Sublist l A := (List.filter_sublist).trans (List.dedup_sublist _)
    have hlP : l.toFinset = P := by
      ext v
      simp only [l,List.mem_toFinset,List.mem_filter,List.mem_dedup,decide_eq_true_eq]
      exact and_iff_right_of_imp fun h => List.mem_toFinset.mp (by rw [ha,active_eq]; exact hs h)
    have hl' : l.length ≤ 3 := by
      rw [← List.toFinset_card_of_nodup (show l.Nodup from (List.nodup_dedup _).filter _),hlP]
      exact hl
    have hx' : x ∈ l := List.mem_toFinset.mp (by rw [hlP]; exact hpx)
    have hP := List.all_eq_true.mp hp l (List.mem_sublists.mpr sub)
    rw [if_pos ⟨hx',hl'⟩,hlP,Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hP
    rcases hP with (ht | h4) | h8
    · have child := a.each y ps hg l ht
      simp only [closed,grow,add_eq,hlP] at child
      convert child using 1
      ext
      simp
    · exact (hn (common_blocked a.s a.M P (hs.trans (filter_subset _ _)) h4)).elim
    · obtain ⟨w,_,hw⟩ := List.any_eq_true.mp h8
      exact (hn (six_blocked a.s a.M P (hs.trans (filter_subset _ _)) (onPath_sound w hw))).elim

end State

theorem root {n : ℕ} (hn : 4 ≤ n) (h : (start (n := n) ⟨0,by omega⟩).closed) :
    RootRefuted n hn := by
  simp only [State.closed,start] at h
  have hf : matrixEdge (n := n) (fun _ _ => false) = fun _ _ => False := by
    funext x y
    simp [matrixEdge]
  rwa [hf] at h

#print axioms onPath_sound
#print axioms State.leaf
#print axioms State.branch
#print axioms root

end Erdos64.Prefix.Split
