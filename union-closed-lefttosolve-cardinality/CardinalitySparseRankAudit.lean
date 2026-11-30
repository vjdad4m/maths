import CardinalityEightOneSevenBoard

namespace UnionClosedBoundary.SparseRankAudit
open Finset EightOneSeven

def triples : List ℕ := (List.range 256).filter fun a => width a == 3
def marked : Finset ℕ := {7,25}
def candidates : List ℕ := triples.filter (fun a => a != 7 && a != 25)

def record (r a b : ℕ) (l : List ℕ) : List ℕ :=
  let c := a ||| b
  if width c == r && !(l.contains c) then c::l else l

def addJoins (r a : ℕ) (chosen : List ℕ) (l : List ℕ) : List ℕ :=
  chosen.foldl (fun acc b => record r a b acc) l

def canAdd (fc sc : Nat) (ch f s : List Nat) (a : Nat) : Bool :=
  decide ((addJoins 5 a ch f).length ≤ fc ∧ (addJoins 6 a ch s).length ≤ sc)

def searchSparse (fc sc : Nat) : Nat → Nat → List Nat → List Nat → List Nat → List Nat → Bool
  | _, 0, _, _, f, s => decide (f.length ≤ fc ∧ s.length ≤ sc)
  | 0, _+1, _, _, _, _ => false
  | _+1, _+1, [], _, _, _ => false
  | fuel+1, n+1, a::xs, ch, f, s =>
    if xs.length < n || f.length > fc || s.length > sc then false else
      let f' := addJoins 5 a ch f
      let s' := addJoins 6 a ch s
      searchSparse fc sc fuel n (xs.filter (canAdd fc sc (a::ch) f' s')) (a::ch) f' s' ||
      searchSparse fc sc fuel (n+1) xs ch f s

def ledger (M : Finset ℕ) (r : ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ ∀ a ∈ l, a ∈ M ∧ width a = r

theorem addJoins_ledger (M : Finset ℕ)
    (hu : ∀ a ∈ M, ∀ b ∈ M, a ||| b ∈ M)
    (r a : ℕ) (ha : a ∈ M) (ch l : List ℕ)
    (hc : ∀ b ∈ ch, b ∈ M) (hl : ledger M r l) :
    ledger M r (addJoins r a ch l) := by
  induction ch generalizing l with
  | nil => exact hl
  | cons b bs ih =>
    apply ih _ (fun i hi => hc i (List.mem_cons_of_mem _ hi))
    change ledger M r (record r a b l)
    unfold record
    dsimp only
    split
    · rename_i h
      simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
      refine ⟨List.nodup_cons.mpr ⟨(fun he => by have hh := List.contains_iff_mem.mpr he; rw [h.2] at hh; contradiction),hl.1⟩,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨hu a ha b (hc b List.mem_cons_self),h.1⟩
      · exact hl.2 z hz
    · exact hl

theorem ledger_length (M : Finset ℕ) (r : ℕ) (l : List ℕ) (h : ledger M r l) :
    l.length ≤ (M.filter (fun a => width a = r)).card := by
  rw [← List.toFinset_card_of_nodup h.1]
  exact card_le_card (fun a ha => mem_filter.mpr (h.2 _ (List.mem_toFinset.mp ha)))

/-- Branch-and-bound is only allowed to refuse a branch when the number
of already forced quintics or sextics exceeds the actual family bound. -/
theorem searchSparse_complete (M : Finset ℕ) (fc sc : ℕ)
    (hu : ∀ a ∈ M, ∀ b ∈ M, a ||| b ∈ M)
    (h5 : (M.filter (fun a => width a = 5)).card ≤ fc)
    (h6 : (M.filter (fun a => width a = 6)).card ≤ sc)
    (fuel n : ℕ) (xs ch f s : List ℕ) (R : Finset ℕ)
    (hlen : xs.length ≤ fuel) (hR : ∀ a ∈ R, a ∈ xs ∧ a ∈ M) (hn : R.card = n)
    (hch : ∀ a ∈ ch, a ∈ M) (hf : ledger M 5 f) (hs : ledger M 6 s) :
    searchSparse fc sc fuel n xs ch f s = true := by
  induction fuel generalizing n xs ch f s R with
  | zero =>
    have hv : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst xs
    have hr : R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact List.not_mem_nil (hR a ha).1
    simp [hr] at hn
    subst n
    exact decide_eq_true_eq.mpr ⟨(ledger_length _ _ _ hf).trans h5,(ledger_length _ _ _ hs).trans h6⟩
  | succ fuel ih =>
    cases n with
    | zero =>
      exact decide_eq_true_eq.mpr ⟨(ledger_length _ _ _ hf).trans h5,(ledger_length _ _ _ hs).trans h6⟩
    | succ n =>
      cases xs with
      | nil =>
        exfalso
        obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < R.card)
        exact List.not_mem_nil (hR a ha).1
      | cons a xs =>
        have hxs : xs.length ≤ fuel := by simpa using hlen
        have hr : R.card ≤ xs.length+1 :=
          (card_le_card (fun a ha => List.mem_toFinset.mpr (hR a ha).1)).trans (List.toFinset_card_le _)
        have hmin : ¬ xs.length < n := by omega
        have hf3 : ¬ f.length > fc := fun h => (not_lt_of_ge ((ledger_length _ _ _ hf).trans h5)) h
        have hs2 : ¬ s.length > sc := fun h => (not_lt_of_ge ((ledger_length _ _ _ hs).trans h6)) h
        rw [searchSparse]
        simp only [hmin,hf3,hs2,decide_false,Bool.or_self,Bool.false_eq_true,if_false]
        by_cases ha : a ∈ R
        · have haM := (hR a ha).2
          have hre (v : ℕ) (hv : v ∈ R.erase a) : v ∈ xs ∧ v ∈ M := by
            obtain ⟨hne,hvR⟩ := mem_erase.mp hv
            obtain ⟨hl,hM⟩ := hR v hvR
            exact ⟨(List.mem_cons.mp hl).resolve_left hne,hM⟩
          have hc' (b : ℕ) (hb : b ∈ a::ch) : b ∈ M := by
            rcases List.mem_cons.mp hb with rfl|h
            · exact haM
            · exact hch b h
          have hcn : (R.erase a).card = n := by rw [card_erase_of_mem ha,hn]; omega
          have hf' := addJoins_ledger M hu _ _ haM _ _ hch hf
          have hs' := addJoins_ledger M hu _ _ haM _ _ hch hs
          have adm (v : ℕ) (hv : v ∈ M) :
              canAdd fc sc (a::ch) (addJoins 5 a ch f) (addJoins 6 a ch s) v = true :=
            decide_eq_true_eq.mpr ⟨
              (ledger_length _ _ _ (addJoins_ledger M hu 5 v hv _ _ hc' hf')).trans h5,
              (ledger_length _ _ _ (addJoins_ledger M hu 6 v hv _ _ hc' hs')).trans h6⟩
          have hRF (v : ℕ) (hv : v ∈ R.erase a) :
              v ∈ xs.filter (canAdd fc sc (a::ch) (addJoins 5 a ch f) (addJoins 6 a ch s)) ∧ v ∈ M :=
            ⟨List.mem_filter.mpr ⟨(hre v hv).1,adm v (hre v hv).2⟩,(hre v hv).2⟩
          have hlf := (List.length_filter_le (p := canAdd fc sc (a::ch) (addJoins 5 a ch f) (addJoins 6 a ch s))
            (l := xs)).trans hxs
          simp only [ih _ _ _ _ _ _ hlf hRF hcn hc' hf' hs',Bool.true_or]
        · have hre (v : ℕ) (hv : v ∈ R) : v ∈ xs ∧ v ∈ M := by
            obtain ⟨hl,hM⟩ := hR v hv
            exact ⟨(List.mem_cons.mp hl).resolve_left (fun he => ha (he ▸ hv)),hM⟩
          simp only [ih _ _ _ _ _ _ hxs hre hn hch hf hs,Bool.or_true]

#print axioms searchSparse_complete
end UnionClosedBoundary.SparseRankAudit
