import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

namespace Kneser231319Search

abbrev Domains := List (Nat × Nat)

def bits (mask : Nat) : List Nat := (List.range 8).filter (fun i => mask.testBit i)
def keys : List Nat := (List.range 256).filter (fun a => (bits a).length == 3 && a != 7)

def initial (exceptionalPairs : List Nat) : Domains := keys.map fun a =>
  (a, (exceptionalPairs.filter (fun p => a == 248 ^^^ p)).foldl
    (fun d p => d &&& (255 ^^^ p)) (255 ^^^ a))

def Holds (f : Nat → Nat) (ds : Domains) : Prop :=
  ∀ a d, (a,d) ∈ ds → d.testBit (f a) = true

def Bounded (f : Nat → Nat) : Prop := ∀ a, f a < 8

def Compatible (f : Nat → Nat) : Prop :=
  ∀ a ∈ keys, ∀ b ∈ keys, a &&& b = 0 →
      b.testBit (f a) = true ∨ a.testBit (f b) = true

def ValidKeys (ds : Domains) : Prop := ∀ a d, (a,d) ∈ ds → a ∈ keys

def shrink (a d : Nat) (ds : Domains) : Domains :=
  ds.map fun (b,e) =>
    if a &&& b == 0 && d &&& b == 0 then (b,e &&& a) else (b,e)

theorem shrink_preserves {f : Nat → Nat} {ds : Domains} {a d : Nat}
    (hf : Holds f ds) (hv : ValidKeys ds) (ha : a ∈ keys)
    (hd : d.testBit (f a) = true) (hc : Compatible f) :
    Holds f (shrink a d ds) ∧ ValidKeys (shrink a d ds) := by
  have step (b e : Nat) (h : (b,e) ∈ ds) (hab : a &&& b = 0)
      (hdb : d &&& b = 0) : (e &&& a).testBit (f b) = true := by
    have hb := hc a ha b (hv b e h) hab
    have hn : b.testBit (f a) ≠ true := by
      intro h'
      have hz := congrArg (fun n : Nat => n.testBit (f a)) hdb
      simp [Nat.testBit_and,hd,h'] at hz
    simp [Nat.testBit_and,hf b e h,hb.resolve_left hn]
  constructor <;> intro b e h
  all_goals
    obtain ⟨⟨c,g⟩,hm,he⟩ := List.mem_map.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    split at he
    · next hs =>
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      subst b
      subst e
      first | exact step c g hm hs.1 hs.2 | exact hv c g hm
    · obtain ⟨h1,h2⟩ := Prod.mk.inj he
      subst b
      subst e
      first | exact hf c g hm | exact hv c g hm

def empty (ds : Domains) : Bool := ds.any (fun p => p.2 == 0)

def goodSize (entry : Nat × Nat) : Nat :=
  let c := (bits entry.2).length
  if 1 < c then c else 9

def pick (ds : Domains) : Nat × Nat :=
  ds.foldl (fun best p => if goodSize p < goodSize best then p else best) (0,0)

def assign (a i : Nat) (ds : Domains) : Domains :=
  ds.map fun (b,e) => if b == a then (b,2^i) else (b,e)

/-- Scan one snapshot. Shrinking with its (possibly stale) domains still preserves solutions. -/
def sweep (todo ds : Domains) : Domains :=
  todo.foldl (fun cur (a,d) => shrink a d cur) ds

def stabilize : Nat → Domains → Domains
  | 0, ds => ds
  | n+1, ds =>
    let next := sweep ds ds
    if empty next || next == ds then next else stabilize n next

private theorem sweep_preserves {f : Nat → Nat} (todo ds : Domains)
    (ht : Holds f todo) (hvt : ValidKeys todo)
    (hd : Holds f ds) (hvd : ValidKeys ds) (hc : Compatible f) :
    Holds f (sweep todo ds) ∧ ValidKeys (sweep todo ds) := by
  induction todo generalizing ds with
  | nil => exact ⟨hd,hvd⟩
  | cons a todo ih =>
    have hs := shrink_preserves hd hvd (hvt a.1 a.2 (by simp))
        (ht a.1 a.2 (by simp)) hc
    exact ih _ (fun x y h => ht x y (List.mem_cons_of_mem _ h))
      (fun x y h => hvt x y (List.mem_cons_of_mem _ h)) hs.1 hs.2

private theorem stabilize_preserves {f : Nat → Nat} (fuel : Nat) (ds : Domains)
    (hd : Holds f ds) (hv : ValidKeys ds) (hc : Compatible f) :
    Holds f (stabilize fuel ds) ∧ ValidKeys (stabilize fuel ds) := by
  induction fuel generalizing ds with
  | zero => exact ⟨hd,hv⟩
  | succ n ih =>
    have hnext := sweep_preserves ds ds hd hv hd hv hc
    simp only [stabilize]
    split
    · exact hnext
    · exact ih _ hnext.1 hnext.2

private theorem assign_preserves {f : Nat → Nat} {ds : Domains} (a : Nat)
    (hd : Holds f ds) (hv : ValidKeys ds) :
    Holds f (assign a (f a) ds) ∧ ValidKeys (assign a (f a) ds) := by
  constructor <;> intro b e h
  all_goals
    obtain ⟨⟨c,g⟩,hm,he⟩ := List.mem_map.mp h
    simp only [beq_iff_eq] at he
    split at he
    · next hs =>
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      subst b
      subst e
      subst a
      first | (solve | simp) | exact hv _ _ hm
    · obtain ⟨h1,h2⟩ := Prod.mk.inj he
      subst b
      subst e
      first | exact hd _ _ hm | exact hv _ _ hm

def search : Nat → Domains → Bool
  | 0, _ => true
  | n+1, ds =>
    let next := stabilize 10 ds
    if empty next then false else
      let p := pick next
      if 1 < (bits p.2).length then
        if next.contains p then
          (bits p.2).any (fun i => search n (assign p.1 i next))
        else true
      else true

theorem search_sound {f : Nat → Nat} (fuel : Nat) (ds : Domains)
    (hd : Holds f ds) (hv : ValidKeys ds) (hc : Compatible f) (hb : Bounded f) :
    search fuel ds = true := by
  induction fuel generalizing ds with
  | zero => rfl
  | succ n ih =>
    have hn := stabilize_preserves 10 ds hd hv hc
    simp only [search]
    split
    · next h =>
      obtain ⟨⟨a,d⟩,hm,hz⟩ := List.any_eq_true.mp h
      simp only [beq_iff_eq] at hz
      have hx := hn.1 a d hm
      simp [hz] at hx
    · split
      · split
        · next hm =>
          let p := pick (stabilize 10 ds)
          have hp : p ∈ stabilize 10 ds := List.contains_iff_mem.mp hm
          apply List.any_eq_true.mpr
          refine ⟨f p.1, ?_, ?_⟩
          · change f p.1 ∈ bits p.2
            simp [bits, hb p.1, hn.1 p.1 p.2 hp]
          · have ha := assign_preserves p.1 hn.1 hn.2
            exact ih _ ha.1 ha.2
        · rfl
      · rfl

end Kneser231319Search

#print axioms Kneser231319Search.search_sound
