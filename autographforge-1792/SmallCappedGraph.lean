import SmallCappedData
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic.FinCases

namespace SmallCapped
open SimpleGraph Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

private theorem bit_symm : ∀ a b : V,bit a b=bit b a := by
  intro a
  fin_cases a <;> decide +kernel
private theorem bit_irref : ∀ a : V,bit a a=false := by decide +kernel

def G : SimpleGraph V where
  Adj a b := bit a b=true
  symm := ⟨fun a b h=>(bit_symm a b).symm.trans h⟩
  loopless := ⟨fun a h=>Bool.false_ne_true ((bit_irref a).symm.trans h)⟩
instance : DecidableRel G.Adj := fun a b=>inferInstanceAs (Decidable (bit a b=true))

def grid (r : Fin 3) (c : Fin 12) : V :=
  ⟨12*r.val+c.val,by have a := r.isLt; have b := c.isLt; omega⟩
def south : V := 36
def north : V := 37

theorem grid_inj : Function.Injective (fun p : Fin 3×Fin 12=>grid p.1 p.2) := by
  rintro ⟨r,c⟩ ⟨s,d⟩ eq
  have h : 12*r.val+c.val=12*s.val+d.val := congrArg Fin.val eq
  have cr := c.isLt
  have dr := d.isLt
  have rr : r.val=s.val := by omega
  have cc : c.val=d.val := by omega
  exact Prod.ext (Fin.ext rr) (Fin.ext cc)

theorem gridCases (v : V) : v=south ∨ v=north ∨ ∃ (r : Fin 3) (c : Fin 12),v=grid r c := by
  have vx := v.isLt
  by_cases h : v.val<36
  · let r : Fin 3 := ⟨v.val/12,by omega⟩
    let c : Fin 12 := ⟨v.val%12,by omega⟩
    right
    right
    refine ⟨r,c,Fin.ext ?_⟩
    change v.val=12*(v.val/12)+v.val%12
    omega
  · have e : v.val=36 ∨ v.val=37 := by omega
    rcases e with e|e
    · left; exact Fin.ext e
    · exact Or.inr (Or.inl (Fin.ext e))

theorem slab : ∀ (r : Fin 3) (a b : Fin 12),a.val+1=b.val → G.Adj (grid r a) (grid r b) := by
  intro r
  fin_cases r <;> decide +kernel
theorem wrap : ∀ r : Fin 3,G.Adj (grid r 11) (grid r 0) := by decide +kernel
theorem climb : ∀ (c : Fin 12) (a b : Fin 3),a.val+1=b.val → G.Adj (grid a c) (grid b c) := by
  intro c
  fin_cases c <;> decide +kernel
theorem bottom : ∀ c : Fin 12,G.Adj south (grid 0 c) := by decide +kernel
theorem top : ∀ c : Fin 12,G.Adj (grid 2 c) north := by decide +kernel

theorem toGrid (c : Fin 12) (r : Fin 3) :
    ∃ p : G.Walk south (grid r c),p.length≤r.val+1 := by
  have H (n : ℕ) : ∀ s : Fin 3,s.val=n →
      ∃ p : G.Walk south (grid s c),p.length≤s.val+1 := by
    induction n with
    | zero =>
      intro s e
      have h : s=0 := Fin.ext e
      subst s
      exact ⟨(bottom c).toWalk,by simp⟩
    | succ n ih =>
      intro s e
      let i : Fin 3 := ⟨n,by have := s.isLt; omega⟩
      obtain ⟨p,l⟩ := ih i rfl
      refine ⟨p.concat (climb c i s (by simpa [i] using e.symm)),?_⟩
      rw [Walk.length_concat]
      change p.length≤n+1 at l
      omega
  exact H r.val r rfl

theorem fromSouth (v : V) : ∃ p : G.Walk south v,p.length≤4 := by
  rcases gridCases v with h|h|⟨r,c,h⟩
  · subst v; exact ⟨.nil,by decide⟩
  · subst v
    obtain ⟨p,h⟩ := toGrid 0 2
    exact ⟨p.concat (top 0),by rw [Walk.length_concat]; change p.length≤3 at h; omega⟩
  · subst v
    obtain ⟨p,h⟩ := toGrid c r
    have b := r.isLt
    exact ⟨p,by omega⟩

theorem connected : G.Connected := ⟨fun u v=>by
  obtain ⟨a,_⟩ := fromSouth u
  obtain ⟨b,_⟩ := fromSouth v
  exact a.reachable.symm.trans b.reachable⟩

theorem radius_cap : G.radius≤4 := by
  apply G.radius_le_eccent (u:=south) |>.trans
  apply iSup_le
  intro v
  obtain ⟨w,h⟩ := fromSouth v
  exact (edist_le w).trans (by exact_mod_cast h)

#print axioms radius_cap
end SmallCapped
