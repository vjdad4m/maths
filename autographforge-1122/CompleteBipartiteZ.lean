import PlanarComplementForcing
import OuterConnected
import Mathlib.Data.Fin.VecNotation

/-! The planarity restriction is essential, already at K₃,₃. -/
namespace PlanarComplementForcing.Bipartite
open Finset SimpleGraph
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000

abbrev V (p q : ℕ) := Fin p⊕Fin q
def side {p q : ℕ} : V p q→Bool
  | .inl _ => false
  | .inr _ => true

def G (p q : ℕ) : SimpleGraph (V p q) where
  Adj a b := side a≠side b
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun _ h=>h rfl⟩

instance (p q : ℕ) : DecidableRel (G p q).Adj := fun a b=>inferInstanceAs (Decidable (side a≠side b))

variable {p q : ℕ}

private theorem twin_never {S : Finset (V p q)} {a b : V p q}
    (ne : a≠b) (same : side a=side b) (na : a∉S) (nb : b∉S) :
    ∀ n,¬Blue (G p q) S n a ∧ ¬Blue (G p q) S n b := by
  intro n
  induction n with
  | zero => exact ⟨na,nb⟩
  | succ k ih =>
    have parity (u : V p q) : (G p q).Adj u a ↔ (G p q).Adj u b := by
      change (side u≠side a) ↔ (side u≠side b)
      rw [same]
    constructor
    · rintro (ha|⟨u,_,e,h⟩)
      · exact ih.1 ha
      · exact ne.symm (h b ((parity u).mp e) ih.2)
    · rintro (hb|⟨u,_,e,h⟩)
      · exact ih.2 hb
      · exact ne (h a ((parity u).mpr e) ih.1)

theorem lower {S : Finset (V p q)} (obs : ∀ v,∃ t,Blue (G p q) S t v) :
    p+q-2≤S.card := by
  let R := (univ : Finset (V p q))\S
  have inj : Function.Injective (fun a : R=>side a.val) := by
    intro a b same
    by_contra e
    have ne : a.val≠b.val := fun h=>e (Subtype.ext h)
    obtain ⟨t,cht⟩ := obs a.val
    exact (twin_never ne same (mem_sdiff.mp a.prop).2 (mem_sdiff.mp b.prop).2 t).1 cht
  have P := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe] at P
  have E := card_sdiff_add_card_eq_card (subset_univ S)
  change R.card+S.card=_ at E
  rw [card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at E
  have cardBool : Fintype.card Bool=2 := by decide
  omega

theorem upper (hp : 2≤p) (hq : 2≤q) :
    ∃ S : Finset (V p q),ConnectedForces (G p q) S ∧ S.card=p+q-2 := by
  classical
  let a : V p q := .inl ⟨0,by omega⟩
  let b : V p q := .inr ⟨0,by omega⟩
  let l : V p q := .inl ⟨1,by omega⟩
  let r : V p q := .inr ⟨1,by omega⟩
  have la : l≠a := by simp [l,a]
  have rb : r≠b := by simp [r,b]
  have ab : a≠b := by simp [a,b]
  let S := (univ : Finset (V p q))\{a,b}
  have mem (x : V p q) : x∈S ↔ x≠a ∧ x≠b := by simp [S]
  have lS : l∈S := (mem l).mpr ⟨la,by simp [l,b]⟩
  have rS : r∈S := (mem r).mpr ⟨by simp [r,a],rb⟩
  let L : (S : Set (V p q)) := ⟨l,lS⟩
  let R : (S : Set (V p q)) := ⟨r,rS⟩
  have lr : ((G p q).induce (S : Set (V p q))).Adj L R := by
    change side l≠side r
    simp [l,r,side]
  have con : ((G p q).induce (S : Set (V p q))).Connected := by
    let _ : Nonempty (S : Set (V p q)) := ⟨L⟩
    have path (u : (S : Set (V p q))) :
        ((G p q).induce (S : Set (V p q))).Reachable L u := by
      cases tag : side u.val
      · have ru : ((G p q).induce (S : Set (V p q))).Adj R u := by change true≠side u.val; rw [tag]; decide
        exact lr.reachable.trans ru.reachable
      · have lu : ((G p q).induce (S : Set (V p q))).Adj L u := by change false≠side u.val; rw [tag]; decide
        exact lu.reachable
    exact ⟨fun u v=>(path u).symm.trans (path v)⟩
  have E : S.card=p+q-2 := by
    have C := card_sdiff_add_card_eq_card (subset_univ ({a,b}:Finset (V p q)))
    change S.card+({a,b}:Finset (V p q)).card=_ at C
    rw [card_pair ab,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at C
    omega
  refine ⟨S,⟨con,?_⟩,E⟩
  intro x
  by_cases A : x=a
  · subst x
    refine ⟨1,Or.inr ⟨r,rS,by change side r≠side a; simp [r,a,side],?_⟩⟩
    intro w rw nw
    by_contra na
    have nb : w≠b := by
      intro E
      subst w
      exact rw (by simp [r,b,side])
    exact nw ((mem w).mpr ⟨na,nb⟩)
  · by_cases B : x=b
    · subst x
      refine ⟨1,Or.inr ⟨l,lS,by change side l≠side b; simp [l,b,side],?_⟩⟩
      intro w lw nw
      by_contra nb
      have na : w≠a := by
        intro E
        subst w
        exact lw (by simp [l,a,side])
      exact nw ((mem w).mpr ⟨na,nb⟩)
    · exact ⟨0,(mem x).mpr ⟨A,B⟩⟩

theorem exact (hp : 2≤p) (hq : 2≤q) : number (G p q)=p+q-2 := by
  obtain ⟨S,force,card⟩ := upper hp hq
  let A : Set ℕ := {n | ∃ S : Finset (V p q),ConnectedForces (G p q) S ∧ S.card=n}
  have h : p+q-2∈A := ⟨S,force,card⟩
  obtain ⟨T,F,C⟩ := Nat.sInf_mem (s:=A) ⟨_,h⟩
  have bound := lower F.2
  change T.card=number (G p q) at C
  rw [C] at bound
  exact le_antisymm (Nat.sInf_le h) bound

theorem cograph (p q : ℕ) : CographBurning.Cograph (G p q) := by
  intro a b c d ab bc cd _ _
  change side a≠side b at ab
  change side b≠side c at bc
  change side c≠side d at cd
  change side a≠side d
  cases sa : side a <;> cases sb : side b <;> cases sc : side c <;> cases sd : side d <;> simp_all

theorem nonplanar_cograph_example :
    CographBurning.Cograph (G 3 3) ∧ number (G 3 3)=4 ∧ (G 3 3).maxDegree=3 ∧
    ¬CubicAttachment.PlanarTheorem.HasIndependentEdgeDrawing (G 3 3) := by
  refine ⟨cograph _ _,exact (by decide) (by decide),by decide,?_⟩
  let S := complete_crossing_subdivision (G 3 3) Sum.inl Sum.inr
    Sum.inl_injective Sum.inr_injective (fun _ _=>by change false≠true; decide)
  exact S.no_drawing

#print axioms exact
#print axioms nonplanar_cograph_example
end PlanarComplementForcing.Bipartite
