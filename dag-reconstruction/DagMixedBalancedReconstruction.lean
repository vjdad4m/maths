import DagMixedBalance

open Finset
open scoped BigOperators
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagDegreeSignatures DagBiDegreeSignatures DagBalanced DagMixedBalance
open private checked_out_loss from DagBalanced
open private fullDelta erasedDelta erased_delta flag from DagMixedBalance
open private signature_matched from DagSeparatedSink
open DagBiSeparated
open private match_degrees match_head incoming_same from DagBiSeparated

namespace DagMixedBalancedReconstruction
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

private theorem recip_card_iso {G H : Graph (n+1)} {p q : Fin (n+1)}
    (e : Iso (card G p) (card H q)) : Iso (card (recip G) p) (card (recip H) q) := by
  obtain ⟨ρ,e⟩ := e
  refine ⟨ρ,fun a b=>?_⟩
  unfold DagPathSquare.card recip
  have h (x y : Fin n) : G (p.succAbove x) (p.succAbove y)=H (q.succAbove (ρ x)) (q.succAbove (ρ y)) := e x y
  rw [h a b,h b a]

private theorem recip_loopless {G : Graph n} (gl : Loopless G) : Loopless (recip G) := by
  intro a
  simp [recip,gl a]

private theorem recip_symmetric (G : Graph n) : transpose (recip G)=recip G := by
  funext a b
  exact recip_symm G b a

private theorem arcs_equal {G H : Graph n}
    (bg : Balanced G) (bh : Balanced H)
    {a b p q : Fin n} (ap : a≠p) (bq : b≠q)
    (e : erasedDelta G p a=erasedDelta H q b)
    (d : recip G a p=recip H b q) :
    G a p=H b q ∧ G p a=H q b := by
  have s := erased_delta G ap
  have u := erased_delta H bq
  have z : fullDelta G a=0 := by simp [fullDelta,bg a]
  have w : fullDelta H b=0 := by simp [fullDelta,bh b]
  rw [z,e] at s
  rw [w] at u
  rw [u] at s
  cases x : G a p <;> cases y : G p a <;> cases v : H b q <;> cases w : H q b
  all_goals simp [recip,x,y,v,w] at d
  all_goals simp [flag,x,y,v,w] at s ⊢

def RestoresReciprocity {G H : Graph (n+1)} (p : Fin (n+1)) : Prop :=
  ∀ q,Iso (card G p) (card H q) → ∀ a b,a≠p → b≠q →
    indeg (transpose (recip G)) (univ.erase p) a =
      indeg (transpose (recip H)) (univ.erase q) b →
    recip G a p=recip H b q

theorem reconstruct {G H : Graph (n+1)} (hn : 4≤n)
    (deck : SameDeck G H) (gl : Loopless G) (bg : Balanced G)
    {p : Fin (n+1)} (restore : RestoresReciprocity (G:=G) (H:=H) p) : Iso G H := by
  have hl := loopless_deck (by omega : 0<n) deck gl
  have bh := general_balance_deck hn deck bg
  obtain ⟨π,mate⟩ := deck
  let q := π p
  obtain ⟨σ,e⟩ := mate p
  let U : FIso G (univ.erase p) H (univ.erase q) := cardIso σ e
  let T : FIso (transpose G) (univ.erase p) (transpose H) (univ.erase q) :=
    ⟨U.val,fun i j=>U.property j i⟩
  let M : FIso (transpose (recip G)) (univ.erase p) (transpose (recip H)) (univ.erase q) :=
    ⟨U.val,fun i j=>by
      change (G j i && G i j)=(H (U.val j) (U.val i) && H (U.val i) (U.val j))
      rw [U.property i j,U.property j i]⟩
  have restore_arcs (i : Fin n) :
      G (p.succAbove i) p=H (q.succAbove (σ i)) q ∧
      G p (p.succAbove i)=H q (q.succAbove (σ i)) := by
    have hI := indeg_iso U (eraseEquiv p i)
    have hO := indeg_iso T (eraseEquiv p i)
    have eI : indeg G (univ.erase p) (p.succAbove i)=
        indeg H (univ.erase q) (q.succAbove (σ i)) := by simpa [U,cardIso] using hI
    have eO : indeg (transpose G) (univ.erase p) (p.succAbove i)=
        indeg (transpose H) (univ.erase q) (q.succAbove (σ i)) := by simpa [T,U,cardIso] using hO
    have eM : indeg (transpose (recip G)) (univ.erase p) (p.succAbove i)=
        indeg (transpose (recip H)) (univ.erase q) (q.succAbove (σ i)) := by
      simpa [M,U,cardIso] using (indeg_iso M (eraseEquiv p i))
    have eD : erasedDelta G p (p.succAbove i)=erasedDelta H q (q.succAbove (σ i)) := by
      unfold erasedDelta
      rw [eI,eO]
    have rm := restore q ⟨σ,e⟩ (p.succAbove i) (q.succAbove (σ i))
      (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _) eM
    exact arcs_equal bg bh (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _) eD rm
  let τ : Equiv.Perm (Fin (n+1)) := (finSuccEquiv' p).trans
    ((Equiv.optionCongr σ).trans (finSuccEquiv' q).symm)
  have h₀ : τ p=q := by simp [τ]
  have hs (j : Fin n) : τ (p.succAbove j)=q.succAbove (σ j) := by simp [τ]
  refine ⟨τ,?_⟩
  intro a b
  by_cases a0 : a=p <;> by_cases b0 : b=p
  · subst a; subst b
    rw [h₀,gl,hl]
  · subst a
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq b0
    rw [h₀,hs]
    exact (restore_arcs k).2
  · subst b
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq a0
    rw [hs,h₀]
    exact (restore_arcs k).1
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq a0
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq b0
    rw [hs,hs]
    exact e j k

theorem reconstruct_no_partner {G H : Graph (n+1)} (hn : 4≤n)
    (deck : SameDeck G H) (gl : Loopless G) (bg : Balanced G)
    {p : Fin (n+1)} (zero : outdeg (recip G) p=0) : Iso G H := by
  apply reconstruct hn deck gl bg (p:=p)
  intro q mat a b ap bq _
  have hl := loopless_deck (by omega : 0<n) deck gl
  have sig := signature_matched hn (recip_deck deck) (recip_card_iso mat)
  have eq := congrArg (fun f : Fin (n+1)→ℕ=>∑ j,f j) sig
  rw [signature_sum (recip_loopless gl),signature_sum (recip_loopless hl)] at eq
  have pg : indeg (recip G) univ p=outdeg (recip G) p := by
    change _=indeg (transpose (recip G)) univ p
    rw [recip_symmetric]
  have qh : indeg (recip H) univ q=outdeg (recip H) q := by
    change _=indeg (transpose (recip H)) univ q
    rw [recip_symmetric]
  rw [pg,qh,zero] at eq
  have gh : outdeg (recip H) q=0 := by omega
  have e : recip G a p=false := indeg_zero_iff.mp (pg.trans zero) a (mem_univ _) ap
  have f : recip H b q=false := indeg_zero_iff.mp (qh.trans gh) b (mem_univ _) bq
  exact e.trans f.symm

theorem reconstruct_even_reciprocal {G H : Graph (n+1)} (hn : 4≤n)
    (deck : SameDeck G H) (gl : Loopless G) (bg : Balanced G)
    (even : ∀ p,Even (outdeg (recip G) p)) : Iso G H := by
  apply reconstruct hn deck gl bg (p:=0)
  intro q _ a b ap bq d
  obtain ⟨ρ,e⟩ := full_outdegree_equiv hn (recip_deck deck)
  have ef := even (ρ.symm b)
  have deg := e (ρ.symm b)
  rw [ρ.apply_symm_apply] at deg
  rw [←deg] at ef
  obtain ⟨u,ua⟩ := even a
  obtain ⟨v,vb⟩ := ef
  have x := checked_out_loss (recip G) ap
  have y := checked_out_loss (recip H) bq
  cases s : recip G a 0 <;> cases t : recip H b q
  all_goals try rfl
  all_goals simp [s,t] at x y
  all_goals omega


/-- Any degree-separating vertex of the reciprocal graph is enough. -/
theorem reconstruct_separated_reciprocal {G H : Graph (n+1)} (hn : 4≤n)
    (deck : SameDeck G H) (gl : Loopless G) (bg : Balanced G)
    {p : Fin (n+1)} (safe : SafeIncoming (recip G) p) : Iso G H := by
  apply reconstruct hn deck gl bg (p:=p)
  intro q mat a b ap bq d
  have hl := loopless_deck (by omega : 0<n) deck gl
  have rg := recip_loopless gl
  have rh := recip_loopless hl
  have rd := recip_deck deck
  have sg := signature_matched hn rd (recip_card_iso mat)
  have s2 : degreeSignature (transpose (recip G)) p=degreeSignature (transpose (recip H)) q := by
    simpa only [recip_symmetric] using sg
  have s' : SafeBoth (recip G) p := ⟨safe,by rwa [recip_symmetric]⟩
  have eq := match_degrees rg rh s' sg s2
  have hc := match_head rg rh sg eq.1
  exact incoming_same hn rd rg rh safe hc ap bq d

#print axioms reconstruct_separated_reciprocal
#print axioms reconstruct_no_partner
#print axioms reconstruct_even_reciprocal
end DagMixedBalancedReconstruction
