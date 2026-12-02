import PendantPower

namespace BurningForts
open Finset SimpleGraph PowerBurn
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {m : ℕ}

private theorem observe_later {S : Finset (V m)} {v : V m} {t u : ℕ}
    (hu : t≤u) (h : Observed (G m) S t v) : Observed (G m) S u v := by
  induction hu with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private def allPend (m : ℕ) : Finset (V m) := (univ : Finset (Fin m)).image (fun i=>(i,3))
def seeds {m : ℕ} (p : 0<m) : Finset (V m) :=
  insert ((⟨0,p⟩ : Fin m),0) (allPend m)

theorem seeds_card {m : ℕ} (p : 0<m) : (seeds p).card=m+1 := by
  have I : Function.Injective (fun i : Fin m=>(i,(3:Fin 6))) := fun _ _ e=>congrArg Prod.fst e
  have E : (allPend m).card=m := by simp [allPend,card_image_of_injective _ I]
  have no : ((⟨0,p⟩ : Fin m),(0:Fin 6))∉allPend m := by
    intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    have q := congrArg Prod.snd e
    exact (by decide : (3:Fin 6)≠0) q
  rw [seeds,card_insert_of_notMem no,E]

private theorem local_from0 : ∀ a : Fin 6,localAdj 0 a→a=1∨a=2 := by decide
private theorem local_from1 : ∀ a : Fin 6,localAdj 1 a→a=0∨a=2 := by decide
private theorem p_closed {m : ℕ} (p : 0<m) (i : Fin m) (a : Fin 6) (e : 2≤a.val) :
    Observed (G m) (seeds p) 0 (i,a) := by
  have seed : (i,(3:Fin 6))∈seeds p := mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  have C : ∀ a : Fin 6,2≤a.val → a=3 ∨ localAdj 3 a := by decide
  rcases C a e with rfl|e
  · exact Or.inl seed
  · exact Or.inr ⟨(i,3),seed,inside i e⟩

private theorem next0 {m : ℕ} {S : Finset (V m)} {t : ℕ} {i j : Fin m}
    (step : i.val+1=j.val) (o0 : Observed (G m) S t (i,0)) (o1 : Observed (G m) S t (i,1))
    (o2 : Observed (G m) S t (i,2)) : Observed (G m) S (t+1) (j,0) := by
  refine Or.inr ⟨(i,1),o1,advance step,?_⟩
  rintro ⟨k,a⟩ h no
  rcases h with ⟨e,z⟩|⟨e,h0,h1⟩|⟨_,h0,_⟩
  · have eq : i=k := e
    subst k
    rcases local_from1 a z with rfl|rfl
    · exact (no o0).elim
    · exact (no o2).elim
  · have eq : k=j := Fin.ext (e.symm.trans step)
    have h : a=0 := h1
    exact Prod.ext eq h
  · have X : (1:Fin 6)=0 := h0
    exact ((by decide : (1:Fin 6)≠0) X).elim

private theorem next1 {m : ℕ} {S : Finset (V m)} {t : ℕ} {i j : Fin m}
    (step : i.val+1=j.val) (prev : Observed (G m) S t (i,1))
    (o0 : Observed (G m) S t (j,0)) (o2 : Observed (G m) S t (j,2)) :
    Observed (G m) S (t+1) (j,1) := by
  refine Or.inr ⟨(j,0),o0,inside j (by decide),?_⟩
  rintro ⟨k,a⟩ h no
  rcases h with ⟨e,z⟩|⟨_,h0,_⟩|⟨e,_,h1⟩
  · have eq : j=k := e
    subst k
    rcases local_from0 a z with rfl|rfl
    · rfl
    · exact (no o2).elim
  · have X : (0:Fin 6)=1 := h0
    exact ((by decide : (0:Fin 6)≠1) X).elim
  · have same : k=i := Fin.ext (by change k.val+1=j.val at e; omega)
    have h : a=1 := h1
    subst k; subst a
    exact (no prev).elim

private theorem paired_observed {m : ℕ} (p : 0<m) (i : Fin m) :
    Observed (G m) (seeds p) (2*i.val) (i,0) ∧ Observed (G m) (seeds p) (2*i.val) (i,1) := by
  have H (n : ℕ) (i : Fin m) (iv : i.val=n) :
      Observed (G m) (seeds p) (2*n) (i,0) ∧ Observed (G m) (seeds p) (2*n) (i,1) := by
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      by_cases zero : n=0
      · have eq : i=(⟨0,p⟩ : Fin m) := Fin.ext (iv.trans zero)
        subst i
        rw [zero]
        exact ⟨Or.inl (mem_insert_self _ _),
          Or.inr ⟨_,mem_insert_self _ _,inside _ (by decide)⟩⟩
      · let j : Fin m := ⟨i.val-1,by have := i.isLt; omega⟩
        have prior := ih j.val (by dsimp [j]; omega) j rfl
        have step : j.val+1=i.val := by dsimp [j]; omega
        have O := next0 step prior.1 prior.2 (observe_later (Nat.zero_le _) (p_closed p j 2 (by decide)))
        have P := next1 step (observe_later (by omega) prior.2) O
          (observe_later (Nat.zero_le _) (p_closed p i 2 (by decide)))
        have eq : (2*j.val+1)+1=2*n := by omega
        rw [←eq]
        exact ⟨observe_later (by omega) O,P⟩
  exact H i.val i rfl

theorem seeds_power (p : 0<m) : PowerDominates (G m) (seeds p) := by
  rintro ⟨i,a⟩
  fin_cases a
  · exact ⟨_,(paired_observed p i).1⟩
  · exact ⟨_,(paired_observed p i).2⟩
  all_goals exact ⟨0,p_closed p i _ (by decide)⟩

noncomputable def power (m : ℕ) : ℕ :=
  sInf {n | ∃ S : Finset (V m),S.card=n ∧ PowerDominates (G m) S}

theorem exact_power (p : 0<m) : power m=m+1 := by
  let A : Set ℕ := {n | ∃ S : Finset (V m),S.card=n ∧ PowerDominates (G m) S}
  have hw : m+1∈A := ⟨seeds p,seeds_card p,seeds_power p⟩
  obtain ⟨S,hs,h⟩ := Nat.sInf_mem (s:=A) ⟨_,hw⟩
  change S.card=power m at hs
  exact le_antisymm (Nat.sInf_le hw) (hs ▸ power_lower p h)

#print axioms exact_power
end BurningForts
