import CappedLadderGraph
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace CappedLadder
open Finset SimpleGraph
set_option maxHeartbeats 18000000
set_option maxRecDepth 25000

def Stable (X : Set V) : Prop :=
  ∀ u∈X,∀ v,G.Adj u v → (∀ w,G.Adj u w → w≠v → w∈X) → v∈X

def Forces (S : Finset V) : Prop :=
  ∀ X : Set V,(S : Set V)⊆X → Stable X → ∀ v,v∈X

def Total (S : Finset V) : Prop := Forces S ∧ ∀ u∈S,∃ v∈S,G.Adj u v

def closed (P : Finset V) : Finset V :=
  univ.filter (fun v=>v∈P ∨ ∃ u∈P,G.Adj u v)

noncomputable def zero : ℕ := sInf {n | ∃ S : Finset V,Forces S ∧ S.card=n}
noncomputable def total : ℕ := sInf {n | ∃ S : Finset V,Total S ∧ S.card=n}
noncomputable def power : ℕ := sInf {n | ∃ S : Finset V,Forces (closed S) ∧ S.card=n}
noncomputable def connZero : ℕ :=
  sInf {n | ∃ S : Finset V,Forces S ∧ (G.induce (S : Set V)).Connected ∧ S.card=n}

theorem mono {A B : Finset V} (sub : A⊆B) (h : Forces A) : Forces B :=
  fun X hx st=>h X (fun _ a=>hx (sub a)) st

private def start : Finset V := {0,1,2,3,30}
private def startTotal : Finset V := {0,1,2,30,31}
private def startShort : Finset V := {0,1,2,30}
private def startPower : Finset V := {0,30}

private def rank (v : V) : ℕ :=
  if v∈start then 0 else
  if v.val=31 then 29 else
  if v.val=32 then 27 else
  if v.val=33 then 28 else v.val-3

private def parent (v : V) : V :=
  if v=4 then 2 else if v=5 then 3 else if v=32 then 28 else if v=33 then 29 else
  if v=31 then 30 else ⟨v.val-2,by have z := v.isLt; omega⟩

private theorem seeds_iff : ∀ v : V,rank v=0↔v∈start := by decide +kernel

private theorem steps : ∀ v : V,rank v≠0 → G.Adj (parent v) v ∧ rank (parent v)<rank v ∧
    ∀ w : V,G.Adj (parent v) w → w≠v → rank w<rank v := by
  intro v
  fin_cases v <;> decide +kernel

theorem start_forces : Forces start := by
  intro X inc st
  have aux (n : ℕ) : ∀ v : V,rank v=n → v∈X := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v r
      by_cases z : rank v=0
      · exact inc ((seeds_iff v).mp z)
      · obtain ⟨e,l,other⟩ := steps v z
        apply st (parent v) (ih _ (r ▸ l) _ rfl) v e
        intro w ew nw
        exact ih _ (r ▸ other w ew nw) _ rfl
  exact fun v=>aux (rank v) v rfl

private theorem short_forces : Forces startShort := by
  intro X inc st
  have third : (3:V)∈X := by
    apply st 0 (inc (by decide +kernel)) 3 (by decide +kernel)
    intro w e ne
    have h : w∈startShort := (by decide +kernel : ∀ v : V,G.Adj 0 v → v≠3 → v∈startShort) w e ne
    exact inc h
  apply start_forces X _ st
  intro v k
  have loc := (by decide +kernel : ∀ z : V,z∈start → z∈startShort ∨ z=3) _ k
  rcases loc with h|rfl
  · exact inc h
  · exact third

theorem zero_upper : zero≤4 :=
  Nat.sInf_le ⟨startShort,short_forces,by decide +kernel⟩

theorem total_upper : total≤5 := by
  apply Nat.sInf_le
  refine ⟨startTotal,⟨?_,?_⟩,by decide +kernel⟩
  · exact mono (by decide +kernel : startShort⊆startTotal) short_forces
  · decide +kernel

theorem power_upper : power≤2 := by
  apply Nat.sInf_le
  exact ⟨startPower,mono (by decide +kernel) start_forces,by decide +kernel⟩

private theorem hit_twins {S : Finset V} (h : Forces S) (a b : V) (ne : a≠b)
    (same : ∀ u : V,u≠a → u≠b → (G.Adj u a ↔ G.Adj u b)) :
    a∈S ∨ b∈S := by
  by_contra! absent
  let X : Set V := {v | v≠a ∧ v≠b}
  have e : (S : Set V)⊆X := by
    intro v vm
    exact ⟨fun q=>absent.1 (q ▸ vm),fun q=>absent.2 (q ▸ vm)⟩
  have stable : Stable X := by
    rintro u ⟨ua,ub⟩ v uv hw
    constructor
    · rintro rfl
      exact (hw b ((same u ua ub).mp uv) ne.symm).2 rfl
    · rintro rfl
      exact (hw a ((same u ua ub).mpr uv) ne).1 rfl
  exact (h X e stable a).1 rfl

def height (v : V) : ℕ :=
  if v.val<2 then 0 else if v.val<4 then 1 else
  if v.val=30 ∨ v.val=31 then 16 else if 32≤v.val then 15 else (v.val-4)/2+2
private theorem height_step : ∀ u v : V,G.Adj u v → height v≤height u+1 := by
  intro u
  fin_cases u <;> decide +kernel

private theorem path_height {S : Finset V} {a b : S}
    (p : (G.induce (S : Set V)).Walk a b) :
    height b.val≤height a.val+p.length := by
  induction p with
  | nil => simp
  | @cons a b d e _ ih =>
    have gap : height b.val≤height a.val+1 := height_step _ _ e
    rw [Walk.length_cons]
    omega

theorem connected_seed_lower {S : Finset V} (h : Forces S)
    (conn : (G.induce (S : Set V)).Connected) : 17≤S.card := by
  have L := hit_twins h 0 1 (by decide) (by decide +kernel)
  have R := hit_twins h 30 31 (by decide) (by decide +kernel)
  have hL : ∃ a : S,height a.val=0 := by
    rcases L with a|a
    · exact ⟨⟨0,a⟩,rfl⟩
    · exact ⟨⟨1,a⟩,rfl⟩
  have hR : ∃ b : S,height b.val=16 := by
    rcases R with b|b
    · exact ⟨⟨30,b⟩,rfl⟩
    · exact ⟨⟨31,b⟩,rfl⟩
  obtain ⟨a,ha⟩ := hL
  obtain ⟨b,hb⟩ := hR
  obtain ⟨p⟩ := conn a b
  let q := p.toPath
  have le := path_height q.val
  have card := q.prop.length_lt
  change q.val.length<Fintype.card S at card
  rw [Fintype.card_coe] at card
  rw [ha,hb] at le
  omega

theorem conn_lower : 17≤connZero := by
  let A : Set ℕ := {n | ∃ S : Finset V,Forces S ∧ (G.induce (S : Set V)).Connected ∧ S.card=n}
  have full : Forces univ := fun _ h _ v=>h (mem_univ v)
  have conn : (G.induce ((univ : Finset V) : Set V)).Connected := by
    let f : G→g G.induce ((univ : Finset V) : Set V) :=
      ⟨fun v=>⟨v,mem_univ v⟩,fun h=>h⟩
    let : Nonempty ↑((univ : Finset V) : Set V) := ⟨f 0⟩
    exact ⟨fun a b=>(connected a.val b.val).map f⟩
  have ex : A.Nonempty := ⟨34,univ,full,conn,by decide +kernel⟩
  obtain ⟨S,hS,hcon,eq⟩ := Nat.sInf_mem ex
  change S.card=connZero at eq
  rw [←eq]
  exact connected_seed_lower hS hcon

theorem rows1773_1794_false : (∀ v : V,G.degree v=3) ∧
    ¬connZero≤4*power-1 ∧ ¬connZero≤2*total-3 := by
  have a := conn_lower
  have b := power_upper
  have c := total_upper
  exact ⟨cubic,by omega,by omega⟩

private def conSeed : Finset V := {0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32}

private theorem con_forces : Forces conSeed := by
  intro X inc st
  have one : (1:V)∈X := by
    apply st 2 (inc (by decide +kernel)) 1 (by decide +kernel)
    intro w e ne
    have h : w∈conSeed := (by decide +kernel : ∀ v : V,G.Adj 2 v → v≠1 → v∈conSeed) w e ne
    exact inc h
  apply short_forces X _ st
  intro v k
  rcases (by decide +kernel : ∀ z : V,z∈startShort → z∈conSeed ∨ z=1) v k with h|rfl
  · exact inc h
  · exact one

private theorem con_connected : (G.induce (conSeed : Set V)).Connected := by
  let J := G.induce (conSeed : Set V)
  let z : conSeed := ⟨0,by decide +kernel⟩
  have go : ∀ v∈conSeed,v≠0 → ∃ w∈conSeed,height w<height v ∧ G.Adj w v := by
    intro v
    fin_cases v <;> decide +kernel
  have h (i : ℕ) : ∀ v : conSeed,height v.val=i → J.Reachable z v := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro v e
      by_cases g : v.val=0
      · have q : v=z := Subtype.ext g
        subst v
        exact .rfl
      · obtain ⟨w,wm,wlt,a⟩ := go _ v.prop g
        let u : conSeed := ⟨w,wm⟩
        have j : J.Adj u v := a
        exact (ih (height w) (e ▸ wlt) u rfl).trans j.reachable
  let : Nonempty conSeed := ⟨z⟩
  exact ⟨fun a b=>(h _ a rfl).symm.trans (h _ b rfl)⟩

theorem connected_exact : connZero=17 :=
  le_antisymm (Nat.sInf_le ⟨conSeed,con_forces,con_connected,by decide +kernel⟩) conn_lower

#print axioms connected_exact
#print axioms rows1773_1794_false
end CappedLadder
