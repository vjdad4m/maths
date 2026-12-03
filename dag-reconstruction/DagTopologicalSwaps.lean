import DagSevenAdjacentSwap

open DagPathSquare Finset
namespace DagTopologicalSwaps

def Step (G H : Graph n) : Prop :=
  ∃ a b : Fin n, a.val+1=b.val ∧ G a b=false ∧ H=rename G (Equiv.swap a b)

private def score (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n,(n-i.val)*(σ i).val

private theorem score_decreases {a b : Fin n} (ab : a.val+1=b.val)
    (σ : Equiv.Perm (Fin n)) (desc : σ b<σ a) :
    score ((Equiv.swap a b).trans σ)<score σ := by
  have ne : a≠b := by intro e; rw [e] at ab; omega
  let S : Finset (Fin n) := (univ.erase a).erase b
  let f (z : Fin n) := (n-z.val)*(σ z).val
  let g (z : Fin n) := (n-z.val)*(σ (Equiv.swap a b z)).val
  have sumE : ∑ z∈S,g z = ∑ z∈S,f z := by
    refine sum_congr rfl ?_
    intro z hz
    obtain ⟨hb,ha⟩ := mem_erase.mp hz
    have za := (mem_erase.mp ha).1
    simp [f,g,Equiv.swap_apply_of_ne_of_ne za hb]
  have ba : b∈(univ : Finset (Fin n)).erase a := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have ea := sum_erase_add univ f (mem_univ a)
  have eb := sum_erase_add (univ.erase a) f ba
  have ec := sum_erase_add univ g (mem_univ a)
  have ed := sum_erase_add (univ.erase a) g ba
  change (∑ z∈S,f z)+f b=∑ z∈univ.erase a,f z at eb
  change (∑ z∈S,g z)+g b=∑ z∈univ.erase a,g z at ed
  have w : n-a.val=(n-b.val)+1 := by have hb := b.isLt; omega
  have m : (σ b).val < (σ a).val := desc
  have v : g b+g a < f b+f a := by
    simp only [f,g,Equiv.swap_apply_left,Equiv.swap_apply_right,w,Nat.add_mul,one_mul]
    omega
  change (∑ z,g z)<∑ z,f z
  omega

private theorem solve {H : Graph (n+1)} (fh : Forward H)
    (X : Graph (n+1)) (τ : Equiv.Perm (Fin (n+1))) (fx : Forward X)
    (e : ∀ i j,X i j=H (τ i) (τ j)) : Relation.ReflTransGen Step X H := by
  by_cases ord : StrictMono τ
  · have h : (τ:Fin (n+1)→Fin (n+1))=id := ord.eq_id
    have eq : X=H := funext fun i=>funext fun j=>by simpa only [h,id_eq] using e i j
    subst X
    exact .refl
  · have adj : ∃ k : Fin n,τ k.succ<τ k.castSucc := by
      by_contra! h
      apply ord
      apply (Fin.strictMono_iff_lt_succ (f:=τ)).mpr
      intro k
      exact lt_of_le_of_ne (h k) (fun q=>k.castSucc_lt_succ.ne (τ.injective q))
    obtain ⟨k,rev⟩ := adj
    let a := k.castSucc
    let b := k.succ
    let w := Equiv.swap a b
    have ab : a.val+1=b.val := rfl
    have missing : X a b=false := by
      apply Bool.eq_false_iff.mpr
      intro edge
      exact rev.asymm (fh _ _ ((e a b).symm.trans edge))
    have f' : Forward (rename X w) := DagSeven.adjacent_swap_preserves_forward fx ab missing
    have e' (i j : Fin (n+1)) : (rename X w) i j=H ((w.trans τ) i) ((w.trans τ) j) :=
      e (w i) (w j)
    have reduced := solve fh (rename X w) (w.trans τ) f' e'
    exact Relation.ReflTransGen.head ⟨a,b,ab,missing,rfl⟩ reduced
termination_by score τ
decreasing_by exact score_decreases ab τ rev

theorem swap_chain {G H : Graph (n+1)} (fg : Forward G) (fh : Forward H) (iso : Iso G H) :
    Relation.ReflTransGen Step G H := by
  obtain ⟨σ,he⟩ := iso
  exact solve fh G σ fg he

private theorem step_iso {G H : Graph n} (s : Step G H) : Iso G H := by
  obtain ⟨a,b,_,_,rfl⟩ := s
  exact ⟨Equiv.swap a b,fun i j=>by simp [rename]⟩

theorem chain_iff_iso {G H : Graph (n+1)} (fg : Forward G) (fh : Forward H) :
    Relation.ReflTransGen Step G H ↔ Iso G H := by
  constructor
  · intro s
    clear fg fh
    induction s with
    | refl => exact ⟨Equiv.refl _,fun _ _=>rfl⟩
    | tail _ step ih =>
      obtain ⟨σ,a⟩ := ih
      obtain ⟨τ,b⟩ := step_iso step
      exact ⟨σ.trans τ,fun i j=>(a i j).trans (b (σ i) (σ j))⟩
  · exact swap_chain fg fh

#print axioms swap_chain
#print axioms chain_iff_iso
end DagTopologicalSwaps
