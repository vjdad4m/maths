import LapForkEndpointEmbedding

open SimpleGraph Matrix
namespace LapComplement

def forwardForkPlus {n : ℕ} (a b : Fin n) (i j : Fin n) : Prop :=
  (i.val=0 ∧ (j.val=1 ∨ j.val=2 ∨ j.val=3)) ∨
    (i.val=3 ∧ j.val=4) ∨ (i.val=a.val ∧ j.val=b.val)

def forkPlus {n : ℕ} (a b : Fin n) (h : a≠b) : SimpleGraph (Fin n) where
  Adj i j := forwardForkPlus a b i j ∨ forwardForkPlus a b j i
  symm := ⟨by intro i j ij; exact ij.symm⟩
  loopless := ⟨by
    intro i p
    have q := p.elim id id
    rcases q with ⟨h0,h1|h2|h3⟩|⟨h3,h4⟩|⟨x,y⟩
    all_goals omega⟩

instance {n : ℕ} (a b : Fin n) (h : a≠b) : DecidableRel (forkPlus a b h).Adj := by
  intro i j
  change Decidable (forwardForkPlus a b i j ∨ forwardForkPlus a b j i)
  unfold forwardForkPlus
  infer_instance

variable {V : Type*} (G : SimpleGraph V)

theorem forkPlus_inside_embedding (e : Fin 5 ↪ V)
    (edges : ∀ i j,forkGraph.Adj i j → G.Adj (e i) (e j))
    {a b : Fin 5} (adj : G.Adj (e a) (e b)) :
    ∀ i j,(forkPlus a b (fun h=>adj.ne (congrArg e h))).Adj i j → G.Adj (e i) (e j) := by
  have one (i j : Fin 5) (p : forwardForkPlus a b i j) : G.Adj (e i) (e j) := by
    rcases p with h|h|⟨x,y⟩
    · exact edges i j (Or.inl (Or.inl h))
    · exact edges i j (Or.inl (Or.inr h))
    · rw [show i=a from Fin.ext x,show j=b from Fin.ext y]
      exact adj
  intro i j p
  rcases p with p|p
  · exact one i j p
  · exact (one j i p).symm

def extraVertexEmbedding (e : Fin 5 ↪ V) (w : V) (out : ∀ j,e j≠w) : Fin 6 ↪ V :=
  ⟨Fin.snoc e w,by
    intro i j eq
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · rfl
    · simp only [Fin.snoc_last,Fin.snoc_castSucc] at eq
      exact False.elim (out _ eq.symm)
    · simp only [Fin.snoc_last,Fin.snoc_castSucc] at eq
      exact False.elim (out _ eq)
    · simp only [Fin.snoc_castSucc] at eq
      exact congrArg Fin.castSucc (e.injective eq)⟩

theorem extraVertex_has_edges (e : Fin 5 ↪ V)
    (edges : ∀ i j,forkGraph.Adj i j → G.Adj (e i) (e j))
    (a : Fin 5) (w : V) (out : ∀ j,e j≠w) (adj : G.Adj (e a) w) :
    ∀ i j,(forkPlus a.castSucc (Fin.last 5) (Fin.castSucc_ne_last a)).Adj i j →
      G.Adj (extraVertexEmbedding e w out i) (extraVertexEmbedding e w out j) := by
  let E := extraVertexEmbedding e w out
  have last : ∀ j : Fin 5, E j.castSucc=e j := by
    intro j
    change Fin.snoc (α := fun _ : Fin 6=>V) (fun k : Fin 5=>e k) w j.castSucc=e j
    exact Fin.snoc_castSucc (α := fun _ : Fin 6=>V) w (fun k : Fin 5=>e k) j
  have final : E (Fin.last 5)=w := by
    change Fin.snoc (α := fun _ : Fin 6=>V) (fun k : Fin 5=>e k) w (Fin.last 5)=w
    exact Fin.snoc_last (α := fun _ : Fin 6=>V) w (fun k : Fin 5=>e k)
  have old {i j : Fin 6} (hi : i.val<5) (hj : j.val<5)
      (p : forwardFork ⟨i.val,hi⟩ ⟨j.val,hj⟩) :
      G.Adj (E i) (E j) := by
    let i' : Fin 5 := ⟨i.val,hi⟩
    let j' : Fin 5 := ⟨j.val,hj⟩
    have ie : i'.castSucc=i := Fin.ext rfl
    have je : j'.castSucc=j := Fin.ext rfl
    rw [←ie,←je,last,last]
    exact edges i' j' (Or.inl p)
  have both (i j : Fin 6) (p : forwardForkPlus a.castSucc (Fin.last 5) i j) :
      G.Adj (E i) (E j) := by
    rcases p with h|h|⟨x,y⟩
    · exact old (by omega) (by rcases h.2 with h|h|h <;> omega) (Or.inl h)
    · exact old (by omega) (by omega) (Or.inr h)
    · rw [show i=a.castSucc from Fin.ext x,show j=Fin.last 5 from Fin.ext y,last,final]
      exact adj
  intro i j p
  rcases p with p|p
  · exact both i j p
  · exact (both j i p).symm

#print axioms extraVertex_has_edges
end LapComplement
