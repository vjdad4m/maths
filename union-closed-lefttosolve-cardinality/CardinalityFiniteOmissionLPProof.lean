import CardinalityFiniteOmissionLPSemantics

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)

inductive LPProof (n : ℕ) (s : OmissionShape) (H : List ℕ) : List (ℕ×Bool) → Type
  | leaf {S} (L : ShapeLPCombo n) (check : lpPass s H S L) : LPProof n s H S
  | split {S} (a : ℕ) (absent : LPProof n s H ((a,false)::S))
      (present : LPProof n s H ((a,true)::S)) : LPProof n s H S

theorem LPProof.sound {n : ℕ} {s : OmissionShape} {H : List ℕ} {S : List (ℕ×Bool)}
    (P : LPProof n s H S) : ∀ _M : ShapeLPModel n s H S, False := by
  induction P with
  | leaf L check =>
    intro M
    exact shapeLP_check_sound L check M
  | @split S a _ _ first second =>
    intro M
    have push (v : Bool) (e : M.v a = if v then 1 else 0) :
        ShapeLPModel n s H ((a,v)::S) := by
      refine ⟨M.v,M.binary,M.zero,M.closed,M.known,M.bad,?_⟩
      intro b w bw
      rcases List.mem_cons.mp bw with p|p
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
        exact e
      · exact M.fixed _ _ p
    rcases M.binary a with h|h
    · exact first (push false h)
    · exact second (push true h)

theorem cardinalityWeighted_from_LPProof {V : Type*} [DecidableEq V]
    {n : ℕ} {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding n F U) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (H : List ℕ) (hH : H.toFinset ⊆ F.image E.f)
    (P : LPProof n E.shape H []) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1)) ≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_contra! n'
  have neg (x : V) : score F x < 0 := lt_of_not_ge (fun hx =>
    (not_le_of_gt (n' x)) ((score_nonneg_iff F x).mp hx))
  exact P.sound (model_of_omission_family F U E hsub hu hmin H hH neg []
    (fun _ _ c => False.elim (List.not_mem_nil c)))

#print axioms cardinalityWeighted_from_LPProof
end UnionClosedBoundary.FiniteMask
