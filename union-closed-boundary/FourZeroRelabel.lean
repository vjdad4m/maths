import FifthFourZeroTraces
import Mathlib.Data.Fintype.EquivFin

namespace UnionClosedBoundary
open Finset

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype U]

private def pullTrace (e : U ↪ V) (A : Finset (Finset V)) : Finset (Finset U) :=
  univ.powerset.filter (fun S => S.map e ∈ A)

omit [DecidableEq U] in
private theorem mem_pullTrace (e : U ↪ V) (A : Finset (Finset V)) (S : Finset U) :
    S ∈ pullTrace e A ↔ S.map e ∈ A := by simp [pullTrace]

omit [DecidableEq U] in
private theorem map_pullTrace (e : U ↪ V) (A : Finset (Finset V))
    (hA : A ⊆ ((univ : Finset U).map e).powerset) :
    (pullTrace e A).map (mapEmbedding e).toEmbedding = A := by
  ext S
  constructor
  · intro hh
    obtain ⟨T,hT,rfl⟩ := mem_map.mp hh
    exact (mem_pullTrace e A T).mp hT
  · intro h
    have sub := mem_powerset.mp (hA h)
    let T := (univ : Finset U).filter (fun u => e u ∈ S)
    have eq : T.map e = S := by
      ext v
      constructor
      · intro hv
        obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
        exact (mem_filter.mp hu).2
      · intro hv
        obtain ⟨u,_,eu⟩ := mem_map.mp (sub hv)
        exact mem_map.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,eu.symm ▸ hv⟩,eu⟩
    exact mem_map.mpr ⟨T,(mem_pullTrace e A T).mpr (eq.symm ▸ h),eq⟩

private theorem pullTrace_score (e : U ↪ V) (A : Finset (Finset V))
    (hA : A ⊆ ((univ : Finset U).map e).powerset) (k : U) :
    traceScore (e k) A = traceScore k (pullTrace e A) := by
  calc
    traceScore (e k) A =
        traceScore (e k) ((pullTrace e A).map (mapEmbedding e).toEmbedding) :=
      congrArg (traceScore (e k)) (map_pullTrace e A hA).symm
    _ = traceScore k (pullTrace e A) := by
      unfold traceScore
      rw [sum_map]
      apply sum_congr rfl
      intro T _
      change (if e k ∈ T.map e then (-1 : ℝ) else 1) = _
      simp

private theorem pullTrace_closed (e : U ↪ V) (A : Finset (Finset V))
    (hA : InterClosed A) : InterClosed (pullTrace e A) := by
  intro S hs T ht
  apply (mem_pullTrace e A _).mpr
  rw [map_inter]
  exact hA _ ((mem_pullTrace e A _).mp hs) _ ((mem_pullTrace e A _).mp ht)

private theorem pullTrace_compatible (e : U ↪ V) (A B D : Finset (Finset V))
    (h : TraceCompatible A B D) :
    TraceCompatible (pullTrace e A) (pullTrace e B) (pullTrace e D) := by
  intro S hs T ht
  apply (mem_pullTrace e A _).mpr
  rw [map_inter]
  exact h _ ((mem_pullTrace e B _).mp hs) _ ((mem_pullTrace e D _).mp ht)

/-- Any checked trace certificate transports along an embedding to the
image of the labeled universe. -/
theorem traceCertificate_map (e : U ↪ V) (h : TraceCertificate (univ : Finset U)) :
    TraceCertificate ((univ : Finset U).map e) := by
  intro A R ha hbot hAclosed hrows hpairs
  let A' := pullTrace e A
  let f := pullTrace e
  let R' := R.image f
  have hcard (B : Finset (Finset V)) (hb : B ⊆ ((univ : Finset U).map e).powerset) :
      (f B).card = B.card := by
    rw [← card_map (f := (mapEmbedding e).toEmbedding), map_pullTrace e B hb]
  have hs : A' ⊆ (univ : Finset U).powerset := filter_subset _ _
  have bot' : ∅ ∈ A' := (mem_pullTrace e A ∅).mpr (by simpa using hbot)
  have rows' : ∀ B ∈ R', B ⊆ (univ : Finset U).powerset ∧ InterClosed B ∧
      A'.card < B.card ∧ TraceCompatible A' A' B := by
    intro B hb
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hb
    obtain ⟨sub,closed,more,compat⟩ := hrows D hd
    exact ⟨filter_subset _ _,pullTrace_closed e D closed,
      by change (f A).card < (f D).card; rw [hcard A ha,hcard D sub]; exact more,
      pullTrace_compatible e A A D compat⟩
  have pairs' : ∀ B ∈ R', ∀ D ∈ R', B ≠ D → TraceCompatible A' B D := by
    intro B hb D hd neq
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hb
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hd
    exact pullTrace_compatible e A S T (hpairs S hs T ht (fun eq => neq (congrArg f eq)))
  obtain ⟨k,_,hk⟩ := h A' R' hs bot' (pullTrace_closed e A hAclosed) rows' pairs'
  refine ⟨e k,mem_map.mpr ⟨k,mem_univ _,rfl⟩,?_⟩
  intro B hb
  rw [pullTrace_score e A ha,pullTrace_score e B (hrows B hb).1]
  exact hk (f B) (mem_image.mpr ⟨B,hb,rfl⟩)

/-- It suffices to check on four labeled elements once. -/
theorem traceCertificate_of_fin4 (Z : Finset V) (hz : Z.card = 4)
    (h : TraceCertificate (univ : Finset (Fin 4))) : TraceCertificate Z := by
  let q := (Z.equivFinOfCardEq hz).symm
  let e : Fin 4 ↪ V := q.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have he : (univ : Finset (Fin 4)).map e = Z := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_map.mp hv
      exact (q i).property
    · intro hv
      let v' : Z := ⟨v,hv⟩
      have eq : q (q.symm v') = v' := q.apply_symm_apply v'
      exact mem_map.mpr ⟨q.symm v',mem_univ _,congrArg Subtype.val eq⟩
  exact he ▸ traceCertificate_map e h

#print axioms traceCertificate_map
#print axioms traceCertificate_of_fin4
end UnionClosedBoundary
