import CubicSharpUniversal

/-! A sharp minimum edge cover at order 30m−2 has a maximal-deficiency Tutte cut. -/
namespace CubicExtremalCut
open Finset SimpleGraph MatchingTotal SharpCoverTranslation TuttePadding
open CubicOddDeficiency CubicLocalCut CubicSharpUniversal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cut_exists_even (hG : ∀ x,G.degree x=3) {m : ℕ} (hm : 0<m)
    (even : Even (Fintype.card V))
    (ex : ∀ E : Family V,EdgeCover G E → Fintype.card V/2+m≤E.card) :
    ∃ S : Set V, S.ncard+2*m ≤ (D G S).coe.oddComponents.ncard := by
  classical
  let k := 2*(m-1)
  obtain ⟨hh,hN⟩ := even
  have evenK : Even k := ⟨m-1,by dsimp [k]; omega⟩
  by_contra! h
  have allCuts (S : Set V) : (D G S).coe.oddComponents.ncard ≤ S.ncard+k := by
    have H := h S
    have C := left_cut_card G S
    have parity := odd_ncard_oddComponents ((D G S).coe)
    by_cases q : Odd (D G S).coe.oddComponents.ncard
    · obtain ⟨a,ha⟩ := q
      obtain ⟨b,hb⟩ := parity.mp ⟨a,ha⟩
      change Nat.card (D G S).verts = _ at hb
      dsimp [k]
      omega
    · obtain ⟨a,ha⟩ := Nat.not_odd_iff_even.mp q
      obtain ⟨b,hb⟩ := Nat.not_odd_iff_even.mp (fun t=>q (parity.mpr t))
      change Nat.card (D G S).verts = _ at hb
      dsimp [k]
      omega
  obtain ⟨P,hP⟩ := perfect_extension_of G ⟨hh,hN⟩ evenK allCuts
  obtain ⟨M,hM,mat,ordM⟩ := matching_from_pad G hP
  obtain ⟨E,hE,H⟩ := cover_extend_matching G (incident G hG) hM mat
  have lower := ex E hE
  dsimp [k] at ordM
  omega

theorem cut_exists (hG : ∀ x,G.degree x=3) {m : ℕ} (hm : 0<m)
    (ord : Fintype.card V=30*m-2)
    (ex : ∀ E : Family V,EdgeCover G E → 16*m-1≤E.card) :
    ∃ S : Set V, S.ncard+2*m ≤ (D G S).coe.oddComponents.ncard :=
  cut_exists_even G hG hm ⟨15*m-1,by omega⟩ (fun E h=>by have L:=ex E h; omega)

theorem cut_deficit_exact (hG : ∀x,G.degree x=3) (conn : G.Connected)
    (small : ∀ s : Finset V,s.Nonempty → s≠univ → Odd s.card → crossing G s=1 → 9≤s.card)
    {m : ℕ} (hm : 0<m) (ord : Fintype.card V=30*m-2)
    (ex : ∀ E : Family V,EdgeCover G E → 16*m-1≤E.card) :
    ∃ S : Set V, (D G S).coe.oddComponents.ncard=S.ncard+2*m := by
  obtain ⟨S,hs⟩ := cut_exists G hG hm ord ex
  have h := deficiency_scaled G true hG conn small S
  change 15*(D G S).coe.oddComponents.ncard≤Fintype.card V+15*S.ncard+2 at h
  exact ⟨S,by omega⟩

#print axioms cut_deficit_exact
end CubicExtremalCut
