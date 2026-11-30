import CardinalityEightThreeSexticNormalizeCore

namespace UnionClosedBoundary.ThreeSexticNormalize
open Finset EightOneSeven TwoSexticQuartics

def allowed (S : Finset ℕ) (a : ℕ) : Bool := width a != 6 || decide (a ∈ S)

def cover (S : Finset ℕ) (a : ℕ) : Bool := (sextics.filter (· ∈ S)).any (contained a)

def covered (S : Finset ℕ) (r : ℕ) : List ℕ :=
  (if r == 3 then triples else quarts).filter (cover S)

def rootJoins (R : List ℕ) : List ℕ :=
  R.foldl (fun acc r => acc ++ acc.map (fun a => a ||| r)) [0]

def noHost (S : Finset ℕ) (R : List ℕ) : Bool :=
  (sextics.filter (· ∈ S)).all (fun d => R.any (fun a => !(contained a d)))

def pureGood (S : Finset ℕ) (rj : List ℕ) (a b : ℕ) : Bool :=
  rj.all (fun r => allowed S (a ||| b ||| r))

def mixedBoard3 (S : Finset ℕ) (R : List ℕ) : List ℕ :=
  (covered S 3).filter (fun a => !(R.contains a) && pureGood S (rootJoins R) a a)

def mixedCheck3 (S : Finset ℕ) (R : List ℕ) : Prop :=
  searchPairedClique (pureGood S (rootJoins R)) 64 (15-R.length) (mixedBoard3 S R) = false

instance (S : Finset ℕ) (R : List ℕ) : Decidable (mixedCheck3 S R) := by
  unfold mixedCheck3; infer_instance

theorem mixedBoard3Len (S : Finset ℕ) (R : List ℕ) : (mixedBoard3 S R).length ≤ 64 := by
  have ht : triples.length ≤ 64 := by decide +kernel
  exact (List.length_filter_le ..).trans ((List.length_filter_le ..).trans ht)

def outer3 (S : Finset ℕ) (d : ℕ) : List ℕ :=
  (covered S 4).filter (fun a => !(contained a d))

def inside3 (S : Finset ℕ) (d q : ℕ) : List ℕ :=
  triples.filter (fun t => contained t d && allowed S (t ||| q))

def outerGood3 (S : Finset ℕ) (q a b : ℕ) : Bool := allowed S (a ||| b ||| q)

def outCheck3 (S : Finset ℕ) (d q : ℕ) : Prop :=
  searchPairedClique (outerGood3 S q) 64 15 (inside3 S d q) = false

instance (S : Finset ℕ) (d q : ℕ) : Decidable (outCheck3 S d q) := by
  unfold outCheck3; infer_instance

theorem inside3Len (S : Finset ℕ) (d q : ℕ) : (inside3 S d q).length ≤ 64 := by
  have ht : triples.length ≤ 64 := by decide +kernel
  exact (List.length_filter_le ..).trans ht

def outerProfile (S : Finset ℕ) : Prop :=
  ∀ d ∈ S, ∀ q ∈ outer3 S d, outCheck3 S d q
instance (S : Finset ℕ) : Decidable (outerProfile S) := by unfold outerProfile; infer_instance

def twoProfile (S : Finset ℕ) (r : ℕ) : Prop :=
  ∀ s ∈ covered S 3, r < s →
    noHost S [r,s] = true → (rootJoins [r,s]).all (allowed S) = true → mixedCheck3 S [r,s]
instance (S : Finset ℕ) (r : ℕ) : Decidable (twoProfile S r) := by unfold twoProfile; infer_instance

def threeProfile (S : Finset ℕ) (r : ℕ) : Prop :=
  ∀ s ∈ covered S 3, r < s → noHost S [r,s] = false →
    ∀ t ∈ covered S 3, s < t → noHost S [r,t] = false → noHost S [s,t] = false →
    noHost S [r,s,t] = true → (rootJoins [r,s,t]).all (allowed S) = true →
    mixedCheck3 S [r,s,t]
instance (S : Finset ℕ) (r : ℕ) : Decidable (threeProfile S r) := by unfold threeProfile; infer_instance

end UnionClosedBoundary.ThreeSexticNormalize
