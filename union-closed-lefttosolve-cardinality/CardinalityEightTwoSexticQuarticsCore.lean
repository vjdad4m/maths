import CardinalityEightOneSevenBoard
import CardinalityPairedCliqueSearch

namespace UnionClosedBoundary.TwoSexticQuartics
open Finset EightOneSeven

def sextics : List ℕ := (List.range 256).filter (fun a => width a == 6)

def quarts : List ℕ := (List.range 256).filter (fun a => width a == 4)

def qboard (d e : ℕ) : List ℕ := quarts.filter (fun a => a ||| d == d || a ||| e == e)

def qedge (d e a b : ℕ) : Bool :=
  let u := a ||| b
  width u != 6 || u == d || u == e

def qcap (d e : ℕ) : Prop := searchPairedClique (qedge d e) 70 16 (qboard d e) = false

instance (d e : ℕ) : Decidable (qcap d e) := by unfold qcap; infer_instance

theorem board_len (d e : ℕ) : (qboard d e).length ≤ 70 := by
  have hn : quarts.length ≤ 70 := by decide +kernel
  exact (List.length_filter_le ..).trans hn

theorem qedge_sym (d e : ℕ) : qedge d e = qedge e d := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp only [qedge,Bool.or_eq_true]
  tauto

end UnionClosedBoundary.TwoSexticQuartics
