module

public import ConvexUnfolding.Bounds.DecisionTransfer
public import ConvexUnfolding.Bounds.QueryBits
public import ConvexUnfolding.Bounds.ExponentBounds

/-! Conditional power-saving lower bounds for uniform decision machines on both unfolding languages. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained

open Complexity SATEncoding

/-- A width-at-most-three CNF and its declared variable range. -/
structure Source3 where
  src : BinarySource.Source
  covers : Covers (List.range src.variables) src.clauses
  width : ∀ c ∈ src.clauses, c.length ≤ 3

namespace Source3

def size (s : Source3) := s.src.variables+s.src.clauses.length
def word (s : Source3) := BinarySource.encode s.src
def bits (s : Source3) := s.word.length
noncomputable def query (s : Source3) := geometricQuery s.word

end Source3

/-- Faces in the result of the project's checked mesh parser; a parse failure receives size zero. -/
def faceCount (y : Word) : Nat := ((BinaryTarget.parseMesh y).map (fun m => m.faces.length)).getD 0

/-- A single physical decider, with a separate input-dependent upper bound on its fuel. -/
def TargetDecisionClock (v : Variant) (size : Word → Nat) (p q : Nat) : Prop :=
  ∃ M : Machine, ∃ time : Word → Nat,
    (∀ x, DecidesAt M (targetLanguage v) x (time x)) ∧ ScaledClock p q size List.length time

/-- The machine is uniform over all covered width-at-most-three source instances. -/
def SATClock (p q : Nat) : Prop :=
  ∃ M : Machine, ∃ time : Source3 → Nat,
    (∀ s, DecidesAt M (fun x => 0 < BinarySource.count x) s.word (time s)) ∧
      ScaledClock p q Source3.size Source3.bits time

/-- No fixed saving in the power of n+m is achievable for 3-SAT. This is used as a premise. -/
def SATPowerHypothesis : Prop := ∀ p q : Nat, p < q → ¬ SATClock p q

theorem query_faces_linear (s : Source3) : faceCount s.query ≤ 1828*(s.size+1) := by
  obtain ⟨m,hm,hF⟩ := UnfoldingQuerySize.at_most_three_query_faces s.src s.covers s.width
  change (BinaryTarget.parseMesh s.query) = some m at hm
  simp only [faceCount,hm,Option.map_some,Option.getD_some,Source3.size]
  omega

private theorem pullback_bits {p q : Nat} {size time : Word → Nat}
    (h : ScaledClock p q size List.length time) :
    ScaledClock p q (fun s : Source3 => size s.query) Source3.bits (fun s => time s.query) := by
  obtain ⟨B,j,hB⟩ := polyTime_output_length geometricQuery_polyTime
  exact (h.comp Source3.query).replaceBits (B:=B) (j:=j) (fun s => hB s.word)

private theorem lift_decider {p q r u : Nat} {v : Variant} {size : Word → Nat}
    (clock : ∀ time : Word → Nat, ScaledClock p q size List.length time →
      ScaledClock r u Source3.size Source3.bits (fun s => time s.query))
    (h : TargetDecisionClock v size p q) : SATClock r u := by
  obtain ⟨S,t,hS,ht⟩ := h
  obtain ⟨M,c,k,hM⟩ := decision_query_transfer v S
  refine ⟨M,fun s => powerBound c k s.bits + t s.query,?_,(clock t ht).addPoly c k⟩
  intro s
  exact hM s.word _ (hS s.query)

/-- A target decider of face exponent p/q yields the same source exponent in n+m. -/
theorem face_decider_to_sat (v : Variant) {p q : Nat}
    (h : TargetDecisionClock v faceCount p q) : SATClock p q :=
  lift_decider (fun _ ht => (pullback_bits ht).face query_faces_linear) h

/-- A target decider of bit exponent p/q yields a source exponent (6p+1)/(2q).
The squared logarithm in the wire-length bound is included in this estimate. -/
theorem bit_decider_to_sat (v : Variant) {p q : Nat}
    (h : TargetDecisionClock v List.length p q) : SATClock (6*p+1) (2*q) := by
  obtain ⟨K,hK⟩ := query_length_upper
  exact lift_decider (fun _ ht => (pullback_bits ht).bit (K:=K)
    (fun s => hK s.src s.covers s.width)) h

/-- Conditional lower bound against every fixed saving in the face exponent. -/
theorem no_face_decider (h : SATPowerHypothesis) (v : Variant) {p q : Nat} (hp : p<q) :
    ¬ TargetDecisionClock v faceCount p q :=
  fun solver => h _ _ hp (face_decider_to_sat v solver)

/-- Conditional lower bound against every fixed bit exponent strictly below one third. -/
theorem no_bit_decider (h : SATPowerHypothesis) (v : Variant) {p q : Nat} (hp : 3*p<q) :
    ¬ TargetDecisionClock v List.length p q :=
  fun solver => h _ _ (ScaledClock.bitExponent_lt hp) (bit_decider_to_sat v solver)

#print axioms face_decider_to_sat
#print axioms bit_decider_to_sat
#print axioms no_face_decider
#print axioms no_bit_decider
end ConvexUnfolding.FineGrained
