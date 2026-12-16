module
public import ConvexUnfolding.Bounds.FineGrainedResults
@[expose] public section
open Complexity ConvexUnfolding ConvexUnfolding.SATEncoding ConvexUnfolding.FineGrained
namespace PalomarUnfolding

/-- A single machine decides Boolean satisfiability at the supplied variable/clause clock. -/
def SatisfiesWithin (f : Nat → Nat → Nat) : Prop :=
  ∃ M : Machine, ∀ s : Source3, ∃ b tape,
    runInput M (f s.src.variables s.src.clauses.length) s.word = some (b,tape) ∧
    (b = true ↔ SAT.Satisfiable s.src.clauses)

/-- No fixed power saving in the sum of the variable and clause counts on width-three CNF. -/
def SATHard : Prop := ∀ p q : Nat, p < q → ¬ ∃ M : Machine, ∃ time : Source3 → Nat,
  (∀ s, ∃ b tape, runInput M (time s) s.word = some (b,tape) ∧ (b = true ↔ SAT.Satisfiable s.src.clauses)) ∧
  ScaledClock p q Source3.size Source3.bits time

private theorem toHard (h : SATHard) : SATPowerHypothesis := by
  rintro p q hlt ⟨M,t,hM,ht⟩
  apply h p q hlt
  refine ⟨M,t,fun s => ?_,ht⟩
  obtain ⟨b,tape,hr,hb⟩ := hM s
  exact ⟨b,tape,hr,hb.trans (positive_source_iff_satisfiable s.src s.covers)⟩

theorem face_power (h : SATHard) (v : Variant) {p q : Nat} (hp : p < q) :
    (¬ TargetDecisionClock v faceCount p q) ∧ (¬ TargetCountingClock v faceCount p q) :=
  face_power_bounds (toHard h) v hp

theorem bit_power (h : SATHard) (v : Variant) {p q : Nat} (hp : 3*p < q) :
    (¬ TargetDecisionClock v List.length p q) ∧ (¬ TargetCountingClock v List.length p q) :=
  bit_power_bounds (toHard h) v hp

theorem bit_upper (v : Variant) : ∃ (D N : Machine) (A : Nat), SublinearExponent (bitRate A) ∧
    (∀ x, DecidesAt D (targetLanguage v) x (2^(bitRate A x.length))) ∧
    CountsWithin N (targetCount v) (fun x => 2^(bitRate A x.length)) :=
  subexponential_algorithms v

theorem sat_profile : ∃ C, ∀ (v : Variant) (T : Nat → Nat → Nat),
    (∀ {a b c d : Nat}, a ≤ b → c ≤ d → T a c ≤ T b d) →
    ∀ solver : Machine, (∀ y mesh, BinaryTarget.parseMesh y = some mesh →
      DecidesAt solver (targetLanguage v) y (T mesh.faces.length y.length)) →
    ∃ c k, SatisfiesWithin (fun n m => powerBound c k (48*(n+m+1)*((n+m+2).log2+1)) +
      T (1828+12*n+108*m) (C*(n+m+1)^3*((n+m+2).log2+1)^2)) := by
  obtain ⟨C,hC⟩ := decision_face_wire_transfer
  refine ⟨C,fun v T hT S hS => ?_⟩
  obtain ⟨c,k,H⟩ := hC v T hT S hS
  obtain ⟨M,hM⟩ := (threeSATWithin_iff_decides_satisfiability _).mp H
  exact ⟨c,k,M,fun s => hM s.src s.covers s.width⟩

end PalomarUnfolding
