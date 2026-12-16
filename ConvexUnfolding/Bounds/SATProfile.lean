module

public import ConvexUnfolding.Bounds.DecisionTransfer
public import ConvexUnfolding.Bounds.QueryBits

/-! The parameterized transfer with both geometric face count and complete
binary query length, and the ordinary assignment semantics of the SAT clock. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained
open Complexity SATEncoding UnfoldingQuerySize

/-- Positivity of the counted finite assignments on a covered source is
ordinary SAT satisfiability. Restricting an arbitrary satisfying assignment
to the declared variables preserves every literal in the formula. -/
theorem positive_source_iff_satisfiable (s : BinarySource.Source)
    (hc : Covers (List.range s.variables) s.clauses) :
    0 < BinarySource.count (BinarySource.encode s) ↔ SAT.Satisfiable s.clauses := by
  rw [BinarySource.count_encode s hc, MachineCounting.satCount, CountingBridge.countWords_pos_iff]
  constructor
  · rintro ⟨w, _, hw⟩
    exact ⟨MachineCounting.wordAssignment w, hw⟩
  · rintro ⟨a, ha⟩
    let w := MachineCounting.assignmentWord s.variables a
    refine ⟨w, MachineCounting.assignmentWord_length .., ?_⟩
    apply Eq.trans _ ha
    apply CountingSource.evalCNF_congr_on_variables (List.range s.variables) s.clauses hc
    intro i hi
    simp [w, MachineCounting.wordAssignment, MachineCounting.assignmentWord,
      List.getD, List.mem_range.mp hi]

/-- The source-clock predicate is equivalent to the existence of a machine
correct for existential Boolean satisfiability on every width-three formula. -/
theorem threeSATWithin_iff_decides_satisfiability (f : Nat → Nat → Nat) :
    ThreeSATWithin f ↔ ∃ M : Machine, ∀ (s : BinarySource.Source),
      Covers (List.range s.variables) s.clauses → SAT.IsThreeCNF s.clauses →
      ∃ b tape, runInput M (f s.variables s.clauses.length) (BinarySource.encode s) =
        some (b,tape) ∧ (b = true ↔ SAT.Satisfiable s.clauses) := by
  constructor <;> rintro ⟨M,h⟩ <;> refine ⟨M,?_⟩ <;> intro s hc h3
  · obtain ⟨b,tape,hr,hb⟩ := h s hc h3
    exact ⟨b,tape,hr,hb.trans (positive_source_iff_satisfiable s hc)⟩
  · obtain ⟨b,tape,hr,hb⟩ := h s hc h3
    exact ⟨b,tape,hr,hb.trans (positive_source_iff_satisfiable s hc).symm⟩

/-- Wire-length envelope for width-three reductions with n variables and m clauses. -/
def queryBitBound (C n m : Nat) := C*(n+m+1)^3*((n+m+2).log2+1)^2

/-- The constant C in the wire-length bound is uniform over both unfolding
variants, every proposed target time function, and every solver. -/
theorem decision_face_wire_transfer : ∃ C, ∀ (v : Variant) (T : Nat → Nat → Nat),
    (∀ {a b c d : Nat}, a ≤ b → c ≤ d → T a c ≤ T b d) →
    ∀ solver : Machine, (∀ y mesh, BinaryTarget.parseMesh y = some mesh →
      DecidesAt solver (targetLanguage v) y (T mesh.faces.length y.length)) →
    ∃ c k, ThreeSATWithin (fun n m => powerBound c k (formulaBitBound n m) +
      T (1828+12*n+108*m) (queryBitBound C n m)) := by
  obtain ⟨C,hC⟩ := query_length_upper
  refine ⟨C,?_⟩
  intro v T hm solver hs
  obtain ⟨M,c,k,hM⟩ := decision_query_transfer v solver
  refine ⟨c,k,M,?_⟩
  intro s hc h3
  obtain ⟨mesh,hmesh,hfaces⟩ := at_most_three_query_faces s hc h3
  have ht := hM (BinarySource.encode s) _ (hs (query s) mesh hmesh)
  exact ht.mono (Nat.add_le_add (powerBound_mono c k (source_length_upper s hc h3))
    (hm hfaces (hC s hc h3)))

/-- If 3-SAT has no machine at the induced (n,m) profile, a correct
unfolding solver with the proposed two-parameter clock cannot exist. -/
theorem no_face_wire_solver_of_sat_profile (v : Variant) (T : Nat → Nat → Nat)
    (hm : ∀ {a b c d : Nat}, a ≤ b → c ≤ d → T a c ≤ T b d)
    (hard : ∀ C c k, ¬ ThreeSATWithin (fun n m => powerBound c k (formulaBitBound n m) +
      T (1828+12*n+108*m) (queryBitBound C n m))) :
    ¬ ∃ solver : Machine, ∀ y mesh, BinaryTarget.parseMesh y = some mesh →
      DecidesAt solver (targetLanguage v) y (T mesh.faces.length y.length) := by
  rintro ⟨solver,hs⟩
  obtain ⟨C,hC⟩ := decision_face_wire_transfer
  obtain ⟨c,k,h⟩ := hC v T hm solver hs
  exact hard C c k h

#print axioms positive_source_iff_satisfiable
#print axioms threeSATWithin_iff_decides_satisfiability
#print axioms decision_face_wire_transfer
#print axioms no_face_wire_solver_of_sat_profile
end ConvexUnfolding.FineGrained
