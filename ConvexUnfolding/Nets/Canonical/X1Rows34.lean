module

public import ConvexUnfolding.Nets.Canonical.X1FracRows
public import ConvexUnfolding.Nets.Canonical.X1CandTree

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Bounded canonical nominal contact margin checks

Every coefficient is computed from the registered nominal slot family.
No row coefficient table or additional correctness premise is introduced.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem x1_rows_34 : (List.range' 1088 32).all (fun i => nominalContactCheck
    (ConvexUnfolding.SectionI.CanB.candFlat.getD i (0,0,0,[])))=true := by
  rw [← X1F.nominalContactCheckF2_eq]; simp only [← candFlatF_app]; decide +kernel

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.x1_rows_34
